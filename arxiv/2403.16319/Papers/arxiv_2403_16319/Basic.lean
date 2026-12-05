module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, "Erasure codes and Tur\'an
   hypercube problems", arXiv:2403.16319, https://arxiv.org/abs/2403.16319. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CubicalComplex.Subcube.Flag
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.InformationTheory.Coding.BinaryHamming
public import Mathlib.Order.Filter.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Foundations for Erasure List-Decodable Codes and Turán Hypercube Problems

This module establishes the foundational definitions and basic properties for the formalization of
Noga Alon, *Erasure codes and Turán hypercube problems* (`arXiv:2403.16319`), using canonical
hypercube, uniform hypergraph, and binary vector space carriers:

1. **Erasure list-decodable codes and subcube hitting sets**: `IsErasureListDecodable`, its
   subcube characterization `isErasureListDecodable_iff_forall_subcube`, `HitsAllSubcubes`, and
   complement duality `hitsAllSubcubes_iff_compl_isErasureListDecodable`.
2. **Subcube hitting numbers `g(n, d)` and asymptotic limit `γ_d`**: `subcubeHittingNumber`,
   code-size duality `subcubeHittingNumber_add_max_erasureCode`, density monotonicity
   `subcubeHittingNumber_div_mono`, limit `gamma` and convergence
   `tendsto_subcubeHittingNumber_div_two_pow`, and exact evaluation `subcubeHittingNumber_one` and
   `gamma_one`.
3. **Positive-density list bound `L(d)`**: `HasPosDensityCode`, `posDensityListBound`, and the
   trivial upper bound `posDensityListBound_le_two_pow`.
4. **Hypergraph and graph `r`-augmentations, daisies, and linear-independence hypergraphs**:
   `augmentation`, `graphAugmentation`, `augmentation_embeds_of_embeds`,
   `augmentation_embeds_subcube_le`, `daisyHypergraph`, and `linearIndepHypergraph`.
5. **Basis probability `P(t)` and limit `c`**: `basisProb`, recurrence `basisProb_succ`,
   monotonicity `basisProb_strictAnti`, limit `basisProbLim`, tail lower bound
   `basisProb_tail_lower_bound`, and numerical bounds `0.28 < basisProbLim < 0.30`.

## Main declarations

* `Papers.«arxiv-2403.16319».IsErasureListDecodable`
* `Papers.«arxiv-2403.16319».isErasureListDecodable_iff_forall_subcube`
* `Papers.«arxiv-2403.16319».isErasureListDecodable_mono_L`
* `Papers.«arxiv-2403.16319».isErasureListDecodable_subset`
* `Papers.«arxiv-2403.16319».HitsAllSubcubes`
* `Papers.«arxiv-2403.16319».hitsAllSubcubes_iff_compl_isErasureListDecodable`
* `Papers.«arxiv-2403.16319».subcubeHittingNumber`
* `Papers.«arxiv-2403.16319».exists_hitsAllSubcubes_card_eq_subcubeHittingNumber`
* `Papers.«arxiv-2403.16319».subcubeHittingNumber_le_card_of_hitsAllSubcubes`
* `Papers.«arxiv-2403.16319».subcubeHittingNumber_le_two_pow`
* `Papers.«arxiv-2403.16319».subcubeHittingNumber_add_max_erasureCode`
* `Papers.«arxiv-2403.16319».two_mul_subcubeHittingNumber_le_succ`
* `Papers.«arxiv-2403.16319».subcubeHittingNumber_div_mono`
* `Papers.«arxiv-2403.16319».gamma`
* `Papers.«arxiv-2403.16319».tendsto_subcubeHittingNumber_div_two_pow`
* `Papers.«arxiv-2403.16319».subcubeHittingNumber_one`
* `Papers.«arxiv-2403.16319».gamma_one`
* `Papers.«arxiv-2403.16319».HasPosDensityCode`
* `Papers.«arxiv-2403.16319».hasPosDensityCode_mono_L`
* `Papers.«arxiv-2403.16319».posDensityListBound`
* `Papers.«arxiv-2403.16319».hasPosDensityCode_two_pow`
* `Papers.«arxiv-2403.16319».hasPosDensityCode_posDensityListBound`
* `Papers.«arxiv-2403.16319».posDensityListBound_le_of_hasPosDensityCode`
* `Papers.«arxiv-2403.16319».le_posDensityListBound_of_not_hasPosDensityCode`
* `Papers.«arxiv-2403.16319».lt_posDensityListBound_of_not_hasPosDensityCode`
* `Papers.«arxiv-2403.16319».posDensityListBound_le_two_pow`
* `Papers.«arxiv-2403.16319».augmentation`
* `Papers.«arxiv-2403.16319».card_edges_augmentation`
* `Papers.«arxiv-2403.16319».card_edges_augmentation_of_le`
* `Papers.«arxiv-2403.16319».augmentation_embeds_of_embeds`
* `Papers.«arxiv-2403.16319».augmentation_embeds_subcube_le`
* `Papers.«arxiv-2403.16319».graphAugmentation`
* `Papers.«arxiv-2403.16319».daisyHypergraph`
* `Papers.«arxiv-2403.16319».card_edges_daisyHypergraph`
* `Papers.«arxiv-2403.16319».linearIndepHypergraph`
* `Papers.«arxiv-2403.16319».basisProb`
* `Papers.«arxiv-2403.16319».basisProb_succ`
* `Papers.«arxiv-2403.16319».basisProb_pos`
* `Papers.«arxiv-2403.16319».basisProb_strictAnti`
* `Papers.«arxiv-2403.16319».basisProbLim`
* `Papers.«arxiv-2403.16319».tendsto_basisProb_basisProbLim`
* `Papers.«arxiv-2403.16319».basisProbLim_lt_basisProb`
* `Papers.«arxiv-2403.16319».basisProb_tail_lower_bound`
* `Papers.«arxiv-2403.16319».pointTwoEight_lt_basisProbLim`
* `Papers.«arxiv-2403.16319».basisProbLim_lt_pointThreeZero`

## Source correspondence

* `main.tex` (Section 1.1, lines 72–92):
  `IsErasureListDecodable`, `isErasureListDecodable_iff_forall_subcube`.
* `main.tex` (Section 1.2, lines 98–111):
  `HitsAllSubcubes`, `hitsAllSubcubes_iff_compl_isErasureListDecodable`, `subcubeHittingNumber`,
  `subcubeHittingNumber_add_max_erasureCode`, `two_mul_subcubeHittingNumber_le_succ`,
  `subcubeHittingNumber_div_mono`, `gamma`, `tendsto_subcubeHittingNumber_div_two_pow`,
  `subcubeHittingNumber_one`, `gamma_one`.
* `main.tex` (Section 1.3, lines 132–135):
  `HasPosDensityCode`, `posDensityListBound`, `hasPosDensityCode_posDensityListBound`,
  `posDensityListBound_le_two_pow`.
* `main.tex` (Section 1.4, lines 191–200; Section 2.2, lines
  309–327, 356–360; Section 2.3, lines 400–402):
  `augmentation`, `augmentation_embeds_of_embeds`, `augmentation_embeds_subcube_le`,
  `graphAugmentation`, `daisyHypergraph`, `linearIndepHypergraph`.
* `main.tex` (Section 2.3, eqs. `(\ref{e21})`–`(\ref{e23})`,
  lines 416–469):
  `basisProb`, `basisProb_one`, `basisProb_succ`, `basisProb_strictAnti`, `basisProbLim`,
  `tendsto_basisProb_basisProbLim`, `basisProbLim_lt_basisProb`, `basisProb_tail_lower_bound`,
  `pointTwoEight_lt_basisProbLim`, `basisProbLim_lt_pointThreeZero`.
-/

@[expose] public section

namespace Papers.arxiv_2403_16319

open Finset Filter

/-- Decidable membership in `c.verts` over a finite coordinate type `ι`. -/
scoped instance instDecidableMemSubcubeVerts {ι : Type*} [Fintype ι] (c : Subcube ι) :
    DecidablePred (· ∈ c.verts) :=
  fun x ↦ decidable_of_iff (∀ i : ι, ∀ b : Bool, c i = some b → x i = b)
    (Subcube.mem_verts_iff).symm

/-! ### 1. Erasure list-decodable codes and subcube hitting sets -/

section ErasureCodes

/-- A binary code `C ⊆ {0, 1}^n` is `(d, L)`-erasure list-decodable if erasing any `d`
coordinates of any codeword leaves at most `L` completions in `C`. -/
def IsErasureListDecodable {n : ℕ} (C : Finset (Fin n → Bool)) (d L : ℕ) : Prop :=
  ∀ w ∈ C, ∀ I : Finset (Fin n), I.card = d →
    (C.filter (fun u ↦ ∀ j, j ∉ I → u j = w j)).card ≤ L

/-- Definitional unfolding of `IsErasureListDecodable`. -/
lemma isErasureListDecodable_def {n : ℕ} (C : Finset (Fin n → Bool)) (d L : ℕ) :
    IsErasureListDecodable C d L =
      (∀ w ∈ C, ∀ I : Finset (Fin n), I.card = d →
        (C.filter (fun u ↦ ∀ j, j ∉ I → u j = w j)).card ≤ L) := rfl

/-- Characterization of `IsErasureListDecodable`. -/
@[simp, grind =]
theorem isErasureListDecodable_iff {n : ℕ} (C : Finset (Fin n → Bool)) (d L : ℕ) :
    IsErasureListDecodable C d L ↔
      ∀ w ∈ C, ∀ I : Finset (Fin n), I.card = d →
        (C.filter (fun u ↦ ∀ j, j ∉ I → u j = w j)).card ≤ L := Iff.rfl

/-- A binary code `C` is `(d, L)`-erasure list-decodable if and only if every `d`-dimensional
subcube of `{0, 1}^n` contains at most `L` vertices of `C`. -/
theorem isErasureListDecodable_iff_forall_subcube {n d L : ℕ} (C : Finset (Fin n → Bool)) :
    IsErasureListDecodable C d L ↔
      ∀ c : Subcube (Fin n), c.dim = d → (C.filter (· ∈ c.verts)).card ≤ L := by
  constructor
  · intro hC c hdim
    by_cases hne : (C.filter (· ∈ c.verts)).Nonempty
    · obtain ⟨w, hw⟩ := hne
      rw [Finset.mem_filter] at hw
      have hcfin : c.IsFiniteDim := Subcube.isFiniteDim_of_finite c
      let I : Finset (Fin n) := hcfin.freeFinset
      have hIcard : I.card = d := hcfin.card_freeFinset.trans hdim
      have hc_eq : Subcube.ofVertexFinset w I = c :=
        Subcube.ofVertexFinset_mem_verts_freeFinset hw.2 hcfin
      have hfilt : C.filter (· ∈ c.verts) = C.filter (fun u ↦ ∀ j, j ∉ I → u j = w j) := by
        ext u
        simp only [Finset.mem_filter]
        refine and_congr_right fun _ ↦ ?_
        rw [← hc_eq, Subcube.mem_verts_ofVertexFinset_iff]
      rw [hfilt]
      exact hC w hw.1 I hIcard
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le L
  · intro hsub w _ I hI
    let c : Subcube (Fin n) := Subcube.ofVertexFinset w I
    have hdim : c.dim = d := (Subcube.dim_ofVertexFinset w I).trans hI
    have hfilt : C.filter (fun u ↦ ∀ j, j ∉ I → u j = w j) = C.filter (· ∈ c.verts) := by
      ext u
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ ↦ ?_
      exact (Subcube.mem_verts_ofVertexFinset_iff (x := w) (y := u) (σ := I)).symm
    rw [hfilt]
    exact hsub c hdim

/-- Erasure list-decodability is monotone in the list size `L`. -/
theorem isErasureListDecodable_mono_L {n d L₁ L₂ : ℕ} {C : Finset (Fin n → Bool)}
    (hC : IsErasureListDecodable C d L₁) (hL : L₁ ≤ L₂) :
    IsErasureListDecodable C d L₂ :=
  fun w hw I hI ↦ (hC w hw I hI).trans hL

/-- Erasure list-decodability is hereditary under passing to subcodes. -/
theorem isErasureListDecodable_subset {n d L : ℕ} {C₁ C₂ : Finset (Fin n → Bool)}
    (hC : IsErasureListDecodable C₂ d L) (hsub : C₁ ⊆ C₂) :
    IsErasureListDecodable C₁ d L := by
  intro w hw I hI
  exact (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hC w (hsub hw) I hI)

/-- A subset `S ⊆ {0, 1}^n` hits all `d`-dimensional subcubes if every `d`-dimensional subcube
contains at least one vertex of `S`. -/
def HitsAllSubcubes {n : ℕ} (S : Finset (Fin n → Bool)) (d : ℕ) : Prop :=
  ∀ c : Subcube (Fin n), c.dim = d → ∃ x ∈ S, x ∈ c.verts

/-- Definitional unfolding of `HitsAllSubcubes`. -/
lemma hitsAllSubcubes_def {n : ℕ} (S : Finset (Fin n → Bool)) (d : ℕ) :
    HitsAllSubcubes S d = (∀ c : Subcube (Fin n), c.dim = d → ∃ x ∈ S, x ∈ c.verts) := rfl

/-- Characterization of `HitsAllSubcubes`. -/
@[simp, grind =]
theorem hitsAllSubcubes_iff {n : ℕ} (S : Finset (Fin n → Bool)) (d : ℕ) :
    HitsAllSubcubes S d ↔ ∀ c : Subcube (Fin n), c.dim = d → ∃ x ∈ S, x ∈ c.verts := Iff.rfl

private lemma card_univ_filter_mem_verts {n : ℕ} (c : Subcube (Fin n)) :
    (Finset.univ.filter (· ∈ c.verts)).card = 2 ^ c.dim := by
  have hcfin : c.IsFiniteDim := Subcube.isFiniteDim_of_finite c
  have hncard := hcfin.ncard_verts
  have hset : (Finset.univ.filter (· ∈ c.verts) : Set (Fin n → Bool)) = c.verts := by
    ext x
    simp
  rw [← Set.ncard_coe_finset, hset, hncard]

/-- A set `S ⊆ {0, 1}^n` hits all `d`-subcubes if and only if its complement `Finset.univ \ S`
is `(d, 2^d - 1)`-erasure list-decodable. -/
theorem hitsAllSubcubes_iff_compl_isErasureListDecodable {n d : ℕ}
    (S : Finset (Fin n → Bool)) :
    HitsAllSubcubes S d ↔ IsErasureListDecodable (Finset.univ \ S) d (2 ^ d - 1) := by
  rw [hitsAllSubcubes_iff, isErasureListDecodable_iff_forall_subcube]
  refine forall₂_congr fun c hc ↦ ?_
  have hpart :
      (Finset.univ \ S).filter (· ∈ c.verts) ∪ S.filter (· ∈ c.verts) =
        Finset.univ.filter (· ∈ c.verts) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint ((Finset.univ \ S).filter (· ∈ c.verts)) (S.filter (· ∈ c.verts)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_filter, Finset.mem_sdiff] at hx₁
    rw [Finset.mem_filter] at hx₂
    exact hx₁.1.2 hx₂.1
  have hsum :
      ((Finset.univ \ S).filter (· ∈ c.verts)).card + (S.filter (· ∈ c.verts)).card = 2 ^ d := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart, card_univ_filter_mem_verts, hc]
  have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  constructor
  · rintro ⟨x, hxS, hxc⟩
    have hpos : 1 ≤ (S.filter (· ∈ c.verts)).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, hxc⟩⟩
    omega
  · intro hle
    have hpos : 1 ≤ (S.filter (· ∈ c.verts)).card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hx
    exact ⟨x, hx.1, hx.2⟩

end ErasureCodes

/-! ### 2. Subcube hitting numbers `g(n, d)` and asymptotic limit `γ_d` -/

section SubcubeHittingNumber

/-- The subcube hitting number `g(n, d)`: the minimum cardinality of a subset of `{0, 1}^n`
intersecting every `d`-dimensional subcube. -/
noncomputable def subcubeHittingNumber (n d : ℕ) : ℕ :=
  sInf {k | ∃ S : Finset (Fin n → Bool), S.card = k ∧ HitsAllSubcubes S d}

/-- Definitional unfolding of `subcubeHittingNumber`. -/
lemma subcubeHittingNumber_def (n d : ℕ) :
    subcubeHittingNumber n d =
      sInf {k | ∃ S : Finset (Fin n → Bool), S.card = k ∧ HitsAllSubcubes S d} := rfl

private lemma hitsAllSubcubes_univ (n d : ℕ) :
    HitsAllSubcubes (Finset.univ : Finset (Fin n → Bool)) d := fun c _ ↦ by
  obtain ⟨x, hx⟩ := c.verts_nonempty
  exact ⟨x, Finset.mem_univ x, hx⟩

private lemma hittingCardSet_nonempty (n d : ℕ) :
    {k | ∃ S : Finset (Fin n → Bool), S.card = k ∧ HitsAllSubcubes S d}.Nonempty :=
  ⟨2 ^ n, Finset.univ, by simp, hitsAllSubcubes_univ n d⟩

/-- There exists a hitting set for `d`-subcubes of `{0, 1}^n` attaining `subcubeHittingNumber n d`.
-/
theorem exists_hitsAllSubcubes_card_eq_subcubeHittingNumber (n d : ℕ) :
    ∃ S : Finset (Fin n → Bool), S.card = subcubeHittingNumber n d ∧ HitsAllSubcubes S d :=
  Nat.sInf_mem (hittingCardSet_nonempty n d)

/-- Any subset `S ⊆ {0, 1}^n` hitting all `d`-subcubes has size at least `g(n, d)`. -/
theorem subcubeHittingNumber_le_card_of_hitsAllSubcubes {n d : ℕ}
    {S : Finset (Fin n → Bool)} (hS : HitsAllSubcubes S d) :
    subcubeHittingNumber n d ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

/-- Trivial upper bound `g(n, d) ≤ 2^n`. -/
theorem subcubeHittingNumber_le_two_pow (n d : ℕ) : subcubeHittingNumber n d ≤ 2 ^ n := by
  have h := subcubeHittingNumber_le_card_of_hitsAllSubcubes (hitsAllSubcubes_univ n d)
  simpa using h

/-- Exact complementarity between `g(n, d)` and the maximum cardinality of a `(d, 2^d - 1, n)`
erasure list-decodable code. -/
theorem subcubeHittingNumber_add_max_erasureCode (n d : ℕ) :
    subcubeHittingNumber n d +
      sSup {m | ∃ C : Finset (Fin n → Bool),
        C.card = m ∧ IsErasureListDecodable C d (2 ^ d - 1)} = 2 ^ n := by
  let M : Set ℕ :=
    {m | ∃ C : Finset (Fin n → Bool), C.card = m ∧ IsErasureListDecodable C d (2 ^ d - 1)}
  have hM_bdd : BddAbove M := ⟨2 ^ n, by
    rintro m ⟨C, rfl, _⟩
    simpa using Finset.card_le_univ C⟩
  have hM_ne : M.Nonempty := ⟨0, ∅, rfl, fun _ h _ _ ↦ by simp at h⟩
  obtain ⟨S, hScard, hShits⟩ := exists_hitsAllSubcubes_card_eq_subcubeHittingNumber n d
  have hcompl_dec : IsErasureListDecodable (Finset.univ \ S) d (2 ^ d - 1) :=
    (hitsAllSubcubes_iff_compl_isErasureListDecodable S).mp hShits
  have hcompl_card : (Finset.univ \ S).card = 2 ^ n - subcubeHittingNumber n d := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hScard]
  have hge : 2 ^ n - subcubeHittingNumber n d ≤ sSup M :=
    le_csSup hM_bdd ⟨Finset.univ \ S, hcompl_card, hcompl_dec⟩
  have hle : sSup M ≤ 2 ^ n - subcubeHittingNumber n d := by
    refine csSup_le hM_ne ?_
    rintro m ⟨C, rfl, hC⟩
    have hS' : HitsAllSubcubes (Finset.univ \ C) d := by
      rw [hitsAllSubcubes_iff_compl_isErasureListDecodable]
      have hcc : Finset.univ \ (Finset.univ \ C) = C := by
        ext x
        simp
      rwa [hcc]
    have hg := subcubeHittingNumber_le_card_of_hitsAllSubcubes hS'
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hg
    have hC_le : C.card ≤ 2 ^ n := by simpa using Finset.card_le_univ C
    omega
  have hg_le := subcubeHittingNumber_le_two_pow n d
  change subcubeHittingNumber n d + sSup M = 2 ^ n
  omega

/-- Slices along the last coordinate give `2 * g(n, d) ≤ g(n + 1, d)` for all `n` and `d`. -/
theorem two_mul_subcubeHittingNumber_le_succ (n d : ℕ) :
    2 * subcubeHittingNumber n d ≤ subcubeHittingNumber (n + 1) d := by
  obtain ⟨S, hScard, hShits⟩ := exists_hitsAllSubcubes_card_eq_subcubeHittingNumber (n + 1) d
  let Sfalse : Finset (Fin n → Bool) :=
    Finset.univ.filter fun x ↦ Fin.snoc x false ∈ S
  let Strue : Finset (Fin n → Bool) :=
    Finset.univ.filter fun x ↦ Fin.snoc x true ∈ S
  have liftHits (b : Bool) (Sb : Finset (Fin n → Bool))
      (hSb : ∀ x, x ∈ Sb ↔ Fin.snoc x b ∈ S) : HitsAllSubcubes Sb d := by
    intro c hc
    let c' : Subcube (Fin (n + 1)) :=
      ⟨Fin.snoc (fun i ↦ c i) (some b)⟩
    have hc'_free : c'.freeSet = Fin.castSucc '' c.freeSet := by
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp [c']
      · intro i
        simp [c']
    have hc'_dim : c'.dim = d := by
      rw [Subcube.dim_def, hc'_free,
        Set.ncard_image_of_injective _ (Fin.castSucc_injective n), ← Subcube.dim_def, hc]
    obtain ⟨y, hyS, hyc'⟩ := hShits c' hc'_dim
    have hy_last : y (Fin.last n) = b := by
      have hlast : c' (Fin.last n) = some b := by simp [c']
      exact Subcube.mem_verts_iff.mp hyc' (Fin.last n) b hlast
    have hy_snoc : Fin.snoc (Fin.init y) b = y := by
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simpa using hy_last.symm
      · intro i
        simp [Fin.init]
    refine ⟨Fin.init y, (hSb (Fin.init y)).mpr (hy_snoc.symm ▸ hyS), ?_⟩
    intro i b₀ hci
    have hci' : c' i.castSucc = some b₀ := by simp [c', hci]
    simpa [Fin.init] using Subcube.mem_verts_iff.mp hyc' i.castSucc b₀ hci'
  have hfalse : subcubeHittingNumber n d ≤ Sfalse.card :=
    subcubeHittingNumber_le_card_of_hitsAllSubcubes
      (liftHits false Sfalse fun x ↦ by simp [Sfalse])
  have htrue : subcubeHittingNumber n d ≤ Strue.card :=
    subcubeHittingNumber_le_card_of_hitsAllSubcubes
      (liftHits true Strue fun x ↦ by simp [Strue])
  have hbij :
      Sfalse.card + Strue.card = S.card := by
    let P₀ : Finset (Fin (n + 1) → Bool) := S.filter (fun y ↦ y (Fin.last n) = false)
    let P₁ : Finset (Fin (n + 1) → Bool) := S.filter (fun y ↦ y (Fin.last n) = true)
    have hSfalse_card : Sfalse.card = P₀.card := by
      refine Finset.card_bij (fun x _ ↦ Fin.snoc x false) ?_ ?_ ?_
      · intro x hx
        simp only [Sfalse, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Finset.mem_filter.mpr ⟨hx, by simp⟩
      · intro x₁ _ x₂ _ h
        ext i
        simpa using congrFun h i.castSucc
      · intro y hy
        rw [Finset.mem_filter] at hy
        have hy_snoc : Fin.snoc (Fin.init y) false = y := by
          ext j
          refine Fin.lastCases ?_ (fun i ↦ by simp [Fin.init]) j
          simpa using hy.2.symm
        exact ⟨Fin.init y,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_snoc.symm ▸ hy.1⟩, hy_snoc⟩
    have hStrue_card : Strue.card = P₁.card := by
      refine Finset.card_bij (fun x _ ↦ Fin.snoc x true) ?_ ?_ ?_
      · intro x hx
        simp only [Strue, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Finset.mem_filter.mpr ⟨hx, by simp⟩
      · intro x₁ _ x₂ _ h
        ext i
        simpa using congrFun h i.castSucc
      · intro y hy
        rw [Finset.mem_filter] at hy
        have hy_snoc : Fin.snoc (Fin.init y) true = y := by
          ext j
          refine Fin.lastCases ?_ (fun i ↦ by simp [Fin.init]) j
          simpa using hy.2.symm
        exact ⟨Fin.init y,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_snoc.symm ▸ hy.1⟩, hy_snoc⟩
    have hdisj : Disjoint P₀ P₁ := by
      rw [Finset.disjoint_left]
      intro y hy₀ hy₁
      rw [Finset.mem_filter] at hy₀ hy₁
      exact Bool.false_ne_true (hy₀.2.symm.trans hy₁.2)
    have hunion : P₀ ∪ P₁ = S := by
      ext y
      simp only [P₀, P₁, Finset.mem_union, Finset.mem_filter]
      cases y (Fin.last n) <;> simp
    rw [hSfalse_card, hStrue_card, ← Finset.card_union_of_disjoint hdisj, hunion]
  omega

/-- Monotonicity of the hitting density `g(n, d) / 2^n` in `n`. -/
theorem subcubeHittingNumber_div_mono {n d : ℕ} :
    (subcubeHittingNumber n d : ℝ) / (2 : ℝ) ^ n ≤
      (subcubeHittingNumber (n + 1) d : ℝ) / (2 : ℝ) ^ (n + 1) := by
  have h2 : (2 : ℝ) * (subcubeHittingNumber n d : ℝ) ≤
      (subcubeHittingNumber (n + 1) d : ℝ) := by
    exact_mod_cast two_mul_subcubeHittingNumber_le_succ n d
  rw [pow_succ']
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_div_iff₀ hpow (by positivity)]
  nlinarith

/-- The asymptotic subcube hitting density `γ_d = lim_{n → ∞} g(n, d) / 2^n`. -/
noncomputable def gamma (d : ℕ) : ℝ :=
  sSup ((fun n : ℕ ↦ (subcubeHittingNumber n d : ℝ) / (2 : ℝ) ^ n) '' Set.Ici d)

/-- Definitional unfolding of `gamma`. -/
lemma gamma_def (d : ℕ) :
    gamma d =
      sSup ((fun n : ℕ ↦ (subcubeHittingNumber n d : ℝ) / (2 : ℝ) ^ n) '' Set.Ici d) := rfl

private lemma monotone_subcubeHittingNumber_div (d : ℕ) :
    Monotone (fun n : ℕ ↦ (subcubeHittingNumber n d : ℝ) / (2 : ℝ) ^ n) :=
  monotone_nat_of_le_succ fun _ ↦ subcubeHittingNumber_div_mono

/-- As `n → ∞`, the hitting density `g(n, d) / 2^n` converges to `gamma d`. -/
theorem tendsto_subcubeHittingNumber_div_two_pow (d : ℕ) :
    Tendsto (fun n : ℕ ↦ (subcubeHittingNumber n d : ℝ) / (2 : ℝ) ^ n)
      atTop (nhds (gamma d)) := by
  let f : ℕ → ℝ := fun n ↦ (subcubeHittingNumber n d : ℝ) / (2 : ℝ) ^ n
  have hmono : Monotone f := monotone_subcubeHittingNumber_div d
  have hbdd : BddAbove (Set.range f) := ⟨1, by
    rintro _ ⟨n, rfl⟩
    have hle : (subcubeHittingNumber n d : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast subcubeHittingNumber_le_two_pow n d
    exact div_le_one_of_le₀ hle (by positivity)⟩
  have hsSup_eq : sSup (Set.range f) = gamma d := by
    rw [gamma_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.range_nonempty f) ?_
      rintro _ ⟨n, rfl⟩
      have hbdd_ici : BddAbove (f '' Set.Ici d) := hbdd.mono (Set.image_subset_range _ _)
      have hmax : f n ≤ f (max n d) := hmono (le_max_left n d)
      exact hmax.trans (le_csSup hbdd_ici ⟨max n d, Set.mem_Ici.mpr (le_max_right n d), rfl⟩)
    · refine csSup_le ⟨f d, d, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
      rintro _ ⟨n, _, rfl⟩
      exact le_csSup hbdd ⟨n, rfl⟩
  rw [← hsSup_eq, ← iSup]
  exact tendsto_atTop_ciSup hmono hbdd

/-- For `1 ≤ n`, the minimum size of a subset of `{0, 1}^n` hitting all `1`-subcubes (edges)
is `2^(n - 1)`. -/
theorem subcubeHittingNumber_one {n : ℕ} (hn : 1 ≤ n) :
    subcubeHittingNumber n 1 = 2 ^ (n - 1) := by
  apply le_antisymm
  · let parity : (Fin n → Bool) → Bool := fun x ↦
      decide ((Finset.univ.filter fun i : Fin n ↦ x i = true).card % 2 = 0)
    let S : Finset (Fin n → Bool) := Finset.univ.filter fun x ↦ parity x = true
    let i₀ : Fin n := ⟨0, hn⟩
    let flip : (Fin n → Bool) → (Fin n → Bool) := fun x ↦ Function.update x i₀ (!x i₀)
    have hflip_invol : Function.Involutive flip := by
      intro x
      ext i
      by_cases hi : i = i₀
      · subst hi
        simp [flip]
      · simp [flip, hi]
    have hflip_parity : ∀ x, parity (flip x) = !(parity x) := by
      intro x
      let A := Finset.univ.filter fun i : Fin n ↦ x i = true
      let B := Finset.univ.filter fun i : Fin n ↦ flip x i = true
      have hB : B = if x i₀ = true then A.erase i₀ else insert i₀ A := by
        ext i
        by_cases hi : i = i₀
        · subst hi
          cases hx : x i₀ <;> simp [A, B, flip, hx]
        · cases hx : x i₀ <;> simp [A, B, flip, hx, hi]
      have hcard : B.card = if x i₀ = true then A.card - 1 else A.card + 1 := by
        rw [hB]
        cases hx : x i₀
        · have hni : i₀ ∉ A := by simp [A, hx]
          simp [Finset.card_insert_of_notMem hni]
        · have hiA : i₀ ∈ A := by simp [A, hx]
          simp [Finset.card_erase_of_mem hiA]
      have hpos : x i₀ = true → 1 ≤ A.card := fun hx ↦
        Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      simp only [parity]
      change decide (B.card % 2 = 0) = !decide (A.card % 2 = 0)
      rw [hcard]
      rcases Nat.mod_two_eq_zero_or_one A.card with hmod | hmod
      · cases hx : x i₀
        · simp [hmod, show (A.card + 1) % 2 = 1 by omega]
        · have h1 := hpos hx
          simp [hmod, show (A.card - 1) % 2 = 1 by omega]
      · cases hx : x i₀
        · simp [hmod, show (A.card + 1) % 2 = 0 by omega]
        · have h1 := hpos hx
          simp [hmod, show (A.card - 1) % 2 = 0 by omega]
    have hcard_S : S.card = 2 ^ (n - 1) := by
      have hSc_card : S.card = (Finset.univ \ S).card := by
        refine Finset.card_bij (fun x _ ↦ flip x) ?_ ?_ ?_
        · intro x hx
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
            hflip_parity, hx]
          decide
        · intro x₁ _ x₂ _ h
          exact hflip_invol.injective h
        · intro y hy
          simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at hy
          refine ⟨flip y, ?_, hflip_invol y⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hflip_parity]
          cases hpy : parity y <;> simp_all
      have hsum : S.card + (Finset.univ \ S).card = 2 ^ n := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        have hle : S.card ≤ 2 ^ n := by simpa using Finset.card_le_univ S
        omega
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      omega
    have hShits : HitsAllSubcubes S 1 := by
      intro c hc
      have hcfin : c.IsFiniteDim := Subcube.isFiniteDim_of_finite c
      have hfree1 : hcfin.freeFinset.card = 1 := hcfin.card_freeFinset.trans hc
      obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hfree1
      have hcr : c r = none := (Subcube.mem_freeFinset_iff hcfin).mp (by simp [hr])
      let x₀ := c.lowerVertex
      let x₁ := c.upperVertex
      have hx₀ : x₀ ∈ c.verts := c.lowerVertex_mem_verts
      have hx₁ : x₁ ∈ c.verts := c.upperVertex_mem_verts
      have hx_diff : x₁ = Function.update x₀ r true := by
        ext i
        by_cases hi : i = r
        · subst hi
          simp [x₁, hcr]
        · have hni : i ∉ hcfin.freeFinset := by simp [hr, hi]
          have hne : c i ≠ none := by simpa [Subcube.mem_freeFinset_iff hcfin] using hni
          cases hci : c i with
          | none => exact absurd hci hne
          | some b => simp [x₀, x₁, hci, hi]
      have hx₀r : x₀ r = false := by simp [x₀, hcr]
      let A₀ := Finset.univ.filter fun i : Fin n ↦ x₀ i = true
      let A₁ := Finset.univ.filter fun i : Fin n ↦ x₁ i = true
      have hA₁ : A₁ = insert r A₀ := by
        ext i
        by_cases hi : i = r
        · subst hi
          simp [A₁, hx_diff]
        · simp [A₀, A₁, hx_diff, hi]
      have hrA₀ : r ∉ A₀ := by simp [A₀, hx₀r]
      have hcardA : A₁.card = A₀.card + 1 := by
        rw [hA₁, Finset.card_insert_of_notMem hrA₀]
      by_cases hpar : A₀.card % 2 = 0
      · refine ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hx₀⟩
        simp [parity, A₀, hpar]
      · refine ⟨x₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hx₁⟩
        simp only [parity, decide_eq_true_eq]
        change A₁.card % 2 = 0
        omega
    rw [← hcard_S]
    exact subcubeHittingNumber_le_card_of_hitsAllSubcubes hShits
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction k with
    | zero =>
      simp only [zero_add, Nat.sub_self, pow_zero]
      obtain ⟨S, hScard, hShits⟩ := exists_hitsAllSubcubes_card_eq_subcubeHittingNumber 1 1
      have htop_dim : (⊤ : Subcube (Fin 1)).dim = 1 := by simp [Subcube.dim_top]
      obtain ⟨x, hxS, _⟩ := hShits ⊤ htop_dim
      rw [← hScard]
      exact Finset.card_pos.mpr ⟨x, hxS⟩
    | succ k ih =>
      have hstep := two_mul_subcubeHittingNumber_le_succ (k + 1) 1
      have hk := ih (by omega)
      have hpow : 2 ^ (k + 1 + 1 - 1) = 2 * 2 ^ (k + 1 - 1) := by
        rw [show k + 1 + 1 - 1 = (k + 1 - 1) + 1 by omega, pow_succ']
      omega

/-- The asymptotic `1`-subcube hitting density is `γ_1 = 1 / 2`. -/
theorem gamma_one : gamma 1 = 1 / 2 := by
  refine tendsto_nhds_unique (tendsto_subcubeHittingNumber_div_two_pow 1) ?_
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [subcubeHittingNumber_one hn]
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  rw [hpow, Nat.cast_pow, Nat.cast_ofNat]
  have hne : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  field_simp [hne]

end SubcubeHittingNumber

/-! ### 3. Positive-density list bound `L(d)` -/

section PosDensityListBound

/-- There exist `(d, L, n)`-erasure list-decodable codes of positive asymptotic density
`≥ ε > 0` for all lengths `n`. -/
def HasPosDensityCode (d L : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ∃ C : Finset (Fin n → Bool),
    IsErasureListDecodable C d L ∧ ε * (2 : ℝ) ^ n ≤ (C.card : ℝ)

/-- Definitional unfolding of `HasPosDensityCode`. -/
lemma hasPosDensityCode_def (d L : ℕ) :
    HasPosDensityCode d L =
      (∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ∃ C : Finset (Fin n → Bool),
        IsErasureListDecodable C d L ∧ ε * (2 : ℝ) ^ n ≤ (C.card : ℝ)) := rfl

/-- Characterization of `HasPosDensityCode`. -/
@[simp, grind =]
theorem hasPosDensityCode_iff (d L : ℕ) :
    HasPosDensityCode d L ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ∃ C : Finset (Fin n → Bool),
        IsErasureListDecodable C d L ∧ ε * (2 : ℝ) ^ n ≤ (C.card : ℝ) := Iff.rfl

/-- `HasPosDensityCode` is monotone in the list size `L`. -/
theorem hasPosDensityCode_mono_L {d L₁ L₂ : ℕ} (h : HasPosDensityCode d L₁) (hL : L₁ ≤ L₂) :
    HasPosDensityCode d L₂ := by
  obtain ⟨ε, hε, hC⟩ := h
  refine ⟨ε, hε, fun n ↦ ?_⟩
  obtain ⟨C, hdec, hcard⟩ := hC n
  exact ⟨C, isErasureListDecodable_mono_L hdec hL, hcard⟩

/-- The minimum list size `L(d)` admitting positive-density `(d, L, n)`-codes for all `n`. -/
noncomputable def posDensityListBound (d : ℕ) : ℕ :=
  sInf {L | HasPosDensityCode d L}

/-- Definitional unfolding of `posDensityListBound`. -/
lemma posDensityListBound_def (d : ℕ) :
    posDensityListBound d = sInf {L | HasPosDensityCode d L} := rfl

/-- The full hypercube shows `HasPosDensityCode d (2 ^ d)` for every `d`. -/
theorem hasPosDensityCode_two_pow (d : ℕ) : HasPosDensityCode d (2 ^ d) := by
  refine ⟨1, one_pos, fun n ↦ ⟨Finset.univ, ?_, ?_⟩⟩
  · rw [isErasureListDecodable_iff_forall_subcube]
    intro c hc
    rw [card_univ_filter_mem_verts, hc]
  · simp

/-- `posDensityListBound d` itself admits positive-density `(d, L(d), n)`-codes. -/
theorem hasPosDensityCode_posDensityListBound (d : ℕ) :
    HasPosDensityCode d (posDensityListBound d) := by
  rw [posDensityListBound_def]
  exact Nat.sInf_mem (s := {L | HasPosDensityCode d L}) ⟨2 ^ d, hasPosDensityCode_two_pow d⟩

/-- Any list size `L` with positive-density codes bounds `L(d) ≤ L`. -/
theorem posDensityListBound_le_of_hasPosDensityCode {d L : ℕ} (h : HasPosDensityCode d L) :
    posDensityListBound d ≤ L :=
  Nat.sInf_le h

/-- If no list size `L' < L` admits positive-density codes, then `L ≤ L(d)`. -/
theorem le_posDensityListBound_of_not_hasPosDensityCode {d L : ℕ}
    (h : ∀ L' < L, ¬ HasPosDensityCode d L') : L ≤ posDensityListBound d := by
  by_contra hlt
  exact h (posDensityListBound d) (Nat.lt_of_not_le hlt) (hasPosDensityCode_posDensityListBound d)

/-- If `L` does not admit positive-density codes, then `L < L(d)`. -/
theorem lt_posDensityListBound_of_not_hasPosDensityCode {d L : ℕ}
    (h : ¬ HasPosDensityCode d L) : L < posDensityListBound d := by
  by_contra hle
  have hmono := hasPosDensityCode_mono_L (hasPosDensityCode_posDensityListBound d)
    (Nat.le_of_not_lt hle)
  exact h hmono

/-- Trivial upper bound `L(d) ≤ 2^d`. -/
theorem posDensityListBound_le_two_pow (d : ℕ) : posDensityListBound d ≤ 2 ^ d :=
  posDensityListBound_le_of_hasPosDensityCode (hasPosDensityCode_two_pow d)

end PosDensityListBound

/-! ### 4. Hypergraph and graph `r`-augmentations, daisies, and `B_r(r+k)` -/

section Augmentations

private lemma augEdge_injective {V : Type*} [DecidableEq V] (r k : ℕ) :
    Function.Injective (fun e : Finset V ↦
      e.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ : Finset (Fin (r - k))).map ⟨Sum.inr, Sum.inr_injective⟩) := by
  intro e₁ e₂ h
  ext v
  have hv := congrArg (Sum.inl v ∈ ·) h
  simpa using hv

/-- The `r`-augmentation `H(r)` of a `k`-uniform hypergraph `H` on `V`, obtained by adjoining a
disjoint stem of `r - k` vertices to every hyperedge when `k ≤ r` (and empty when `r < k`). -/
def augmentation {k : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph k V) (r : ℕ) :
    TauCeti.UniformHypergraph r (V ⊕ Fin (r - k)) :=
  if h : k ≤ r then
    { edges := H.edges.image (fun e ↦
        e.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (Finset.univ : Finset (Fin (r - k))).map ⟨Sum.inr, Sum.inr_injective⟩)
      edge_card := fun e he ↦ by
        obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
        have hdisj :
            Disjoint (e₀.map ⟨Sum.inl, Sum.inl_injective⟩)
              ((Finset.univ : Finset (Fin (r - k))).map ⟨Sum.inr, Sum.inr_injective⟩) := by
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          rw [Finset.mem_map] at hx₁ hx₂
          rcases hx₁ with ⟨_, _, rfl⟩
          rcases hx₂ with ⟨_, _, hne⟩
          cases hne
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
          Finset.card_univ, Fintype.card_fin, H.edge_card e₀ he₀]
        omega }
  else
    TauCeti.UniformHypergraph.empty r (V ⊕ Fin (r - k))

/-- Definitional unfolding of `augmentation` when `k ≤ r`. -/
lemma augmentation_of_le {k : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph k V) {r : ℕ} (hkr : k ≤ r) :
    (augmentation H r).edges =
      H.edges.image (fun e ↦
        e.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (Finset.univ : Finset (Fin (r - k))).map ⟨Sum.inr, Sum.inr_injective⟩) := by
  simp [augmentation, hkr]

/-- Membership characterization for edges of `augmentation H r`. -/
@[simp, grind =]
theorem mem_edges_augmentation_iff {k : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph k V) (r : ℕ) (e : Finset (V ⊕ Fin (r - k))) :
    e ∈ (augmentation H r).edges ↔
      k ≤ r ∧ ∃ e₀ ∈ H.edges,
        e₀.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (Finset.univ : Finset (Fin (r - k))).map ⟨Sum.inr, Sum.inr_injective⟩ = e := by
  by_cases hkr : k ≤ r
  · simp [augmentation_of_le H hkr, hkr]
  · simp [augmentation, hkr]

/-- Edge count of `augmentation H r`. -/
theorem card_edges_augmentation {k : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph k V) (r : ℕ) :
    #(augmentation H r).edges = if k ≤ r then #H.edges else 0 := by
  by_cases hkr : k ≤ r
  · simp only [hkr, ↓reduceIte]
    rw [augmentation_of_le H hkr]
    exact Finset.card_image_of_injective H.edges (augEdge_injective r k)
  · simp [augmentation, hkr]

/-- When `k ≤ r`, `augmentation H r` has the same number of edges as `H`. -/
theorem card_edges_augmentation_of_le {k : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph k V) {r : ℕ} (hkr : k ≤ r) :
    #(augmentation H r).edges = #H.edges := by
  rw [card_edges_augmentation, ite_eq_left hkr]

/-- Embeddings of `k`-uniform hypergraphs lift to embeddings of their `r`-augmentations. -/
theorem augmentation_embeds_of_embeds {k : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V]
    {H₁ : TauCeti.UniformHypergraph k U} {H₂ : TauCeti.UniformHypergraph k V}
    (h : H₁.Embeds H₂) (r : ℕ) :
    (augmentation H₁ r).Embeds (augmentation H₂ r) := by
  obtain ⟨f, hf⟩ := (TauCeti.UniformHypergraph.embeds_iff).mp h
  obtain ⟨hfinj, hfhom⟩ := (TauCeti.UniformHypergraph.isEmbed_iff).mp hf
  refine (TauCeti.UniformHypergraph.embeds_iff).mpr ⟨Sum.map f id, ?_⟩
  refine (TauCeti.UniformHypergraph.isEmbed_iff).mpr
    ⟨hfinj.sumMap Function.injective_id, TauCeti.UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩
  rw [mem_edges_augmentation_iff] at he ⊢
  obtain ⟨hkr, e₀, he₀, rfl⟩ := he
  refine ⟨hkr, e₀.image f, (TauCeti.UniformHypergraph.isHom_iff.mp hfhom) e₀ he₀, ?_⟩
  ext x
  rcases x with v | j
  · simp
  · simp

/-- If an `r`-augmentation `augmentation H r` embeds into a binary code `C ⊆ {0, 1}^n` via
indicator vectors of edges, then `C` contains at least `#H.edges` vertices in a single
`(|V|)`-dimensional subcube of `{0, 1}^n`. -/
theorem augmentation_embeds_subcube_le {k r n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph k V} (hkr : k ≤ r) (C : Finset (Fin n → Bool))
    (f : V ⊕ Fin (r - k) ↪ Fin n)
    (hf : ∀ e ∈ (augmentation H r).edges,
      Subcube.boolFunEquivFinset.symm (e.map f) ∈ C) :
    ∃ c : Subcube (Fin n), c.dim = Fintype.card V ∧ #H.edges ≤ (C.filter (· ∈ c.verts)).card := by
  let fInl : V ↪ Fin n := ⟨f ∘ Sum.inl, f.injective.comp Sum.inl_injective⟩
  let fInr : Fin (r - k) ↪ Fin n := ⟨f ∘ Sum.inr, f.injective.comp Sum.inr_injective⟩
  let free : Finset (Fin n) := Finset.univ.map fInl
  let stem : Finset (Fin n) := Finset.univ.map fInr
  let x₀ : Fin n → Bool := Subcube.boolFunEquivFinset.symm stem
  let c : Subcube (Fin n) := Subcube.ofVertexFinset x₀ free
  refine ⟨c, ?_, ?_⟩
  · rw [Subcube.dim_ofVertexFinset, Finset.card_map, Finset.card_univ]
  · let aug : Finset V → Finset (V ⊕ Fin (r - k)) := fun e₀ ↦
      e₀.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ : Finset (Fin (r - k))).map ⟨Sum.inr, Sum.inr_injective⟩
    let g : Finset V → (Fin n → Bool) := fun e₀ ↦
      Subcube.boolFunEquivFinset.symm ((aug e₀).map f)
    have hg_inj : Function.Injective g := fun e₁ e₂ h ↦
      augEdge_injective r k (Finset.map_injective f
        (Subcube.boolFunEquivFinset.symm.injective h))
    have hg_mem : ∀ e₀ ∈ H.edges, g e₀ ∈ C.filter (· ∈ c.verts) := by
      intro e₀ he₀
      have he_aug : aug e₀ ∈ (augmentation H r).edges := by
        rw [mem_edges_augmentation_iff]
        exact ⟨hkr, e₀, he₀, rfl⟩
      refine Finset.mem_filter.mpr ⟨hf _ he_aug, ?_⟩
      rw [Subcube.mem_verts_ofVertexFinset_iff]
      intro i hi
      simp only [g, x₀, Subcube.boolFunEquivFinset_symm_apply]
      congr 1
      apply propext
      simp only [Finset.mem_map, aug, Finset.mem_union, stem, fInr]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rcases hz with ⟨v, _, rfl⟩ | ⟨j, _, rfl⟩
        · exfalso
          exact hi (Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩)
        · exact ⟨j, Finset.mem_univ j, rfl⟩
      · rintro ⟨j, _, rfl⟩
        exact ⟨Sum.inr j, Or.inr ⟨j, Finset.mem_univ j, rfl⟩, rfl⟩
    calc #H.edges = (H.edges.image g).card := (Finset.card_image_of_injective H.edges hg_inj).symm
      _ ≤ (C.filter (· ∈ c.verts)).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr hg_mem)

/-- The `r`-augmentation `G(r)` of a finite simple graph `G`. -/
noncomputable def graphAugmentation {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) : TauCeti.UniformHypergraph r (V ⊕ Fin (r - 2)) :=
  augmentation (@SimpleGraph.toUniformHypergraph V _ _ G (Classical.decRel G.Adj)) r

/-- Identification of `graphAugmentation G r` with `augmentation G.toUniformHypergraph r` under any
decidable adjacency instance. -/
lemma graphAugmentation_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    graphAugmentation G r = augmentation G.toUniformHypergraph r := by
  have hG : @SimpleGraph.toUniformHypergraph V _ _ G (Classical.decRel G.Adj) =
      G.toUniformHypergraph := by
    ext e
    simp [SimpleGraph.mem_toUniformHypergraph_edges]
  rw [graphAugmentation, hG]

/-- The daisy hypergraph `D_r(s, t)`: the `r`-augmentation of the complete `s`-uniform hypergraph
on `Fin t`. -/
def daisyHypergraph (r s t : ℕ) : TauCeti.UniformHypergraph r (Fin t ⊕ Fin (r - s)) :=
  augmentation (TauCeti.UniformHypergraph.complete s (Fin t)) r

/-- Definitional unfolding of `daisyHypergraph`. -/
lemma daisyHypergraph_def (r s t : ℕ) :
    daisyHypergraph r s t = augmentation (TauCeti.UniformHypergraph.complete s (Fin t)) r := rfl

/-- Membership characterization for edges of `daisyHypergraph r s t`. -/
@[simp, grind =]
theorem mem_edges_daisyHypergraph_iff {r s t : ℕ} {e : Finset (Fin t ⊕ Fin (r - s))} :
    e ∈ (daisyHypergraph r s t).edges ↔
      s ≤ r ∧ ∃ e₀ : Finset (Fin t), e₀.card = s ∧
        e₀.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (Finset.univ : Finset (Fin (r - s))).map ⟨Sum.inr, Sum.inr_injective⟩ = e := by
  rw [daisyHypergraph_def, mem_edges_augmentation_iff]
  simp

/-- Edge count of `daisyHypergraph r s t`. -/
theorem card_edges_daisyHypergraph (r s t : ℕ) :
    #(daisyHypergraph r s t).edges = if s ≤ r then t.choose s else 0 := by
  rw [daisyHypergraph_def, card_edges_augmentation, TauCeti.UniformHypergraph.card_edges_complete,
    Fintype.card_fin]

/-- The `r`-uniform linear-independence hypergraph on the `2^(r+k) - 1` nonzero vectors in
`𝔽₂^(r+k)`, whose edges are `r`-element linearly independent subsets. -/
noncomputable def linearIndepHypergraph (r k : ℕ) :
    TauCeti.UniformHypergraph r (TauCeti.NonzeroBitVec (r + k)) where
  edges := @Finset.filter (Finset (TauCeti.NonzeroBitVec (r + k)))
    (fun e ↦ LinearIndependent (ZMod 2) (fun v : e ↦ v.1.1))
    (Classical.decPred _) (Finset.univ.powersetCard r)
  edge_card _ he :=
    (Finset.mem_powersetCard.mp
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp he).1).2

/-- Definitional unfolding of `linearIndepHypergraph`. -/
lemma linearIndepHypergraph_def (r k : ℕ) :
    (linearIndepHypergraph r k).edges =
      @Finset.filter (Finset (TauCeti.NonzeroBitVec (r + k)))
        (fun e ↦ LinearIndependent (ZMod 2) (fun v : e ↦ v.1.1))
        (Classical.decPred _) (Finset.univ.powersetCard r) := rfl

/-- Membership characterization for edges of `linearIndepHypergraph r k`. -/
@[simp, grind =]
theorem mem_edges_linearIndepHypergraph_iff {r k : ℕ}
    {e : Finset (TauCeti.NonzeroBitVec (r + k))} :
    e ∈ (linearIndepHypergraph r k).edges ↔
      e.card = r ∧ LinearIndependent (ZMod 2) (fun v : e ↦ v.1.1) := by
  rw [linearIndepHypergraph_def]
  simp [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_powersetCard]

end Augmentations

/-! ### 5. Basis probability `P(t)` and limit `c` -/

section BasisProb

/-- The probability `P(t)` that `t` independent uniformly random nonzero vectors in `𝔽₂^t` form a
basis (taking value `1` at `t = 0` as an empty product). -/
noncomputable def basisProb (t : ℕ) : ℝ :=
  ∏ i ∈ Finset.range t, ((2 : ℝ) ^ t - (2 : ℝ) ^ i) / ((2 : ℝ) ^ t - 1)

/-- Definitional unfolding of `basisProb`. -/
lemma basisProb_def (t : ℕ) :
    basisProb t = ∏ i ∈ Finset.range t, ((2 : ℝ) ^ t - (2 : ℝ) ^ i) / ((2 : ℝ) ^ t - 1) := rfl

/-- `P(0) = 1`. -/
@[simp]
theorem basisProb_zero : basisProb 0 = 1 := by simp [basisProb]

/-- `P(1) = 1`. -/
@[simp]
theorem basisProb_one : basisProb 1 = 1 := by norm_num [basisProb]

/-- `P(2) = 2 / 3`. -/
@[simp]
theorem basisProb_two : basisProb 2 = 2 / 3 := by
  norm_num [basisProb, Finset.prod_range_succ]

/-- Recurrence `P(t + 1) = ((2^(t+1) - 2) / (2^(t+1) - 1))^t * P(t)` for `1 ≤ t`. -/
theorem basisProb_succ {t : ℕ} (ht : 1 ≤ t) :
    basisProb (t + 1) =
      (((2 : ℝ) ^ (t + 1) - 2) / ((2 : ℝ) ^ (t + 1) - 1)) ^ t * basisProb t := by
  rw [basisProb_def, Finset.prod_range_succ']
  have h0 : ((2 : ℝ) ^ (t + 1) - (2 : ℝ) ^ 0) / ((2 : ℝ) ^ (t + 1) - 1) = 1 := by
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (t + 1) := one_lt_pow₀ (by norm_num) (by omega)
    rw [pow_zero, div_self (sub_ne_zero.mpr hgt.ne')]
  rw [h0, mul_one, basisProb_def]
  have hconst :
      (((2 : ℝ) ^ (t + 1) - 2) / ((2 : ℝ) ^ (t + 1) - 1)) ^ t =
        ∏ _i ∈ Finset.range t, ((2 : ℝ) ^ (t + 1) - 2) / ((2 : ℝ) ^ (t + 1) - 1) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hconst, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hgt1 : (1 : ℝ) < (2 : ℝ) ^ t := one_lt_pow₀ (by norm_num) (by omega)
  have hgt2 : (1 : ℝ) < (2 : ℝ) ^ (t + 1) := one_lt_pow₀ (by norm_num) (by omega)
  have hne1 : (2 : ℝ) ^ t - 1 ≠ 0 := sub_ne_zero.mpr hgt1.ne'
  have hne2 : (2 : ℝ) ^ (t + 1) - 1 ≠ 0 := sub_ne_zero.mpr hgt2.ne'
  rw [pow_succ', pow_succ']
  field_simp [hne1, hne2]

/-- `0 < P(t)` for all `1 ≤ t`. -/
theorem basisProb_pos {t : ℕ} (ht : 1 ≤ t) : 0 < basisProb t := by
  rw [basisProb_def]
  refine Finset.prod_pos fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hden : (0 : ℝ) < (2 : ℝ) ^ t - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  have hnum : (0 : ℝ) < (2 : ℝ) ^ t - (2 : ℝ) ^ i :=
    sub_pos.mpr (pow_lt_pow_right₀ (by norm_num) hi)
  exact div_pos hnum hden

/-- `P(t + 1) < P(t)` for all `1 ≤ t`. -/
theorem basisProb_strictAnti {t : ℕ} (ht : 1 ≤ t) : basisProb (t + 1) < basisProb t := by
  rw [basisProb_succ ht]
  have hgt : (2 : ℝ) < (2 : ℝ) ^ (t + 1) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ < (2 : ℝ) ^ (t + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hr_pos : 0 < ((2 : ℝ) ^ (t + 1) - 2) / ((2 : ℝ) ^ (t + 1) - 1) :=
    div_pos (sub_pos.mpr hgt) (sub_pos.mpr (by linarith))
  have hr_lt : ((2 : ℝ) ^ (t + 1) - 2) / ((2 : ℝ) ^ (t + 1) - 1) < 1 :=
    (div_lt_one (sub_pos.mpr (by linarith))).mpr (by linarith)
  have hpow_lt : (((2 : ℝ) ^ (t + 1) - 2) / ((2 : ℝ) ^ (t + 1) - 1)) ^ t < 1 :=
    pow_lt_one₀ hr_pos.le hr_lt (by omega)
  exact mul_lt_of_lt_one_left (basisProb_pos ht) hpow_lt

private lemma basisProb_antitoneOn : AntitoneOn basisProb (Set.Ici 1) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hb hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := (basisProb_strictAnti (t := a + k) (by omega)).le
    exact hstep.trans ih

/-- The limiting basis probability `c = lim_{t → ∞} P(t) = inf_{t ≥ 1} P(t)`. -/
noncomputable def basisProbLim : ℝ :=
  sInf (basisProb '' Set.Ici 1)

/-- Definitional unfolding of `basisProbLim`. -/
lemma basisProbLim_def : basisProbLim = sInf (basisProb '' Set.Ici 1) := rfl

private lemma bddBelow_basisProb_image : BddBelow (basisProb '' Set.Ici 1) :=
  ⟨0, by
    rintro _ ⟨t, ht, rfl⟩
    exact (basisProb_pos ht).le⟩

/-- As `t → ∞`, `P(t)` converges to `basisProbLim`. -/
theorem tendsto_basisProb_basisProbLim :
    Tendsto basisProb atTop (nhds basisProbLim) := by
  let f : {t : ℕ // 1 ≤ t} → ℝ := fun t ↦ basisProb t.1
  have hanti : Antitone f := fun a b hab ↦ basisProb_antitoneOn a.2 b.2 hab
  have hbdd : BddBelow (Set.range f) := ⟨0, by
    rintro _ ⟨t, rfl⟩
    exact (basisProb_pos t.2).le⟩
  have hinf : ⨅ t : {t : ℕ // 1 ≤ t}, f t = basisProbLim := by
    rw [iInf, basisProbLim_def]
    refine congrArg sInf ?_
    ext x
    simp [f]
  have htend : Tendsto f atTop (nhds (⨅ t : {t : ℕ // 1 ≤ t}, f t)) :=
    tendsto_atTop_ciInf hanti hbdd
  rw [hinf] at htend
  rw [tendsto_atTop']
  intro s hs
  rw [tendsto_atTop'] at htend
  obtain ⟨⟨a, ha⟩, hfa⟩ := htend s hs
  refine ⟨a, fun n hn ↦ hfa ⟨n, ha.trans hn⟩ hn⟩

/-- Strict upper bound `basisProbLim < P(t)` for every `1 ≤ t`. -/
theorem basisProbLim_lt_basisProb {t : ℕ} (ht : 1 ≤ t) : basisProbLim < basisProb t := by
  have hle : basisProbLim ≤ basisProb (t + 1) :=
    csInf_le bddBelow_basisProb_image ⟨t + 1, Set.mem_Ici.mpr (by omega), rfl⟩
  exact hle.trans_lt (basisProb_strictAnti ht)

private lemma sum_range_nat_add_div_two_pow (k m : ℕ) :
    ∑ j ∈ Finset.range m, ((k + j : ℕ) : ℝ) / (2 : ℝ) ^ (k + j) =
      (2 * (k : ℝ) + 2) / (2 : ℝ) ^ k - (2 * ((k + m : ℕ) : ℝ) + 2) / (2 : ℝ) ^ (k + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : (2 : ℝ) ^ (k + (m + 1)) = 2 * (2 : ℝ) ^ (k + m) := by
      rw [← add_assoc, pow_succ']
    have hne : (2 : ℝ) ^ (k + m) ≠ 0 := by positivity
    rw [hpow]
    push_cast
    field_simp [hne]
    ring

private lemma basisProb_add_ge_tail {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    basisProb k * (1 - ∑ j ∈ Finset.range m, ((k + j : ℕ) : ℝ) / (2 : ℝ) ^ (k + j)) ≤
      basisProb (k + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, basisProb_succ (t := k + m) (by omega)]
    let t : ℕ := k + m
    let b : ℝ := (t : ℝ) / (2 : ℝ) ^ t
    let r : ℝ := (((2 : ℝ) ^ (t + 1) - 2) / ((2 : ℝ) ^ (t + 1) - 1)) ^ t
    let S : ℝ := ∑ j ∈ Finset.range m, ((k + j : ℕ) : ℝ) / (2 : ℝ) ^ (k + j)
    have ht : 1 ≤ t := by omega
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (t + 1) - 1 :=
      sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
    have hbern_base : -2 ≤ -1 / ((2 : ℝ) ^ (t + 1) - 1) := by
      have h3 : (3 : ℝ) ≤ (2 : ℝ) ^ (t + 1) - 1 := by
        have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (t + 1) := by
          calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
            _ ≤ (2 : ℝ) ^ (t + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hle1 : 1 / ((2 : ℝ) ^ (t + 1) - 1) ≤ 1 := div_le_one_of_le₀ (by linarith) hden_pos.le
      rw [neg_div]
      linarith
    have hbern := one_add_mul_le_pow hbern_base t
    have hbase_eq : 1 + -1 / ((2 : ℝ) ^ (t + 1) - 1) =
        ((2 : ℝ) ^ (t + 1) - 2) / ((2 : ℝ) ^ (t + 1) - 1) := by
      field_simp [hden_pos.ne']
      ring
    rw [hbase_eq] at hbern
    have hden_ge : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (t + 1) - 1 := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
      rw [pow_succ']
      linarith
    have hfrac_le : (t : ℝ) / ((2 : ℝ) ^ (t + 1) - 1) ≤ b :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg t) (by positivity) hden_ge
    have hr_ge : 1 - b ≤ r := by
      change 1 + (t : ℝ) * (-1 / ((2 : ℝ) ^ (t + 1) - 1)) ≤ r at hbern
      have hmul : (t : ℝ) * (-1 / ((2 : ℝ) ^ (t + 1) - 1)) =
          -((t : ℝ) / ((2 : ℝ) ^ (t + 1) - 1)) := by ring
      rw [hmul] at hbern
      linarith
    have hb_nonneg : 0 ≤ b := by positivity
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hr_pos : 0 < r := by
      have h2 : (2 : ℝ) < (2 : ℝ) ^ (t + 1) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ < (2 : ℝ) ^ (t + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
      exact pow_pos (div_pos (sub_pos.mpr h2) hden_pos) t
    have hPk_pos : 0 < basisProb k := basisProb_pos hk
    have hPkm_pos : 0 < basisProb (k + m) := basisProb_pos (by omega)
    change basisProb k * (1 - (S + b)) ≤ r * basisProb t
    by_cases hS1 : 1 - S ≤ 0
    · have hle0 : basisProb k * (1 - (S + b)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hPk_pos.le (by linarith)
      exact hle0.trans (mul_pos hr_pos hPkm_pos).le
    · have hS1_pos : 0 < 1 - S := lt_of_not_ge hS1
      by_cases hb1 : 1 - b ≤ 0
      · have hle0 : basisProb k * (1 - (S + b)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hPk_pos.le (by linarith)
        exact hle0.trans (mul_pos hr_pos hPkm_pos).le
      · have hb1_pos : 0 < 1 - b := lt_of_not_ge hb1
        calc basisProb k * (1 - (S + b))
            ≤ basisProb k * ((1 - S) * (1 - b)) := by
              refine mul_le_mul_of_nonneg_left ?_ hPk_pos.le
              have hSb : 0 ≤ S * b := mul_nonneg hS_nonneg hb_nonneg
              linarith
          _ = (basisProb k * (1 - S)) * (1 - b) := by ring
          _ ≤ basisProb t * r :=
              mul_le_mul ih hr_ge hb1_pos.le hPkm_pos.le
          _ = r * basisProb t := mul_comm _ _

/-- Quantitative tail lower bound `P(k) * (1 - (2k + 2) / 2^k) ≤ c` for all `1 ≤ k`. -/
theorem basisProb_tail_lower_bound {k : ℕ} (hk : 1 ≤ k) :
    basisProb k * (1 - (2 * (k : ℝ) + 2) / (2 : ℝ) ^ k) ≤ basisProbLim := by
  have hconst : Tendsto (fun _ : ℕ ↦ basisProb k * (1 - (2 * (k : ℝ) + 2) / (2 : ℝ) ^ k))
      atTop (nhds (basisProb k * (1 - (2 * (k : ℝ) + 2) / (2 : ℝ) ^ k))) :=
    tendsto_const_nhds
  have htend : Tendsto (fun m : ℕ ↦ basisProb (m + k)) atTop (nhds basisProbLim) :=
    tendsto_basisProb_basisProbLim.comp (tendsto_add_atTop_nat k)
  refine le_of_tendsto_of_tendsto hconst htend (Eventually.of_forall fun m ↦ ?_)
  have hsum : ∑ j ∈ Finset.range m, ((k + j : ℕ) : ℝ) / (2 : ℝ) ^ (k + j) ≤
      (2 * (k : ℝ) + 2) / (2 : ℝ) ^ k := by
    rw [sum_range_nat_add_div_two_pow]
    have hnonneg : 0 ≤ (2 * ((k + m : ℕ) : ℝ) + 2) / (2 : ℝ) ^ (k + m) := by positivity
    linarith
  have h1 : basisProb k * (1 - (2 * (k : ℝ) + 2) / (2 : ℝ) ^ k) ≤
      basisProb k * (1 - ∑ j ∈ Finset.range m, ((k + j : ℕ) : ℝ) / (2 : ℝ) ^ (k + j)) :=
    mul_le_mul_of_nonneg_left (by linarith) (basisProb_pos hk).le
  dsimp only
  rw [add_comm m k]
  exact h1.trans (basisProb_add_ge_tail hk m)

/-- Lower numerical bound `0.28 < c` on the limiting basis probability. -/
theorem pointTwoEight_lt_basisProbLim : (0.28 : ℝ) < basisProbLim := by
  have htail := basisProb_tail_lower_bound (k := 9) (by omega)
  have hnum : (0.28 : ℝ) < basisProb 9 * (1 - (2 * (9 : ℝ) + 2) / (2 : ℝ) ^ 9) := by
    norm_num [basisProb, Finset.prod_range_succ]
  exact hnum.trans_le htail

/-- Upper numerical bound `c < 0.30` on the limiting basis probability. -/
theorem basisProbLim_lt_pointThreeZero : basisProbLim < (0.30 : ℝ) := by
  have hlt := basisProbLim_lt_basisProb (t := 8) (by omega)
  have hnum : basisProb 8 < (0.30 : ℝ) := by
    norm_num [basisProb, Finset.prod_range_succ]
  exact hlt.trans hnum

end BasisProb

end Papers.arxiv_2403_16319
