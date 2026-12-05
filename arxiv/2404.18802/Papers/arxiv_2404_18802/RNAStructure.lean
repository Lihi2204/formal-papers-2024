module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Célia Biane, Greg Hampikian, Sergey
   Kirgizov, Khaydar Nurligareev, "Endhered patterns in matchings and RNA", arXiv:2404.18802,
   https://arxiv.org/abs/2404.18802, DOI: https://doi.org/10.1089/cmb.2024.0658. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18802.Size3Enum
public import Papers.arxiv_2404_18802.Size3ClusterEnum
public import TauCeti.Combinatorics.ChordDiagram
public import TauCeti.Combinatorics.PlanarMatching.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# RNA secondary structures, extended dot-bracket notation, and PDB examples

This module formalizes Section 1.1 (Waterman--Ponty RNA secondary structures) and Section 3
(extended dot-bracket stack conversion and PDB structure computations) of Biane, Hampikian,
Kirgizov, and Nurligareev (`arXiv:2404.18802`).

## Main declarations

* `Papers.arxiv_2404_18802.WatermanPontyStructure`,
  `Papers.arxiv_2404_18802.fullWatermanPontyEquiv`:
  Waterman--Ponty RNA secondary structures, their bijection with `TauCeti.PlanarMatching (2 * n)`
  for full `n`-pair structures with `θ = 1`, and crossing-pattern avoidance
  (`isNoncrossingMatching_occurrenceCount_eq_zero_of_asc`).
* `Papers.arxiv_2404_18802.BracketToken`, `Papers.arxiv_2404_18802.collapseDots`,
  `Papers.arxiv_2404_18802.dotBracketPairList`, `Papers.arxiv_2404_18802.dotBracketPairs`,
  `Papers.arxiv_2404_18802.IsWellBracketed`,
  `Papers.arxiv_2404_18802.dotBracketToMatching`,
  `Papers.arxiv_2404_18802.dotBracketToEvenMatching`,
  `Papers.arxiv_2404_18802.isNoncrossingMatching_dotBracketToEvenMatching`,
  `Papers.arxiv_2404_18802.parseDotBracket`:
  computable per-bracket-kind stack conversion from extended dot-bracket notation to matchings,
  partition and bracket-kind invariants, and non-crossing guarantee for single-bracket words.
* Concrete verified examples for `\label{fig:conversion}`, and PDB entries `4M4O`, `5U3G`,
  and `7K16`.

## Source correspondence

* Section 1.1, Waterman--Ponty structures and `\label{fig:enter-label}`
* Section 3, extended dot-bracket stack algorithm, and PDB secondary structures `4M4O`, `5U3G`,
  `7K16`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_18802

section WatermanPonty

/-- A Waterman--Ponty RNA secondary structure of size `n` with minimal unpaired span `θ`
consists of a set of ordered base pairs `(i, j)` (`i < j`) that are pairwise disjoint
(monogamous), satisfy `j - i ≥ θ`, and contain no crossing pairs (pseudoknots). -/
@[ext]
structure WatermanPontyStructure (n θ : ℕ) where
  /-- The set of paired base positions `(i, j)` with `i < j`. -/
  pairs : Finset (Fin n × Fin n)
  /-- Every base pair `(i, j)` satisfies `i < j`. -/
  ordered : ∀ p ∈ pairs, p.1 < p.2
  /-- No nucleotide belongs to more than one base pair. -/
  monogamous : ∀ p ∈ pairs, ∀ q ∈ pairs,
    p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2
  /-- Every base pair has distance at least `θ`. -/
  min_dist : ∀ p ∈ pairs, θ ≤ p.2.1 - p.1.1
  /-- No two base pairs cross. -/
  noncrossing : ∀ p ∈ pairs, ∀ q ∈ pairs, p.1 < q.1 → q.2 < p.2 ∨ p.2 < q.1

private theorem watermanPonty_pair_unique {n θ : ℕ} (S : WatermanPontyStructure n θ)
    {x y z : Fin n} (hy : (x, y) ∈ S.pairs ∨ (y, x) ∈ S.pairs)
    (hz : (x, z) ∈ S.pairs ∨ (z, x) ∈ S.pairs) : y = z := by
  rcases hy with hy1 | hy2 <;> rcases hz with hz1 | hz2
  · by_contra hne
    have hm := S.monogamous _ hy1 _ hz1 (fun h ↦ hne (congrArg Prod.snd h))
    exact hm.1 rfl
  · by_cases heq : (x, y) = (z, x)
    · have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      have hord := S.ordered _ hy1
      dsimp at h1 h2 hord
      omega
    · exact absurd rfl (S.monogamous _ hy1 _ hz2 heq).2.1
  · by_cases heq : (y, x) = (x, z)
    · have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      have hord := S.ordered _ hy2
      dsimp at h1 h2 hord
      omega
    · exact absurd rfl (S.monogamous _ hy2 _ hz1 heq).2.2.1
  · by_contra hne
    have hm := S.monogamous _ hy2 _ hz2 (fun h ↦ hne (congrArg Prod.fst h))
    exact hm.2.2.2 rfl

private theorem watermanPonty_pair_exists_unique {n : ℕ}
    (S : WatermanPontyStructure (2 * n) 1) (hcard : S.pairs.card = n) (x : Fin (2 * n)) :
    ∃! y : Fin (2 * n), (x, y) ∈ S.pairs ∨ (y, x) ∈ S.pairs := by
  let covered : Finset (Fin (2 * n)) := S.pairs.biUnion fun p ↦ ({p.1, p.2} : Finset (Fin (2 * n)))
  have hcov_card : covered.card = 2 * n := by
    have hdisj : Set.PairwiseDisjoint (S.pairs : Set (Fin (2 * n) × Fin (2 * n)))
        (fun p ↦ ({p.1, p.2} : Finset (Fin (2 * n)))) := by
      intro p hp q hq hpq
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have hm := S.monogamous p hp q hq hpq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
      rcases hu1 with rfl | rfl <;> rcases hu2 with h1 | h2
      · exact hm.1 h1
      · exact hm.2.1 h2
      · exact hm.2.2.1 h1
      · exact hm.2.2.2 h2
    have hpair_card : ∀ p ∈ S.pairs, ({p.1, p.2} : Finset (Fin (2 * n))).card = 2 := by
      intro p hp
      exact Finset.card_pair (ne_of_lt (S.ordered p hp))
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hpair_card, Finset.sum_const,
      smul_eq_mul, hcard]
    ring
  have hcov_univ : covered = Finset.univ :=
    Finset.eq_univ_of_card covered (by rw [hcov_card, Fintype.card_fin])
  have hx : x ∈ covered := hcov_univ ▸ Finset.mem_univ x
  rcases Finset.mem_biUnion.mp hx with ⟨p, hp, hxp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxp
  rcases hxp with rfl | rfl
  · refine ⟨p.2, Or.inl (by simpa using hp), fun z hz ↦ ?_⟩
    exact (watermanPonty_pair_unique S (Or.inl (by simpa using hp)) hz).symm
  · refine ⟨p.1, Or.inr (by simpa using hp), fun z hz ↦ ?_⟩
    exact (watermanPonty_pair_unique S (Or.inr (by simpa using hp)) hz).symm

private noncomputable def watermanPontyFun {n : ℕ} (S : WatermanPontyStructure (2 * n) 1)
    (hcard : S.pairs.card = n) (x : Fin (2 * n)) : Fin (2 * n) :=
  (watermanPonty_pair_exists_unique S hcard x).exists.choose

private theorem watermanPontyFun_rel {n : ℕ} (S : WatermanPontyStructure (2 * n) 1)
    (hcard : S.pairs.card = n) (x : Fin (2 * n)) :
    (x, watermanPontyFun S hcard x) ∈ S.pairs ∨
      (watermanPontyFun S hcard x, x) ∈ S.pairs :=
  (watermanPonty_pair_exists_unique S hcard x).exists.choose_spec

private theorem watermanPontyFun_eq_iff {n : ℕ} (S : WatermanPontyStructure (2 * n) 1)
    (hcard : S.pairs.card = n) (x y : Fin (2 * n)) :
    watermanPontyFun S hcard x = y ↔ (x, y) ∈ S.pairs ∨ (y, x) ∈ S.pairs := by
  constructor
  · rintro rfl
    exact watermanPontyFun_rel S hcard x
  · intro hxy
    exact watermanPonty_pair_unique S (watermanPontyFun_rel S hcard x) hxy

private theorem watermanPontyFun_involutive {n : ℕ} (S : WatermanPontyStructure (2 * n) 1)
    (hcard : S.pairs.card = n) : Function.Involutive (watermanPontyFun S hcard) := fun x ↦ by
  have h1 := watermanPontyFun_rel S hcard x
  have h2 : (watermanPontyFun S hcard x, x) ∈ S.pairs ∨
      (x, watermanPontyFun S hcard x) ∈ S.pairs := h1.symm
  exact (watermanPontyFun_eq_iff S hcard (watermanPontyFun S hcard x) x).mpr h2

private theorem watermanPontyFun_ne {n : ℕ} (S : WatermanPontyStructure (2 * n) 1)
    (hcard : S.pairs.card = n) (x : Fin (2 * n)) :
    watermanPontyFun S hcard x ≠ x := by
  intro heq
  rcases (watermanPontyFun_eq_iff S hcard x x).mp heq with h | h <;>
    exact lt_irrefl x (S.ordered _ h)

private noncomputable def watermanPontyToMatching {n : ℕ}
    (S : WatermanPontyStructure (2 * n) 1) (hcard : S.pairs.card = n) :
    TauCeti.PerfectMatching (Fin (2 * n)) :=
  TauCeti.PerfectMatching.ofInvolutive (watermanPontyFun_involutive S hcard)
    (watermanPontyFun_ne S hcard)

private theorem watermanPontyToMatching_val_eq_iff {n : ℕ}
    (S : WatermanPontyStructure (2 * n) 1) (hcard : S.pairs.card = n) (x y : Fin (2 * n)) :
    (watermanPontyToMatching S hcard).val x = y ↔ (x, y) ∈ S.pairs ∨ (y, x) ∈ S.pairs := by
  rw [watermanPontyToMatching, TauCeti.PerfectMatching.ofInvolutive_apply,
    watermanPontyFun_eq_iff]

private theorem watermanPontyToMatching_isNoncrossingMatching {n : ℕ}
    (S : WatermanPontyStructure (2 * n) 1) (hcard : S.pairs.card = n) :
    (watermanPontyToMatching S hcard).val.IsNoncrossingMatching := by
  rw [Equiv.Perm.isNoncrossingMatching_iff]
  intro a b hab hbμ
  set μ := watermanPontyToMatching S hcard
  have ha_mem : (a, μ.val a) ∈ S.pairs := by
    rcases (watermanPontyToMatching_val_eq_iff S hcard a _).mp rfl with h | h
    · exact h
    · exact absurd (lt_trans (lt_trans hab hbμ) (S.ordered _ h)) (lt_irrefl a)
  intro hcross
  by_cases hb_lt : b < μ.val b
  · have hb_mem : (b, μ.val b) ∈ S.pairs := by
      rcases (watermanPontyToMatching_val_eq_iff S hcard b _).mp rfl with h | h
      · exact h
      · exact absurd (lt_trans hb_lt (S.ordered _ h)) (lt_irrefl b)
    rcases S.noncrossing _ ha_mem _ hb_mem hab with hnest | hdisj
    · exact not_lt.mpr hnest.le hcross
    · exact not_lt.mpr hdisj.le hbμ
  · exact (lt_asymm (lt_of_le_of_lt (not_lt.mp hb_lt) hbμ) hcross).elim

private def planarMatchingToWatermanPonty {n : ℕ} (μ : TauCeti.PlanarMatching (2 * n)) :
    WatermanPontyStructure (2 * n) 1 where
  pairs := (Finset.univ.filter fun a : Fin (2 * n) ↦ isStart μ.1 a).image fun a ↦ (a, μ.1.val a)
  ordered p hp := by
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    exact (isStart_iff μ.1 a).mp (Finset.mem_filter.mp ha).2
  monogamous p hp q hq hpq := by
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨b, hb, rfl⟩
    have hsa : isStart μ.1 a := (Finset.mem_filter.mp ha).2
    have hsb : isStart μ.1 b := (Finset.mem_filter.mp hb).2
    have hab : a ≠ b := fun h ↦ hpq (by subst h; rfl)
    refine ⟨hab, ?_, ?_, fun h ↦ hab (μ.1.val.injective h)⟩
    · intro h
      dsimp at h
      have h1 := (isStart_iff μ.1 a).mp hsa
      have h2 := (isStart_iff μ.1 b).mp hsb
      rw [h, μ.1.apply_apply] at h1
      exact lt_irrefl b (lt_trans h2 h1)
    · intro h
      dsimp at h
      have h1 := (isStart_iff μ.1 a).mp hsa
      have h2 := (isStart_iff μ.1 b).mp hsb
      rw [← h, μ.1.apply_apply] at h2
      exact lt_irrefl a (lt_trans h1 h2)
  min_dist p hp := by
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    have hlt := (isStart_iff μ.1 a).mp (Finset.mem_filter.mp ha).2
    rw [Fin.lt_def] at hlt
    dsimp
    omega
  noncrossing p hp q hq hpq := by
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨b, hb, rfl⟩
    have ha_lt : a < μ.1.val a := (isStart_iff μ.1 a).mp (Finset.mem_filter.mp ha).2
    have hb_lt : b < μ.1.val b := (isStart_iff μ.1 b).mp (Finset.mem_filter.mp hb).2
    by_cases hdisj : μ.1.val a < b
    · exact Or.inr hdisj
    · refine Or.inl ?_
      have hne : b ≠ μ.1.val a := fun heq ↦ by
        have h1 := congrArg μ.1.val heq
        rw [μ.1.apply_apply] at h1
        exact lt_irrefl a (lt_trans hpq (h1 ▸ hb_lt))
      have hba : b < μ.1.val a := lt_of_le_of_ne (not_lt.mp hdisj) hne
      exact (μ.val_apply_mem_Ioo hpq hba).2

private theorem planarMatchingToWatermanPonty_card {n : ℕ}
    (μ : TauCeti.PlanarMatching (2 * n)) :
    (planarMatchingToWatermanPonty μ).pairs.card = n := by
  dsimp [planarMatchingToWatermanPonty]
  rw [Finset.card_image_of_injective _ (fun a b h ↦ congrArg Prod.fst h), card_filter_isStart]

/-- Full `n`-pair Waterman--Ponty RNA secondary structures with minimal distance `θ = 1` are in
canonical bijection with non-crossing perfect matchings (`TauCeti.PlanarMatching (2 * n)`). -/
noncomputable def fullWatermanPontyEquiv (n : ℕ) :
    {S : WatermanPontyStructure (2 * n) 1 // S.pairs.card = n} ≃
      TauCeti.PlanarMatching (2 * n) where
  toFun S :=
    ⟨watermanPontyToMatching S.1 S.2, watermanPontyToMatching_isNoncrossingMatching S.1 S.2⟩
  invFun μ := ⟨planarMatchingToWatermanPonty μ, planarMatchingToWatermanPonty_card μ⟩
  left_inv S := by
    ext p
    simp only [planarMatchingToWatermanPonty, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, isStart_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases (watermanPontyToMatching_val_eq_iff S.1 S.2 a _).mp rfl with h | h
      · exact h
      · exact absurd (lt_trans ha (S.1.ordered _ h)) (lt_irrefl a)
    · intro hp
      have hval : (watermanPontyToMatching S.1 S.2).val p.1 = p.2 :=
        (watermanPontyToMatching_val_eq_iff S.1 S.2 p.1 p.2).mpr (Or.inl hp)
      refine ⟨p.1, ?_, Prod.ext rfl hval⟩
      rw [hval]
      exact S.1.ordered p hp
  right_inv μ := by
    apply TauCeti.PlanarMatching.ext
    intro x
    have hval := (watermanPontyToMatching_val_eq_iff
      (planarMatchingToWatermanPonty μ) (planarMatchingToWatermanPonty_card μ)
      x (μ.1.val x)).mpr
    apply hval
    simp only [planarMatchingToWatermanPonty, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, isStart_iff]
    by_cases hx : isStart μ.1 x
    · exact Or.inl ⟨x, (isStart_iff _ _).mp hx, rfl⟩
    · have hxend : μ.1.val x < x := (isEnd_iff μ.1 x).mp ((isEnd_iff_not_isStart μ.1 x).mpr hx)
      exact Or.inr ⟨μ.1.val x, by simpa [μ.1.apply_apply] using hxend,
        by simp [μ.1.apply_apply]⟩

/-- Characterization of the matching partner under `fullWatermanPontyEquiv`. -/
theorem fullWatermanPontyEquiv_val_eq_iff {n : ℕ}
    (S : {S : WatermanPontyStructure (2 * n) 1 // S.pairs.card = n}) (x y : Fin (2 * n)) :
    (fullWatermanPontyEquiv n S).1.val x = y ↔ (x, y) ∈ S.1.pairs ∨ (y, x) ∈ S.1.pairs :=
  watermanPontyToMatching_val_eq_iff S.1 S.2 x y

/-- Membership in the Waterman--Ponty pair set produced by `(fullWatermanPontyEquiv n).symm`. -/
@[simp]
theorem mem_fullWatermanPontyEquiv_symm_pairs {n : ℕ}
    (μ : TauCeti.PlanarMatching (2 * n)) (p : Fin (2 * n) × Fin (2 * n)) :
    p ∈ ((fullWatermanPontyEquiv n).symm μ).1.pairs ↔ p.1 < p.2 ∧ μ.1.val p.1 = p.2 := by
  simp only [fullWatermanPontyEquiv, Equiv.coe_fn_symm_mk, planarMatchingToWatermanPonty,
    Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, isStart_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨ha, rfl⟩
  · rintro ⟨hlt, heq⟩
    exact ⟨p.1, heq ▸ hlt, Prod.ext rfl heq⟩

/-- Any non-crossing matching avoids every pattern `π` containing an ascending pair `s < t` with
`π⁻¹ s < π⁻¹ t`. -/
theorem isNoncrossingMatching_occurrenceCount_eq_zero_of_asc {n p : ℕ} (hp : 0 < p)
    {μ : TauCeti.PerfectMatching (Fin (2 * n))} (hnc : μ.val.IsNoncrossingMatching)
    {π : Equiv.Perm (Fin p)} (s t : Fin p) (hst : s < t) (hinv : π⁻¹ s < π⁻¹ t) :
    occurrenceCount μ π = 0 := by
  rw [occurrenceCount_eq_zero_iff hp μ π]
  intro i j hocc
  have hij := hocc.left_add_le
  have hjn := hocc.right_add_le
  have hspec := ((hasOccurrence_def μ π i j).mp hocc).2.2
  let a : Fin (2 * n) := ⟨i + s.1, by have := s.2; omega⟩
  let b : Fin (2 * n) := ⟨i + t.1, by have := t.2; omega⟩
  have hab : a < b := Fin.lt_def.mpr (by dsimp [a, b]; exact Nat.add_lt_add_left hst i)
  have hμa : (μ.val a).1 = j + (π⁻¹ s).1 := hspec s
  have hμb : (μ.val b).1 = j + (π⁻¹ t).1 := hspec t
  have hb_lt : b < μ.val a := Fin.lt_def.mpr (by
    rw [hμa]; dsimp [b]; have := t.2; omega)
  have hnot := (Equiv.Perm.isNoncrossingMatching_iff.mp hnc) hab hb_lt
  apply hnot
  rw [Fin.lt_def, hμa, hμb]
  exact Nat.add_lt_add_left (Fin.lt_def.mp hinv) j

/-- A non-crossing matching has zero occurrences of `pattern12`. -/
theorem isNoncrossingMatching_occurrenceCount_pattern12_eq_zero {n : ℕ}
    {μ : TauCeti.PerfectMatching (Fin (2 * n))} (hnc : μ.val.IsNoncrossingMatching) :
    occurrenceCount μ pattern12 = 0 :=
  isNoncrossingMatching_occurrenceCount_eq_zero_of_asc
    (by omega) hnc (0 : Fin 2) 1 (by decide) (by simp)

/-- A non-crossing matching has zero occurrences of `pattern123`. -/
theorem isNoncrossingMatching_occurrenceCount_pattern123_eq_zero {n : ℕ}
    {μ : TauCeti.PerfectMatching (Fin (2 * n))} (hnc : μ.val.IsNoncrossingMatching) :
    occurrenceCount μ pattern123 = 0 :=
  isNoncrossingMatching_occurrenceCount_eq_zero_of_asc
    (by omega) hnc (0 : Fin 3) 1 (by decide) (by simp)

/-- A non-crossing matching has zero occurrences of `pattern132`. -/
theorem isNoncrossingMatching_occurrenceCount_pattern132_eq_zero {n : ℕ}
    {μ : TauCeti.PerfectMatching (Fin (2 * n))} (hnc : μ.val.IsNoncrossingMatching) :
    occurrenceCount μ pattern132 = 0 :=
  isNoncrossingMatching_occurrenceCount_eq_zero_of_asc
    (by omega) hnc (0 : Fin 3) 1 (by decide) (by simp)

/-- A non-crossing matching has zero occurrences of `pattern213`. -/
theorem isNoncrossingMatching_occurrenceCount_pattern213_eq_zero {n : ℕ}
    {μ : TauCeti.PerfectMatching (Fin (2 * n))} (hnc : μ.val.IsNoncrossingMatching) :
    occurrenceCount μ pattern213 = 0 :=
  isNoncrossingMatching_occurrenceCount_eq_zero_of_asc
    (by omega) hnc (0 : Fin 3) 2 (by decide) (by simp)

/-- A non-crossing matching has zero occurrences of `pattern231`. -/
theorem isNoncrossingMatching_occurrenceCount_pattern231_eq_zero {n : ℕ}
    {μ : TauCeti.PerfectMatching (Fin (2 * n))} (hnc : μ.val.IsNoncrossingMatching) :
    occurrenceCount μ pattern231 = 0 :=
  isNoncrossingMatching_occurrenceCount_eq_zero_of_asc
    (by omega) hnc (1 : Fin 3) 2 (by decide) (by simp)

/-- A non-crossing matching has zero occurrences of `pattern312`. -/
theorem isNoncrossingMatching_occurrenceCount_pattern312_eq_zero {n : ℕ}
    {μ : TauCeti.PerfectMatching (Fin (2 * n))} (hnc : μ.val.IsNoncrossingMatching) :
    occurrenceCount μ pattern312 = 0 :=
  isNoncrossingMatching_occurrenceCount_eq_zero_of_asc
    (by omega) hnc (0 : Fin 3) 1 (by decide) (by simp)

end WatermanPonty

section ExtendedDotBracket

/-- Tokens of an extended dot-bracket word with bracket kinds in `α`. -/
inductive BracketToken (α : Type*)
  /-- Unpaired nucleotide position (`.`). -/
  | dot
  /-- Opening bracket of kind `kind`. -/
  | openB (kind : α)
  /-- Closing bracket of kind `kind`. -/
  | closeB (kind : α)
  deriving DecidableEq, Repr

/-- Collapse unpaired positions by dropping all `.dot` tokens from a dot-bracket word. -/
@[expose] def collapseDots {α : Type*} : List (BracketToken α) → List (BracketToken α)
  | [] => []
  | .dot :: rest => collapseDots rest
  | .openB k :: rest => .openB k :: collapseDots rest
  | .closeB k :: rest => .closeB k :: collapseDots rest

/-- `collapseDots` on the empty list is empty. -/
@[simp]
theorem collapseDots_nil {α : Type*} :
    collapseDots ([] : List (BracketToken α)) = [] := by rfl

/-- `collapseDots` drops a leading `.dot` token. -/
@[simp]
theorem collapseDots_cons_dot {α : Type*} (rest : List (BracketToken α)) :
    collapseDots (.dot :: rest) = collapseDots rest := by rfl

/-- `collapseDots` preserves a leading `.openB` token. -/
@[simp]
theorem collapseDots_cons_openB {α : Type*} (k : α) (rest : List (BracketToken α)) :
    collapseDots (.openB k :: rest) = .openB k :: collapseDots rest := by rfl

/-- `collapseDots` preserves a leading `.closeB` token. -/
@[simp]
theorem collapseDots_cons_closeB {α : Type*} (k : α) (rest : List (BracketToken α)) :
    collapseDots (.closeB k :: rest) = .closeB k :: collapseDots rest := by rfl

/-- Collapsing dots is idempotent. -/
@[simp]
theorem collapseDots_idem {α : Type*} (w : List (BracketToken α)) :
    collapseDots (collapseDots w) = collapseDots w := by
  induction w with
  | nil => rfl
  | cons t rest ih => cases t <;> simp [ih]

private theorem ne_dot_of_mem_collapseDots {α : Type*} {w : List (BracketToken α)}
    {t : BracketToken α} (ht : t ∈ collapseDots w) : t ≠ .dot := by
  induction w with
  | nil => simp at ht
  | cons u rest ih =>
    cases u with
    | dot => exact ih ht
    | openB k =>
      simp only [collapseDots_cons_openB, List.mem_cons] at ht
      rcases ht with rfl | ht'
      · intro h; cases h
      · exact ih ht'
    | closeB k =>
      simp only [collapseDots_cons_closeB, List.mem_cons] at ht
      rcases ht with rfl | ht'
      · intro h; cases h
      · exact ih ht'

/-- A word is unchanged by `collapseDots` iff it contains no `.dot` token. -/
theorem collapseDots_eq_self_iff {α : Type*} (w : List (BracketToken α)) :
    collapseDots w = w ↔ ∀ t ∈ w, t ≠ .dot := by
  constructor
  · intro h t ht
    rw [← h] at ht
    exact ne_dot_of_mem_collapseDots ht
  · intro h
    induction w with
    | nil => rfl
    | cons u rest ih =>
      have hu : u ≠ .dot := h u (by simp)
      have hrest := ih (fun t ht ↦ h t (by simp [ht]))
      cases u with
      | dot => exact absurd rfl hu
      | openB k => simp [hrest]
      | closeB k => simp [hrest]

/-- Pop the most recent open bracket of kind `k` from a stack of `(kind, index)` pairs. -/
@[expose] def popKind {α : Type*} [DecidableEq α] (k : α) :
    List (α × ℕ) → Option (ℕ × List (α × ℕ))
  | [] => none
  | (k', i) :: rest =>
    if k' = k then some (i, rest)
    else match popKind k rest with
      | none => none
      | some (j, rest') => some (j, (k', i) :: rest')

private theorem popKind_perm {α : Type*} [DecidableEq α] (k : α) :
    ∀ {stack : List (α × ℕ)} {i : ℕ} {stack' : List (α × ℕ)},
      popKind k stack = some (i, stack') → ((k, i) :: stack').Perm stack
  | [], _, _, h => by simp [popKind] at h
  | (k', j) :: rest, i, stack', h => by
    by_cases hk : k' = k
    · subst hk
      simp only [popKind, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact List.Perm.refl _
    · simp only [popKind, hk, ↓reduceIte] at h
      cases hpop : popKind k rest with
      | none => simp [hpop] at h
      | some res =>
        rcases res with ⟨j', rest'⟩
        simp only [hpop, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact (List.Perm.swap (k', j) (k, j') rest').trans ((popKind_perm k hpop).cons (k', j))

/-- Recursive per-bracket-kind stack scan accumulating base pairs `(i, j)`. -/
@[expose] def dotBracketAux {α : Type*} [DecidableEq α] :
    List (BracketToken α) → ℕ → List (α × ℕ) → List (ℕ × ℕ) → Option (List (ℕ × ℕ))
  | [], _, stack, acc => if stack.isEmpty then some acc.reverse else none
  | .dot :: rest, idx, stack, acc => dotBracketAux rest (idx + 1) stack acc
  | .openB k :: rest, idx, stack, acc =>
    dotBracketAux rest (idx + 1) ((k, idx) :: stack) acc
  | .closeB k :: rest, idx, stack, acc =>
    match popKind k stack with
    | none => none
    | some (i, stack') => dotBracketAux rest (idx + 1) stack' ((i, idx) :: acc)

/-- Ordered list of base pairs `(i, j)` (`0`-indexed, `i < j`) produced by reading `w` left to
right with independent per-bracket-kind stacks. -/
@[expose] def dotBracketPairList {α : Type*} [DecidableEq α] (w : List (BracketToken α)) :
    Option (List (ℕ × ℕ)) :=
  dotBracketAux w 0 [] []

/-- Finite set of base pairs `(i, j)` (`0`-indexed, `i < j`) produced by the stack conversion of
`w`. -/
@[expose] def dotBracketPairs {α : Type*} [DecidableEq α] (w : List (BracketToken α)) :
    Option (Finset (ℕ × ℕ)) :=
  (dotBracketPairList w).map List.toFinset

/-- Defining equation for `dotBracketPairs`. -/
theorem dotBracketPairs_def {α : Type*} [DecidableEq α] (w : List (BracketToken α)) :
    dotBracketPairs w = (dotBracketPairList w).map List.toFinset := by rfl

/-- Predicate stating that `w` is well-bracketed under independent per-bracket-kind stacks. -/
@[expose] def IsWellBracketed {α : Type*} [DecidableEq α] (w : List (BracketToken α)) : Prop :=
  (dotBracketPairs w).isSome

/-- Defining equivalence for `IsWellBracketed`. -/
theorem isWellBracketed_def {α : Type*} [DecidableEq α] (w : List (BracketToken α)) :
    IsWellBracketed w ↔ (dotBracketPairs w).isSome := by rfl

/-- Characterization of `IsWellBracketed` via `dotBracketPairList`. -/
theorem isWellBracketed_iff_pairList {α : Type*} [DecidableEq α] (w : List (BracketToken α)) :
    IsWellBracketed w ↔ (dotBracketPairList w).isSome := by
  simp [isWellBracketed_def, dotBracketPairs_def]

/-- Decidability of `IsWellBracketed`. -/
instance instDecidableIsWellBracketed {α : Type*} [DecidableEq α]
    (w : List (BracketToken α)) : Decidable (IsWellBracketed w) :=
  decidable_of_iff ((dotBracketPairs w).isSome = true) (isWellBracketed_def w).symm

/-- Look up the matching partner of index `x` in an explicit pair list `pairs`. -/
@[expose] def pairListPartner (pairs : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  match pairs.findSome? fun p ↦
    if p.1 = x then some p.2 else if p.2 = x then some p.1 else none with
  | some y => y
  | none => x

/-- Predicate certifying that `pairs` partitions `{0, ..., N - 1}` into disjoint ordered pairs
`p.1 < p.2 < N`. -/
def IsValidPairList (N : ℕ) (pairs : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ pairs, p.1 < p.2 ∧ p.2 < N) ∧
  (pairs.flatMap fun p ↦ [p.1, p.2]).Nodup ∧
  (∀ x : Fin N, ∃ p ∈ pairs, x.1 = p.1 ∨ x.1 = p.2)

/-- Defining equivalence for `IsValidPairList`. -/
theorem isValidPairList_def (N : ℕ) (pairs : List (ℕ × ℕ)) :
    IsValidPairList N pairs ↔
      (∀ p ∈ pairs, p.1 < p.2 ∧ p.2 < N) ∧
      (pairs.flatMap fun p ↦ [p.1, p.2]).Nodup ∧
      (∀ x : Fin N, ∃ p ∈ pairs, x.1 = p.1 ∨ x.1 = p.2) := by rfl

/-- Decidability of `IsValidPairList`. -/
instance instDecidableIsValidPairList (N : ℕ) (pairs : List (ℕ × ℕ)) :
    Decidable (IsValidPairList N pairs) :=
  decidable_of_iff
    ((∀ p ∈ pairs, p.1 < p.2 ∧ p.2 < N) ∧
      (pairs.flatMap fun p ↦ [p.1, p.2]).Nodup ∧
      (∀ x : Fin N, ∃ p ∈ pairs, x.1 = p.1 ∨ x.1 = p.2))
    (isValidPairList_def N pairs).symm

private theorem pairListPartner_of_mem {pairs : List (ℕ × ℕ)}
    (hnodup : (pairs.flatMap fun p ↦ [p.1, p.2]).Nodup) {a b : ℕ} (hm : (a, b) ∈ pairs) :
    pairListPartner pairs a = b ∧ pairListPartner pairs b = a := by
  induction pairs with
  | nil => simp at hm
  | cons p rest ih =>
    rcases p with ⟨a', b'⟩
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, List.mem_flatMap, Prod.exists, not_or, not_exists, not_and] at hnodup
    rcases hnodup with ⟨⟨ha'b', ha'rest⟩, hb'rest, hnodup_rest⟩
    have hflat : ∀ x y, (x, y) ∈ rest → x ≠ a' ∧ y ≠ a' ∧ x ≠ b' ∧ y ≠ b' := by
      intro x y hxy
      have h1 := ha'rest x y hxy
      have h2 := hb'rest x y hxy
      exact ⟨fun h ↦ h1.1 h.symm, fun h ↦ h1.2.1 h.symm,
        fun h ↦ h2.1 h.symm, fun h ↦ h2.2.1 h.symm⟩
    simp only [List.mem_cons] at hm
    rcases hm with hp | hm'
    · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      have hne : a ≠ b := ha'b'
      constructor
      · simp [pairListPartner, List.findSome?]
      · simp [pairListPartner, List.findSome?, hne]
    · have hne := hflat a b hm'
      have ih' := ih hnodup_rest hm'
      have h1 : (if a' = a then some b' else if b' = a then some a' else none) = none := by
        simp [hne.1.symm, hne.2.2.1.symm]
      have h2 : (if a' = b then some b' else if b' = b then some a' else none) = none := by
        simp [hne.2.1.symm, hne.2.2.2.symm]
      constructor
      · simp only [pairListPartner, List.findSome?, h1]
        exact ih'.1
      · simp only [pairListPartner, List.findSome?, h2]
        exact ih'.2

private theorem pairListPartner_lt {N : ℕ} {pairs : List (ℕ × ℕ)} (h : IsValidPairList N pairs)
    {x : ℕ} (hx : x < N) : pairListPartner pairs x < N := by
  rcases h.2.2 ⟨x, hx⟩ with ⟨⟨a, b⟩, hab, hxa | hxb⟩
  · rcases pairListPartner_of_mem h.2.1 hab with ⟨ha, _⟩
    have hlt := (h.1 (a, b) hab).2
    dsimp at hxa hlt
    rw [hxa, ha]
    exact hlt
  · rcases pairListPartner_of_mem h.2.1 hab with ⟨_, hb⟩
    have hlt := h.1 (a, b) hab
    dsimp at hxb hlt
    rw [hxb, hb]
    omega

private theorem pairListPartner_involutive {N : ℕ} {pairs : List (ℕ × ℕ)}
    (h : IsValidPairList N pairs) {x : ℕ} (hx : x < N) :
    pairListPartner pairs (pairListPartner pairs x) = x := by
  rcases h.2.2 ⟨x, hx⟩ with ⟨⟨a, b⟩, hab, hxa | hxb⟩
  · rcases pairListPartner_of_mem h.2.1 hab with ⟨ha, hb⟩
    dsimp at hxa
    rw [hxa, ha, hb]
  · rcases pairListPartner_of_mem h.2.1 hab with ⟨ha, hb⟩
    dsimp at hxb
    rw [hxb, hb, ha]

private theorem pairListPartner_ne {N : ℕ} {pairs : List (ℕ × ℕ)}
    (h : IsValidPairList N pairs) {x : ℕ} (hx : x < N) : pairListPartner pairs x ≠ x := by
  rcases h.2.2 ⟨x, hx⟩ with ⟨⟨a, b⟩, hab, hxa | hxb⟩
  · rcases pairListPartner_of_mem h.2.1 hab with ⟨ha, _⟩
    have hlt := (h.1 (a, b) hab).1
    dsimp at hxa hlt
    rw [hxa, ha]
    omega
  · rcases pairListPartner_of_mem h.2.1 hab with ⟨_, hb⟩
    have hlt := (h.1 (a, b) hab).1
    dsimp at hxb hlt
    rw [hxb, hb]
    omega

private def pairListFinFun (N : ℕ) (pairs : List (ℕ × ℕ)) (h : IsValidPairList N pairs)
    (x : Fin N) : Fin N :=
  ⟨pairListPartner pairs x.1, pairListPartner_lt h x.2⟩

private theorem pairListFinFun_involutive (N : ℕ) (pairs : List (ℕ × ℕ))
    (h : IsValidPairList N pairs) : Function.Involutive (pairListFinFun N pairs h) := fun x ↦
  Fin.ext (by dsimp [pairListFinFun]; exact pairListPartner_involutive h x.2)

private theorem pairListFinFun_ne (N : ℕ) (pairs : List (ℕ × ℕ))
    (h : IsValidPairList N pairs) (x : Fin N) : pairListFinFun N pairs h x ≠ x := by
  intro heq
  exact pairListPartner_ne h x.2 (congrArg Fin.val heq)

/-- Construct a `TauCeti.PerfectMatching (Fin N)` directly from a valid pair list. -/
def pairListToMatching (N : ℕ) (pairs : List (ℕ × ℕ)) (h : IsValidPairList N pairs) :
    TauCeti.PerfectMatching (Fin N) :=
  TauCeti.PerfectMatching.ofInvolutive (pairListFinFun_involutive N pairs h)
    (pairListFinFun_ne N pairs h)

/-- Evaluation of `pairListToMatching` on coordinates. -/
@[simp]
theorem pairListToMatching_val_apply (N : ℕ) (pairs : List (ℕ × ℕ)) (h : IsValidPairList N pairs)
    (x : Fin N) : ((pairListToMatching N pairs h).val x).1 = pairListPartner pairs x.1 := by
  rw [pairListToMatching, TauCeti.PerfectMatching.ofInvolutive_apply]
  rfl

/-- Partner characterization of `pairListToMatching`. -/
theorem pairListToMatching_val_eq_iff (N : ℕ) (pairs : List (ℕ × ℕ)) (h : IsValidPairList N pairs)
    (x y : Fin N) :
    (pairListToMatching N pairs h).val x = y ↔ (x.1, y.1) ∈ pairs ∨ (y.1, x.1) ∈ pairs := by
  constructor
  · intro heq
    have hval : pairListPartner pairs x.1 = y.1 := by
      rw [← pairListToMatching_val_apply N pairs h x, heq]
    rcases h.2.2 x with ⟨⟨a, b⟩, hab, hxa | hxb⟩
    · rcases pairListPartner_of_mem h.2.1 hab with ⟨ha, _⟩
      dsimp at hxa
      rw [hxa, ha] at hval
      exact Or.inl (by rw [hxa, ← hval]; exact hab)
    · rcases pairListPartner_of_mem h.2.1 hab with ⟨_, hb⟩
      dsimp at hxb
      rw [hxb, hb] at hval
      exact Or.inr (by rw [hxb, ← hval]; exact hab)
  · intro hmem
    apply Fin.ext
    rw [pairListToMatching_val_apply]
    rcases hmem with hxy | hyx
    · exact (pairListPartner_of_mem h.2.1 hxy).1
    · exact (pairListPartner_of_mem h.2.1 hyx).2

private theorem flatMap_reverse_perm (l : List (ℕ × ℕ)) :
    (l.reverse.flatMap fun p ↦ [p.1, p.2]).Perm (l.flatMap fun p ↦ [p.1, p.2]) := by
  induction l with
  | nil => simp
  | cons p rest ih =>
    simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    exact List.perm_append_comm.trans (List.Perm.append_left _ ih)

private theorem dotBracketAux_inv {α : Type*} [DecidableEq α] (w : List (BracketToken α)) :
    ∀ (rest : List (BracketToken α)) (idx : ℕ) (stack : List (α × ℕ)) (acc pairs : List (ℕ × ℕ)),
      w.drop idx = rest →
      idx ≤ w.length →
      (∀ t ∈ rest, t ≠ .dot) →
      (stack.map Prod.snd ++ acc.flatMap fun p ↦ [p.1, p.2]).Perm (List.range idx) →
      (∀ p ∈ acc, p.1 < p.2) →
      (∀ p ∈ stack, w[p.2]? = some (.openB p.1)) →
      (∀ p ∈ acc, ∃ k : α, w[p.1]? = some (.openB k) ∧ w[p.2]? = some (.closeB k)) →
      dotBracketAux rest idx stack acc = some pairs →
      (pairs.flatMap fun p ↦ [p.1, p.2]).Perm (List.range w.length) ∧
      (∀ p ∈ pairs, p.1 < p.2) ∧
      (∀ p ∈ pairs, ∃ k : α, w[p.1]? = some (.openB k) ∧ w[p.2]? = some (.closeB k))
  | [], idx, stack, acc, pairs, hdrop, hle, _, hperm, hlt, _, hkind, hres => by
    have hidx : idx = w.length := by
      have hnil : w.length ≤ idx := List.drop_eq_nil_iff.mp hdrop
      omega
    subst hidx
    simp only [dotBracketAux] at hres
    split_ifs at hres with hstack
    · rw [List.isEmpty_iff] at hstack
      subst hstack
      simp only [Option.some.injEq] at hres
      subst hres
      simp only [List.map_nil, List.nil_append] at hperm
      exact ⟨(flatMap_reverse_perm acc).trans hperm,
        fun p hp ↦ hlt p (List.mem_reverse.mp hp),
        fun p hp ↦ hkind p (List.mem_reverse.mp hp)⟩
  | t :: rest, idx, stack, acc, pairs, hdrop, hle, hnodot, hperm, hlt, hopen, hkind, hres => by
    have hidx_lt : idx < w.length := by
      by_contra hge
      have hnil : w.drop idx = [] := List.drop_eq_nil_iff.mpr (by omega)
      rw [hnil] at hdrop
      cases hdrop
    have hw_idx : w[idx]? = some t := by
      have h0 : (w.drop idx)[0]? = w[idx + 0]? := List.getElem?_drop
      rw [hdrop] at h0
      simpa using h0.symm
    have hdrop' : w.drop (idx + 1) = rest := by
      rw [← List.tail_drop, hdrop]
      rfl
    have hnodot' : ∀ u ∈ rest, u ≠ .dot := fun u hu ↦ hnodot u (by simp [hu])
    cases t with
    | dot => exact absurd rfl (hnodot .dot (by simp))
    | openB k =>
      simp only [dotBracketAux] at hres
      refine dotBracketAux_inv w rest (idx + 1) ((k, idx) :: stack) acc pairs hdrop'
        (by omega) hnodot' ?_ hlt ?_ hkind hres
      · simp only [List.map_cons, List.cons_append]
        have hr : (idx :: List.range idx).Perm (List.range (idx + 1)) := by
          rw [List.range_succ]
          exact (List.perm_append_singleton idx (List.range idx)).symm
        exact (hperm.cons idx).trans hr
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact hw_idx
        · exact hopen p hp'
    | closeB k =>
      simp only [dotBracketAux] at hres
      cases hpop : popKind k stack with
      | none => simp [hpop] at hres
      | some res =>
        rcases res with ⟨i, stack'⟩
        simp only [hpop] at hres
        have hpop_perm : ((k, i) :: stack').Perm stack := popKind_perm k hpop
        have hmem_stack : (k, i) ∈ stack := hpop_perm.subset (by simp)
        have hi_range : i ∈ List.range idx :=
          hperm.subset (List.mem_append_left _ (List.mem_map.mpr ⟨(k, i), hmem_stack, rfl⟩))
        have hi_lt : i < idx := List.mem_range.mp hi_range
        have hmap_perm : (i :: stack'.map Prod.snd).Perm (stack.map Prod.snd) := by
          simpa using hpop_perm.map Prod.snd
        have hperm' : (stack'.map Prod.snd ++ ((i, idx) :: acc).flatMap fun p ↦ [p.1, p.2]).Perm
            (List.range (idx + 1)) := by
          simp only [List.flatMap_cons, List.cons_append, List.nil_append]
          have h1 : (stack'.map Prod.snd ++ i :: idx :: acc.flatMap fun p ↦ [p.1, p.2]).Perm
              (idx :: (i :: stack'.map Prod.snd ++ acc.flatMap fun p ↦ [p.1, p.2])) := by
            have ha : (stack'.map Prod.snd ++ i :: idx :: acc.flatMap fun p ↦ [p.1, p.2]).Perm
                (i :: idx :: (stack'.map Prod.snd ++ acc.flatMap fun p ↦ [p.1, p.2])) := by
              have hmid := List.perm_middle (a := idx) (l₁ := stack'.map Prod.snd)
                (l₂ := acc.flatMap fun p ↦ [p.1, p.2])
              exact List.perm_middle.trans (hmid.cons i)
            exact ha.trans (List.Perm.swap idx i _)
          have h2 : (idx :: (i :: stack'.map Prod.snd ++ acc.flatMap fun p ↦ [p.1, p.2])).Perm
              (idx :: (stack.map Prod.snd ++ acc.flatMap fun p ↦ [p.1, p.2])) :=
            (hmap_perm.append_right _).cons idx
          have hr : (idx :: List.range idx).Perm (List.range (idx + 1)) := by
            rw [List.range_succ]
            exact (List.perm_append_singleton idx (List.range idx)).symm
          exact h1.trans (h2.trans ((hperm.cons idx).trans hr))
        refine dotBracketAux_inv w rest (idx + 1) stack' ((i, idx) :: acc) pairs hdrop'
          (by omega) hnodot' hperm' ?_ ?_ ?_ hres
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact hi_lt
          · exact hlt p hp'
        · intro p hp
          exact hopen p (hpop_perm.subset (by simp [hp]))
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact ⟨k, hopen (k, i) hmem_stack, hw_idx⟩
          · exact hkind p hp'

/-- Full specification of `dotBracketPairList` on a dot-free word `w`. -/
theorem dotBracketPairList_spec {α : Type*} [DecidableEq α] {w : List (BracketToken α)}
    (hdot : collapseDots w = w) {pairs : List (ℕ × ℕ)} (hp : dotBracketPairList w = some pairs) :
    IsValidPairList w.length pairs ∧
    w.length = 2 * pairs.length ∧
    (∀ p ∈ pairs, ∃ k : α, w[p.1]? = some (.openB k) ∧ w[p.2]? = some (.closeB k)) := by
  have hnodot : ∀ t ∈ w, t ≠ .dot := (collapseDots_eq_self_iff w).mp hdot
  have hinv := dotBracketAux_inv w w 0 [] [] pairs (by simp) (Nat.zero_le _) hnodot
    (by simp) (by simp) (by simp) (by simp) hp
  rcases hinv with ⟨hperm, hlt, hkind⟩
  have hnodup : (pairs.flatMap fun p ↦ [p.1, p.2]).Nodup :=
    hperm.nodup_iff.mpr List.nodup_range
  have hlen_flat : (pairs.flatMap fun p ↦ [p.1, p.2]).length = 2 * pairs.length := by
    clear hp hperm hlt hkind hnodup
    induction pairs with
    | nil => simp
    | cons p rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      omega
  have hlen : w.length = 2 * pairs.length := by
    rw [← List.length_range (n := w.length), ← hperm.length_eq, hlen_flat]
  refine ⟨⟨fun p hpm ↦ ⟨hlt p hpm, ?_⟩, hnodup, fun x ↦ ?_⟩, hlen, hkind⟩
  · exact List.mem_range.mp (hperm.subset (List.mem_flatMap.mpr ⟨p, hpm, by simp⟩))
  · have hx : x.1 ∈ pairs.flatMap fun q ↦ [q.1, q.2] :=
      hperm.symm.subset (List.mem_range.mpr x.2)
    rcases List.mem_flatMap.mp hx with ⟨p, hpm, hxp⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hxp
    exact ⟨p, hpm, hxp⟩

/-- Full specification of `dotBracketPairs` on a dot-free word `w`: even length, ordered
same-kind pairs, and unique partition of `{0, ..., w.length - 1}`. -/
theorem dotBracketPairs_spec {α : Type*} [DecidableEq α] {w : List (BracketToken α)}
    (hdot : collapseDots w = w) {ps : Finset (ℕ × ℕ)} (hps : dotBracketPairs w = some ps) :
    (∃ m : ℕ, w.length = 2 * m) ∧
    (∀ p ∈ ps, p.1 < p.2 ∧ p.1 < w.length ∧ p.2 < w.length ∧
      ∃ k : α, w[p.1]? = some (.openB k) ∧ w[p.2]? = some (.closeB k)) ∧
    (∀ x : ℕ, x < w.length → ∃! p ∈ ps, x = p.1 ∨ x = p.2) := by
  simp only [dotBracketPairs_def, Option.map_eq_some_iff] at hps
  rcases hps with ⟨pairs, hp, rfl⟩
  rcases dotBracketPairList_spec hdot hp with ⟨hvalid, hlen, hkind⟩
  refine ⟨⟨pairs.length, hlen⟩, fun p hpm ↦ ?_, fun x hx ↦ ?_⟩
  · rw [List.mem_toFinset] at hpm
    rcases hvalid.1 p hpm with ⟨h1, h2⟩
    exact ⟨h1, by omega, h2, hkind p hpm⟩
  · rcases hvalid.2.2 ⟨x, hx⟩ with ⟨p, hpm, hxp⟩
    refine ⟨p, ⟨List.mem_toFinset.mpr hpm, hxp⟩, fun q ⟨hqm, hxq⟩ ↦ ?_⟩
    rw [List.mem_toFinset] at hqm
    rcases hxp with rfl | rfl <;> rcases hxq with h1 | h2
    · have h1' := (pairListPartner_of_mem hvalid.2.1 hpm).1
      have h2' := (pairListPartner_of_mem hvalid.2.1 hqm).1
      rw [← h1] at h2'
      exact Prod.ext h1.symm (h2'.symm.trans h1')
    · have h1' := (pairListPartner_of_mem hvalid.2.1 hpm).1
      have h2' := (pairListPartner_of_mem hvalid.2.1 hqm).2
      rw [← h2] at h2'
      have := (hvalid.1 p hpm).1; have := (hvalid.1 q hqm).1; omega
    · have h1' := (pairListPartner_of_mem hvalid.2.1 hpm).2
      have h2' := (pairListPartner_of_mem hvalid.2.1 hqm).1
      rw [← h1] at h2'
      have := (hvalid.1 p hpm).1; have := (hvalid.1 q hqm).1; omega
    · have h1' := (pairListPartner_of_mem hvalid.2.1 hpm).2
      have h2' := (pairListPartner_of_mem hvalid.2.1 hqm).2
      rw [← h2] at h2'
      exact Prod.ext (h2'.symm.trans h1') h2.symm

/-- Any well-bracketed dot-free word has even length `w.length = 2 * (w.length / 2)`. -/
theorem dotBracket_length_eq {α : Type*} [DecidableEq α] {w : List (BracketToken α)}
    (hdot : collapseDots w = w) (hwb : IsWellBracketed w) : w.length = 2 * (w.length / 2) := by
  have hsome := (isWellBracketed_iff_pairList w).mp hwb
  have hlen := (dotBracketPairList_spec hdot (Option.some_get hsome).symm).2.1
  omega

/-- Canonical perfect matching on `Fin w.length` associated to a dot-free well-bracketed word. -/
def dotBracketToMatching {α : Type*} [DecidableEq α] (w : List (BracketToken α))
    (hdot : collapseDots w = w) (hwb : IsWellBracketed w) :
    TauCeti.PerfectMatching (Fin w.length) :=
  let hsome := (isWellBracketed_iff_pairList w).mp hwb
  pairListToMatching w.length ((dotBracketPairList w).get hsome)
    (dotBracketPairList_spec hdot (Option.some_get hsome).symm).1

/-- Evaluation of `dotBracketToMatching` on vertex coordinates. -/
@[simp]
theorem dotBracketToMatching_val_apply {α : Type*} [DecidableEq α] (w : List (BracketToken α))
    (hdot : collapseDots w = w) (hwb : IsWellBracketed w) (x : Fin w.length) :
    ((dotBracketToMatching w hdot hwb).val x).1 =
      pairListPartner ((dotBracketPairList w).get ((isWellBracketed_iff_pairList w).mp hwb))
        x.1 := by
  simp [dotBracketToMatching]

/-- Partner characterization of `dotBracketToMatching`. -/
theorem dotBracketToMatching_val_eq_iff {α : Type*} [DecidableEq α] (w : List (BracketToken α))
    (hdot : collapseDots w = w) (hwb : IsWellBracketed w) {ps : Finset (ℕ × ℕ)}
    (hps : dotBracketPairs w = some ps) (x y : Fin w.length) :
    (dotBracketToMatching w hdot hwb).val x = y ↔ (x.1, y.1) ∈ ps ∨ (y.1, x.1) ∈ ps := by
  simp only [dotBracketPairs_def, Option.map_eq_some_iff] at hps
  rcases hps with ⟨pairs, hp, rfl⟩
  have hget : (dotBracketPairList w).get ((isWellBracketed_iff_pairList w).mp hwb) = pairs := by
    simp [hp]
  dsimp [dotBracketToMatching]
  rw [pairListToMatching_val_eq_iff]
  simp only [hget, List.mem_toFinset]

/-- Canonical perfect matching on `Fin (2 * (w.length / 2))` associated to a dot-free
well-bracketed word. -/
def dotBracketToEvenMatching {α : Type*} [DecidableEq α] (w : List (BracketToken α))
    (hdot : collapseDots w = w) (hwb : IsWellBracketed w) :
    TauCeti.PerfectMatching (Fin (2 * (w.length / 2))) :=
  TauCeti.PerfectMatching.congr (finCongr (dotBracket_length_eq hdot hwb))
    (dotBracketToMatching w hdot hwb)

/-- Evaluation of `dotBracketToEvenMatching` on vertex coordinates. -/
@[simp]
theorem dotBracketToEvenMatching_val_apply {α : Type*} [DecidableEq α] (w : List (BracketToken α))
    (hdot : collapseDots w = w) (hwb : IsWellBracketed w)
    (x : Fin (2 * (w.length / 2))) :
    ((dotBracketToEvenMatching w hdot hwb).val x).1 =
      pairListPartner ((dotBracketPairList w).get ((isWellBracketed_iff_pairList w).mp hwb))
        x.1 := by
  rw [dotBracketToEvenMatching, TauCeti.PerfectMatching.congr_val_apply]
  change ((dotBracketToMatching w hdot hwb).val ⟨x.1, _⟩).1 = _
  simp [dotBracketToMatching_val_apply]

/-- Partner characterization of `dotBracketToEvenMatching`. -/
theorem dotBracketToEvenMatching_val_eq_iff {α : Type*} [DecidableEq α]
    (w : List (BracketToken α)) (hdot : collapseDots w = w) (hwb : IsWellBracketed w)
    {ps : Finset (ℕ × ℕ)} (hps : dotBracketPairs w = some ps)
    (x y : Fin (2 * (w.length / 2))) :
    (dotBracketToEvenMatching w hdot hwb).val x = y ↔ (x.1, y.1) ∈ ps ∨ (y.1, x.1) ∈ ps := by
  have hlen := dotBracket_length_eq hdot hwb
  rw [dotBracketToEvenMatching, TauCeti.PerfectMatching.congr_val_apply]
  have hx : (finCongr hlen).symm x = ⟨x.1, by have := x.2; omega⟩ := by
    ext; simp [finCongr]
  have heq : (finCongr hlen ((dotBracketToMatching w hdot hwb).val
      ((finCongr hlen).symm x)) = y) ↔
      (dotBracketToMatching w hdot hwb).val ⟨x.1, by have := x.2; omega⟩ =
        ⟨y.1, by have := y.2; omega⟩ := by
    rw [hx]
    constructor <;> intro h <;> apply Fin.ext <;> simpa [finCongr] using congrArg Fin.val h
  rw [heq, dotBracketToMatching_val_eq_iff w hdot hwb hps]

private theorem dotBracketAux_noncrossing_of_subsingleton {α : Type*} [DecidableEq α]
    [Subsingleton α] :
    ∀ (rest : List (BracketToken α)) (idx : ℕ) (stack : List (α × ℕ)) (acc pairs : List (ℕ × ℕ)),
      (∀ p ∈ acc, p.1 < p.2 ∧ p.2 < idx) →
      (∀ s ∈ stack, s.2 < idx) →
      stack.Pairwise (fun x y ↦ y.2 < x.2) →
      (∀ p ∈ acc, ∀ q ∈ acc, p.1 < q.1 → q.2 < p.2 ∨ p.2 < q.1) →
      (∀ p ∈ acc, ∀ s ∈ stack, s.2 < p.1 ∨ p.2 < s.2) →
      dotBracketAux rest idx stack acc = some pairs →
      ∀ p ∈ pairs, ∀ q ∈ pairs, p.1 < q.1 → q.2 < p.2 ∨ p.2 < q.1
  | [], idx, stack, acc, pairs, _, _, _, hnc, _, hres => by
    simp only [dotBracketAux] at hres
    split_ifs at hres with hstack
    · simp only [Option.some.injEq] at hres
      subst hres
      intro p hp q hq
      exact hnc p (List.mem_reverse.mp hp) q (List.mem_reverse.mp hq)
  | t :: rest, idx, stack, acc, pairs, hacc_b, hstk_b, hstk_dec, hnc, hsep, hres => by
    cases t with
    | dot =>
      simp only [dotBracketAux] at hres
      exact dotBracketAux_noncrossing_of_subsingleton rest (idx + 1) stack acc pairs
        (fun p hp ↦ ⟨(hacc_b p hp).1, by have := (hacc_b p hp).2; omega⟩)
        (fun s hs ↦ by have := hstk_b s hs; omega) hstk_dec hnc hsep hres
    | openB k =>
      simp only [dotBracketAux] at hres
      refine dotBracketAux_noncrossing_of_subsingleton rest (idx + 1) ((k, idx) :: stack) acc
        pairs (fun p hp ↦ ⟨(hacc_b p hp).1, by have := (hacc_b p hp).2; omega⟩)
        (fun s hs ↦ ?_) ?_ hnc ?_ hres
      · simp only [List.mem_cons] at hs
        rcases hs with rfl | hs'
        · dsimp; omega
        · have := hstk_b s hs'; omega
      · exact List.pairwise_cons.mpr ⟨fun s hs ↦ hstk_b s hs, hstk_dec⟩
      · intro p hp s hs
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hs'
        · exact Or.inr (hacc_b p hp).2
        · exact hsep p hp s hs'
    | closeB k =>
      simp only [dotBracketAux] at hres
      cases stack with
      | nil => simp [popKind] at hres
      | cons hd stack' =>
        rcases hd with ⟨k', i⟩
        have hk : k' = k := Subsingleton.elim k' k
        subst hk
        simp only [popKind, ↓reduceIte] at hres
        have hi_lt : i < idx := hstk_b (k', i) (by simp)
        have hhd_tail := List.pairwise_cons.mp hstk_dec
        refine dotBracketAux_noncrossing_of_subsingleton rest (idx + 1) stack' ((i, idx) :: acc)
          pairs ?_ ?_ hhd_tail.2 ?_ ?_ hres
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact ⟨hi_lt, by omega⟩
          · exact ⟨(hacc_b p hp').1, by have := (hacc_b p hp').2; omega⟩
        · intro s hs
          have := hstk_b s (by simp [hs]); omega
        · intro p hp q hq hpq
          simp only [List.mem_cons] at hp hq
          rcases hp with rfl | hp' <;> rcases hq with rfl | hq'
          · exact absurd hpq (lt_irrefl _)
          · dsimp at hpq ⊢
            have hqb := hacc_b q hq'
            rcases hsep q hq' (k', i) (by simp) with hsi | hbi
            · exact Or.inl hqb.2
            · omega
          · dsimp at hpq ⊢
            have hpb := hacc_b p hp'
            rcases hsep p hp' (k', i) (by simp) with hsi | hbi
            · omega
            · exact Or.inr hbi
          · exact hnc p hp' q hq' hpq
        · intro p hp s hs
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact Or.inl (hhd_tail.1 s hs)
          · exact hsep p hp' s (by simp [hs])

/-- Any single-bracket (`Subsingleton α`) well-bracketed word without dots yields a non-crossing
perfect matching. -/
theorem isNoncrossingMatching_dotBracketToEvenMatching {α : Type*} [DecidableEq α] [Subsingleton α]
    (w : List (BracketToken α)) (hdot : collapseDots w = w) (hwb : IsWellBracketed w) :
    (dotBracketToEvenMatching w hdot hwb).val.IsNoncrossingMatching := by
  have hsome := (isWellBracketed_iff_pairList w).mp hwb
  let pairs := (dotBracketPairList w).get hsome
  have hp : dotBracketPairList w = some pairs := (Option.some_get hsome).symm
  have hnc_pairs := dotBracketAux_noncrossing_of_subsingleton w 0 [] [] pairs
    (by simp) (by simp) List.Pairwise.nil (by simp) (by simp) hp
  have hspec := dotBracketPairList_spec hdot hp
  have hlen := dotBracket_length_eq hdot hwb
  have hmem_of_lt : ∀ x : Fin (2 * (w.length / 2)),
      x < (dotBracketToEvenMatching w hdot hwb).val x →
      (x.1, ((dotBracketToEvenMatching w hdot hwb).val x).1) ∈ pairs := by
    intro x hxlt
    rw [Fin.lt_def, dotBracketToEvenMatching_val_apply] at hxlt
    rw [dotBracketToEvenMatching_val_apply]
    rcases hspec.1.2.2 ⟨x.1, by have := x.2; omega⟩ with ⟨p, hpm, hxp⟩
    dsimp at hxp
    rcases pairListPartner_of_mem hspec.1.2.1 hpm with ⟨h1, h2⟩
    rcases hspec.1.1 p hpm with ⟨hp1, _⟩
    rcases hxp with hxa | hxb
    · have hp' : (x.1, pairListPartner pairs x.1) = p :=
        Prod.ext hxa (by rw [← hxa] at h1; exact h1)
      rw [hp']; exact hpm
    · have hlt' : x.1 < pairListPartner pairs x.1 := hxlt
      rw [← hxb] at h2; rw [h2] at hlt'; omega
  rw [Equiv.Perm.isNoncrossingMatching_iff]
  intro a b hab hbμa
  let μ := dotBracketToEvenMatching w hdot hwb
  have ha_lt : a < μ.val a := lt_trans hab hbμa
  by_cases hb_lt : b < μ.val b
  · rcases hnc_pairs _ (hmem_of_lt a ha_lt) _ (hmem_of_lt b hb_lt) (Fin.lt_def.mp hab) with
      h1 | h2
    · exact not_lt.mpr (Fin.lt_def.mpr h1).le
    · exact absurd (Fin.lt_def.mpr h2) (not_lt.mpr hbμa.le)
  · exact not_lt.mpr (le_trans (not_lt.mp hb_lt) hbμa.le)

/-- Parse a single character of extended dot-bracket notation (`()`, `[]`, `{}`, `<>`, `.`). -/
@[expose] def parseBracketChar : Char → Option (BracketToken (Fin 4))
  | '.' => some .dot
  | '(' => some (.openB 0)
  | ')' => some (.closeB 0)
  | '[' => some (.openB 1)
  | ']' => some (.closeB 1)
  | '{' => some (.openB 2)
  | '}' => some (.closeB 2)
  | '<' => some (.openB 3)
  | '>' => some (.closeB 3)
  | _ => none

/-- Parse an extended dot-bracket string into a list of bracket tokens over `Fin 4`. -/
@[expose] def parseDotBracket (s : String) : Option (List (BracketToken (Fin 4))) :=
  s.toList.mapM parseBracketChar

/-- Defining equation for `parseDotBracket`. -/
theorem parseDotBracket_def (s : String) :
    parseDotBracket s = s.toList.mapM parseBracketChar := by rfl

end ExtendedDotBracket

section PatternDecisionHelpers

/-- Decidable local check for an occurrence of pattern `π` (with inverse values `invVals`)
starting at left coordinate `i` under partner table `f`. -/
@[expose] def hasPatternCheckAt (f : ℕ → ℕ) (n p : ℕ) (invVals : Fin p → ℕ) (hp : 0 < p)
    (i : ℕ) : Bool :=
  let off0 := invVals ⟨0, hp⟩
  let j := f i - off0
  decide (off0 ≤ f i ∧ i + p ≤ j ∧ j + p ≤ 2 * n) &&
    (List.finRange p).all fun s ↦ f (i + s.1) == j + invVals s

/-- Certify a positive `occurrenceCount μ π` from a coordinate-table presentation `f` of `μ` and
explicit occurrence offsets `(i, j)`. -/
theorem pos_occurrenceCount_of_fn {n p : ℕ} (hp : 0 < p)
    {μ : TauCeti.PerfectMatching (Fin (2 * n))} {π : Equiv.Perm (Fin p)}
    {f : ℕ → ℕ} (hf : ∀ x : Fin (2 * n), (μ.val x).1 = f x.1)
    {invVals : Fin p → ℕ} (hinv : ∀ s : Fin p, (π⁻¹ s).1 = invVals s)
    (i j : ℕ) (hij : i + p ≤ j) (hjn : j + p ≤ 2 * n)
    (hmatch : ∀ s : Fin p, f (i + s.1) = j + invVals s) :
    0 < occurrenceCount μ π := by
  rw [occurrenceCount_def, Finset.card_pos]
  refine ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), (mem_occurrenceFinset μ π _).mpr ?_⟩
  rw [hasOccurrence_def]
  refine ⟨hij, hjn, fun s ↦ ?_⟩
  have hs : s.1 < p := s.2
  rw [hf ⟨i + s.1, by omega⟩, hmatch s, hinv s]

/-- Certify `occurrenceCount μ π = 0` from a coordinate-table presentation `f` of `μ` when
`hasPatternCheckAt` returns `false` at every index `i : Fin (2 * n)`. -/
theorem occurrenceCount_eq_zero_of_fn {n p : ℕ} (hp : 0 < p)
    {μ : TauCeti.PerfectMatching (Fin (2 * n))} {π : Equiv.Perm (Fin p)}
    {f : ℕ → ℕ} (hf : ∀ x : Fin (2 * n), (μ.val x).1 = f x.1)
    {invVals : Fin p → ℕ} (hinv : ∀ s : Fin p, (π⁻¹ s).1 = invVals s)
    (hnone : ∀ i : Fin (2 * n), hasPatternCheckAt f n p invVals hp i.1 = false) :
    occurrenceCount μ π = 0 := by
  rw [occurrenceCount_eq_zero_iff hp μ π]
  intro i j hocc
  have hij := hocc.left_add_le
  have hjn := hocc.right_add_le
  have hi : i < 2 * n := by omega
  have hspec := ((hasOccurrence_def μ π i j).mp hocc).2.2
  have h0 : invVals ⟨0, hp⟩ ≤ f i ∧ j = f i - invVals ⟨0, hp⟩ := by
    have := hspec ⟨0, hp⟩
    rw [hf ⟨i + 0, by omega⟩, hinv ⟨0, hp⟩] at this
    dsimp at this; omega
  have hchk : hasPatternCheckAt f n p invVals hp i = true := by
    simp only [hasPatternCheckAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_finRange, beq_iff_eq, true_implies]
    refine ⟨⟨h0.1, by omega, by omega⟩, fun s ↦ ?_⟩
    have hs := hspec s; have hs_lt : s.1 < p := s.2
    rw [hf ⟨i + s.1, by omega⟩, hinv s] at hs
    dsimp at hs; omega
  exact Bool.false_ne_true ((hnone ⟨i, hi⟩).symm.trans hchk)

private def inv12 : Fin 2 → ℕ | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1
private def inv21 : Fin 2 → ℕ | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0
private def inv123 : Fin 3 → ℕ | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2
private def inv132 : Fin 3 → ℕ | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1
private def inv213 : Fin 3 → ℕ | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 2
private def inv231 : Fin 3 → ℕ | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1
private def inv312 : Fin 3 → ℕ | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0
private def inv321 : Fin 3 → ℕ | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0

private theorem inv12_eq (s : Fin 2) : (pattern12⁻¹ s).1 = inv12 s := by
  fin_cases s <;> simp [inv12]
private theorem inv21_eq (s : Fin 2) : (pattern21⁻¹ s).1 = inv21 s := by
  fin_cases s <;> simp [inv21]
private theorem inv123_eq (s : Fin 3) : (pattern123⁻¹ s).1 = inv123 s := by
  fin_cases s <;> simp [inv123]
private theorem inv132_eq (s : Fin 3) : (pattern132⁻¹ s).1 = inv132 s := by
  fin_cases s <;> simp [inv132]
private theorem inv213_eq (s : Fin 3) : (pattern213⁻¹ s).1 = inv213 s := by
  fin_cases s <;> simp [inv213]
private theorem inv231_eq (s : Fin 3) : (pattern231⁻¹ s).1 = inv231 s := by
  fin_cases s <;> simp [inv231]
private theorem inv312_eq (s : Fin 3) : (pattern312⁻¹ s).1 = inv312 s := by
  fin_cases s <;> simp [inv312]
private theorem inv321_eq (s : Fin 3) : (pattern321⁻¹ s).1 = inv321 s := by
  fin_cases s <;> simp [inv321]

end PatternDecisionHelpers

section PaperExamples

/-- Convert a parsed extended dot-bracket string whose dot-collapsed length is `2 * m` into a
perfect matching of size `m`. -/
def parsedCollapsedMatching (s : String) (m : ℕ)
    (hwb : IsWellBracketed (collapseDots ((parseDotBracket s).getD [])))
    (hlen : (collapseDots ((parseDotBracket s).getD [])).length = 2 * m) :
    TauCeti.PerfectMatching (Fin (2 * m)) :=
  TauCeti.PerfectMatching.congr
    (finCongr hlen)
    (dotBracketToMatching (collapseDots ((parseDotBracket s).getD []))
      (collapseDots_idem _) hwb)

/-- Coordinate evaluation of `parsedCollapsedMatching` in terms of `pairListPartner`. -/
theorem parsedCollapsedMatching_val_apply (s : String) (m : ℕ)
    (hwb : IsWellBracketed (collapseDots ((parseDotBracket s).getD [])))
    (hlen : (collapseDots ((parseDotBracket s).getD [])).length = 2 * m)
    {pairs : List (ℕ × ℕ)}
    (hpairs : dotBracketPairList (collapseDots ((parseDotBracket s).getD [])) = some pairs)
    (x : Fin (2 * m)) :
    ((parsedCollapsedMatching s m hwb hlen).val x).1 = pairListPartner pairs x.1 := by
  rw [parsedCollapsedMatching, TauCeti.PerfectMatching.congr_val_apply]
  change ((dotBracketToMatching _ _ hwb).val ⟨x.1, _⟩).1 = _
  rw [dotBracketToMatching_val_apply]
  have hget : (dotBracketPairList (collapseDots ((parseDotBracket s).getD []))).get
      ((isWellBracketed_iff_pairList _).mp hwb) = pairs := by
    simp [hpairs]
  rw [hget]

/-- The extended dot-bracket word `"()([())]"` illustrating stack conversion. -/
def figConversionStr : String := "()([())]"

/-- Exact pair trace `[(0, 1), (4, 5), (2, 6), (3, 7)]` produced from `figConversionStr`. -/
theorem figConversion_pairList :
    ∃ w, parseDotBracket figConversionStr = some w ∧
      dotBracketPairList w = some [(0, 1), (4, 5), (2, 6), (3, 7)] :=
  ⟨(parseDotBracket figConversionStr).get (by decide), Option.some_get (by decide) |>.symm,
    by decide⟩

/-- The size-4 perfect matching obtained by parsing `figConversionStr`. -/
def figConversionMatching : TauCeti.PerfectMatching (Fin (2 * 4)) :=
  parsedCollapsedMatching figConversionStr 4 (by decide) (by decide)

/-- The matching `figConversionMatching` has an occurrence of `pattern12` at `(2, 6)`. -/
theorem figConversion_hasOccurrence_pattern12 :
    HasOccurrence figConversionMatching pattern12 2 6 := by
  have hval : ∀ x : Fin 8, (figConversionMatching.val x).1 =
      pairListPartner [(0, 1), (4, 5), (2, 6), (3, 7)] x.1 :=
    parsedCollapsedMatching_val_apply figConversionStr 4 (by decide) (by decide) (by decide)
  rw [hasOccurrence_def]
  refine ⟨by omega, by omega, fun s ↦ ?_⟩
  rw [hval ⟨2 + s.1, by omega⟩, inv12_eq]
  fin_cases s <;> decide

/-- The matching `figConversionMatching` contains `pattern12`. -/
theorem figConversion_occurrenceCount_pattern12_pos :
    0 < occurrenceCount figConversionMatching pattern12 := by
  rw [occurrenceCount_def, Finset.card_pos]
  exact ⟨(⟨2, by omega⟩, ⟨6, by omega⟩),
    (mem_occurrenceFinset _ _ _).mpr figConversion_hasOccurrence_pattern12⟩

/-- The 39-character extended dot-bracket word `...(((....[[[.)))...((((.]]]....))))...`. -/
def figEnterLabelStr : String := "...(((....[[[.)))...((((.]]]....))))..."

/-- Exact 10 base pairs (0-indexed) produced by parsing `figEnterLabelStr`. -/
theorem figEnterLabel_pairs :
    ∃ w, parseDotBracket figEnterLabelStr = some w ∧
      dotBracketPairs w = some
        {(3, 16), (4, 15), (5, 14), (10, 27), (11, 26),
         (12, 25), (20, 35), (21, 34), (22, 33), (23, 32)} :=
  ⟨(parseDotBracket figEnterLabelStr).get (by decide), Option.some_get (by decide) |>.symm,
    by decide⟩

/-- The dot-collapsed size-10 perfect matching (`Fin 20`) parsed from `figEnterLabelStr`. -/
def figEnterLabelMatching : TauCeti.PerfectMatching (Fin (2 * 10)) :=
  parsedCollapsedMatching figEnterLabelStr 10 (by decide) (by decide)

private def figPat12LeftPairs : List (ℕ × ℕ) := [(0, 4), (1, 7), (2, 6), (3, 5)]
private def figPat12RightPairs : List (ℕ × ℕ) := [(0, 5), (1, 4), (2, 7), (3, 6)]

/-- The 8-vertex perfect matching with pairs `[(0, 4), (1, 7), (2, 6), (3, 5)]`. -/
def figPat12NestedLeft : TauCeti.PerfectMatching (Fin (2 * 4)) :=
  pairListToMatching 8 figPat12LeftPairs (by decide)

/-- The 8-vertex perfect matching with pairs `[(0, 5), (1, 4), (2, 7), (3, 6)]`. -/
def figPat12NestedRight : TauCeti.PerfectMatching (Fin (2 * 4)) :=
  pairListToMatching 8 figPat12RightPairs (by decide)

private theorem isPattern21Start_iff_fn {n : ℕ} {μ : TauCeti.PerfectMatching (Fin (2 * n))}
    {f : ℕ → ℕ} (hf : ∀ x : Fin (2 * n), (μ.val x).1 = f x.1) (i : Fin (2 * n)) :
    isPattern21Start μ i ↔
      i.1 + 1 < 2 * n ∧ i.1 + 1 < f (i.1 + 1) ∧ f i.1 = f (i.1 + 1) + 1 := by
  rw [isPattern21Start_def]
  constructor
  · rintro ⟨hi, h1, h2⟩
    rw [hf ⟨i.1 + 1, hi⟩] at h1 h2
    rw [hf i] at h2
    exact ⟨hi, h1, h2⟩
  · rintro ⟨hi, h1, h2⟩
    refine ⟨hi, ?_, ?_⟩
    · rw [hf ⟨i.1 + 1, hi⟩]; exact h1
    · rw [hf i, hf ⟨i.1 + 1, hi⟩]; exact h2

/-- Both `figPat12NestedLeft` and `figPat12NestedRight` have `2` occurrences of `pattern21` and
`0` occurrences of `pattern12`. -/
theorem figPat12Nested_counts :
    occurrenceCount figPat12NestedLeft pattern21 = 2 ∧
    0 < occurrenceCount figPat12NestedLeft pattern21 ∧
    occurrenceCount figPat12NestedLeft pattern12 = 0 ∧
    occurrenceCount figPat12NestedRight pattern21 = 2 ∧
    0 < occurrenceCount figPat12NestedRight pattern21 ∧
    occurrenceCount figPat12NestedRight pattern12 = 0 := by
  have hL_val : ∀ x : Fin (2 * 4),
      (figPat12NestedLeft.val x).1 = pairListPartner figPat12LeftPairs x.1 :=
    fun x ↦ pairListToMatching_val_apply 8 figPat12LeftPairs (by decide) x
  have hR_val : ∀ x : Fin (2 * 4),
      (figPat12NestedRight.val x).1 = pairListPartner figPat12RightPairs x.1 :=
    fun x ↦ pairListToMatching_val_apply 8 figPat12RightPairs (by decide) x
  have hL21 : occurrenceCount figPat12NestedLeft pattern21 = 2 := by
    rw [occurrenceCount_pattern21_eq_card_start]
    have hfilt : Finset.univ.filter (isPattern21Start figPat12NestedLeft) = {1, 2} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, isPattern21Start_iff_fn hL_val]
      fin_cases i <;> decide
    rw [hfilt]
    decide
  have hR21 : occurrenceCount figPat12NestedRight pattern21 = 2 := by
    rw [occurrenceCount_pattern21_eq_card_start]
    have hfilt : Finset.univ.filter (isPattern21Start figPat12NestedRight) = {0, 2} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, isPattern21Start_iff_fn hR_val]
      fin_cases i <;> decide
    rw [hfilt]
    decide
  have hL12 : occurrenceCount figPat12NestedLeft pattern12 = 0 :=
    occurrenceCount_eq_zero_of_fn (by omega) hL_val inv12_eq (by decide)
  have hR12 : occurrenceCount figPat12NestedRight pattern12 = 0 :=
    occurrenceCount_eq_zero_of_fn (by omega) hR_val inv12_eq (by decide)
  exact ⟨hL21, by omega, hL12, hR21, by omega, hR12⟩

/-- Extended dot-bracket string for PDB structure `4M4O`. -/
@[expose] def pdb4M4OStr : String :=
  "((((((.(((((.((.......((((.(.(.[..)]..).)))))).))))).))))))"

/-- Dot-collapsed size-20 perfect matching (`Fin 40`) for PDB `4M4O`. -/
def pdb4M4OMatching : TauCeti.PerfectMatching (Fin (2 * 20)) :=
  parsedCollapsedMatching pdb4M4OStr 20 (by decide) (by decide)

/-- Ordered 0-indexed base-pair list for PDB `4M4O` after dot collapse. -/
@[expose] def pdb4M4OPairs : List (ℕ × ℕ) :=
  (dotBracketPairList (collapseDots ((parseDotBracket pdb4M4OStr).getD []))).get (by decide)

/-- Coordinate partner table evaluation for `pdb4M4OMatching`. -/
theorem pdb4M4OMatching_val (x : Fin 40) :
    (pdb4M4OMatching.val x).1 = pairListPartner pdb4M4OPairs x.1 :=
  parsedCollapsedMatching_val_apply pdb4M4OStr 20 (by decide) (by decide)
    (Option.some_get (by decide : (dotBracketPairList _).isSome = true)).symm x

/-- Pattern occurrence profile for PDB `4M4O`: positive for `12`, `231`, `21`, `321` and zero for
`132`, `213`, `312`, `123`. -/
theorem pdb4M4O_pattern_profile :
    0 < occurrenceCount pdb4M4OMatching pattern12 ∧
    0 < occurrenceCount pdb4M4OMatching pattern231 ∧
    0 < occurrenceCount pdb4M4OMatching pattern21 ∧
    0 < occurrenceCount pdb4M4OMatching pattern321 ∧
    occurrenceCount pdb4M4OMatching pattern132 = 0 ∧
    occurrenceCount pdb4M4OMatching pattern213 = 0 ∧
    occurrenceCount pdb4M4OMatching pattern312 = 0 ∧
    occurrenceCount pdb4M4OMatching pattern123 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact pos_occurrenceCount_of_fn (by omega) pdb4M4OMatching_val inv12_eq 18 20
      (by omega) (by omega) (by decide)
  · exact pos_occurrenceCount_of_fn (by omega) pdb4M4OMatching_val inv231_eq 17 20
      (by omega) (by omega) (by decide)
  · exact pos_occurrenceCount_of_fn (by omega) pdb4M4OMatching_val inv21_eq 0 38
      (by omega) (by omega) (by decide)
  · exact pos_occurrenceCount_of_fn (by omega) pdb4M4OMatching_val inv321_eq 0 37
      (by omega) (by omega) (by decide)
  · exact occurrenceCount_eq_zero_of_fn (by omega) pdb4M4OMatching_val inv132_eq (by decide)
  · exact occurrenceCount_eq_zero_of_fn (by omega) pdb4M4OMatching_val inv213_eq (by decide)
  · exact occurrenceCount_eq_zero_of_fn (by omega) pdb4M4OMatching_val inv312_eq (by decide)
  · exact occurrenceCount_eq_zero_of_fn (by omega) pdb4M4OMatching_val inv123_eq (by decide)

/-- Extended dot-bracket string for PDB `5U3G` under `x3DNA-DSSR`. -/
@[expose] def pdb5U3GDSSRStr : String :=
  "((((((..((...(((((....))))).))....))))))(((((((....))))))).(.[...(((.......))).)..].."

/-- Extended dot-bracket string for PDB `5U3G` under `FR3D-python`. -/
@[expose] def pdb5U3GFR3DStr : String :=
  ".(((((..((...(((((....))))).))....))))).(((((((....))))))).(.[...(((.......))).)..].."

/-- Dot-collapsed size-25 perfect matching (`Fin 50`) for PDB `5U3G` (`x3DNA-DSSR`). -/
def pdb5U3GDSSRMatching : TauCeti.PerfectMatching (Fin (2 * 25)) :=
  parsedCollapsedMatching pdb5U3GDSSRStr 25 (by decide) (by decide)

/-- Dot-collapsed size-24 perfect matching (`Fin 48`) for PDB `5U3G` (`FR3D-python`). -/
def pdb5U3GFR3DMatching : TauCeti.PerfectMatching (Fin (2 * 24)) :=
  parsedCollapsedMatching pdb5U3GFR3DStr 24 (by decide) (by decide)

/-- Ordered 0-indexed base-pair list for PDB `5U3G` (`x3DNA-DSSR`) after dot collapse. -/
@[expose] def pdb5U3GDSSRPairs : List (ℕ × ℕ) :=
  (dotBracketPairList (collapseDots ((parseDotBracket pdb5U3GDSSRStr).getD []))).get (by decide)

/-- Ordered 0-indexed base-pair list for PDB `5U3G` (`FR3D-python`) after dot collapse. -/
@[expose] def pdb5U3GFR3DPairs : List (ℕ × ℕ) :=
  (dotBracketPairList (collapseDots ((parseDotBracket pdb5U3GFR3DStr).getD []))).get (by decide)

/-- Coordinate partner table evaluation for `pdb5U3GDSSRMatching`. -/
theorem pdb5U3GDSSRMatching_val (x : Fin 50) :
    (pdb5U3GDSSRMatching.val x).1 = pairListPartner pdb5U3GDSSRPairs x.1 :=
  parsedCollapsedMatching_val_apply pdb5U3GDSSRStr 25 (by decide) (by decide)
    (Option.some_get (by decide : (dotBracketPairList _).isSome = true)).symm x

/-- Coordinate partner table evaluation for `pdb5U3GFR3DMatching`. -/
theorem pdb5U3GFR3DMatching_val (x : Fin 48) :
    (pdb5U3GFR3DMatching.val x).1 = pairListPartner pdb5U3GFR3DPairs x.1 :=
  parsedCollapsedMatching_val_apply pdb5U3GFR3DStr 24 (by decide) (by decide)
    (Option.some_get (by decide : (dotBracketPairList _).isSome = true)).symm x

/-- Both `x3DNA-DSSR` and `FR3D-python` representations of PDB `5U3G` contain patterns `12`,
`312`, `21`, and `321`. -/
theorem pdb5U3G_pattern_profile :
    0 < occurrenceCount pdb5U3GDSSRMatching pattern12 ∧
    0 < occurrenceCount pdb5U3GDSSRMatching pattern312 ∧
    0 < occurrenceCount pdb5U3GDSSRMatching pattern21 ∧
    0 < occurrenceCount pdb5U3GDSSRMatching pattern321 ∧
    0 < occurrenceCount pdb5U3GFR3DMatching pattern12 ∧
    0 < occurrenceCount pdb5U3GFR3DMatching pattern312 ∧
    0 < occurrenceCount pdb5U3GFR3DMatching pattern21 ∧
    0 < occurrenceCount pdb5U3GFR3DMatching pattern321 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact pos_occurrenceCount_of_fn (by omega) pdb5U3GDSSRMatching_val inv12_eq 40 48
      (by omega) (by omega) (by decide)
  · exact pos_occurrenceCount_of_fn (by omega) pdb5U3GDSSRMatching_val inv312_eq 40 47
      (by omega) (by omega) (by decide)
  · exact pos_occurrenceCount_of_fn (by omega) pdb5U3GDSSRMatching_val inv21_eq 0 24
      (by omega) (by omega) (by decide)
  · exact pos_occurrenceCount_of_fn (by omega) pdb5U3GDSSRMatching_val inv321_eq 0 23
      (by omega) (by omega) (by decide)
  · exact pos_occurrenceCount_of_fn (by omega) pdb5U3GFR3DMatching_val inv12_eq 38 46
      (by omega) (by omega) (by decide)
  · exact pos_occurrenceCount_of_fn (by omega) pdb5U3GFR3DMatching_val inv312_eq 38 45
      (by omega) (by omega) (by decide)
  · exact pos_occurrenceCount_of_fn (by omega) pdb5U3GFR3DMatching_val inv21_eq 0 22
      (by omega) (by omega) (by decide)
  · exact pos_occurrenceCount_of_fn (by omega) pdb5U3GFR3DMatching_val inv321_eq 0 21
      (by omega) (by omega) (by decide)

/-- Extended dot-bracket string for PDB `7K16` under `x3DNA-DSSR`. -/
@[expose] def pdb7K16DSSRStr : String :=
  "{{...((((((((....))))))((((...[[[...))))}}.))...]]]"

/-- Extended dot-bracket string for PDB `7K16` under `FR3D-python`. -/
@[expose] def pdb7K16FR3DStr : String :=
  ".(...[[((((((....))))))((((...{{{...)))))..]]...}}}"

/-- Dot-collapsed size-17 perfect matching (`Fin 34`) for PDB `7K16` (`x3DNA-DSSR`). -/
def pdb7K16DSSRMatching : TauCeti.PerfectMatching (Fin (2 * 17)) :=
  parsedCollapsedMatching pdb7K16DSSRStr 17 (by decide) (by decide)

/-- Dot-collapsed size-16 perfect matching (`Fin 32`) for PDB `7K16` (`FR3D-python`). -/
def pdb7K16FR3DMatching : TauCeti.PerfectMatching (Fin (2 * 16)) :=
  parsedCollapsedMatching pdb7K16FR3DStr 16 (by decide) (by decide)

/-- Ordered 0-indexed base-pair list for PDB `7K16` (`x3DNA-DSSR`) after dot collapse. -/
@[expose] def pdb7K16DSSRPairs : List (ℕ × ℕ) :=
  (dotBracketPairList (collapseDots ((parseDotBracket pdb7K16DSSRStr).getD []))).get (by decide)

/-- Ordered 0-indexed base-pair list for PDB `7K16` (`FR3D-python`) after dot collapse. -/
@[expose] def pdb7K16FR3DPairs : List (ℕ × ℕ) :=
  (dotBracketPairList (collapseDots ((parseDotBracket pdb7K16FR3DStr).getD []))).get (by decide)

/-- Coordinate partner table evaluation for `pdb7K16DSSRMatching`. -/
theorem pdb7K16DSSRMatching_val (x : Fin 34) :
    (pdb7K16DSSRMatching.val x).1 = pairListPartner pdb7K16DSSRPairs x.1 :=
  parsedCollapsedMatching_val_apply pdb7K16DSSRStr 17 (by decide) (by decide)
    (Option.some_get (by decide : (dotBracketPairList _).isSome = true)).symm x

/-- Coordinate partner table evaluation for `pdb7K16FR3DMatching`. -/
theorem pdb7K16FR3DMatching_val (x : Fin 32) :
    (pdb7K16FR3DMatching.val x).1 = pairListPartner pdb7K16FR3DPairs x.1 :=
  parsedCollapsedMatching_val_apply pdb7K16FR3DStr 16 (by decide) (by decide)
    (Option.some_get (by decide : (dotBracketPairList _).isSome = true)).symm x

/-- In PDB `7K16`, `x3DNA-DSSR` avoids `pattern132` whereas `FR3D-python` contains `pattern132`. -/
theorem pdb7K16_pattern132_comparison :
    occurrenceCount pdb7K16DSSRMatching pattern132 = 0 ∧
    0 < occurrenceCount pdb7K16FR3DMatching pattern132 := by
  refine ⟨?_, ?_⟩
  · exact occurrenceCount_eq_zero_of_fn (by omega) pdb7K16DSSRMatching_val inv132_eq (by decide)
  · exact pos_occurrenceCount_of_fn (by omega) pdb7K16FR3DMatching_val inv132_eq 0 26
      (by omega) (by omega) (by decide)

end PaperExamples

end Papers.arxiv_2404_18802
