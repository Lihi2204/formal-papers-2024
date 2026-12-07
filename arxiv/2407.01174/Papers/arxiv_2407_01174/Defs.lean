module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Bhowmick, "A problem of
   Erd\H{o}s about rich distances", arXiv:2407.01174, https://arxiv.org/abs/2407.01174v3. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SmallUnitDistance.Basic
public import PaperLib.Geometry.Euclidean.DistanceSet.Basic
public import Mathlib.Data.Finset.Powerset

/-!
# Pairwise Distance Multiplicities and Rich Distance Configurations

Foundational definitions and finite counting lemmas for pairwise distance multiplicities in finite
metric point sets, bridging to `Set.distances` (`PaperLib.Geometry.Euclidean.DistanceSet.Basic`)
and `SimpleGraph.unitDistCount` (`PaperLib.Combinatorics.SmallUnitDistance.Basic`).

## Main declarations

* `Papers.arxiv_2407_01174.distPairs`: unordered 2-element subsets of `S` at distance `d`.
* `Papers.arxiv_2407_01174.distMultiplicity`: multiplicity of distance `d` in `S`.
* `Papers.arxiv_2407_01174.HasRichDistances`: existence of `k` distinct distances each occurring
  at least `t` times in `S`.
* Counting, union, isometry-invariance, and $\binom{|S|}{2}$ upper-bound lemmas.

## Source correspondence

* Bhowmick, *A problem of Erd\H{o}s about rich distances*, `arXiv:2407.01174`
  (`main.tex`), Section 1 and Sections 2–3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_01174

section DistancePairs

variable {E : Type*} [PseudoMetricSpace E]

/-- The finset of unordered pairs `{x, y} ⊆ S` (`x ≠ y`) with `dist x y = d`. -/
noncomputable def distPairs (S : Finset E) (d : ℝ) : Finset (Finset E) :=
  let := Classical.decEq E
  (S.powersetCard 2).filter fun p ↦ ∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧ dist x y = d

/-- Definitional expansion of `distPairs`. -/
theorem distPairs_def (S : Finset E) (d : ℝ) :
    distPairs S d =
      let := Classical.decEq E
      (S.powersetCard 2).filter fun p ↦ ∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧ dist x y = d := by rfl

/-- Membership characterization for `distPairs`. -/
@[simp, grind =]
theorem mem_distPairs_iff {S : Finset E} {d : ℝ} {p : Finset E} :
    p ∈ distPairs S d ↔
      p ⊆ S ∧ p.card = 2 ∧ ∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧ dist x y = d := by
  classical
  rw [distPairs_def, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

/-- Pairwise membership characterization for `{x, y} ∈ distPairs S d`. -/
theorem pair_mem_distPairs_iff [DecidableEq E] {S : Finset E} {d : ℝ} {x y : E} :
    ({x, y} : Finset E) ∈ distPairs S d ↔
      x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ dist x y = d := by
  classical
  rw [mem_distPairs_iff]
  constructor
  · rintro ⟨hsub, hcard, u, hu, v, hv, huv, hduv⟩
    have hx : x ∈ S := hsub (by simp)
    have hy : y ∈ S := hsub (by simp)
    have hxy : x ≠ y := by
      rintro rfl
      simp at hcard
    refine ⟨hx, hy, hxy, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · exact hduv
    · rwa [dist_comm]
    · exact absurd rfl huv
  · rintro ⟨hx, hy, hxy, hd⟩
    refine ⟨?_, Finset.card_pair hxy, x, by simp, y, by simp, hxy, hd⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption

/-- Every pair in `distPairs S d` has cardinality `2` and is a subset of `S`. -/
theorem subset_and_card_of_mem_distPairs {S : Finset E} {d : ℝ} {p : Finset E}
    (hp : p ∈ distPairs S d) : p ⊆ S ∧ p.card = 2 :=
  ⟨(mem_distPairs_iff.mp hp).1, (mem_distPairs_iff.mp hp).2.1⟩

/-- `distPairs` is monotone in the point set `S`. -/
theorem distPairs_mono {S T : Finset E} (hST : S ⊆ T) (d : ℝ) :
    distPairs S d ⊆ distPairs T d := by
  intro p hp
  rcases mem_distPairs_iff.mp hp with ⟨hsub, hcard, hex⟩
  exact mem_distPairs_iff.mpr ⟨hsub.trans hST, hcard, hex⟩

/-- Pairs at distinct distances are disjoint. -/
theorem disjoint_distPairs_of_ne (S : Finset E) {d₁ d₂ : ℝ} (hne : d₁ ≠ d₂) :
    Disjoint (distPairs S d₁) (distPairs S d₂) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rcases mem_distPairs_iff.mp hp₁ with ⟨_, hcard, x, hx, y, hy, hxy, hd₁⟩
  rcases mem_distPairs_iff.mp hp₂ with ⟨_, _, u, hu, v, hv, huv, hd₂⟩
  have hmem : ∀ z ∈ p, z = x ∨ z = y := by
    classical
    intro z hz
    have hsub : ({x, y} : Finset E) ⊆ p := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have heq : ({x, y} : Finset E) = p :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hxy])
    rw [← heq] at hz
    simpa using hz
  rcases hmem u hu with rfl | rfl <;> rcases hmem v hv with rfl | rfl
  · exact huv rfl
  · exact hne (hd₁.symm.trans hd₂)
  · exact hne (hd₁.symm.trans (by rw [dist_comm]; exact hd₂))
  · exact huv rfl

/-- Pairs in `distPairs S d` and `distPairs T d` intersect inside `distPairs (S ∩ T) d`. -/
theorem distPairs_inter_subset [DecidableEq E] (S T : Finset E) (d : ℝ) :
    distPairs S d ∩ distPairs T d ⊆ distPairs (S ∩ T) d := by
  intro p hp
  rcases Finset.mem_inter.mp hp with ⟨hpS, hpT⟩
  rcases mem_distPairs_iff.mp hpS with ⟨hsubS, hcard, hex⟩
  have hsubT := (mem_distPairs_iff.mp hpT).1
  exact mem_distPairs_iff.mpr ⟨Finset.subset_inter hsubS hsubT, hcard, hex⟩

/-- The union of `distPairs S d` and `distPairs T d` is contained in `distPairs (S ∪ T) d`. -/
theorem distPairs_union_subset [DecidableEq E] (S T : Finset E) (d : ℝ) :
    distPairs S d ∪ distPairs T d ⊆ distPairs (S ∪ T) d :=
  Finset.union_subset (distPairs_mono Finset.subset_union_left d)
    (distPairs_mono Finset.subset_union_right d)

/-- Any distance pair in `S` is a 2-element subset of `S`. -/
theorem distPairs_subset_powersetCard (S : Finset E) (d : ℝ) :
    distPairs S d ⊆ S.powersetCard 2 := by
  intro p hp
  rcases mem_distPairs_iff.mp hp with ⟨hsub, hcard, _⟩
  exact Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩

/-- Distance pairs are preserved in cardinality under injective isometries. -/
theorem distPairs_image_isometry_of_injOn {F : Type*} [PseudoMetricSpace F]
    [DecidableEq F] {S : Finset E} {f : E → F} (hf : Isometry f)
    (hinj : Set.InjOn f (S : Set E)) (d : ℝ) :
    distPairs (S.image f) d = (distPairs S d).image (Finset.image f) := by
  classical
  ext q
  simp only [Finset.mem_image]
  constructor
  · intro hq
    rcases mem_distPairs_iff.mp hq with ⟨hsub, hcard, u, hu, v, hv, huv, hduv⟩
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp (hsub hu)
    obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp (hsub hv)
    have hxy : x ≠ y := fun h ↦ huv (congrArg f h)
    have hpair : ({f x, f y} : Finset F) = q := by
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [hcard, Finset.card_pair huv])
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    refine ⟨{x, y}, pair_mem_distPairs_iff.mpr ⟨hxS, hyS, hxy, ?_⟩, ?_⟩
    · rwa [← hf.dist_eq x y]
    · rw [← hpair, Finset.image_insert, Finset.image_singleton]
  · rintro ⟨p, hp, rfl⟩
    rcases mem_distPairs_iff.mp hp with ⟨hsub, hcard, x, hx, y, hy, hxy, hdxy⟩
    have hinj_p : Set.InjOn f (p : Set E) := hinj.mono (by exact_mod_cast hsub)
    refine mem_distPairs_iff.mpr ⟨Finset.image_subset_image hsub, ?_, f x,
      Finset.mem_image_of_mem f hx, f y, Finset.mem_image_of_mem f hy, ?_, ?_⟩
    · rwa [Finset.card_image_of_injOn hinj_p]
    · exact fun h ↦ hxy (hinj (hsub hx) (hsub hy) h)
    · rwa [hf.dist_eq]

end DistancePairs

section DistanceMultiplicity

variable {E : Type*} [PseudoMetricSpace E]

/-- The multiplicity of distance `d` in `S`: the number of unordered pairs `{x, y} ⊆ S` (`x ≠ y`)
with `dist x y = d`. -/
noncomputable def distMultiplicity (S : Finset E) (d : ℝ) : ℕ :=
  (distPairs S d).card

/-- Definitional expansion of `distMultiplicity`. -/
theorem distMultiplicity_def (S : Finset E) (d : ℝ) :
    distMultiplicity S d = (distPairs S d).card := by rfl

/-- A set of size at most `1` has zero distance multiplicity for every `d`. -/
theorem distMultiplicity_eq_zero_of_card_le_one {S : Finset E} (hS : S.card ≤ 1) (d : ℝ) :
    distMultiplicity S d = 0 := by
  rw [distMultiplicity_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have hsub := (subset_and_card_of_mem_distPairs hp).1
  have hcard := (subset_and_card_of_mem_distPairs hp).2
  have := Finset.card_le_card hsub
  omega

/-- The empty point set has zero distance multiplicity for every `d`. -/
@[simp, grind =]
theorem distMultiplicity_empty (d : ℝ) : distMultiplicity (∅ : Finset E) d = 0 :=
  distMultiplicity_eq_zero_of_card_le_one (by simp) d

/-- Any singleton point set has zero distance multiplicity for every `d`. -/
@[simp, grind =]
theorem distMultiplicity_singleton (x : E) (d : ℝ) : distMultiplicity ({x} : Finset E) d = 0 :=
  distMultiplicity_eq_zero_of_card_le_one (by simp) d

/-- Distance multiplicity is monotone in the point set `S`. -/
theorem distMultiplicity_mono {S T : Finset E} (hST : S ⊆ T) (d : ℝ) :
    distMultiplicity S d ≤ distMultiplicity T d :=
  Finset.card_le_card (distPairs_mono hST d)

/-- Distance multiplicity is bounded above by `S.card.choose 2`. -/
theorem distMultiplicity_le_choose_two (S : Finset E) (d : ℝ) :
    distMultiplicity S d ≤ S.card.choose 2 := by
  rw [distMultiplicity_def]
  calc
    (distPairs S d).card ≤ (S.powersetCard 2).card :=
      Finset.card_le_card (distPairs_subset_powersetCard S d)
    _ = S.card.choose 2 := Finset.card_powersetCard 2 S

/-- Summing `distMultiplicity S d` over any finite set of distinct distances `D` cannot exceed
`S.card.choose 2`. -/
theorem sum_distMultiplicity_le_choose_two (S : Finset E) (D : Finset ℝ) :
    ∑ d ∈ D, distMultiplicity S d ≤ S.card.choose 2 := by
  classical
  have hdisj : Set.PairwiseDisjoint (D : Set ℝ) (distPairs S) :=
    fun d₁ _ d₂ _ hne ↦ disjoint_distPairs_of_ne S hne
  have hbi : (D.biUnion (distPairs S)).card = ∑ d ∈ D, distMultiplicity S d := by
    simp_rw [distMultiplicity_def]
    exact Finset.card_biUnion fun d₁ hd₁ d₂ hd₂ hne ↦ hdisj hd₁ hd₂ hne
  rw [← hbi]
  refine (Finset.card_le_card ?_).trans (Finset.card_powersetCard 2 S).le
  intro p hp
  obtain ⟨d, _, hpd⟩ := Finset.mem_biUnion.mp hp
  exact distPairs_subset_powersetCard S d hpd

/-- Positive multiplicity implies membership in `Set.distances` (`PaperLib`). -/
theorem mem_distances_of_distMultiplicity_pos {S : Finset E} {d : ℝ}
    (hd : 0 < distMultiplicity S d) : d ∈ (S : Set E).distances := by
  rw [distMultiplicity_def, Finset.card_pos] at hd
  obtain ⟨p, hp⟩ := hd
  rcases mem_distPairs_iff.mp hp with ⟨hsub, _, x, hx, y, hy, hxy, hdist⟩
  exact Set.mem_distances_iff.mpr ⟨x, hsub hx, y, hsub hy, hxy, hdist⟩

/-- Injective isometries preserve `distMultiplicity`. -/
theorem distMultiplicity_image_isometry_of_injOn {F : Type*} [PseudoMetricSpace F]
    [DecidableEq F] {S : Finset E} {f : E → F} (hf : Isometry f)
    (hinj : Set.InjOn f (S : Set E)) (d : ℝ) :
    distMultiplicity (S.image f) d = distMultiplicity S d := by
  classical
  rw [distMultiplicity_def, distPairs_image_isometry_of_injOn hf hinj d, distMultiplicity_def]
  refine Finset.card_image_of_injOn ?_
  intro p hp q hq hpq
  rcases mem_distPairs_iff.mp hp with ⟨hpS, _, _⟩
  rcases mem_distPairs_iff.mp hq with ⟨hqS, _, _⟩
  ext x
  constructor
  · intro hx
    have hfx : f x ∈ q.image f := hpq ▸ Finset.mem_image_of_mem f hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hfx
    rwa [← hinj (hqS hy) (hpS hx) hyx]
  · intro hx
    have hfx : f x ∈ p.image f := hpq.symm ▸ Finset.mem_image_of_mem f hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hfx
    rwa [← hinj (hpS hy) (hqS hx) hyx]

/-- Every isometry out of a `MetricSpace` preserves `distMultiplicity`. -/
theorem distMultiplicity_image_isometry {E' F' : Type*} [MetricSpace E'] [PseudoMetricSpace F']
    [DecidableEq F'] {S : Finset E'} {f : E' → F'} (hf : Isometry f) (d : ℝ) :
    distMultiplicity (S.image f) d = distMultiplicity S d :=
  distMultiplicity_image_isometry_of_injOn hf hf.injective.injOn d

/-- Union lower bound when `S` and `T` share at most one point (`(S ∩ T).card ≤ 1`). -/
theorem distMultiplicity_union_ge_of_inter_card_le_one [DecidableEq E] {S T : Finset E}
    (hinter : (S ∩ T).card ≤ 1) (d : ℝ) :
    distMultiplicity S d + distMultiplicity T d ≤ distMultiplicity (S ∪ T) d := by
  have hinter_empty : distPairs S d ∩ distPairs T d = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hp' := distPairs_inter_subset S T d hp
    have hcard := (subset_and_card_of_mem_distPairs hp').2
    have hsub := Finset.card_le_card (subset_and_card_of_mem_distPairs hp').1
    omega
  have hdisj : Disjoint (distPairs S d) (distPairs T d) :=
    Finset.disjoint_iff_inter_eq_empty.mpr hinter_empty
  rw [distMultiplicity_def, distMultiplicity_def, distMultiplicity_def,
    ← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card (distPairs_union_subset S T d)

/-- Union lower bound when `S` and `T` share at most two points (`(S ∩ T).card ≤ 2`). -/
theorem distMultiplicity_union_ge_sub_one_of_inter_card_le_two [DecidableEq E] {S T : Finset E}
    (hinter : (S ∩ T).card ≤ 2) (d : ℝ) :
    distMultiplicity S d + distMultiplicity T d - 1 ≤ distMultiplicity (S ∪ T) d := by
  have hinter_le : (distPairs S d ∩ distPairs T d).card ≤ 1 := by
    calc
      (distPairs S d ∩ distPairs T d).card ≤ (distPairs (S ∩ T) d).card :=
        Finset.card_le_card (distPairs_inter_subset S T d)
      _ = distMultiplicity (S ∩ T) d := by rfl
      _ ≤ (S ∩ T).card.choose 2 := distMultiplicity_le_choose_two (S ∩ T) d
      _ ≤ Nat.choose 2 2 := Nat.choose_le_choose 2 hinter
      _ = 1 := by decide
  have hcard_union :
      (distPairs S d).card + (distPairs T d).card =
        (distPairs S d ∪ distPairs T d).card + (distPairs S d ∩ distPairs T d).card :=
    (Finset.card_union_add_card_inter (distPairs S d) (distPairs T d)).symm
  have hle : (distPairs S d ∪ distPairs T d).card ≤ distMultiplicity (S ∪ T) d :=
    Finset.card_le_card (distPairs_union_subset S T d)
  rw [distMultiplicity_def, distMultiplicity_def]
  omega

/-- Inductive counting bound for a reflection chain `P 0, ..., P s` where each new polygon
`P (j + 1)` shares at most `2` points with `⋃ i ≤ j, P i` and has `t ≤ distMultiplicity (P j) d`.
-/
theorem distMultiplicity_biUnion_ge_of_inter_card_le_two [DecidableEq E]
    (P : ℕ → Finset E) {s t : ℕ} (ht : 1 ≤ t) (d : ℝ)
    (hmult : ∀ j ≤ s, t ≤ distMultiplicity (P j) d)
    (hinter : ∀ j : ℕ, 1 ≤ j → j ≤ s → (P j ∩ (Finset.range j).biUnion P).card ≤ 2) :
    (s + 1) * t - s ≤ distMultiplicity ((Finset.range (s + 1)).biUnion P) d := by
  induction s with
  | zero =>
    simpa using hmult 0 le_rfl
  | succ s ih =>
    have ih' := ih (fun j hj ↦ hmult j (Nat.le_succ_of_le hj))
      (fun j hj1 hjs ↦ hinter j hj1 (Nat.le_succ_of_le hjs))
    rw [Finset.range_add_one, Finset.biUnion_insert]
    have hstep := distMultiplicity_union_ge_sub_one_of_inter_card_le_two
      (hinter (s + 1) (Nat.succ_le_succ (Nat.zero_le s)) le_rfl) d
    have hPs := hmult (s + 1) le_rfl
    have hmul : (s + 1 + 1) * t = (s + 1) * t + t := by ring
    omega

/-- Double-counting formula expressing `2 * distMultiplicity S d` via ordered distinct pairs in
`S.offDiag`. -/
theorem two_mul_distMultiplicity_eq_card_offDiag_filter (S : Finset E) (d : ℝ)
    [DecidablePred fun xy : E × E ↦ dist xy.1 xy.2 = d] :
    2 * distMultiplicity S d = (S.offDiag.filter fun xy ↦ dist xy.1 xy.2 = d).card := by
  classical
  let T : Finset (E × E) := S.offDiag.filter fun xy ↦ dist xy.1 xy.2 = d
  have hsum : ∑ p ∈ distPairs S d, (T.filter fun xy ↦ ({xy.1, xy.2} : Finset E) = p).card =
      T.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext xy
      simp only [Finset.mem_biUnion, Finset.mem_filter, T, Finset.mem_offDiag]
      constructor
      · rintro ⟨p, _, ⟨hxy, _⟩⟩
        exact hxy
      · rintro ⟨⟨hx, hy, hne⟩, hd⟩
        exact ⟨{xy.1, xy.2}, pair_mem_distPairs_iff.mpr ⟨hx, hy, hne, hd⟩,
          ⟨⟨⟨hx, hy, hne⟩, hd⟩, rfl⟩⟩
    · intro p _ q _ hpq
      refine Finset.disjoint_left.mpr fun xy h1 h2 ↦ ?_
      simp only [Finset.mem_filter] at h1 h2
      exact hpq (h1.2.symm.trans h2.2)
  have htwo : ∀ p ∈ distPairs S d,
      (T.filter fun xy ↦ ({xy.1, xy.2} : Finset E) = p).card = 2 := by
    intro p hp
    rcases mem_distPairs_iff.mp hp with ⟨hsub, hcard, x, hx, y, hy, hxy, hdist⟩
    have hpair : ({x, y} : Finset E) = p := by
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [hcard, Finset.card_pair hxy])
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hfilt : T.filter (fun xy ↦ ({xy.1, xy.2} : Finset E) = p) = {(x, y), (y, x)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, T, Finset.mem_offDiag, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨_, _, hab⟩, _⟩, hpab⟩
        have ha : a ∈ p := hpab ▸ by simp
        have hb : b ∈ p := hpab ▸ by simp
        rw [← hpair] at ha hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hab
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨hsub hx, hsub hy, hxy⟩, hdist⟩, hpair⟩
        · exact ⟨⟨⟨hsub hy, hsub hx, hxy.symm⟩, by rw [dist_comm]; exact hdist⟩,
            by rw [Finset.pair_comm]; exact hpair⟩
    rw [hfilt, Finset.card_pair]
    intro h
    exact hxy (congrArg Prod.fst h)
  rw [distMultiplicity_def, ← hsum, Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul]
  ring

/-- For `d = 1` in a `MetricSpace`, `distMultiplicity S 1` agrees with
`SimpleGraph.unitDistCount S` (`PaperLib`). -/
theorem distMultiplicity_one_eq_unitDistCount {E' : Type*} [MetricSpace E'] (S : Finset E') :
    distMultiplicity S 1 = SimpleGraph.unitDistCount S := by
  classical
  let inst1 : DecidablePred (fun xy : E' × E' ↦ dist xy.1 xy.2 = 1) := Classical.decPred _
  let inst2 : DecidablePred (fun xy : E' × E' ↦ Dist.dist xy.1 xy.2 = 1) := inst1
  have h1 : 2 * distMultiplicity S 1 =
      (@Finset.filter (E' × E') (fun xy ↦ dist xy.1 xy.2 = 1) inst1 S.offDiag).card :=
    two_mul_distMultiplicity_eq_card_offDiag_filter S 1
  have h2 : 2 * SimpleGraph.unitDistCount S =
      (@Finset.filter (E' × E') (fun xy ↦ Dist.dist xy.1 xy.2 = 1) inst2 (S ×ˢ S)).card :=
    SimpleGraph.two_mul_unitDistCount_eq_card_filter S
  have hcard_eq :
      (@Finset.filter (E' × E') (fun xy ↦ dist xy.1 xy.2 = 1) inst1 S.offDiag).card =
        (@Finset.filter (E' × E') (fun xy ↦ Dist.dist xy.1 xy.2 = 1) inst2 (S ×ˢ S)).card := by
    congr 1
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product]
    constructor
    · rintro ⟨⟨hx, hy, _⟩, hd⟩
      exact ⟨⟨hx, hy⟩, hd⟩
    · rintro ⟨⟨hx, hy⟩, hd⟩
      refine ⟨⟨hx, hy, ?_⟩, hd⟩
      rintro rfl
      rw [dist_self] at hd
      norm_num at hd
  omega

end DistanceMultiplicity

section RichDistances

variable {E : Type*} [PseudoMetricSpace E]

/-- A finite point set `S` has `(k, t)`-rich distances if at least `k` distinct distances each
appear at least `t` times among unordered pairs of distinct points of `S`. -/
def HasRichDistances (S : Finset E) (k t : ℕ) : Prop :=
  ∃ D : Finset ℝ, k ≤ D.card ∧ ∀ d ∈ D, t ≤ distMultiplicity S d

/-- Definitional characterization of `HasRichDistances`. -/
@[simp, grind =]
theorem hasRichDistances_iff {S : Finset E} {k t : ℕ} :
    HasRichDistances S k t ↔ ∃ D : Finset ℝ, k ≤ D.card ∧ ∀ d ∈ D, t ≤ distMultiplicity S d :=
  Iff.rfl

/-- Exact-cardinality characterization of `HasRichDistances`. -/
theorem hasRichDistances_iff_card_eq {S : Finset E} {k t : ℕ} :
    HasRichDistances S k t ↔ ∃ D : Finset ℝ, D.card = k ∧ ∀ d ∈ D, t ≤ distMultiplicity S d := by
  constructor
  · rintro ⟨D, hcard, hD⟩
    obtain ⟨D', hD'sub, hD'card⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨D', hD'card, fun d hd ↦ hD d (hD'sub hd)⟩
  · rintro ⟨D, hcard, hD⟩
    exact ⟨D, le_of_eq hcard.symm, hD⟩

/-- Every point set trivially satisfies `HasRichDistances S 0 t`. -/
theorem hasRichDistances_zero_left (S : Finset E) (t : ℕ) : HasRichDistances S 0 t :=
  ⟨∅, Nat.zero_le _, by simp⟩

/-- `HasRichDistances` is downward-monotone in the number of rich distances `k`. -/
theorem HasRichDistances.mono_count {S : Finset E} {k₁ k₂ t : ℕ} (hk : k₁ ≤ k₂)
    (h : HasRichDistances S k₂ t) : HasRichDistances S k₁ t := by
  obtain ⟨D, hcard, hD⟩ := h
  exact ⟨D, hk.trans hcard, hD⟩

/-- `HasRichDistances` is downward-monotone in the multiplicity threshold `t`. -/
theorem HasRichDistances.mono_mult {S : Finset E} {k t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (h : HasRichDistances S k t₂) : HasRichDistances S k t₁ := by
  obtain ⟨D, hcard, hD⟩ := h
  exact ⟨D, hcard, fun d hd ↦ ht.trans (hD d hd)⟩

/-- When `1 ≤ t`, `HasRichDistances S k t` provides `k` distinct positive distances in
`(S : Set E).distances`. -/
theorem HasRichDistances.exists_subset_distances {E' : Type*} [MetricSpace E'] {S : Finset E'}
    {k t : ℕ} (ht : 1 ≤ t) (h : HasRichDistances S k t) :
    ∃ D : Finset ℝ, D.card = k ∧ (∀ d ∈ D, d ∈ (S : Set E').distances ∧ 0 < d) ∧
      ∀ d ∈ D, t ≤ distMultiplicity S d := by
  obtain ⟨D, hcard, hD⟩ := hasRichDistances_iff_card_eq.mp h
  refine ⟨D, hcard, fun d hd ↦ ?_, hD⟩
  have hm : 0 < distMultiplicity S d := lt_of_lt_of_le ht (hD d hd)
  have hmem := mem_distances_of_distMultiplicity_pos hm
  exact ⟨hmem, Set.distances_pos hmem⟩

end RichDistances

end Papers.arxiv_2407_01174
