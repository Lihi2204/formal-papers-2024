module

/- Source paper attribution (adapted work):
   Auxiliary Condorcet domain properties supporting: Dominic Keehan, Arkadii Slinko,
   "A composition of Condorcet domains", arXiv:2412.09852,
   https://arxiv.org/abs/2412.09852v1.
-/

public import PaperLib.Optimization.GameTheory.CondorcetDomain.LinearOrdering
public import PaperLib.Optimization.GameTheory.CondorcetDomain.Basic
public import PaperLib.Optimization.GameTheory.CondorcetDomain.TripleDomains
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card

/-!
# Condorcet Domain Properties

Local definitions and basic properties of maximal, ample, copious, maximal-width,
Arrow/Black single-peaked, and single-crossing Condorcet domains, together with
betweenness and the covering graph, supporting `Papers.arxiv_2412_09852`.
-/

public section

namespace Papers.arxiv_2412_09852

open PaperLib.CondorcetDomain

variable {α : Type*}

/-- A Condorcet domain `D` is maximal if no strict linear ordering outside `D` can be added while
preserving Condorcetness. -/
def IsMaximal (D : Set (LinearOrdering α)) : Prop :=
  IsCondorcet D ∧ ∀ w : LinearOrdering α, IsCondorcet (insert w D) → w ∈ D

/-- Definitional unfolding of `IsMaximal`. -/
theorem isMaximal_def (D : Set (LinearOrdering α)) :
    IsMaximal D ↔ IsCondorcet D ∧ ∀ w : LinearOrdering α, IsCondorcet (insert w D) → w ∈ D :=
  Iff.rfl

/-- Transport along an equivalence preserves maximality. -/
theorem isMaximal_image_map_iff {β : Type*} (e : α ≃ β) (D : Set (LinearOrdering α)) :
    IsMaximal (LinearOrdering.map e '' D) ↔ IsMaximal D := by
  rw [isMaximal_def, isMaximal_def, isCondorcet_image_map_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
  · have hw' : IsCondorcet (insert (w.map e) (LinearOrdering.map e '' D)) := by
      rw [← Set.image_insert_eq, isCondorcet_image_map_iff]; exact hw
    rcases h (w.map e) hw' with ⟨u, hu, hueq⟩
    exact LinearOrdering.map_injective e hueq ▸ hu
  · have hweq : w = (w.map e.symm).map e := by rw [LinearOrdering.map_trans]; simp
    have hw' : IsCondorcet (insert (w.map e.symm) D) := by
      rw [← isCondorcet_image_map_iff e, Set.image_insert_eq, ← hweq]; exact hw
    exact ⟨w.map e.symm, h _ hw', hweq.symm⟩

/-- A domain `D` is ample if every ordered pair of distinct alternatives occurs in some ordering
of `D`. -/
def IsAmple (D : Set (LinearOrdering α)) : Prop :=
  ∀ a b : α, a ≠ b → ∃ w ∈ D, w.lt a b

/-- Definitional unfolding of `IsAmple`. -/
theorem isAmple_def (D : Set (LinearOrdering α)) :
    IsAmple D ↔ ∀ a b : α, a ≠ b → ∃ w ∈ D, w.lt a b :=
  Iff.rfl

/-- A domain `D` is copious if its restriction to every distinct triple has cardinality `4`. -/
def IsCopious (D : Set (LinearOrdering α)) : Prop :=
  ∀ a b c : α, a ≠ b → a ≠ c → b ≠ c → (restrictSet ({a, b, c} : Set α) D).encard = 4

/-- Definitional unfolding of `IsCopious`. -/
theorem isCopious_def (D : Set (LinearOrdering α)) :
    IsCopious D ↔
      ∀ a b c : α, a ≠ b → a ≠ c → b ≠ c → (restrictSet ({a, b, c} : Set α) D).encard = 4 :=
  Iff.rfl

/-- On at least 3 alternatives, every copious domain is ample. -/
theorem isAmple_of_isCopious {D : Set (LinearOrdering α)} (hcop : IsCopious D)
    (hcard : 3 ≤ ENat.card α) : IsAmple D := by
  classical
  rw [isAmple_def]
  intro a b hab
  have hex_c : ∃ c : α, c ≠ a ∧ c ≠ b := by
    by_contra hnone
    push Not at hnone
    have hsub : (Set.univ : Set α) ⊆ {a, b} := by
      intro x _
      by_cases hxa : x = a
      · exact Or.inl hxa
      · exact Or.inr (hnone x hxa)
    have hle : ENat.card α ≤ 2 := by
      rw [← Set.encard_univ]
      calc (Set.univ : Set α).encard ≤ ({a, b} : Set α).encard := Set.encard_le_encard hsub
        _ ≤ ({b} : Set α).encard + 1 := Set.encard_insert_le {b} a
        _ = 2 := by rw [Set.encard_singleton]; rfl
    exact absurd (hcard.trans hle) (by decide)
  obtain ⟨c, hca, hcb⟩ := hex_c
  by_contra hno
  push Not at hno
  let S : Set α := {a, b, c}
  let a' : S := ⟨a, Set.mem_insert a _⟩
  let b' : S := ⟨b, Set.mem_insert_of_mem a (Set.mem_insert b _)⟩
  let c' : S := ⟨c, Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton c))⟩
  have hba_all : ∀ u ∈ restrictSet S D, u.lt b' a' := by
    intro u hu
    obtain ⟨w, hw, rfl⟩ := (mem_restrictSet S D u).mp hu
    rw [LinearOrdering.restrict_lt]
    exact (w.lt_iff_not_lt_of_ne hab.symm).mpr (hno w hw)
  let f : LinearOrdering S → Fin 3 := fun u ↦
    if u.lt c' b' then 0 else if u.lt c' a' then 1 else 2
  have hinj : Set.InjOn f (restrictSet S D) := by
    intro u hu v hv hfg
    have hbu := hba_all u hu
    have hbv := hba_all v hv
    have hcb' : c' ≠ b' := fun h ↦ hcb (congrArg Subtype.val h)
    have hca' : c' ≠ a' := fun h ↦ hca (congrArg Subtype.val h)
    have hba' : b' ≠ a' := fun h ↦ hab (congrArg Subtype.val h).symm
    have hcb_iff : u.lt c' b' ↔ v.lt c' b' := by
      by_cases h1 : u.lt c' b' <;> by_cases h2 : v.lt c' b'
      · simp [h1, h2]
      · simp only [f, h1, h2, ↓reduceIte] at hfg
        split_ifs at hfg <;> simp at hfg
      · simp only [f, h1, h2, ↓reduceIte] at hfg
        split_ifs at hfg <;> simp at hfg
      · simp [h1, h2]
    have hca_iff : u.lt c' a' ↔ v.lt c' a' := by
      by_cases h1 : u.lt c' b'
      · have h2 : v.lt c' b' := hcb_iff.mp h1
        exact iff_of_true (u.trans h1 hbu) (v.trans h2 hbv)
      · have h2 : ¬v.lt c' b' := mt hcb_iff.mpr h1
        by_cases h3 : u.lt c' a' <;> by_cases h4 : v.lt c' a'
        · simp [h3, h4]
        · simp [f, h1, h2, h3, h4] at hfg
        · simp [f, h1, h2, h3, h4] at hfg
        · simp [h3, h4]
    ext x y
    have hmem : ∀ z : S, z = a' ∨ z = b' ∨ z = c' := fun ⟨z, hz⟩ ↦ by
      rcases hz with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases hmem x with rfl | rfl | rfl <;> rcases hmem y with rfl | rfl | rfl
    · exact ⟨fun h ↦ absurd h (u.irrefl _), fun h ↦ absurd h (v.irrefl _)⟩
    · exact ⟨fun h ↦ absurd h (u.asymm hbu), fun h ↦ absurd h (v.asymm hbv)⟩
    · rw [u.lt_iff_not_lt_of_ne hca'.symm, v.lt_iff_not_lt_of_ne hca'.symm, hca_iff]
    · exact iff_of_true hbu hbv
    · exact ⟨fun h ↦ absurd h (u.irrefl _), fun h ↦ absurd h (v.irrefl _)⟩
    · rw [u.lt_iff_not_lt_of_ne hcb'.symm, v.lt_iff_not_lt_of_ne hcb'.symm, hcb_iff]
    · exact hca_iff
    · exact hcb_iff
    · exact ⟨fun h ↦ absurd h (u.irrefl _), fun h ↦ absurd h (v.irrefl _)⟩
  have hle3 : (restrictSet S D).encard ≤ 3 := by
    rw [← hinj.encard_image]
    calc (f '' restrictSet S D).encard ≤ (Set.univ : Set (Fin 3)).encard :=
          Set.encard_le_encard (Set.subset_univ _)
      _ = 3 := by simp
  have h4 := (isCopious_def D).mp hcop a b c hab hca.symm hcb.symm
  rw [h4] at hle3
  exact absurd hle3 (by decide)

/-- A domain `D` has maximal width if it contains some linear ordering together with its
reverse. -/
def HasMaximalWidth (D : Set (LinearOrdering α)) : Prop :=
  ∃ w ∈ D, w.reverse ∈ D

/-- Definitional unfolding of `HasMaximalWidth`. -/
theorem hasMaximalWidth_def (D : Set (LinearOrdering α)) :
    HasMaximalWidth D ↔ ∃ w ∈ D, w.reverse ∈ D :=
  Iff.rfl

/-- A domain `D` is Arrow single-peaked if every distinct triple satisfies a never-third
condition. -/
def IsArrowSinglePeaked (D : Set (LinearOrdering α)) : Prop :=
  ∀ a b c : α, a ≠ b → a ≠ c → b ≠ c →
    ∃ x ∈ ({a, b, c} : Set α), SatisfiesNever D x a b c .third

/-- Definitional unfolding of `IsArrowSinglePeaked`. -/
theorem isArrowSinglePeaked_def (D : Set (LinearOrdering α)) :
    IsArrowSinglePeaked D ↔
      ∀ a b c : α, a ≠ b → a ≠ c → b ≠ c →
        ∃ x ∈ ({a, b, c} : Set α), SatisfiesNever D x a b c .third :=
  Iff.rfl

/-- The Black single-peaked domain associated to a societal spectrum `spec : LinearOrdering α`:
orderings in which the spectrum-median of every triple is never ranked third. -/
def blackSinglePeaked (spec : LinearOrdering α) : Set (LinearOrdering α) :=
  { w | ∀ a b c : α, spec.lt a b → spec.lt b c → ¬AtTripleRank w b a b c .third }

/-- Membership characterization for `blackSinglePeaked`. -/
@[simp]
theorem mem_blackSinglePeaked (spec w : LinearOrdering α) :
    w ∈ blackSinglePeaked spec ↔
      ∀ a b c : α, spec.lt a b → spec.lt b c → ¬AtTripleRank w b a b c .third :=
  Iff.rfl

/-- Every Black single-peaked domain is a Condorcet domain. -/
theorem isCondorcet_blackSinglePeaked (spec : LinearOrdering α) :
    IsCondorcet (blackSinglePeaked spec) := by
  rw [isCondorcet_iff_forall_hasNeverCondition]
  intro a b c hab hac hbc
  have hord : ∀ x y z : α, ({x, y, z} : Set α) = {a, b, c} → spec.lt x y → spec.lt y z →
      HasNeverCondition (blackSinglePeaked spec) a b c := by
    intro x y z hset hxy hyz
    rw [hasNeverCondition_def]
    refine ⟨y, hset ▸ Set.mem_insert_of_mem x (Set.mem_insert y _), .third, ?_⟩
    rw [satisfiesNever_def]
    intro w hw hat
    rw [← atTripleRank_congr_set w y hset .third] at hat
    exact (mem_blackSinglePeaked spec w).mp hw x y z hxy hyz hat
  rcases spec.lt_or_gt_of_ne hab with h1 | h1 <;>
    rcases spec.lt_or_gt_of_ne hbc with h2 | h2 <;>
    rcases spec.lt_or_gt_of_ne hac with h3 | h3
  · exact hord a b c rfl h1 h2
  · exact absurd (spec.trans h1 h2) (spec.asymm h3)
  · exact hord a c b (by ext t; simp [or_comm]) h3 h2
  · exact hord c a b (by ext t; simp [or_comm, or_left_comm]) h3 h1
  · exact hord b a c (by ext t; simp [or_left_comm]) h1 h3
  · exact hord b c a (by ext t; simp [or_comm, or_left_comm]) h2 h3
  · exact absurd (spec.trans h2 h1) (spec.asymm h3)
  · exact hord c b a (by ext t; simp [or_comm, or_left_comm]) h2 h1

/-- Every Black single-peaked domain has maximal width (containing `spec` and `spec.reverse`). -/
theorem hasMaximalWidth_blackSinglePeaked (spec : LinearOrdering α) :
    HasMaximalWidth (blackSinglePeaked spec) := by
  rw [hasMaximalWidth_def]
  refine ⟨spec, fun a b c _ hbc hat ↦ ?_, fun a b c hab _ hat ↦ ?_⟩
  · have hc := (atTripleRank_third_iff spec b a b c).mp hat |>.2 c
      (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton c)))
      (spec.ne_of_lt hbc).symm
    exact spec.asymm hbc hc
  · have ha := (atTripleRank_third_iff spec.reverse b a b c).mp hat |>.2 a
      (Set.mem_insert a _) (spec.ne_of_lt hab)
    rw [LinearOrdering.reverse_lt] at ha
    exact spec.asymm hab ha

/-- A domain `D` is Black single-peaked if it is contained in `blackSinglePeaked spec` for some
spectrum `spec`. -/
def IsBlackSinglePeaked (D : Set (LinearOrdering α)) : Prop :=
  ∃ spec : LinearOrdering α, D ⊆ blackSinglePeaked spec

/-- Definitional unfolding of `IsBlackSinglePeaked`. -/
theorem isBlackSinglePeaked_def (D : Set (LinearOrdering α)) :
    IsBlackSinglePeaked D ↔ ∃ spec : LinearOrdering α, D ⊆ blackSinglePeaked spec :=
  Iff.rfl

/-- A domain `D` is single-crossing if its orderings can be linearly ordered so that every pair of
distinct alternatives switches relative order at most once. -/
def IsSingleCrossing (D : Set (LinearOrdering α)) : Prop :=
  ∃ r : LinearOrdering D,
    ∀ a b : α, a ≠ b → ∀ u v w : D, r.lt u v → r.lt v w →
      (u.1.lt a b ↔ w.1.lt a b) → (u.1.lt a b ↔ v.1.lt a b)

/-- Definitional unfolding of `IsSingleCrossing`. -/
theorem isSingleCrossing_def (D : Set (LinearOrdering α)) :
    IsSingleCrossing D ↔
      ∃ r : LinearOrdering D,
        ∀ a b : α, a ≠ b → ∀ u v w : D, r.lt u v → r.lt v w →
          (u.1.lt a b ↔ w.1.lt a b) → (u.1.lt a b ↔ v.1.lt a b) :=
  Iff.rfl

/-- `IsBetween u w v` asserts that `w` agrees with `u` and `v` on every pair on which `u` and `v`
agree. -/
def IsBetween (u w v : LinearOrdering α) : Prop :=
  ∀ a b : α, (u.lt a b ↔ v.lt a b) → (u.lt a b ↔ w.lt a b)

/-- Definitional unfolding of `IsBetween`. -/
theorem isBetween_def (u w v : LinearOrdering α) :
    IsBetween u w v ↔ ∀ a b : α, (u.lt a b ↔ v.lt a b) → (u.lt a b ↔ w.lt a b) :=
  Iff.rfl

/-- Betweenness is symmetric in its endpoints `u` and `v`. -/
theorem isBetween_comm {u w v : LinearOrdering α} :
    IsBetween u w v ↔ IsBetween v w u := by
  simp only [isBetween_def]
  exact ⟨fun h a b hvu ↦ hvu.trans (h a b hvu.symm),
    fun h a b huv ↦ huv.trans (h a b huv.symm)⟩

/-- The covering graph of a domain `D`, connecting distinct orderings `u, v ∈ D` when no other
ordering in `D` lies strictly between them. -/
def coveringGraph (D : Set (LinearOrdering α)) : SimpleGraph D where
  Adj u v := u ≠ v ∧ ∀ w : D, IsBetween u.1 w.1 v.1 → w = u ∨ w = v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun w hw ↦ (h.2 w (isBetween_comm.mp hw)).symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `coveringGraph D`. -/
theorem coveringGraph_adj_iff (D : Set (LinearOrdering α)) (u v : D) :
    (coveringGraph D).Adj u v ↔
      u ≠ v ∧ ∀ w : D, IsBetween u.1 w.1 v.1 → w = u ∨ w = v :=
  Iff.rfl

/-- Every maximal Condorcet domain is a Condorcet domain. -/
theorem IsMaximal.isCondorcet {D : Set (LinearOrdering α)} (h : IsMaximal D) : IsCondorcet D :=
  h.1

/-- Every `neverTripleDomain` on a 3-element alternative set is a maximal Condorcet domain. -/
theorem isMaximal_neverTripleDomain {a b c x : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ y : α, y = a ∨ y = b ∨ y = c) (k : RankPos) :
    IsMaximal (neverTripleDomain x a b c k) := by
  rw [isMaximal_def]
  refine ⟨isCondorcet_neverTripleDomain hcov k, fun w hw ↦ ?_⟩
  by_contra hnot
  have hle := encard_le_four_of_isCondorcet_triple hw hab hac hbc hcov
  have h4 := encard_neverTripleDomain_eq_four (x := x) hab hac hbc hcov k
  rw [Set.encard_insert_of_notMem hnot, h4] at hle
  exact absurd hle (by decide)

/-- `triple31 a b c` is a maximal Condorcet domain on `{a, b, c}`. -/
theorem isMaximal_triple31 {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ y : α, y = a ∨ y = b ∨ y = c) : IsMaximal (triple31 a b c) := by
  rw [triple31_def]
  exact isMaximal_neverTripleDomain hab hac hbc hcov .first

/-- `triple32 a b c` is a maximal Condorcet domain on `{a, b, c}`. -/
theorem isMaximal_triple32 {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ y : α, y = a ∨ y = b ∨ y = c) : IsMaximal (triple32 a b c) := by
  rw [triple32_def]
  exact isMaximal_neverTripleDomain hab hac hbc hcov .second

/-- `triple33 a b c` is a maximal Condorcet domain on `{a, b, c}`. -/
theorem isMaximal_triple33 {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ y : α, y = a ∨ y = b ∨ y = c) : IsMaximal (triple33 a b c) := by
  rw [triple33_def]
  exact isMaximal_neverTripleDomain hab hac hbc hcov .third

/-- Every `neverTripleDomain` on a 3-element alternative set is copious. -/
theorem isCopious_neverTripleDomain {a b c x : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ y : α, y = a ∨ y = b ∨ y = c) (k : RankPos) :
    IsCopious (neverTripleDomain x a b c k) := by
  rw [isCopious_def]
  intro a' b' c' hab' hac' hbc'
  have huniv : ({a', b', c'} : Set α) = Set.univ := by
    ext y
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases hcov a' with rfl | rfl | rfl <;>
      rcases hcov b' with rfl | rfl | rfl <;>
      rcases hcov c' with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hab'
      | exact absurd rfl hac'
      | exact absurd rfl hbc'
      | (rcases hcov y with rfl | rfl | rfl <;> simp)
  let e : ({a', b', c'} : Set α) ≃ α :=
    { toFun := Subtype.val
      invFun := fun y ↦ ⟨y, huniv.symm ▸ Set.mem_univ y⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have himg : LinearOrdering.map e ''
      restrictSet ({a', b', c'} : Set α) (neverTripleDomain x a b c k) =
      neverTripleDomain x a b c k := by
    ext u
    simp only [Set.mem_image, mem_restrictSet]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have heq : (w.restrict {a', b', c'}).map e = w := by
        ext p q
        simp [LinearOrdering.map_lt, LinearOrdering.restrict_lt, e]
      rwa [heq]
    · intro hu
      refine ⟨u.restrict {a', b', c'}, ⟨u, hu, rfl⟩, ?_⟩
      ext p q
      simp [LinearOrdering.map_lt, LinearOrdering.restrict_lt, e]
  rw [← (LinearOrdering.map_injective e).encard_image, himg]
  exact encard_neverTripleDomain_eq_four hab hac hbc hcov k

/-- `triple33 a b c` is copious on `{a, b, c}`. -/
theorem isCopious_triple33 {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ y : α, y = a ∨ y = b ∨ y = c) : IsCopious (triple33 a b c) := by
  rw [triple33_def]
  exact isCopious_neverTripleDomain hab hac hbc hcov .third

/-- `triple33 a b c` is ample on `{a, b, c}`. -/
theorem isAmple_triple33 {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ y : α, y = a ∨ y = b ∨ y = c) : IsAmple (triple33 a b c) := by
  refine isAmple_of_isCopious (isCopious_triple33 hab hac hbc hcov) ?_
  rw [← Set.encard_univ]
  have hsub : ({a, b, c} : Set α) ⊆ Set.univ := Set.subset_univ _
  have h3 : ({a, b, c} : Set α).encard = 3 := by
    rw [Set.encard_insert_of_notMem (by simp [hab, hac]),
      Set.encard_insert_of_notMem (by simp [hbc]), Set.encard_singleton]
    rfl
  exact h3 ▸ Set.encard_le_encard hsub

end Papers.arxiv_2412_09852

end
