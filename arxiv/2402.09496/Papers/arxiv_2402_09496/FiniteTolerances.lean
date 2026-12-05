module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "A
   characterization of permutability of 2-uniform tolerances on posets", arXiv:2402.09496,
   https://arxiv.org/abs/2402.09496. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09496.Tolerance

/-!
# Decidable Verification Helpers for Finite Poset Tolerances

This module provides computable boolean decision procedures and soundness theorems for verifying
covering relations, binary joins and meets, poset tolerance axioms, and `2`-uniformity on finite
partially ordered sets, used to verify Section 4 (Examples 1–3) of `arXiv:2402.09496` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2402_09496.forall₂_iff_list_all`,
  `Papers.arxiv_2402_09496.exists_iff_list_any`: list-backed quantifier equivalences.
- `Papers.arxiv_2402_09496.covBy_iff_list`,
  `Papers.arxiv_2402_09496.isLUB_pair_iff_list`,
  `Papers.arxiv_2402_09496.isGLB_pair_iff_list`,
  `Papers.arxiv_2402_09496.computeLub`,
  `Papers.arxiv_2402_09496.isLUB_iff_computeLub_eq_some`,
  `Papers.arxiv_2402_09496.computeGlb`,
  `Papers.arxiv_2402_09496.isGLB_iff_computeGlb_eq_some`: computable covering, join, and meet
  verification on finite posets.
- `Papers.arxiv_2402_09496.computeChainWit`, `Papers.arxiv_2402_09496.computePairWit`,
  `Papers.arxiv_2402_09496.IsToleranceRel`, `Papers.arxiv_2402_09496.toleranceOfBool_valid`,
  `Papers.arxiv_2402_09496.twoUniformCheck`,
  `Papers.arxiv_2402_09496.isTwoUniformOfBlocks`,
  `Papers.arxiv_2402_09496.inPair`: finite poset tolerance and `2`-uniformity checkers.

## Source correspondence

- Supporting finite-poset verification machinery for `arXiv:2402.09496`, Section 4, Examples 1–3.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_09496

open Order

private lemma isLUB_pair_iff_dec {P : Type*} [PartialOrder P] (x z w : P) :
    IsLUB ({x, z} : Set P) w ↔ (x ≤ w ∧ z ≤ w) ∧ ∀ b : P, x ≤ b → z ≤ b → w ≤ b := by
  simp only [IsLUB, IsLeast, upperBounds, lowerBounds, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, Set.mem_ofPred_eq, and_imp]

private lemma isGLB_pair_iff_dec {P : Type*} [PartialOrder P] (x z w : P) :
    IsGLB ({x, z} : Set P) w ↔ (w ≤ x ∧ w ≤ z) ∧ ∀ b : P, b ≤ x → b ≤ z → b ≤ w := by
  simp only [IsGLB, IsGreatest, upperBounds, lowerBounds, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, Set.mem_ofPred_eq, and_imp]

private lemma covBy_iff_dec {P : Type*} [PartialOrder P] (x y : P) :
    x ⋖ y ↔ x < y ∧ ∀ c : P, x < c → ¬ c < y :=
  Iff.rfl

/-- Binary universal quantification over a finite type backed by a complete list `elems`. -/
theorem forall₂_iff_list_all {P : Type*} (elems : List P) (helems : ∀ x : P, x ∈ elems)
    (r : P → P → Prop) [DecidableRel r] :
    (∀ x y : P, r x y) ↔ (elems.all fun x ↦ elems.all fun y ↦ decide (r x y)) = true := by
  simp only [List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h x _ y _ ↦ h x y, fun h x y ↦ h x (helems x) y (helems y)⟩

/-- Existential quantification over a finite type backed by a complete list `elems`. -/
theorem exists_iff_list_any {P : Type*} (elems : List P) (helems : ∀ x : P, x ∈ elems)
    (q : P → Prop) [DecidablePred q] :
    (∃ x : P, q x) ↔ (elems.any fun x ↦ decide (q x)) = true := by
  rw [List.any_eq_true]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, helems x, decide_eq_true hx⟩,
    fun ⟨x, _, hx⟩ ↦ ⟨x, of_decide_eq_true hx⟩⟩

/-- Boolean characterization of the covering relation `x ⋖ y` on a finite poset. -/
theorem covBy_iff_list {P : Type*} [PartialOrder P]
    [DecidableRel (· < · : P → P → Prop)]
    (elems : List P) (helems : ∀ x : P, x ∈ elems) (x y : P) :
    x ⋖ y ↔
      (decide (x < y) && elems.all fun c ↦ !decide (x < c) || !decide (c < y)) = true := by
  rw [covBy_iff_dec]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  refine and_congr_right fun _ ↦ ⟨fun h c _ ↦ ?_, fun h c hxc ↦ ?_⟩
  · by_cases hxc : x < c
    · exact Or.inr (h c hxc)
    · exact Or.inl hxc
  · exact (h c (helems c)).resolve_left (not_not.mpr hxc)

/-- Boolean characterization of `IsLUB {x, z} w` on a finite poset. -/
theorem isLUB_pair_iff_list {P : Type*} [PartialOrder P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    (elems : List P) (helems : ∀ x : P, x ∈ elems) (x z w : P) :
    IsLUB ({x, z} : Set P) w ↔
      (decide (x ≤ w) && decide (z ≤ w) &&
        elems.all fun b ↦ !(decide (x ≤ b) && decide (z ≤ b)) || decide (w ≤ b)) = true := by
  rw [isLUB_pair_iff_dec]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
  refine and_congr_right fun _ ↦ ⟨fun h b _ ↦ ?_, fun h b hxb hzb ↦ ?_⟩
  · by_cases hxb : x ≤ b <;> by_cases hzb : z ≤ b
    · exact Or.inr (h b hxb hzb)
    · exact Or.inl (Or.inr hzb)
    · exact Or.inl (Or.inl hxb)
    · exact Or.inl (Or.inl hxb)
  · rcases h b (helems b) with (hnot | hnot) | hub
    · exact False.elim (hnot hxb)
    · exact False.elim (hnot hzb)
    · exact hub

/-- Boolean characterization of `IsGLB {x, z} w` on a finite poset. -/
theorem isGLB_pair_iff_list {P : Type*} [PartialOrder P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    (elems : List P) (helems : ∀ x : P, x ∈ elems) (x z w : P) :
    IsGLB ({x, z} : Set P) w ↔
      (decide (w ≤ x) && decide (w ≤ z) &&
        elems.all fun b ↦ !(decide (b ≤ x) && decide (b ≤ z)) || decide (b ≤ w)) = true := by
  rw [isGLB_pair_iff_dec]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
  refine and_congr_right fun _ ↦ ⟨fun h b _ ↦ ?_, fun h b hbx hbz ↦ ?_⟩
  · by_cases hbx : b ≤ x <;> by_cases hbz : b ≤ z
    · exact Or.inr (h b hbx hbz)
    · exact Or.inl (Or.inr hbz)
    · exact Or.inl (Or.inl hbx)
    · exact Or.inl (Or.inl hbx)
  · rcases h b (helems b) with (hnot | hnot) | hbu
    · exact False.elim (hnot hbx)
    · exact False.elim (hnot hbz)
    · exact hbu

/-- Computes the binary join of `x` and `z` in a finite poset when it exists. -/
def computeLub {P : Type*} [PartialOrder P] [DecidableRel (· ≤ · : P → P → Prop)]
    (elems : List P) (x z : P) : Option P :=
  if x ≤ z then some z
  else if z ≤ x then some x
  else elems.find? fun w ↦
    decide (x ≤ w) && decide (z ≤ w) &&
      elems.all fun b ↦ !(decide (x ≤ b) && decide (z ≤ b)) || decide (w ≤ b)

/-- `computeLub` returns `some w` iff `w` is the least upper bound of `{x, z}`. -/
theorem isLUB_iff_computeLub_eq_some {P : Type*} [PartialOrder P]
    [DecidableRel (· ≤ · : P → P → Prop)] (elems : List P) (helems : ∀ x : P, x ∈ elems)
    (x z w : P) :
    IsLUB ({x, z} : Set P) w ↔ computeLub elems x z = some w := by
  rw [isLUB_pair_iff_dec, computeLub]
  split_ifs with hxz hzx
  · constructor
    · rintro ⟨⟨_, hzw⟩, hmin⟩
      exact congrArg some (le_antisymm hzw (hmin z hxz le_rfl))
    · intro hw
      obtain rfl := Option.some.inj hw
      exact ⟨⟨hxz, le_rfl⟩, fun _ _ hzb ↦ hzb⟩
  · constructor
    · rintro ⟨⟨hxw, _⟩, hmin⟩
      exact congrArg some (le_antisymm hxw (hmin x le_rfl hzx))
    · intro hw
      obtain rfl := Option.some.inj hw
      exact ⟨⟨le_rfl, hzx⟩, fun _ hxb _ ↦ hxb⟩
  · let p : P → Bool := fun u ↦
      decide (x ≤ u) && decide (z ≤ u) &&
        elems.all fun b ↦ !(decide (x ≤ b) && decide (z ≤ b)) || decide (u ≤ b)
    have hp_iff : ∀ u : P, p u = true ↔
        (x ≤ u ∧ z ≤ u) ∧ ∀ b : P, x ≤ b → z ≤ b → u ≤ b := by
      intro u
      simp only [p, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      refine and_congr_right fun _ ↦ ⟨fun h b hxb hzb ↦ ?_, fun h b _ ↦ ?_⟩
      · rcases h b (helems b) with (hnot | hnot) | hub
        · exact False.elim (hnot hxb)
        · exact False.elim (hnot hzb)
        · exact hub
      · by_cases hxb : x ≤ b <;> by_cases hzb : z ≤ b
        · exact Or.inr (h b hxb hzb)
        · exact Or.inl (Or.inr hzb)
        · exact Or.inl (Or.inl hxb)
        · exact Or.inl (Or.inl hxb)
    constructor
    · intro hw
      have hpw : p w = true := (hp_iff w).mpr hw
      cases hfind : elems.find? p with
      | none =>
        have hnone := List.find?_eq_none.mp hfind w (helems w)
        rw [hpw] at hnone
        exact absurd hnone (by decide)
      | some u =>
        have hu : (x ≤ u ∧ z ≤ u) ∧ ∀ b : P, x ≤ b → z ≤ b → u ≤ b :=
          (hp_iff u).mp (List.find?_some hfind)
        exact congrArg some (le_antisymm (hu.2 w hw.1.1 hw.1.2) (hw.2 u hu.1.1 hu.1.2))
    · intro hfind
      exact (hp_iff w).mp (List.find?_some hfind)

/-- Computes the binary meet of `x` and `z` in a finite poset when it exists. -/
def computeGlb {P : Type*} [PartialOrder P] [DecidableRel (· ≤ · : P → P → Prop)]
    (elems : List P) (x z : P) : Option P :=
  if x ≤ z then some x
  else if z ≤ x then some z
  else elems.find? fun w ↦
    decide (w ≤ x) && decide (w ≤ z) &&
      elems.all fun b ↦ !(decide (b ≤ x) && decide (b ≤ z)) || decide (b ≤ w)

/-- `computeGlb` returns `some w` iff `w` is the greatest lower bound of `{x, z}`. -/
theorem isGLB_iff_computeGlb_eq_some {P : Type*} [PartialOrder P]
    [DecidableRel (· ≤ · : P → P → Prop)] (elems : List P) (helems : ∀ x : P, x ∈ elems)
    (x z w : P) :
    IsGLB ({x, z} : Set P) w ↔ computeGlb elems x z = some w := by
  rw [isGLB_pair_iff_dec, computeGlb]
  split_ifs with hxz hzx
  · constructor
    · rintro ⟨⟨hwx, _⟩, hmax⟩
      exact congrArg some (le_antisymm (hmax x le_rfl hxz) hwx)
    · intro hw
      obtain rfl := Option.some.inj hw
      exact ⟨⟨le_rfl, hxz⟩, fun _ hbx _ ↦ hbx⟩
  · constructor
    · rintro ⟨⟨_, hwz⟩, hmax⟩
      exact congrArg some (le_antisymm (hmax z hzx le_rfl) hwz)
    · intro hw
      obtain rfl := Option.some.inj hw
      exact ⟨⟨hzx, le_rfl⟩, fun _ _ hbz ↦ hbz⟩
  · let p : P → Bool := fun u ↦
      decide (u ≤ x) && decide (u ≤ z) &&
        elems.all fun b ↦ !(decide (b ≤ x) && decide (b ≤ z)) || decide (b ≤ u)
    have hp_iff : ∀ u : P, p u = true ↔
        (u ≤ x ∧ u ≤ z) ∧ ∀ b : P, b ≤ x → b ≤ z → b ≤ u := by
      intro u
      simp only [p, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      refine and_congr_right fun _ ↦ ⟨fun h b hbx hbz ↦ ?_, fun h b _ ↦ ?_⟩
      · rcases h b (helems b) with (hnot | hnot) | hbu
        · exact False.elim (hnot hbx)
        · exact False.elim (hnot hbz)
        · exact hbu
      · by_cases hbx : b ≤ x <;> by_cases hbz : b ≤ z
        · exact Or.inr (h b hbx hbz)
        · exact Or.inl (Or.inr hbz)
        · exact Or.inl (Or.inl hbx)
        · exact Or.inl (Or.inl hbx)
    constructor
    · intro hw
      have hpw : p w = true := (hp_iff w).mpr hw
      cases hfind : elems.find? p with
      | none =>
        have hnone := List.find?_eq_none.mp hfind w (helems w)
        rw [hpw] at hnone
        exact absurd hnone (by decide)
      | some u =>
        have hu : (u ≤ x ∧ u ≤ z) ∧ ∀ b : P, b ≤ x → b ≤ z → b ≤ u :=
          (hp_iff u).mp (List.find?_some hfind)
        exact congrArg some (le_antisymm (hw.2 u hu.1.1 hu.1.2) (hu.2 w hw.1.1 hw.1.2))
    · intro hfind
      exact (hp_iff w).mp (List.find?_some hfind)

/-- Candidate `(u, v)` witness for two-step chain bounding when `x, y, z` form a chain. -/
def computeChainWit {P : Type*} [PartialOrder P] [DecidableRel (· ≤ · : P → P → Prop)]
    (x y z : P) : P × P :=
  let u := if x ≤ y then (if x ≤ z then x else z) else (if y ≤ z then y else z)
  let v := if x ≤ y then (if y ≤ z then z else y) else (if x ≤ z then z else x)
  (u, v)

/-- Candidate `(z, u)` witness for common-bound extension when `x` and `y` are comparable. -/
def computePairWit {P : Type*} [PartialOrder P] [DecidableRel (· ≤ · : P → P → Prop)]
    (x y : P) : P × P :=
  if x ≤ y then (x, y) else (y, x)

/-- List of all `relb`-related pairs `(x, y)` drawn from `elems`. -/
def relPairsList {P : Type*} (elems : List P) (relb : P → P → Bool) : List (P × P) :=
  elems.flatMap fun x ↦ (elems.filter fun y ↦ relb x y).map fun y ↦ (x, y)

private lemma mem_relPairsList {P : Type*} {elems : List P} (helems : ∀ x : P, x ∈ elems)
    {relb : P → P → Bool} {x y : P} (hxy : relb x y = true) :
    (x, y) ∈ relPairsList elems relb :=
  List.mem_flatMap.mpr
    ⟨x, helems x, List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨helems y, hxy⟩, rfl⟩⟩

/-- Boolean check for binary join compatibility on a finite poset. -/
def lubCompatCheck {P : Type*}
    (elems : List P) (relb : P → P → Bool) (lub : P → P → Option P) : Bool :=
  let pairs := relPairsList elems relb
  pairs.all fun p ↦
    pairs.all fun q ↦
      match lub p.1 q.1, lub p.2 q.2 with
      | some w₁, some w₂ => relb w₁ w₂
      | _, _ => true

private lemma lubCompat_of_check {P : Type*} {elems : List P} (helems : ∀ x : P, x ∈ elems)
    {relb : P → P → Bool} {lub : P → P → Option P}
    (h : lubCompatCheck elems relb lub = true)
    {x y z u : P} (hxy : relb x y = true) (hzu : relb z u = true) :
    (match lub x z, lub y u with
     | some w₁, some w₂ => relb w₁ w₂
     | _, _ => true) = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h (x, y) (mem_relPairsList helems hxy))
    (z, u) (mem_relPairsList helems hzu)

/-- Boolean check for binary meet compatibility on a finite poset. -/
def glbCompatCheck {P : Type*}
    (elems : List P) (relb : P → P → Bool) (glb : P → P → Option P) : Bool :=
  let pairs := relPairsList elems relb
  pairs.all fun p ↦
    pairs.all fun q ↦
      match glb p.1 q.1, glb p.2 q.2 with
      | some w₁, some w₂ => relb w₁ w₂
      | _, _ => true

private lemma glbCompat_of_check {P : Type*} {elems : List P} (helems : ∀ x : P, x ∈ elems)
    {relb : P → P → Bool} {glb : P → P → Option P}
    (h : glbCompatCheck elems relb glb = true)
    {x y z u : P} (hxy : relb x y = true) (hzu : relb z u = true) :
    (match glb x z, glb y u with
     | some w₁, some w₂ => relb w₁ w₂
     | _, _ => true) = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h (x, y) (mem_relPairsList helems hxy))
    (z, u) (mem_relPairsList helems hzu)

/-- Boolean check for two-step chain bounding on a finite poset. -/
def chainBoundCheck {P : Type*} [PartialOrder P] [DecidableRel (· ≤ · : P → P → Prop)]
    (elems : List P) (relb : P → P → Bool) (chainWit : P → P → P → P × P) : Bool :=
  let pairs := relPairsList elems relb
  pairs.all fun p ↦
    (elems.filter fun z ↦ relb p.2 z).all fun z ↦
      let uv := chainWit p.1 p.2 z
      decide (uv.1 ≤ p.1) && decide (uv.1 ≤ p.2) && decide (uv.1 ≤ z) &&
        decide (p.1 ≤ uv.2) && decide (p.2 ≤ uv.2) && decide (z ≤ uv.2) &&
        relb uv.1 p.2 && relb p.2 uv.2

private lemma chainBound_of_check {P : Type*} [PartialOrder P]
    [DecidableRel (· ≤ · : P → P → Prop)] {elems : List P} (helems : ∀ x : P, x ∈ elems)
    {relb : P → P → Bool} {chainWit : P → P → P → P × P}
    (h : chainBoundCheck elems relb chainWit = true)
    {x y z : P} (hxy : relb x y = true) (hyz : relb y z = true) :
    let uv := chainWit x y z
    uv.1 ≤ x ∧ uv.1 ≤ y ∧ uv.1 ≤ z ∧ x ≤ uv.2 ∧ y ≤ uv.2 ∧ z ≤ uv.2 ∧
      relb uv.1 y = true ∧ relb y uv.2 = true := by
  have hz := List.all_eq_true.mp
    (List.all_eq_true.mp h (x, y) (mem_relPairsList helems hxy))
    z (List.mem_filter.mpr ⟨helems z, hyz⟩)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
  rcases hz with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Boolean check for common-bound extension on a finite poset. -/
def pairBoundCheck {P : Type*} [PartialOrder P] [DecidableRel (· ≤ · : P → P → Prop)]
    (elems : List P) (relb : P → P → Bool) (pairWit : P → P → P × P) : Bool :=
  let pairs := relPairsList elems relb
  pairs.all fun p ↦
    let zu := pairWit p.1 p.2
    relb zu.1 zu.2 &&
      decide (zu.1 ≤ p.1) && decide (zu.1 ≤ p.2) &&
      decide (p.1 ≤ zu.2) && decide (p.2 ≤ zu.2) &&
      elems.all fun v ↦ !(relb v p.1 && relb v p.2) || (relb v zu.1 && relb v zu.2)

private lemma pairBound_of_check {P : Type*} [PartialOrder P]
    [DecidableRel (· ≤ · : P → P → Prop)] {elems : List P} (helems : ∀ x : P, x ∈ elems)
    {relb : P → P → Bool} {pairWit : P → P → P × P}
    (h : pairBoundCheck elems relb pairWit = true)
    {x y : P} (hxy : relb x y = true) :
    let zu := pairWit x y
    relb zu.1 zu.2 = true ∧ zu.1 ≤ x ∧ zu.1 ≤ y ∧ x ≤ zu.2 ∧ y ≤ zu.2 ∧
      ∀ v : P, relb v x = true → relb v y = true →
        relb v zu.1 = true ∧ relb v zu.2 = true := by
  have hp := List.all_eq_true.mp h (x, y) (mem_relPairsList helems hxy)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  rcases hp with ⟨⟨⟨⟨⟨hzu, h1⟩, h2⟩, h3⟩, h4⟩, hv⟩
  refine ⟨hzu, h1, h2, h3, h4, fun v hvx hvy ↦ ?_⟩
  have hvp := List.all_eq_true.mp hv v (helems v)
  rw [hvx, hvy] at hvp
  simpa only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true] using hvp

private def toleranceOfBool {P : Type*} [PartialOrder P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    (elems : List P) (helems : ∀ x : P, x ∈ elems)
    (rel : P → P → Prop) (relb : P → P → Bool)
    (hrel : ∀ x y : P, rel x y ↔ relb x y = true)
    (hrefl : (elems.all fun x ↦ relb x x) = true)
    (hsymm : (elems.all fun x ↦ elems.all fun y ↦ !relb x y || relb y x) = true)
    (lub : P → P → Option P) (hlub : ∀ x z w : P, IsLUB {x, z} w ↔ lub x z = some w)
    (glb : P → P → Option P) (hglb : ∀ x z w : P, IsGLB {x, z} w ↔ glb x z = some w)
    (chainWit : P → P → P → P × P) (pairWit : P → P → P × P)
    (hlub_compat : lubCompatCheck elems relb lub = true)
    (hglb_compat : glbCompatCheck elems relb glb = true)
    (hchain : chainBoundCheck elems relb chainWit = true)
    (hpair : pairBoundCheck elems relb pairWit = true) : Tolerance P :=
  Order.Tolerance.mk
    rel
    (fun x ↦ (hrel x x).mpr (List.all_eq_true.mp hrefl x (helems x)))
    (fun {x y} h ↦ by
      have hs := List.all_eq_true.mp (List.all_eq_true.mp hsymm x (helems x)) y (helems y)
      rw [(hrel x y).mp h] at hs
      exact (hrel y x).mpr (by simpa only [Bool.not_true, Bool.false_or] using hs))
    (fun {x y z u w₁ w₂} hxy hzu hw₁ hw₂ ↦ by
      have h := lubCompat_of_check helems hlub_compat ((hrel x y).mp hxy) ((hrel z u).mp hzu)
      rw [(hlub x z w₁).mp hw₁, (hlub y u w₂).mp hw₂] at h
      exact (hrel w₁ w₂).mpr h)
    (fun {x y z u w₁ w₂} hxy hzu hw₁ hw₂ ↦ by
      have h := glbCompat_of_check helems hglb_compat ((hrel x y).mp hxy) ((hrel z u).mp hzu)
      rw [(hglb x z w₁).mp hw₁, (hglb y u w₂).mp hw₂] at h
      exact (hrel w₁ w₂).mpr h)
    (fun _ {x y z} hxy hyz ↦ by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
        chainBound_of_check helems hchain ((hrel x y).mp hxy) ((hrel y z).mp hyz)
      exact ⟨(chainWit x y z).1, (chainWit x y z).2, h1, h2, h3, h4, h5, h6,
        (hrel _ y).mpr h7, (hrel y _).mpr h8⟩)
    (fun _ {x y} hxy ↦ by
      obtain ⟨hzu, h1, h2, h3, h4, hv⟩ := pairBound_of_check helems hpair ((hrel x y).mp hxy)
      refine ⟨(pairWit x y).1, (pairWit x y).2, (hrel _ _).mpr hzu, h1, h2, h3, h4,
        fun v hvx hvy ↦ ?_⟩
      obtain ⟨hv1, hv2⟩ := hv v ((hrel v x).mp hvx) ((hrel v y).mp hvy)
      exact ⟨(hrel v _).mpr hv1, (hrel v _).mpr hv2⟩)

/-- Conjunction of the six poset tolerance axioms for an unbundled relation `rel`. -/
def IsToleranceRel {P : Type*} [PartialOrder P] (rel : P → P → Prop) : Prop :=
  (∀ x : P, rel x x) ∧
  (∀ {x y : P}, rel x y → rel y x) ∧
  (∀ {x y z u w₁ w₂ : P}, rel x y → rel z u → IsLUB {x, z} w₁ → IsLUB {y, u} w₂ →
    rel w₁ w₂) ∧
  (∀ {x y z u w₁ w₂ : P}, rel x y → rel z u → IsGLB {x, z} w₁ → IsGLB {y, u} w₂ →
    rel w₁ w₂) ∧
  ((∃ a b : P, ¬ rel a b) → ∀ {x y z : P}, rel x y → rel y z →
    ∃ u v : P, u ≤ x ∧ u ≤ y ∧ u ≤ z ∧ x ≤ v ∧ y ≤ v ∧ z ≤ v ∧ rel u y ∧ rel y v) ∧
  ((∃ a b : P, ¬ rel a b) → ∀ {x y : P}, rel x y →
    ∃ z u : P, rel z u ∧ z ≤ x ∧ z ≤ y ∧ x ≤ u ∧ y ≤ u ∧
      ∀ v : P, rel v x → rel v y → rel v z ∧ rel v u)

/-- Soundness of boolean tolerance verification on a finite poset. -/
theorem toleranceOfBool_valid {P : Type*} [PartialOrder P]
    [DecidableRel (· ≤ · : P → P → Prop)]
    (elems : List P) (helems : ∀ x : P, x ∈ elems)
    (rel : P → P → Prop) (relb : P → P → Bool)
    (hrel : ∀ x y : P, rel x y ↔ relb x y = true)
    (hrefl : (elems.all fun x ↦ relb x x) = true)
    (hsymm : (elems.all fun x ↦ elems.all fun y ↦ !relb x y || relb y x) = true)
    (lub : P → P → Option P) (hlub : ∀ x z w : P, IsLUB {x, z} w ↔ lub x z = some w)
    (glb : P → P → Option P) (hglb : ∀ x z w : P, IsGLB {x, z} w ↔ glb x z = some w)
    (chainWit : P → P → P → P × P) (pairWit : P → P → P × P)
    (hlub_compat : lubCompatCheck elems relb lub = true)
    (hglb_compat : glbCompatCheck elems relb glb = true)
    (hchain : chainBoundCheck elems relb chainWit = true)
    (hpair : pairBoundCheck elems relb pairWit = true) : IsToleranceRel rel :=
  let t := toleranceOfBool elems helems rel relb hrel hrefl hsymm lub hlub glb hglb
    chainWit pairWit hlub_compat hglb_compat hchain hpair
  ⟨t.refl, t.symm, t.lub_compat, t.glb_compat, t.chain_bound, t.pair_bound⟩

/-- Boolean check that a relation is covered by pairwise maximal two-element blocks. -/
def twoUniformCheck {P : Type*} [DecidableEq P]
    (elems : List P) (relb : P → P → Bool) (blocks : List (P × P)) : Bool :=
  (blocks.all fun p ↦ decide (p.1 ≠ p.2) && relb p.1 p.2) &&
  (elems.all fun x ↦ elems.all fun y ↦
    !relb x y || blocks.any fun p ↦
      (decide (x = p.1) || decide (x = p.2)) && (decide (y = p.1) || decide (y = p.2))) &&
  (blocks.all fun p ↦ elems.all fun z ↦
    !(relb p.1 z && relb p.2 z) || (decide (z = p.1) || decide (z = p.2)))

private lemma twoUniform_of_check {P : Type*} [DecidableEq P]
    {elems : List P} (helems : ∀ x : P, x ∈ elems)
    {relb : P → P → Bool} {blocks : List (P × P)}
    (h : twoUniformCheck elems relb blocks = true) :
    (∀ p ∈ blocks, p.1 ≠ p.2 ∧ relb p.1 p.2 = true) ∧
    (∀ x y : P, relb x y = true →
      ∃ p ∈ blocks, (x = p.1 ∨ x = p.2) ∧ (y = p.1 ∨ y = p.2)) ∧
    (∀ p ∈ blocks, ∀ z : P, relb p.1 z = true → relb p.2 z = true → z = p.1 ∨ z = p.2) := by
  simp only [twoUniformCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq] at h
  rcases h with ⟨⟨h1, h2⟩, h3⟩
  refine ⟨fun p hp ↦ h1 p hp, fun x y hxy ↦ ?_, fun p hp z hp1z hp2z ↦ ?_⟩
  · rcases h2 x (helems x) y (helems y) with hnot | ⟨p, hp, hx, hy⟩
    · exact False.elim (Bool.noConfusion (hnot.symm.trans hxy))
    · exact ⟨p, hp, hx, hy⟩
  · rcases h3 p hp z (helems z) with (hnot | hnot) | hz
    · exact False.elim (Bool.noConfusion (hnot.symm.trans hp1z))
    · exact False.elim (Bool.noConfusion (hnot.symm.trans hp2z))
    · exact hz

/-- Soundness of `twoUniformCheck`: a tolerance passing the check is `2`-uniform. -/
theorem isTwoUniformOfBlocks {P : Type*} [DecidableEq P] [PartialOrder P]
    (elems : List P) (helems : ∀ x : P, x ∈ elems)
    (T : Tolerance P) (relb : P → P → Bool) (hrel : ∀ x y : P, T x y ↔ relb x y = true)
    (x₀ : P) (blocks : List (P × P)) (hcheck : twoUniformCheck elems relb blocks = true) :
    T.IsTwoUniform := by
  obtain ⟨h1, h2, h3⟩ := twoUniform_of_check helems hcheck
  intro B hB
  have hB_nonempty : ∃ x : P, x ∈ B := by
    by_contra! hB_empty
    have hsub : B ⊆ ({x₀} : Set P) := fun x hx ↦ False.elim (hB_empty x hx)
    have hrel0 : ∀ u ∈ ({x₀} : Set P), ∀ v ∈ ({x₀} : Set P), T u v := by
      intro u hu v hv
      rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv]
      exact T.refl x₀
    have heq : B = {x₀} := hB.eq_of_subset hrel0 hsub
    exact hB_empty x₀ (heq ▸ Set.mem_singleton x₀)
  obtain ⟨x, hxB⟩ := hB_nonempty
  have hB_two : ∃ y : P, y ∈ B ∧ y ≠ x := by
    by_contra! hsingle
    obtain ⟨p, hp, hx_or, _⟩ := h2 x x ((hrel x x).mp (T.refl x))
    obtain ⟨hpne, hprel⟩ := h1 p hp
    have hprelT : T p.1 p.2 := (hrel p.1 p.2).mpr hprel
    have hsub : B ⊆ ({p.1, p.2} : Set P) := by
      intro y hy
      rw [hsingle y hy]
      rcases hx_or with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    have hrelp : ∀ u ∈ ({p.1, p.2} : Set P), ∀ v ∈ ({p.1, p.2} : Set P), T u v := by
      intro u hu v hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact T.refl _
      · exact hprelT
      · exact T.symm hprelT
      · exact T.refl _
    have heq : B = {p.1, p.2} := hB.eq_of_subset hrelp hsub
    have hp1 : p.1 = x := hsingle p.1 (heq ▸ Set.mem_insert _ _)
    have hp2 : p.2 = x := hsingle p.2 (heq ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))
    exact hpne (hp1.trans hp2.symm)
  obtain ⟨y, hyB, hyx⟩ := hB_two
  obtain ⟨p, hp, hx_or, hy_or⟩ := h2 x y ((hrel x y).mp (hB.rel hxB hyB))
  obtain ⟨hpne, _⟩ := h1 p hp
  have hp1B : p.1 ∈ B := by
    rcases hx_or with rfl | rfl
    · exact hxB
    · rcases hy_or with rfl | rfl
      · exact hyB
      · exact False.elim (hyx rfl)
  have hp2B : p.2 ∈ B := by
    rcases hy_or with rfl | rfl
    · rcases hx_or with rfl | rfl
      · exact False.elim (hyx rfl)
      · exact hxB
    · exact hyB
  have heq : B = ({p.1, p.2} : Set P) := by
    ext z
    constructor
    · intro hzB
      rcases h3 p hp z ((hrel p.1 z).mp (hB.rel hp1B hzB))
          ((hrel p.2 z).mp (hB.rel hp2B hzB)) with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · rintro (rfl | rfl)
      · exact hp1B
      · exact hp2B
  rw [heq, Set.ncard_pair hpne]

/-- Boolean membership of `(x, y)` in `{a, b}^2`. -/
def inPair {P : Type*} [DecidableEq P] (a b x y : P) : Bool :=
  (decide (x = a) || decide (x = b)) && (decide (y = a) || decide (y = b))

end Papers.arxiv_2402_09496
