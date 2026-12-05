module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Anita Pasotti, "More Heffter
   Spaces via finite fields", arXiv:2408.12412, https://arxiv.org/abs/2408.12412. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marco Buratti and Anita Pasotti,
"More Heffter Spaces via finite fields", arXiv:2408.12412 (v1),
https://arxiv.org/abs/2408.12412. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2408_12412/README.md.
-/

public import PaperLib.Combinatorics.Configuration.Tactical
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Tactic.Positivity

/-!
# Foundations of Resolvable Configurations, Half-Sets, Heffter Spaces, and Heffter Systems

Foundational definitions and structural lemmas from Section 1 (`\section{Introduction}`) of
Marco Buratti and Anita Pasotti, *More Heffter Spaces via finite fields* (`arXiv:2408.12412v1`).

## Main declarations

- **Configurations, resolutions, and automorphisms (`IncidenceConfig`)**: `subtypeMembership`,
  `IsPartialLinearSpace`, `IsConfig`, `IsConfig.mul_eq_mul`, `IsParallelClass`,
  `existsUnique_mem_of_isParallelClass`, `IsParallelClass.card_mul_eq_card`,
  `IsParallelClass.dvd_card`, `IsResolution`, `IsResolution.isConfig`,
  `IsResolution.dvd_card_of_pos`, `pointPerm`, `permBlock`, `permClass`, `permResolution`,
  `IsResolvableAut`, `resolvableAutSubgroup`, `IsPointSemiregular`.
- **Half-sets and simple orderings (`HalfSet`)**: `HalfSet.IsHalfSet`,
  `HalfSet.IsHalfSet.natCard_eq`, `HalfSet.IsHalfSet.odd_natCard`,
  `HalfSet.IsHalfSet.card_eq`, `HalfSet.not_exists_isHalfSet_of_even`,
  `HalfSet.IsSimpleBlock`, `HalfSet.isSimpleBlock_iff_of_card_eq`.
- **Heffter spaces and systems (`HeffterSpace`, `HeffterSystem`)**: `HeffterSpace`,
  `HeffterSpace.isConfig`, `HeffterSpace.card_blocks_mul_eq`, `HeffterSpace.dvd_of_pos`,
  `HeffterSpace.natCard_group`, `HeffterSpace.IsSimple`, `HeffterSpace.three_le_of_pos`,
  `HeffterSpace.isEmpty_of_lt_three`, `HeffterSpace.density`, `HeffterSpace.density_le_one`,
  `HeffterSystem`, `HeffterSystem.equivHeffterSpaceOne`, `HeffterSystem.Orthogonal`,
  `HeffterSpace.systems`, `HeffterSpace.toOrthogonalSystems`,
  `HeffterSystem.exists_heffterSpace_of_pairwise_orthogonal`,
  `HeffterSystem.nonempty_heffterSpace_iff_exists_orthogonal`,
  `HeffterSpace.zmodSevenHeffterSpace`, `HeffterSpace.isSimple_zmodSevenHeffterSpace`.

## Source correspondence

- Section 1 (`\section{Introduction}`), lines 88–162 of
  `main.tex` (`arXiv:2408.12412v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_12412

/-! ### 1. Point-block incidence configurations, resolutions, and automorphisms -/

namespace IncidenceConfig
section IncidenceDefs
variable {P : Type*}

/-- Canonical point-block incidence between point subtype `↥V` and block subtype `↥ℬ`. -/
@[instance_reducible]
def subtypeMembership (V : Finset P) (ℬ : Finset (Finset P)) : Membership ↥V ↥ℬ :=
  ⟨fun B x ↦ x.1 ∈ B.1⟩
lemma subtypeMembership_def (V : Finset P) (ℬ : Finset (Finset P)) :
    subtypeMembership V ℬ = ⟨fun B x ↦ x.1 ∈ B.1⟩ := rfl

/-- A point-block incidence structure `(V, ℬ)` is a *partial linear space* if every block is a
subset of `V` and any two distinct points of `V` lie in at most one block of `ℬ`. -/
def IsPartialLinearSpace (V : Finset P) (ℬ : Finset (Finset P)) : Prop :=
  (∀ B ∈ ℬ, (B : Set P) ⊆ (V : Set P)) ∧
    ∀ ⦃x y : P⦄, x ∈ V → y ∈ V → x ≠ y → ∀ ⦃B₁ B₂ : Finset P⦄,
      B₁ ∈ ℬ → B₂ ∈ ℬ → x ∈ B₁ → y ∈ B₁ → x ∈ B₂ → y ∈ B₂ → B₁ = B₂
lemma isPartialLinearSpace_def (V : Finset P) (ℬ : Finset (Finset P)) :
    IsPartialLinearSpace V ℬ = ((∀ B ∈ ℬ, (B : Set P) ⊆ (V : Set P)) ∧
      ∀ ⦃x y : P⦄, x ∈ V → y ∈ V → x ≠ y → ∀ ⦃B₁ B₂ : Finset P⦄,
        B₁ ∈ ℬ → B₂ ∈ ℬ → x ∈ B₁ → y ∈ B₁ → x ∈ B₂ → y ∈ B₂ → B₁ = B₂) := rfl
@[simp, grind =] lemma isPartialLinearSpace_iff {V : Finset P} {ℬ : Finset (Finset P)} :
    IsPartialLinearSpace V ℬ ↔ (∀ B ∈ ℬ, (B : Set P) ⊆ (V : Set P)) ∧
      ∀ ⦃x y : P⦄, x ∈ V → y ∈ V → x ≠ y → ∀ ⦃B₁ B₂ : Finset P⦄,
        B₁ ∈ ℬ → B₂ ∈ ℬ → x ∈ B₁ → y ∈ B₁ → x ∈ B₂ → y ∈ B₂ → B₁ = B₂ := Iff.rfl
/-- In a partial linear space `(V, ℬ)`, two blocks containing two distinct points coincide. -/
lemma IsPartialLinearSpace.eq_of_mem {V : Finset P} {ℬ : Finset (Finset P)}
    (h : IsPartialLinearSpace V ℬ) {x y : P} (hxy : x ≠ y) {B₁ B₂ : Finset P}
    (hB₁ : B₁ ∈ ℬ) (hB₂ : B₂ ∈ ℬ) (hx₁ : x ∈ B₁) (hy₁ : y ∈ B₁)
    (hx₂ : x ∈ B₂) (hy₂ : y ∈ B₂) : B₁ = B₂ :=
  h.2 (h.1 B₁ hB₁ hx₁) (h.1 B₁ hB₁ hy₁) hxy hB₁ hB₂ hx₁ hy₁ hx₂ hy₂
/-- A partial linear space `(V, ℬ)` induces `Configuration.PartialLinear ↥V ↥ℬ`. -/
lemma IsPartialLinearSpace.partialLinear {V : Finset P} {ℬ : Finset (Finset P)}
    (h : IsPartialLinearSpace V ℬ) : @Configuration.PartialLinear ↥V ↥ℬ (subtypeMembership V ℬ) :=
  let _ : Membership ↥V ↥ℬ := subtypeMembership V ℬ
  ⟨fun {p₁ p₂ l₁ l₂} h₁₁ h₂₁ h₁₂ h₂₂ ↦ (eq_or_ne p₁ p₂).elim (Or.inl ·) fun hne ↦
    Or.inr (Subtype.ext (h.2 p₁.2 p₂.2 (Subtype.coe_ne_coe.mpr hne) l₁.2 l₂.2 h₁₁ h₂₁ h₁₂ h₂₂))⟩
/-- Equivalence between `IsPartialLinearSpace V ℬ` and `Configuration.PartialLinear ↥V ↥ℬ`. -/
lemma isPartialLinearSpace_iff_partialLinear {V : Finset P} {ℬ : Finset (Finset P)} :
    IsPartialLinearSpace V ℬ ↔ (∀ B ∈ ℬ, (B : Set P) ⊆ (V : Set P)) ∧
      @Configuration.PartialLinear ↥V ↥ℬ (subtypeMembership V ℬ) := by
  let _ : Membership ↥V ↥ℬ := subtypeMembership V ℬ
  refine ⟨fun h ↦ ⟨h.1, h.partialLinear⟩, fun ⟨hsub, hpl⟩ ↦ ⟨hsub, fun x y hx hy hne _ _ h₁ h₂
    hx₁ hy₁ hx₂ hy₂ ↦ congrArg Subtype.val (@Configuration.PartialLinear.eq_of_ne_point ↥V ↥ℬ _ hpl
      ⟨x, hx⟩ ⟨y, hy⟩ ⟨_, h₁⟩ ⟨_, h₂⟩ (Subtype.coe_ne_coe.mp hne) hx₁ hy₁ hx₂ hy₂)⟩⟩

/-- A `(v_r, b_k)` *configuration* is a partial linear space `(V, ℬ)` with `v` points, `b`
blocks each of size `k`, such that every point lies in exactly `r` blocks. -/
def IsConfig (V : Finset P) (ℬ : Finset (Finset P)) (v b r k : ℕ) : Prop :=
  V.card = v ∧ ℬ.card = b ∧ IsPartialLinearSpace V ℬ ∧ (∀ B ∈ ℬ, B.card = k) ∧
    ∀ x ∈ V, Set.ncard {B ∈ (ℬ : Set (Finset P)) | x ∈ B} = r
lemma isConfig_def (V : Finset P) (ℬ : Finset (Finset P)) (v b r k : ℕ) :
    IsConfig V ℬ v b r k = (V.card = v ∧ ℬ.card = b ∧ IsPartialLinearSpace V ℬ ∧
      (∀ B ∈ ℬ, B.card = k) ∧ ∀ x ∈ V, Set.ncard {B ∈ (ℬ : Set (Finset P)) | x ∈ B} = r) := rfl
lemma ncard_blocks_mem_eq_card_filter [DecidableEq P] (ℬ : Finset (Finset P)) (x : P) :
    Set.ncard {B ∈ (ℬ : Set (Finset P)) | x ∈ B} = (ℬ.filter (x ∈ ·)).card := by
  have hset : {B ∈ (ℬ : Set (Finset P)) | x ∈ B} =
      ((ℬ.filter (x ∈ ·) : Finset (Finset P)) : Set (Finset P)) := by ext B; simp
  rw [hset, Set.ncard_coe_finset]
@[simp, grind =] lemma isConfig_iff [DecidableEq P] {V : Finset P} {ℬ : Finset (Finset P)}
    {v b r k : ℕ} : IsConfig V ℬ v b r k ↔ V.card = v ∧ ℬ.card = b ∧ IsPartialLinearSpace V ℬ ∧
      (∀ B ∈ ℬ, B.card = k) ∧ ∀ x ∈ V, (ℬ.filter (x ∈ ·)).card = r := by
  simp only [isConfig_def, ncard_blocks_mem_eq_card_filter]
lemma IsConfig.card_filter_mem_eq [DecidableEq P] {V : Finset P} {ℬ : Finset (Finset P)}
    {v b r k : ℕ} (h : IsConfig V ℬ v b r k) {x : P} (hx : x ∈ V) :
    (ℬ.filter (x ∈ ·)).card = r := (isConfig_iff.mp h).2.2.2.2 x hx
private lemma lineCount_subtype_eq {V : Finset P} {ℬ : Finset (Finset P)} (p : ↥V) :
    @Configuration.lineCount ↥V ↥ℬ (subtypeMembership V ℬ) p =
      Set.ncard {B ∈ (ℬ : Set (Finset P)) | p.1 ∈ B} := by
  let _ : Membership ↥V ↥ℬ := subtypeMembership V ℬ
  rw [Configuration.lineCount,
    Nat.card_congr (α := {B : ↥ℬ // p ∈ B}) (β := ↥{B ∈ (ℬ : Set (Finset P)) | p.1 ∈ B})
      ⟨fun B ↦ ⟨B.1.1, B.1.2, B.2⟩, fun B ↦ ⟨⟨B.1, B.2.1⟩, B.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩]
  exact Nat.card_coe_set_eq _
private lemma pointCount_subtype_eq {V : Finset P} {ℬ : Finset (Finset P)}
    (hsub : ∀ B ∈ ℬ, (B : Set P) ⊆ (V : Set P)) (B : ↥ℬ) :
    @Configuration.pointCount ↥V ↥ℬ (subtypeMembership V ℬ) B = B.1.card := by
  let _ : Membership ↥V ↥ℬ := subtypeMembership V ℬ
  rw [Configuration.pointCount, Nat.card_congr (α := {p : ↥V // p ∈ B}) (β := ↥(B.1 : Set P))
    ⟨fun p ↦ ⟨p.1.1, p.2⟩, fun p ↦ ⟨⟨p.1, hsub B.1 B.2 p.2⟩, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    Nat.card_coe_set_eq, Set.ncard_coe_finset]
/-- A `(v_r, b_k)` configuration `(V, ℬ)` induces `Configuration.IsTactical ↥V ↥ℬ r k`. -/
lemma IsConfig.isTactical {V : Finset P} {ℬ : Finset (Finset P)} {v b r k : ℕ}
    (h : IsConfig V ℬ v b r k) : @Configuration.IsTactical ↥V ↥ℬ (subtypeMembership V ℬ) r k :=
  let _ : Membership ↥V ↥ℬ := subtypeMembership V ℬ
  { lineCount_eq := fun p ↦ (lineCount_subtype_eq p).trans (h.2.2.2.2 p.1 p.2)
    pointCount_eq := fun B ↦ (pointCount_subtype_eq h.2.2.1.1 B).trans (h.2.2.2.1 B.1 B.2) }
/-- Equivalence between `IsConfig V ℬ v b r k` and `Configuration.IsTactical ↥V ↥ℬ r k`. -/
lemma isConfig_iff_isTactical {V : Finset P} {ℬ : Finset (Finset P)} {v b r k : ℕ} :
    IsConfig V ℬ v b r k ↔ V.card = v ∧ ℬ.card = b ∧ IsPartialLinearSpace V ℬ ∧
      @Configuration.IsTactical ↥V ↥ℬ (subtypeMembership V ℬ) r k := by
  let _ : Membership ↥V ↥ℬ := subtypeMembership V ℬ
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.isTactical⟩, fun ⟨hv, hb, hpls, htac⟩ ↦
    ⟨hv, hb, hpls, fun B hB ↦ ?_, fun x hx ↦ ?_⟩⟩
  · have hpc := @Configuration.IsLineRegular.pointCount_eq ↥V ↥ℬ _ k htac.toIsLineRegular ⟨B, hB⟩
    rwa [pointCount_subtype_eq hpls.1 ⟨B, hB⟩] at hpc
  · have hlc := @Configuration.IsPointRegular.lineCount_eq ↥V ↥ℬ _ r htac.toIsPointRegular ⟨x, hx⟩
    rwa [lineCount_subtype_eq ⟨x, hx⟩] at hlc
/-- Double-counting identity for a `(v_r, b_k)` configuration: `v * r = b * k`. -/
theorem IsConfig.mul_eq_mul {V : Finset P} {ℬ : Finset (Finset P)} {v b r k : ℕ}
    (h : IsConfig V ℬ v b r k) : v * r = b * k := by
  let _ : Membership ↥V ↥ℬ := subtypeMembership V ℬ
  have htac : Configuration.IsTactical ↥V ↥ℬ r k := h.isTactical
  have hdc := @Configuration.IsTactical.card_points_mul_eq_card_lines_mul ↥V ↥ℬ _ r k _ _ htac
  have hV : Nat.card ↥V = V.card := by rw [← Set.ncard_coe_finset V, ← Nat.card_coe_set_eq]; rfl
  have hB : Nat.card ↥ℬ = ℬ.card := by rw [← Set.ncard_coe_finset ℬ, ← Nat.card_coe_set_eq]; rfl
  rwa [hV, hB, h.1, h.2.1] at hdc

/-- A *parallel class* `C` of `(V, ℬ)` is a subfamily of nonempty pairwise disjoint blocks of `ℬ`
that partitions `V`. -/
def IsParallelClass (V : Finset P) (ℬ C : Finset (Finset P)) : Prop :=
  (C : Set (Finset P)) ⊆ (ℬ : Set (Finset P)) ∧ (∀ B ∈ C, B.Nonempty) ∧
    (C : Set (Finset P)).PairwiseDisjoint (fun B ↦ (B : Set P)) ∧
    (⋃ B ∈ (C : Set (Finset P)), (B : Set P)) = (V : Set P)
lemma isParallelClass_def (V : Finset P) (ℬ C : Finset (Finset P)) :
    IsParallelClass V ℬ C = ((C : Set (Finset P)) ⊆ (ℬ : Set (Finset P)) ∧
      (∀ B ∈ C, B.Nonempty) ∧ (C : Set (Finset P)).PairwiseDisjoint (fun B ↦ (B : Set P)) ∧
      (⋃ B ∈ (C : Set (Finset P)), (B : Set P)) = (V : Set P)) := rfl
@[simp, grind =] lemma isParallelClass_iff {V : Finset P} {ℬ C : Finset (Finset P)} :
    IsParallelClass V ℬ C ↔ (C : Set (Finset P)) ⊆ (ℬ : Set (Finset P)) ∧
      (∀ B ∈ C, B.Nonempty) ∧ (C : Set (Finset P)).PairwiseDisjoint (fun B ↦ (B : Set P)) ∧
      (⋃ B ∈ (C : Set (Finset P)), (B : Set P)) = (V : Set P) := Iff.rfl
/-- Every point `x ∈ V` belongs to a unique block of a parallel class `C`. -/
theorem existsUnique_mem_of_isParallelClass {V : Finset P} {ℬ C : Finset (Finset P)}
    (hC : IsParallelClass V ℬ C) {x : P} (hx : x ∈ V) : ∃! B : Finset P, B ∈ C ∧ x ∈ B := by
  have hxU : x ∈ ⋃ B ∈ (C : Set (Finset P)), (B : Set P) := hC.2.2.2.symm ▸ hx
  simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop] at hxU
  obtain ⟨B, hBC, hxB⟩ := hxU
  exact ⟨B, ⟨hBC, hxB⟩, fun B' ⟨hB'C, hxB'⟩ ↦ by_contra fun hne ↦
    (Set.disjoint_left.mp (hC.2.2.1 hB'C hBC hne) hxB') hxB⟩
/-- If all blocks in a parallel class `C` have size `k`, then `C.card * k = V.card`. -/
theorem IsParallelClass.card_mul_eq_card {V : Finset P} {ℬ C : Finset (Finset P)} {k : ℕ}
    (hC : IsParallelClass V ℬ C) (hk : ∀ B ∈ C, B.card = k) : C.card * k = V.card := by
  classical
  have hbi : C.biUnion id = V := by
    ext x; simp only [Finset.mem_biUnion, id_eq]
    simpa only [Set.mem_iUnion, Finset.mem_coe, exists_prop] using Set.ext_iff.mp hC.2.2.2 x
  have hdisj : (C : Set (Finset P)).PairwiseDisjoint id := fun _ h₁ _ h₂ hne ↦
    Finset.disjoint_coe.mp (hC.2.2.1 h₁ h₂ hne)
  rw [← hbi, Finset.card_biUnion hdisj]; simp only [id_eq]
  rw [Finset.sum_congr rfl hk, Finset.sum_const, smul_eq_mul]
/-- If all blocks in a parallel class `C` have size `k`, then `k ∣ V.card`. -/
theorem IsParallelClass.dvd_card {V : Finset P} {ℬ C : Finset (Finset P)} {k : ℕ}
    (hC : IsParallelClass V ℬ C) (hk : ∀ B ∈ C, B.card = k) : k ∣ V.card :=
  ⟨C.card, (hC.card_mul_eq_card hk).symm.trans (mul_comm _ _)⟩

/-- A *resolution* `ℛ` of `(V, ℬ)` with `r` classes is a partition of `ℬ` into `r` nonempty
parallel classes. -/
def IsResolution (V : Finset P) (ℬ : Finset (Finset P))
    (ℛ : Finset (Finset (Finset P))) (r : ℕ) : Prop :=
  ℛ.card = r ∧ (∀ C ∈ ℛ, IsParallelClass V ℬ C ∧ C.Nonempty) ∧
    (ℛ : Set (Finset (Finset P))).PairwiseDisjoint (fun C ↦ (C : Set (Finset P))) ∧
    (⋃ C ∈ (ℛ : Set (Finset (Finset P))), (C : Set (Finset P))) = (ℬ : Set (Finset P))
lemma isResolution_def (V : Finset P) (ℬ : Finset (Finset P))
    (ℛ : Finset (Finset (Finset P))) (r : ℕ) :
    IsResolution V ℬ ℛ r = (ℛ.card = r ∧ (∀ C ∈ ℛ, IsParallelClass V ℬ C ∧ C.Nonempty) ∧
      (ℛ : Set (Finset (Finset P))).PairwiseDisjoint (fun C ↦ (C : Set (Finset P))) ∧
      (⋃ C ∈ (ℛ : Set (Finset (Finset P))), (C : Set (Finset P))) = (ℬ : Set (Finset P))) := rfl
@[simp, grind =] lemma isResolution_iff {V : Finset P} {ℬ : Finset (Finset P)}
    {ℛ : Finset (Finset (Finset P))} {r : ℕ} :
    IsResolution V ℬ ℛ r ↔ ℛ.card = r ∧ (∀ C ∈ ℛ, IsParallelClass V ℬ C ∧ C.Nonempty) ∧
      (ℛ : Set (Finset (Finset P))).PairwiseDisjoint (fun C ↦ (C : Set (Finset P))) ∧
      (⋃ C ∈ (ℛ : Set (Finset (Finset P))), (C : Set (Finset P))) = (ℬ : Set (Finset P)) := Iff.rfl
private noncomputable def blocksThroughEquivResolution {V : Finset P} {ℬ : Finset (Finset P)}
    {ℛ : Finset (Finset (Finset P))} {r : ℕ} (hℛ : IsResolution V ℬ ℛ r)
    {x : P} (hx : x ∈ V) : {B : Finset P // B ∈ ℬ ∧ x ∈ B} ≃ ↥ℛ where
  toFun B :=
    have hex : ∃ C ∈ ℛ, B.1 ∈ C := by simpa [Set.mem_iUnion] using (hℛ.2.2.2.symm ▸ B.2.1 :
      B.1 ∈ ⋃ C ∈ (ℛ : Set (Finset (Finset P))), (C : Set (Finset P)))
    ⟨hex.choose, hex.choose_spec.1⟩
  invFun C :=
    have hex := existsUnique_mem_of_isParallelClass (hℛ.2.1 C.1 C.2).1 hx
    ⟨hex.choose, (hℛ.2.1 C.1 C.2).1.1 hex.choose_spec.1.1, hex.choose_spec.1.2⟩
  left_inv B := Subtype.ext <| by
    have hex : ∃ C ∈ ℛ, B.1 ∈ C := by simpa [Set.mem_iUnion] using (hℛ.2.2.2.symm ▸ B.2.1 :
      B.1 ∈ ⋃ C ∈ (ℛ : Set (Finset (Finset P))), (C : Set (Finset P)))
    exact (existsUnique_mem_of_isParallelClass (hℛ.2.1 _ hex.choose_spec.1).1 hx).unique
      (existsUnique_mem_of_isParallelClass (hℛ.2.1 _ hex.choose_spec.1).1 hx).choose_spec.1
      ⟨hex.choose_spec.2, B.2.2⟩
  right_inv C := Subtype.ext <| by
    have huniq := existsUnique_mem_of_isParallelClass (hℛ.2.1 C.1 C.2).1 hx
    have hex : ∃ C' ∈ ℛ, huniq.choose ∈ C' := by simpa [Set.mem_iUnion] using
      (hℛ.2.2.2.symm ▸ (hℛ.2.1 C.1 C.2).1.1 huniq.choose_spec.1.1 :
        huniq.choose ∈ ⋃ C' ∈ (ℛ : Set (Finset (Finset P))), (C' : Set (Finset P)))
    exact by_contra fun hne ↦ (Set.disjoint_left.mp (hℛ.2.2.1 hex.choose_spec.1 C.2 hne)
      hex.choose_spec.2) huniq.choose_spec.1.1
/-- A resolvable partial linear space with uniform block size `k` and `r` parallel classes is a
`(v_r, b_k)` configuration. -/
theorem IsResolution.isConfig {V : Finset P} {ℬ : Finset (Finset P)}
    {ℛ : Finset (Finset (Finset P))} {v r k : ℕ} (hPLS : IsPartialLinearSpace V ℬ)
    (hV : V.card = v) (hk : ∀ B ∈ ℬ, B.card = k) (hℛ : IsResolution V ℬ ℛ r) :
    IsConfig V ℬ v ℬ.card r k := by
  refine ⟨hV, rfl, hPLS, hk, fun x hx ↦ ?_⟩
  rw [← Nat.card_coe_set_eq,
    Nat.card_congr (α := ↥{B ∈ (ℬ : Set (Finset P)) | x ∈ B}) (β := {B // B ∈ ℬ ∧ x ∈ B})
      ⟨fun B ↦ ⟨B.1, B.2⟩, fun B ↦ ⟨B.1, B.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    Nat.card_congr (blocksThroughEquivResolution hℛ hx)]
  change Nat.card ↥(ℛ : Set (Finset (Finset P))) = r
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, hℛ.1]
/-- In a resolvable incidence structure with uniform block size `k` and `1 ≤ r` parallel classes,
`k ∣ V.card`. -/
theorem IsResolution.dvd_card_of_pos {V : Finset P} {ℬ : Finset (Finset P)}
    {ℛ : Finset (Finset (Finset P))} {r k : ℕ}
    (hk : ∀ B ∈ ℬ, B.card = k) (hℛ : IsResolution V ℬ ℛ r) (hr : 1 ≤ r) : k ∣ V.card := by
  obtain ⟨C, hC⟩ := Finset.card_pos.mp (hℛ.1 ▸ hr)
  exact (hℛ.2.1 C hC).1.dvd_card fun B hB ↦ hk B ((hℛ.2.1 C hC).1.1 hB)
end IncidenceDefs

section ResolvableAut
variable {P : Type*}

/-- Extension of a point permutation `σ : Equiv.Perm ↥V` by the identity outside `V`. -/
noncomputable def pointPerm (V : Finset P) (σ : Equiv.Perm ↥V) : Equiv.Perm P := by
  classical exact Equiv.Perm.ofSubtype σ
lemma pointPerm_def (V : Finset P) (σ : Equiv.Perm ↥V) :
    pointPerm V σ = by classical exact Equiv.Perm.ofSubtype σ := rfl
@[simp, grind =] lemma pointPerm_apply_of_mem {V : Finset P} {σ : Equiv.Perm ↥V} {x : P}
    (hx : x ∈ V) : pointPerm V σ x = (σ ⟨x, hx⟩).1 := by
  classical simp [pointPerm_def, Equiv.Perm.ofSubtype_apply_of_mem, hx]
lemma pointPerm_coe {V : Finset P} {σ : Equiv.Perm ↥V} (x : ↥V) :
    pointPerm V σ x.1 = (σ x).1 := pointPerm_apply_of_mem x.2
@[simp, grind =] lemma pointPerm_symm_coe {V : Finset P} {σ : Equiv.Perm ↥V} (y : ↥V) :
    (pointPerm V σ)⁻¹ y.1 = (σ⁻¹ y).1 := by apply (pointPerm V σ).injective; simp
@[simp, grind =] lemma pointPerm_apply_of_notMem {V : Finset P} {σ : Equiv.Perm ↥V} {x : P}
    (hx : x ∉ V) : pointPerm V σ x = x := by
  classical simp [pointPerm_def, Equiv.Perm.ofSubtype_apply_of_not_mem, hx]
@[simp, grind =] lemma pointPerm_one (V : Finset P) : pointPerm V 1 = 1 := by
  ext x; by_cases hx : x ∈ V <;> simp [hx]
@[simp, grind =] lemma pointPerm_mul (V : Finset P) (σ τ : Equiv.Perm ↥V) :
    pointPerm V (σ * τ) = pointPerm V σ * pointPerm V τ := by
  ext x; by_cases hx : x ∈ V <;> simp [hx]
@[simp, grind =] lemma pointPerm_inv (V : Finset P) (σ : Equiv.Perm ↥V) :
    pointPerm V σ⁻¹ = (pointPerm V σ)⁻¹ := by
  apply Equiv.Perm.ext; intro x
  by_cases hx : x ∈ V <;> apply (pointPerm V σ).injective <;> simp [hx]

/-- Action of a point permutation `σ : Equiv.Perm ↥V` on a block `B : Finset P`. -/
noncomputable def permBlock (V : Finset P) (σ : Equiv.Perm ↥V) (B : Finset P) : Finset P :=
  B.map (pointPerm V σ).toEmbedding
lemma permBlock_def (V : Finset P) (σ : Equiv.Perm ↥V) (B : Finset P) :
    permBlock V σ B = B.map (pointPerm V σ).toEmbedding := rfl
@[simp, grind =] lemma mem_permBlock_iff {V : Finset P} {σ : Equiv.Perm ↥V} {B : Finset P}
    {y : P} : y ∈ permBlock V σ B ↔ (pointPerm V σ)⁻¹ y ∈ B := by
  rw [permBlock_def, Finset.mem_map]
  exact ⟨fun ⟨_, hxB, hx⟩ ↦ by simpa [← hx] using hxB, fun hy ↦ ⟨_, hy, by simp⟩⟩
lemma coe_mem_permBlock_iff {V : Finset P} {σ : Equiv.Perm ↥V} {B : Finset P} {y : ↥V} :
    y.1 ∈ permBlock V σ B ↔ (σ⁻¹ y).1 ∈ B := by simp
lemma perm_coe_mem_permBlock_iff {V : Finset P} {σ : Equiv.Perm ↥V} {B : Finset P} {x : ↥V} :
    (σ x).1 ∈ permBlock V σ B ↔ x.1 ∈ B := by
  rw [coe_mem_permBlock_iff]; change (σ.symm (σ x)).1 ∈ B ↔ x.1 ∈ B; rw [σ.symm_apply_apply]
@[simp, grind =] lemma permBlock_one (V : Finset P) (B : Finset P) :
    permBlock V 1 B = B := by ext x; simp
@[simp, grind =] lemma permBlock_mul (V : Finset P) (σ τ : Equiv.Perm ↥V) (B : Finset P) :
    permBlock V (σ * τ) B = permBlock V σ (permBlock V τ B) := by ext x; simp [mul_inv_rev]
@[simp, grind =] lemma card_permBlock (V : Finset P) (σ : Equiv.Perm ↥V) (B : Finset P) :
    (permBlock V σ B).card = B.card := Finset.card_map _
lemma permBlock_injective (V : Finset P) (σ : Equiv.Perm ↥V) :
    Function.Injective (permBlock V σ) := fun _ _ h ↦ by
  have h' := congrArg (permBlock V σ⁻¹) h; simpa [← permBlock_mul] using h'

/-- Action of a point permutation `σ : Equiv.Perm ↥V` on a parallel class `C`. -/
noncomputable def permClass (V : Finset P) (σ : Equiv.Perm ↥V) (C : Finset (Finset P)) :
    Finset (Finset P) := C.map ⟨permBlock V σ, permBlock_injective V σ⟩
lemma permClass_def (V : Finset P) (σ : Equiv.Perm ↥V) (C : Finset (Finset P)) :
    permClass V σ C = C.map ⟨permBlock V σ, permBlock_injective V σ⟩ := rfl
@[simp, grind =] lemma mem_permClass_iff {V : Finset P} {σ : Equiv.Perm ↥V}
    {C : Finset (Finset P)} {B : Finset P} : B ∈ permClass V σ C ↔ permBlock V σ⁻¹ B ∈ C := by
  rw [permClass_def, Finset.mem_map]
  exact ⟨fun ⟨_, hB₀, h⟩ ↦
      (by change permBlock V σ _ = B at h; simpa [← h, ← permBlock_mul] using hB₀),
    fun hB ↦ ⟨_, hB, by change permBlock V σ (permBlock V σ⁻¹ B) = B; simp [← permBlock_mul]⟩⟩
@[simp, grind =] lemma permClass_one (V : Finset P) (C : Finset (Finset P)) :
    permClass V 1 C = C := by ext B; simp
@[simp, grind =] lemma permClass_mul (V : Finset P) (σ τ : Equiv.Perm ↥V)
    (C : Finset (Finset P)) : permClass V (σ * τ) C = permClass V σ (permClass V τ C) := by
  ext B; simp [mul_inv_rev]
lemma permClass_injective (V : Finset P) (σ : Equiv.Perm ↥V) :
    Function.Injective (permClass V σ) := fun _ _ h ↦ by
  have h' := congrArg (permClass V σ⁻¹) h; simpa [← permClass_mul] using h'

/-- Action of a point permutation `σ : Equiv.Perm ↥V` on a resolution `ℛ`. -/
noncomputable def permResolution (V : Finset P) (σ : Equiv.Perm ↥V)
    (ℛ : Finset (Finset (Finset P))) : Finset (Finset (Finset P)) :=
  ℛ.map ⟨permClass V σ, permClass_injective V σ⟩
lemma permResolution_def (V : Finset P) (σ : Equiv.Perm ↥V) (ℛ : Finset (Finset (Finset P))) :
    permResolution V σ ℛ = ℛ.map ⟨permClass V σ, permClass_injective V σ⟩ := rfl
@[simp, grind =] lemma mem_permResolution_iff {V : Finset P} {σ : Equiv.Perm ↥V}
    {ℛ : Finset (Finset (Finset P))} {C : Finset (Finset P)} :
    C ∈ permResolution V σ ℛ ↔ permClass V σ⁻¹ C ∈ ℛ := by
  rw [permResolution_def, Finset.mem_map]
  exact ⟨fun ⟨_, hC₀, h⟩ ↦
      (by change permClass V σ _ = C at h; simpa [← h, ← permClass_mul] using hC₀),
    fun hC ↦ ⟨_, hC, by change permClass V σ (permClass V σ⁻¹ C) = C; simp [← permClass_mul]⟩⟩
@[simp, grind =] lemma permResolution_one (V : Finset P) (ℛ : Finset (Finset (Finset P))) :
    permResolution V 1 ℛ = ℛ := by ext C; simp
@[simp, grind =] lemma permResolution_mul (V : Finset P) (σ τ : Equiv.Perm ↥V)
    (ℛ : Finset (Finset (Finset P))) : permResolution V (σ * τ) ℛ =
      permResolution V σ (permResolution V τ ℛ) := by ext C; simp [mul_inv_rev]
@[simp, grind =] lemma card_permResolution (V : Finset P) (σ : Equiv.Perm ↥V)
    (ℛ : Finset (Finset (Finset P))) : (permResolution V σ ℛ).card = ℛ.card := Finset.card_map _

/-- A point permutation `σ : Equiv.Perm ↥V` is an *automorphism* of a resolution `ℛ` if it leaves
`ℛ` invariant under the induced action on parallel classes. -/
def IsResolvableAut (V : Finset P) (ℛ : Finset (Finset (Finset P)))
    (σ : Equiv.Perm ↥V) : Prop := permResolution V σ ℛ = ℛ
lemma isResolvableAut_def (V : Finset P) (ℛ : Finset (Finset (Finset P)))
    (σ : Equiv.Perm ↥V) : IsResolvableAut V ℛ σ = (permResolution V σ ℛ = ℛ) := rfl
@[simp, grind =] lemma isResolvableAut_iff {V : Finset P} {ℛ : Finset (Finset (Finset P))}
    {σ : Equiv.Perm ↥V} : IsResolvableAut V ℛ σ ↔ permResolution V σ ℛ = ℛ := Iff.rfl
/-- A point permutation `σ` leaves `ℛ` invariant iff it maps every parallel class into `ℛ`. -/
lemma isResolvableAut_iff_forall_mem {V : Finset P} {ℛ : Finset (Finset (Finset P))}
    {σ : Equiv.Perm ↥V} : IsResolvableAut V ℛ σ ↔ ∀ C ∈ ℛ, permClass V σ C ∈ ℛ := by
  refine ⟨fun h C hC ↦ ?_, fun h ↦ Finset.eq_of_subset_of_card_le (fun C hC ↦ by
    rw [permResolution_def, Finset.mem_map] at hC; obtain ⟨C₀, hC₀, rfl⟩ := hC; exact h C₀ hC₀)
    (by simp)⟩
  rw [isResolvableAut_iff] at h
  rw [← h, mem_permResolution_iff, ← permClass_mul, inv_mul_cancel, permClass_one]; exact hC
/-- Under a resolvable automorphism `σ`, `permBlock V σ` preserves the resolved block family `ℬ`. -/
lemma IsResolvableAut.permBlock_mem_of_isResolution {V : Finset P} {ℬ : Finset (Finset P)}
    {ℛ : Finset (Finset (Finset P))} {r : ℕ} (hℛ : IsResolution V ℬ ℛ r)
    {σ : Equiv.Perm ↥V} (hσ : IsResolvableAut V ℛ σ) {B : Finset P} (hB : B ∈ ℬ) :
    permBlock V σ B ∈ ℬ := by
  have hB' : B ∈ ⋃ C ∈ (ℛ : Set (Finset (Finset P))), (C : Set (Finset P)) := hℛ.2.2.2.symm ▸ hB
  simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop] at hB'
  obtain ⟨C, hC, hBC⟩ := hB'
  exact (hℛ.2.1 _ ((isResolvableAut_iff_forall_mem.mp hσ) C hC)).1.1
    (by simp [← permBlock_mul, hBC])
/-- Subgroup of `Equiv.Perm ↥V` consisting of all automorphisms leaving `ℛ` invariant. -/
noncomputable def resolvableAutSubgroup (V : Finset P) (ℛ : Finset (Finset (Finset P))) :
    Subgroup (Equiv.Perm ↥V) where
  carrier := {σ | IsResolvableAut V ℛ σ}
  one_mem' := by simp [isResolvableAut_iff]
  mul_mem' {σ τ} hσ hτ := by simp_all [isResolvableAut_iff]
  inv_mem' {σ} hσ := by
    change IsResolvableAut V ℛ σ at hσ; change IsResolvableAut V ℛ σ⁻¹
    rw [isResolvableAut_iff] at hσ ⊢
    exact calc permResolution V σ⁻¹ ℛ = permResolution V σ⁻¹ (permResolution V σ ℛ) := by rw [hσ]
      _ = ℛ := by simp [← permResolution_mul]
@[simp, grind =] lemma mem_resolvableAutSubgroup_iff {V : Finset P}
    {ℛ : Finset (Finset (Finset P))} {σ : Equiv.Perm ↥V} :
    σ ∈ resolvableAutSubgroup V ℛ ↔ IsResolvableAut V ℛ σ := Iff.rfl
/-- A subgroup `H ≤ Equiv.Perm ↥V` acts *semiregularly* if only `1` fixes any point of `V`. -/
def IsPointSemiregular {V : Finset P} (H : Subgroup (Equiv.Perm ↥V)) : Prop :=
  ∀ σ ∈ H, ∀ x : ↥V, σ x = x → σ = 1
lemma isPointSemiregular_def {V : Finset P} (H : Subgroup (Equiv.Perm ↥V)) :
    IsPointSemiregular H = ∀ σ ∈ H, ∀ x : ↥V, σ x = x → σ = 1 := rfl
@[simp, grind =] lemma isPointSemiregular_iff {V : Finset P} {H : Subgroup (Equiv.Perm ↥V)} :
    IsPointSemiregular H ↔ ∀ σ ∈ H, ∀ x : ↥V, σ x = x → σ = 1 := Iff.rfl
end ResolvableAut
end IncidenceConfig

/-! ### 2. Half-sets, zero-sum blocks, and simple orderings -/

namespace HalfSet
section HalfSetAndSimple
variable {G : Type*} [AddCommGroup G]

/-- A finite subset `V ⊆ G` is a *half-set* of `G` if `0 ∉ V`, `V` is disjoint from `-V`, and
`V ∪ (-V) = G \ {0}`. -/
def IsHalfSet (V : Finset G) : Prop :=
  (0 : G) ∉ V ∧ Disjoint (V : Set G) (Neg.neg '' (V : Set G)) ∧
    (V : Set G) ∪ (Neg.neg '' (V : Set G)) = {(0 : G)}ᶜ
lemma isHalfSet_def (V : Finset G) :
    IsHalfSet V = ((0 : G) ∉ V ∧ Disjoint (V : Set G) (Neg.neg '' (V : Set G)) ∧
      (V : Set G) ∪ (Neg.neg '' (V : Set G)) = {(0 : G)}ᶜ) := rfl
@[simp, grind =] lemma isHalfSet_iff {V : Finset G} :
    IsHalfSet V ↔ (0 : G) ∉ V ∧ Disjoint (V : Set G) (Neg.neg '' (V : Set G)) ∧
      (V : Set G) ∪ (Neg.neg '' (V : Set G)) = {(0 : G)}ᶜ := Iff.rfl
lemma IsHalfSet.zero_notMem {V : Finset G} (hV : IsHalfSet V) : (0 : G) ∉ V := hV.1
lemma IsHalfSet.neg_notMem_of_mem {V : Finset G} (hV : IsHalfSet V) {x : G} (hx : x ∈ V) :
    -x ∉ V := fun hnx ↦ (Set.disjoint_left.mp hV.2.1 hx) ⟨-x, hnx, neg_neg x⟩
lemma IsHalfSet.mem_or_neg_mem_of_ne_zero {V : Finset G} (hV : IsHalfSet V) {x : G}
    (hx : x ≠ 0) : x ∈ V ∨ -x ∈ V := by
  have hxU : x ∈ (V : Set G) ∪ (Neg.neg '' (V : Set G)) := by rw [hV.2.2]; exact hx
  rcases hxU with hxV | ⟨y, hyV, rfl⟩
  · exact Or.inl hxV
  · rw [neg_neg]; exact Or.inr hyV
lemma IsHalfSet.add_ne_zero_of_mem {V : Finset G} (hV : IsHalfSet V) {x y : G}
    (hx : x ∈ V) (hy : y ∈ V) : x + y ≠ 0 := fun hsum ↦
  hV.neg_notMem_of_mem hx ((eq_neg_of_add_eq_zero_right hsum) ▸ hy)
/-- An abelian group admitting a half-set is finite. -/
lemma IsHalfSet.finite_group {V : Finset G} (hV : IsHalfSet V) : Finite G := by
  have huniv : (Set.univ : Set G) = insert (0 : G) ((V : Set G) ∪ (Neg.neg '' (V : Set G))) := by
    rw [hV.2.2]; ext x; simp [em]
  exact Set.finite_univ_iff.mp
    (by rw [huniv]; exact (V.finite_toSet.union (V.finite_toSet.image Neg.neg)).insert 0)
/-- An abelian group admitting a half-set `V` has order `2 * V.card + 1`. -/
theorem IsHalfSet.natCard_eq {V : Finset G} (hV : IsHalfSet V) : Nat.card G = 2 * V.card + 1 := by
  classical
  have : Finite G := hV.finite_group; cases nonempty_fintype G; rw [Nat.card_eq_fintype_card]
  let negV : Finset G := V.image Neg.neg
  have hdisj : Disjoint V negV := Finset.disjoint_left.mpr fun x hxV hxneg ↦ by
    obtain ⟨y, hyV, rfl⟩ := Finset.mem_image.mp hxneg
    exact (Set.disjoint_left.mp hV.2.1 hxV) ⟨y, hyV, rfl⟩
  have h0neg : (0 : G) ∉ negV := fun hmem ↦ by
    obtain ⟨y, hyV, hy0⟩ := Finset.mem_image.mp hmem
    exact hV.zero_notMem ((neg_eq_zero.mp hy0) ▸ hyV)
  have huniv : insert (0 : G) (V ∪ negV) = Finset.univ := by
    ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr (hV.mem_or_neg_mem_of_ne_zero hx |>.elim Or.inl
        fun h ↦ Or.inr (Finset.mem_image.mpr ⟨-x, h, neg_neg x⟩))
  calc Fintype.card G = (insert (0 : G) (V ∪ negV)).card := by rw [huniv]; rfl
    _ = (V ∪ negV).card + 1 := Finset.card_insert_of_notMem (by simp [hV.zero_notMem, h0neg])
    _ = 2 * V.card + 1 := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective V neg_injective,
        two_mul]
/-- An abelian group admitting a half-set has odd order. -/
theorem IsHalfSet.odd_natCard {V : Finset G} (hV : IsHalfSet V) : Odd (Nat.card G) :=
  ⟨V.card, by rw [hV.natCard_eq, two_mul]⟩
/-- `Fintype.card` version of `HalfSet.IsHalfSet.natCard_eq`. -/
theorem IsHalfSet.card_eq [Fintype G] {V : Finset G} (hV : IsHalfSet V) :
    Fintype.card G = 2 * V.card + 1 := by rw [← Nat.card_eq_fintype_card, hV.natCard_eq]
lemma IsHalfSet.two_nsmul_ne_zero {V : Finset G} (hV : IsHalfSet V) {x : G} (hx : x ≠ 0) :
    x + x ≠ 0 :=
  (hV.mem_or_neg_mem_of_ne_zero hx).elim (fun h ↦ hV.add_ne_zero_of_mem h h)
    fun h hsum ↦ hV.add_ne_zero_of_mem h h (by rw [← neg_add, hsum, neg_zero])
lemma IsHalfSet.existsUnique_mem_or_neg_mem {V : Finset G} (hV : IsHalfSet V) {x : G}
    (hx : x ≠ 0) : (x ∈ V ∧ -x ∉ V) ∨ (-x ∈ V ∧ x ∉ V) :=
  (hV.mem_or_neg_mem_of_ne_zero hx).elim (fun h ↦ Or.inl ⟨h, hV.neg_notMem_of_mem h⟩)
    fun h ↦ Or.inr ⟨h, fun hxV ↦ hV.neg_notMem_of_mem hxV h⟩
/-- A finite subset `B ⊆ G` is *simple* (`IsSimpleBlock`) if its elements can be ordered so that
all partial sums are pairwise distinct. -/
def IsSimpleBlock (B : Finset G) : Prop :=
  ∃ e : Fin B.card → G, Function.Injective e ∧ Set.range e = (B : Set G) ∧
    Function.Injective (fun j : Fin B.card ↦ ∑ i ∈ Finset.Iic j, e i)
lemma isSimpleBlock_def (B : Finset G) : IsSimpleBlock B = (∃ e : Fin B.card → G,
    Function.Injective e ∧ Set.range e = (B : Set G) ∧
      Function.Injective (fun j : Fin B.card ↦ ∑ i ∈ Finset.Iic j, e i)) := rfl
lemma isSimpleBlock_iff_of_card_eq {B : Finset G} {k : ℕ} (hk : B.card = k) :
    IsSimpleBlock B ↔ ∃ e : Fin k → G, Function.Injective e ∧ Set.range e = (B : Set G) ∧
      Function.Injective (fun j : Fin k ↦ ∑ i ∈ Finset.Iic j, e i) := by subst hk; rfl
end HalfSetAndSimple

/-- Negative witness: an abelian group of even order cannot admit a half-set. -/
theorem not_exists_isHalfSet_of_even (G : Type*) [AddCommGroup G] (heven : Even (Nat.card G)) :
    ¬ ∃ V : Finset G, IsHalfSet V := fun ⟨_, hV⟩ ↦ (Nat.not_odd_iff_even.mpr heven) hV.odd_natCard
end HalfSet

/-! ### 3. Heffter spaces and Heffter systems -/

open HalfSet IncidenceConfig

/-- A `(v, k; r)` *Heffter space* over an abelian group `G` is a `G`-additive resolvable
`(v_r, b_k)` configuration whose point set `points` is a half-set of `G`. -/
@[ext] structure HeffterSpace (G : Type*) [AddCommGroup G] (v k r : ℕ) where
  /-- Point set of the Heffter space, forming a half-set of `G`. -/
  points : Finset G
  /-- Block family of the configuration. -/
  blocks : Finset (Finset G)
  /-- Resolution of `blocks` into `r` parallel classes. -/
  resolution : Finset (Finset (Finset G))
  /-- Cardinality of the point set equals `v`. -/
  card_points : points.card = v
  /-- The incidence structure `(points, blocks)` is a partial linear space. -/
  isPartialLinear : IsPartialLinearSpace points blocks
  /-- Every block has cardinality `k`. -/
  card_block : ∀ B ∈ blocks, B.card = k
  /-- `resolution` is an `r`-resolution of `(points, blocks)`. -/
  isResolution : IsResolution points blocks resolution r
  /-- Every block has sum `0` in `G`. -/
  zero_sum : ∀ B ∈ blocks, ∑ x ∈ B, x = 0
  /-- The point set `points` is a half-set of `G`. -/
  isHalfSet : IsHalfSet points

namespace HeffterSpace
section BasicAPI
variable {G : Type*} [AddCommGroup G] {v k r : ℕ}

/-- A `(v, k; r)` Heffter space is a `(v_r, b_k)` configuration with `b = H.blocks.card`. -/
theorem isConfig (H : HeffterSpace G v k r) : IsConfig H.points H.blocks v H.blocks.card r k :=
  H.isResolution.isConfig H.isPartialLinear H.card_points H.card_block
/-- Double-counting identity for a Heffter space: `H.blocks.card * k = v * r`. -/
theorem card_blocks_mul_eq (H : HeffterSpace G v k r) : H.blocks.card * k = v * r :=
  H.isConfig.mul_eq_mul.symm
/-- In a `(v, k; r)` Heffter space with `1 ≤ r`, the block size `k` divides `v`. -/
theorem dvd_of_pos (H : HeffterSpace G v k r) (hr : 1 ≤ r) : k ∣ v :=
  H.card_points ▸ H.isResolution.dvd_card_of_pos H.card_block hr
/-- The ambient abelian group of a `(v, k; r)` Heffter space has order `2 * v + 1`. -/
theorem natCard_group (H : HeffterSpace G v k r) : Nat.card G = 2 * v + 1 := by
  rw [H.isHalfSet.natCard_eq, H.card_points]
/-- A Heffter space is *simple* if every block has an ordering with distinct partial sums. -/
def IsSimple (H : HeffterSpace G v k r) : Prop := ∀ B ∈ H.blocks, IsSimpleBlock B
lemma isSimple_def (H : HeffterSpace G v k r) :
    H.IsSimple = ∀ B ∈ H.blocks, IsSimpleBlock B := rfl
@[simp, grind =] lemma isSimple_iff {H : HeffterSpace G v k r} :
    H.IsSimple ↔ ∀ B ∈ H.blocks, IsSimpleBlock B := Iff.rfl
private lemma three_le_card_of_halfSet_zero_sum {V B : Finset G} (hV : IsHalfSet V)
    (hBV : (B : Set G) ⊆ (V : Set G)) (hBne : B.Nonempty) (hsum : ∑ x ∈ B, x = 0) :
    3 ≤ B.card := by
  classical
  by_contra hlt
  have hle : B.card ≤ 2 := Nat.lt_succ_iff.mp (lt_of_not_ge hlt)
  have hpos : 1 ≤ B.card := Finset.card_pos.mpr hBne
  by_cases hc : B.card = 1
  · obtain ⟨x, hxB⟩ := Finset.card_eq_one.mp hc; rw [hxB, Finset.sum_singleton] at hsum
    exact hV.zero_notMem (hsum ▸ hBV (hxB ▸ Finset.mem_singleton_self x))
  · obtain ⟨x, y, hxy, hxB⟩ := Finset.card_eq_two.mp (by omega : B.card = 2)
    rw [hxB, Finset.sum_pair hxy] at hsum
    exact hV.add_ne_zero_of_mem (hBV (hxB ▸ Finset.mem_insert_self x {y}))
      (hBV (hxB ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))) hsum
/-- In any `(v, k; r)` Heffter space with `1 ≤ r`, the block size satisfies `3 ≤ k`. -/
theorem three_le_of_pos (H : HeffterSpace G v k r) (hr : 1 ≤ r) : 3 ≤ k := by
  obtain ⟨C, hC⟩ := Finset.card_pos.mp (H.isResolution.1 ▸ hr)
  obtain ⟨B, hBC⟩ := (H.isResolution.2.1 C hC).2
  have hBℬ : B ∈ H.blocks := (H.isResolution.2.1 C hC).1.1 hBC
  rw [← H.card_block B hBℬ]
  exact three_le_card_of_halfSet_zero_sum H.isHalfSet (H.isPartialLinear.1 B hBℬ)
    ((H.isResolution.2.1 C hC).1.2.1 B hBC) (H.zero_sum B hBℬ)
/-- No `(v, k; r)` Heffter space exists when `k < 3` and `1 ≤ r`. -/
theorem isEmpty_of_lt_three (hk : k < 3) (hr : 1 ≤ r) : IsEmpty (HeffterSpace G v k r) :=
  ⟨fun H ↦ absurd (H.three_le_of_pos hr) (not_le_of_gt hk)⟩
/-- Pairwise tactical inequality `r * (k - 1) ≤ v - 1` for any `(v, k; r)` Heffter space with
`1 ≤ v`. -/
theorem mul_pred_le_pred (H : HeffterSpace G v k r) (hv : 1 ≤ v) : r * (k - 1) ≤ v - 1 := by
  let _ : Membership ↥H.points ↥H.blocks := subtypeMembership H.points H.blocks
  have hpos : 0 < H.points.card := by rw [H.card_points]; exact hv
  have : Nonempty ↥H.points := ⟨⟨_, (Finset.card_pos.mp hpos).choose_spec⟩⟩
  have : Configuration.PartialLinear ↥H.points ↥H.blocks := H.isPartialLinear.partialLinear
  have : Configuration.IsTactical ↥H.points ↥H.blocks r k := H.isConfig.isTactical
  have hge := Configuration.IsTactical.card_points_ge
    (P := ↥H.points) (L := ↥H.blocks) (r := r) (k := k)
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, H.card_points] at hge; omega
/-- The *density* `δ = r * (k - 1) / (v - 1)` of a `(v, k; r)` Heffter space. -/
def density (_H : HeffterSpace G v k r) : ℚ := (r * (k - 1) : ℚ) / (v - 1 : ℚ)
lemma density_def (H : HeffterSpace G v k r) : H.density = (r * (k - 1) : ℚ) / (v - 1 : ℚ) := rfl
/-- The density of any `(v, k; r)` Heffter space with `2 ≤ v` and `1 ≤ k` satisfies `δ ≤ 1`. -/
theorem density_le_one (H : HeffterSpace G v k r) (hv : 2 ≤ v) (hk : 1 ≤ k) : H.density ≤ 1 := by
  rw [density_def]
  have hvpos : (0 : ℚ) < (v : ℚ) - 1 := by
    have hvq : (2 : ℚ) ≤ (v : ℚ) := by exact_mod_cast hv
    linarith
  refine div_le_one_of_le₀ ?_ hvpos.le
  have hcast : ((r * (k - 1) : ℕ) : ℚ) ≤ ((v - 1 : ℕ) : ℚ) := by
    exact_mod_cast H.mul_pred_le_pred (by omega)
  rwa [Nat.cast_mul, Nat.cast_sub hk, Nat.cast_sub (by omega : 1 ≤ v), Nat.cast_one] at hcast
end BasicAPI
end HeffterSpace

/-- A `(v, k)` *Heffter system* over an abelian group `G` is a partition of a half-set `points`
of size `v` into nonempty zero-sum blocks of size `k`. -/
@[ext] structure HeffterSystem (G : Type*) [AddCommGroup G] (v k : ℕ) where
  /-- Point set of the Heffter system, forming a half-set of `G`. -/
  points : Finset G
  /-- Partition of `points` into zero-sum `k`-blocks. -/
  blocks : Finset (Finset G)
  /-- Cardinality of the point set equals `v`. -/
  card_points : points.card = v
  /-- Every block is nonempty. -/
  nonempty_blocks : ∀ B ∈ blocks, B.Nonempty
  /-- Blocks in `blocks` are pairwise disjoint. -/
  pairwiseDisjoint : (blocks : Set (Finset G)).PairwiseDisjoint (fun B ↦ (B : Set G))
  /-- Blocks in `blocks` cover `points`. -/
  iUnion_blocks : (⋃ B ∈ (blocks : Set (Finset G)), (B : Set G)) = (points : Set G)
  /-- Every block has cardinality `k`. -/
  card_block : ∀ B ∈ blocks, B.card = k
  /-- Every block has sum `0` in `G`. -/
  zero_sum : ∀ B ∈ blocks, ∑ x ∈ B, x = 0
  /-- The point set `points` is a half-set of `G`. -/
  isHalfSet : IsHalfSet points

namespace HeffterSystem
section SystemAPI
variable {G : Type*} [AddCommGroup G] {v k : ℕ}

lemma block_subset (S : HeffterSystem G v k) {B : Finset G} (hB : B ∈ S.blocks) :
    (B : Set G) ⊆ (S.points : Set G) := by
  rw [← S.iUnion_blocks]; exact Set.subset_biUnion_of_mem hB
/-- Every block of a Heffter system `S` has cardinality at least `3`. -/
theorem three_le_card_block (S : HeffterSystem G v k) {B : Finset G} (hB : B ∈ S.blocks) :
    3 ≤ B.card :=
  HeffterSpace.three_le_card_of_halfSet_zero_sum S.isHalfSet (S.block_subset hB)
    (S.nonempty_blocks B hB) (S.zero_sum B hB)
lemma blocks_nonempty (S : HeffterSystem G v k) (hv : 1 ≤ v) : S.blocks.Nonempty := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (S.card_points ▸ hv)
  have hxU : x ∈ ⋃ B ∈ (S.blocks : Set (Finset G)), (B : Set G) := S.iUnion_blocks.symm ▸ hx
  simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop] at hxU
  obtain ⟨B, hB, -⟩ := hxU; exact ⟨B, hB⟩
/-- Convert a `(v, k)` Heffter system (with `1 ≤ v`) into a `(v, k; 1)` Heffter space. -/
def toHeffterSpace (hv : 1 ≤ v) (S : HeffterSystem G v k) : HeffterSpace G v k 1 where
  points := S.points; blocks := S.blocks; resolution := {S.blocks}; card_points := S.card_points
  isPartialLinear := ⟨fun _ hB ↦ S.block_subset hB, fun _ _ _ _ _ _ _ h₁ h₂ hx₁ _ hx₂ _ ↦ by
    by_contra hneB; exact (Set.disjoint_left.mp (S.pairwiseDisjoint h₁ h₂ hneB) hx₁) hx₂⟩
  card_block := S.card_block
  isResolution := ⟨Finset.card_singleton _, fun C hC ↦ by
      rw [Finset.mem_singleton] at hC; subst hC
      exact ⟨⟨Set.Subset.rfl, S.nonempty_blocks, S.pairwiseDisjoint, S.iUnion_blocks⟩,
        S.blocks_nonempty hv⟩,
    by rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _, by simp⟩
  zero_sum := S.zero_sum; isHalfSet := S.isHalfSet
/-- In a `(v, k; 1)` Heffter space, the unique resolution equals `{H.blocks}`. -/
lemma resolution_eq_singleton_blocks (H : HeffterSpace G v k 1) : H.resolution = {H.blocks} := by
  obtain ⟨C, hC⟩ := Finset.card_eq_one.mp H.isResolution.1
  have hU := H.isResolution.2.2.2; rw [hC, Finset.coe_singleton, Set.biUnion_singleton] at hU
  rwa [Finset.coe_injective hU] at hC
/-- Convert a `(v, k; 1)` Heffter space into a `(v, k)` Heffter system. -/
def ofHeffterSpaceOne (H : HeffterSpace G v k 1) : HeffterSystem G v k :=
  have hC : IsParallelClass H.points H.blocks H.blocks := (H.isResolution.2.1 H.blocks
    (by rw [resolution_eq_singleton_blocks H]; exact Finset.mem_singleton_self _)).1
  { points := H.points, blocks := H.blocks, card_points := H.card_points,
    nonempty_blocks := hC.2.1, pairwiseDisjoint := hC.2.2.1, iUnion_blocks := hC.2.2.2,
    card_block := H.card_block, zero_sum := H.zero_sum, isHalfSet := H.isHalfSet }
/-- Equivalence between `(v, k)` Heffter systems and `(v, k; 1)` Heffter spaces when `1 ≤ v`. -/
def equivHeffterSpaceOne (hv : 1 ≤ v) : HeffterSystem G v k ≃ HeffterSpace G v k 1 where
  toFun := toHeffterSpace hv; invFun := ofHeffterSpaceOne
  left_inv _ := HeffterSystem.ext rfl rfl
  right_inv H := HeffterSpace.ext rfl rfl (resolution_eq_singleton_blocks H).symm
lemma equivHeffterSpaceOne_def (hv : 1 ≤ v) :
    (equivHeffterSpaceOne (G := G) (v := v) (k := k) hv) = ⟨toHeffterSpace hv, ofHeffterSpaceOne,
      (equivHeffterSpaceOne hv).left_inv, (equivHeffterSpaceOne hv).right_inv⟩ := rfl
@[simp, grind =] lemma equivHeffterSpaceOne_apply (hv : 1 ≤ v) (S : HeffterSystem G v k) :
    equivHeffterSpaceOne hv S = S.toHeffterSpace hv := rfl
@[simp, grind =] lemma equivHeffterSpaceOne_symm_apply (hv : 1 ≤ v) (H : HeffterSpace G v k 1) :
    (equivHeffterSpaceOne hv).symm H = ofHeffterSpaceOne H := rfl

/-- Two `(v, k)` Heffter systems are *orthogonal* if they share the same point set and every block
of one meets every block of the other in at most one point. -/
def Orthogonal (S₁ S₂ : HeffterSystem G v k) : Prop :=
  S₁.points = S₂.points ∧
    ∀ B₁ ∈ S₁.blocks, ∀ B₂ ∈ S₂.blocks, ((B₁ : Set G) ∩ (B₂ : Set G)).Subsingleton
lemma orthogonal_def (S₁ S₂ : HeffterSystem G v k) : Orthogonal S₁ S₂ = (S₁.points = S₂.points ∧
    ∀ B₁ ∈ S₁.blocks, ∀ B₂ ∈ S₂.blocks, ((B₁ : Set G) ∩ (B₂ : Set G)).Subsingleton) := rfl
@[simp, grind =] lemma orthogonal_iff {S₁ S₂ : HeffterSystem G v k} : Orthogonal S₁ S₂ ↔
    S₁.points = S₂.points ∧
      ∀ B₁ ∈ S₁.blocks, ∀ B₂ ∈ S₂.blocks, ((B₁ : Set G) ∩ (B₂ : Set G)).Subsingleton := Iff.rfl
lemma Orthogonal.symm {S₁ S₂ : HeffterSystem G v k} (h : Orthogonal S₁ S₂) : Orthogonal S₂ S₁ :=
  ⟨h.1.symm, fun B₂ hB₂ B₁ hB₁ ↦ by rw [Set.inter_comm]; exact h.2 B₁ hB₁ B₂ hB₂⟩
lemma Orthogonal.disjoint_blocks {S₁ S₂ : HeffterSystem G v k} (h : Orthogonal S₁ S₂) :
    Disjoint (S₁.blocks : Set (Finset G)) (S₂.blocks : Set (Finset G)) := by
  rw [Set.disjoint_left]; intro B hB₁ hB₂
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp
    (lt_of_lt_of_le (by omega) (S₁.three_le_card_block hB₁))
  have hsub : (B : Set G).Subsingleton := by simpa only [Set.inter_self] using h.2 B hB₁ B hB₂
  exact hxy (hsub hx hy)
lemma Orthogonal.blocks_ne {S₁ S₂ : HeffterSystem G v k} (h : Orthogonal S₁ S₂) (hv : 1 ≤ v) :
    S₁.blocks ≠ S₂.blocks := fun heq ↦ by
  obtain ⟨B, hB⟩ := S₁.blocks_nonempty hv
  exact Set.disjoint_left.mp h.disjoint_blocks hB (heq ▸ hB)
end SystemAPI
end HeffterSystem

namespace HeffterSpace
section OrthogonalCorrespondence
variable {G : Type*} [AddCommGroup G] {v k r : ℕ}

/-- Build the `(v, k)` Heffter system determined by a parallel class `C ∈ H.resolution`. -/
def parallelClassToSystem (H : HeffterSpace G v k r) {C : Finset (Finset G)}
    (hC : C ∈ H.resolution) : HeffterSystem G v k :=
  have hpc := (H.isResolution.2.1 C hC).1
  { points := H.points, blocks := C, card_points := H.card_points,
    nonempty_blocks := hpc.2.1, pairwiseDisjoint := hpc.2.2.1, iUnion_blocks := hpc.2.2.2,
    card_block := fun B hB ↦ H.card_block B (hpc.1 hB),
    zero_sum := fun B hB ↦ H.zero_sum B (hpc.1 hB), isHalfSet := H.isHalfSet }
/-- The `Finset` of `r` pairwise orthogonal `(v, k)` Heffter systems associated to `H`. -/
noncomputable def systems (H : HeffterSpace G v k r) : Finset (HeffterSystem G v k) := by
  classical exact H.resolution.attach.image fun C ↦ H.parallelClassToSystem C.2
@[simp, grind =] lemma mem_systems_iff (H : HeffterSpace G v k r) {S : HeffterSystem G v k} :
    S ∈ H.systems ↔ ∃ C ∈ H.resolution, S.points = H.points ∧ S.blocks = C := by
  classical rw [systems, Finset.mem_image]
  exact ⟨fun ⟨⟨C, hC⟩, _, heq⟩ ↦ ⟨C, hC, heq ▸ rfl, heq ▸ rfl⟩,
    fun ⟨C, hC, hpts, hblks⟩ ↦ ⟨⟨C, hC⟩, Finset.mem_attach _ _,
      HeffterSystem.ext hpts.symm hblks.symm⟩⟩
/-- Every `(v, k; r)` Heffter space `H` produces `r` pairwise orthogonal `(v, k)` Heffter systems
on `H.points` whose blocks cover `H.blocks`. -/
theorem toOrthogonalSystems (H : HeffterSpace G v k r) :
    H.systems.card = r ∧ (∀ S ∈ H.systems, S.points = H.points) ∧
      (H.systems : Set (HeffterSystem G v k)).Pairwise HeffterSystem.Orthogonal ∧
      (⋃ S ∈ (H.systems : Set (HeffterSystem G v k)), (S.blocks : Set (Finset G))) =
        (H.blocks : Set (Finset G)) := by
  classical
  refine ⟨?_, fun S hS ↦ ((mem_systems_iff H).mp hS).choose_spec.2.1, ?_, ?_⟩
  · rw [systems, Finset.card_image_of_injective _ fun ⟨_, _⟩ ⟨_, _⟩ e ↦
        Subtype.ext (congrArg HeffterSystem.blocks e), Finset.card_attach, H.isResolution.1]
  · intro S₁ hS₁ S₂ hS₂ hne
    obtain ⟨C₁, hC₁, hpts₁, hblks₁⟩ := (mem_systems_iff H).mp hS₁
    obtain ⟨C₂, hC₂, hpts₂, hblks₂⟩ := (mem_systems_iff H).mp hS₂
    have hneC : C₁ ≠ C₂ := fun heq ↦ hne (by ext <;> [rw [hpts₁, hpts₂]; rw [hblks₁, hblks₂, heq]])
    refine ⟨hpts₁.trans hpts₂.symm, fun B₁ hB₁ B₂ hB₂ x hx y hy ↦ by_contra fun hxy ↦ ?_⟩
    have hneB : B₁ ≠ B₂ := fun heq ↦ Set.disjoint_left.mp (H.isResolution.2.2.1 hC₁ hC₂ hneC)
      (hblks₁ ▸ hB₁) (heq ▸ hblks₂ ▸ hB₂)
    exact hneB (H.isPartialLinear.eq_of_mem hxy ((H.isResolution.2.1 C₁ hC₁).1.1 (hblks₁ ▸ hB₁))
      ((H.isResolution.2.1 C₂ hC₂).1.1 (hblks₂ ▸ hB₂)) hx.1 hy.1 hx.2 hy.2)
  · ext B; simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop]
    refine ⟨fun ⟨S, hS, hBS⟩ ↦ ?_, fun hB ↦ ?_⟩
    · obtain ⟨C, hC, -, hblks⟩ := (mem_systems_iff H).mp hS
      exact (H.isResolution.2.1 C hC).1.1 (hblks ▸ hBS)
    · have hB' : B ∈ ⋃ C ∈ (H.resolution : Set (Finset (Finset G))), (C : Set (Finset G)) :=
        H.isResolution.2.2.2.symm ▸ hB
      simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop] at hB'
      obtain ⟨C, hC, hBC⟩ := hB'
      exact ⟨H.parallelClassToSystem hC, (mem_systems_iff H).mpr ⟨C, hC, rfl, rfl⟩, hBC⟩
end OrthogonalCorrespondence
end HeffterSpace

namespace HeffterSystem
section OrthogonalToSpace
variable {G : Type*} [AddCommGroup G] {v k r : ℕ}

/-- Conversely, a `Finset` of `r` pairwise orthogonal `(v, k)` Heffter systems on a common
half-set `V` of size `v ≥ 1` constructs a `(v, k; r)` Heffter space whose systems are `𝒮`. -/
theorem exists_heffterSpace_of_pairwise_orthogonal {V : Finset G} (hV_card : V.card = v)
    (hV : IsHalfSet V) (hv : 1 ≤ v) {𝒮 : Finset (HeffterSystem G v k)} (h𝒮_card : 𝒮.card = r)
    (h𝒮_pts : ∀ S ∈ 𝒮, S.points = V)
    (h𝒮_orth : (𝒮 : Set (HeffterSystem G v k)).Pairwise Orthogonal) :
    ∃ H : HeffterSpace G v k r, H.points = V ∧ H.systems = 𝒮 := by
  classical
  let ℬ : Finset (Finset G) := 𝒮.biUnion HeffterSystem.blocks
  let ℛ : Finset (Finset (Finset G)) := 𝒮.image HeffterSystem.blocks
  have hinj : Set.InjOn HeffterSystem.blocks (𝒮 : Set (HeffterSystem G v k)) := fun S₁ h₁ S₂ h₂ e ↦
    by_contra fun hne ↦ (h𝒮_orth h₁ h₂ hne).blocks_ne hv e
  have hpls : IsPartialLinearSpace V ℬ := by
    refine ⟨fun B hB ↦ ?_, fun x y _ _ hne B₁ B₂ hB₁ hB₂ hx₁ hy₁ hx₂ hy₂ ↦ ?_⟩
    · obtain ⟨S, hS, hBS⟩ := Finset.mem_biUnion.mp hB
      simpa only [h𝒮_pts S hS] using S.block_subset hBS
    · obtain ⟨S₁, hS₁, hB₁S⟩ := Finset.mem_biUnion.mp hB₁
      obtain ⟨S₂, hS₂, hB₂S⟩ := Finset.mem_biUnion.mp hB₂
      rcases eq_or_ne S₁ S₂ with rfl | hneS
      · by_contra hneB; exact (Set.disjoint_left.mp (S₁.pairwiseDisjoint hB₁S hB₂S hneB) hx₁) hx₂
      · exact absurd ((h𝒮_orth hS₁ hS₂ hneS).2 B₁ hB₁S B₂ hB₂S ⟨hx₁, hx₂⟩ ⟨hy₁, hy₂⟩) hne
  have hres : IsResolution V ℬ ℛ r := by
    refine ⟨by rw [Finset.card_image_of_injOn hinj, h𝒮_card], fun C hC ↦ ?_, ?_, ?_⟩
    · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hC
      refine ⟨⟨fun B hB ↦ Finset.mem_biUnion.mpr ⟨S, hS, hB⟩, S.nonempty_blocks,
        S.pairwiseDisjoint, (by rw [S.iUnion_blocks, h𝒮_pts S hS])⟩, S.blocks_nonempty hv⟩
    · intro C₁ hC₁ C₂ hC₂ hneC; rw [Finset.mem_coe, Finset.mem_image] at hC₁ hC₂
      obtain ⟨S₁, hS₁, rfl⟩ := hC₁; obtain ⟨S₂, hS₂, rfl⟩ := hC₂
      exact (h𝒮_orth hS₁ hS₂ (fun heq ↦ hneC (congrArg HeffterSystem.blocks heq))).disjoint_blocks
    · ext B; simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_image, exists_prop,
        exists_exists_and_eq_and, Finset.mem_biUnion, ℬ, ℛ]
  refine ⟨⟨V, ℬ, ℛ, hV_card, hpls, fun B hB ↦ ?_, hres, fun B hB ↦ ?_, hV⟩, rfl, ?_⟩
  · obtain ⟨S, -, hBS⟩ := Finset.mem_biUnion.mp hB; exact S.card_block B hBS
  · obtain ⟨S, -, hBS⟩ := Finset.mem_biUnion.mp hB; exact S.zero_sum B hBS
  · ext S; rw [HeffterSpace.mem_systems_iff]
    refine ⟨fun ⟨C, hC, hpts, hblks⟩ ↦ ?_, fun hS ↦ ⟨S.blocks, Finset.mem_image_of_mem _ hS,
      h𝒮_pts S hS, rfl⟩⟩
    obtain ⟨S₀, hS₀, rfl⟩ := Finset.mem_image.mp (show C ∈ ℛ from hC)
    exact (HeffterSystem.ext (hpts.trans (h𝒮_pts S₀ hS₀).symm) hblks) ▸ hS₀
/-- When `1 ≤ v`, a `(v, k; r)` Heffter space over `G` exists iff there exist a half-set `V ⊆ G`
of size `v` and `r` pairwise orthogonal `(v, k)` Heffter systems on `V`. -/
theorem nonempty_heffterSpace_iff_exists_orthogonal (hv : 1 ≤ v) :
    Nonempty (HeffterSpace G v k r) ↔
      ∃ (V : Finset G) (𝒮 : Finset (HeffterSystem G v k)),
        V.card = v ∧ IsHalfSet V ∧ 𝒮.card = r ∧ (∀ S ∈ 𝒮, S.points = V) ∧
          (𝒮 : Set (HeffterSystem G v k)).Pairwise Orthogonal :=
  ⟨fun ⟨H⟩ ↦ let ⟨hc, hp, ho, _⟩ := H.toOrthogonalSystems
    ⟨H.points, H.systems, H.card_points, H.isHalfSet, hc, hp, ho⟩,
   fun ⟨_, _, hVc, hV, hSc, hSp, hSo⟩ ↦
    ⟨(exists_heffterSpace_of_pairwise_orthogonal hVc hV hv hSc hSp hSo).choose⟩⟩
end OrthogonalToSpace
end HeffterSystem

/-! ### 4. Concrete simple benchmark over `ZMod 7` -/

namespace HeffterSpace
/-- `{1, 2, 4}` is a half-set of `ZMod 7`. -/
lemma isHalfSet_zmodSevenHalfSet : IsHalfSet ({1, 2, 4} : Finset (ZMod 7)) := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ hx ⟨y, hy, rfl⟩; revert y hx hy; decide
  · ext x; simp only [Set.mem_union, Finset.mem_coe, Set.mem_image, Set.mem_compl_iff,
      Set.mem_singleton_iff]; revert x; decide
/-- Explicit `(3, 3; 1)` Heffter space over `ZMod 7` with point set `{1, 2, 4}` and unique
block `{1, 2, 4}`. -/
def zmodSevenHeffterSpace : HeffterSpace (ZMod 7) 3 3 1 where
  points := {1, 2, 4}; blocks := {{1, 2, 4}}; resolution := {{{1, 2, 4}}}
  card_points := by decide
  isPartialLinear := ⟨fun _ hB ↦ by rw [Finset.mem_singleton] at hB; rw [hB],
    fun _ _ _ _ _ _ _ h₁ h₂ _ _ _ _ ↦ by rw [Finset.mem_singleton] at h₁ h₂; exact h₁.trans h₂.symm⟩
  card_block := fun _ hB ↦ by rw [Finset.mem_singleton] at hB; rw [hB]; decide
  isResolution := ⟨by decide, fun C hC ↦ by
      rw [Finset.mem_singleton] at hC; subst hC
      exact ⟨⟨Set.Subset.rfl, fun _ hB ↦ by rw [Finset.mem_singleton] at hB; rw [hB]; decide,
        by rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _, by simp⟩,
        Finset.singleton_nonempty _⟩,
    by rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _, by simp⟩
  zero_sum := fun _ hB ↦ by rw [Finset.mem_singleton] at hB; rw [hB]; decide
  isHalfSet := isHalfSet_zmodSevenHalfSet
/-- The explicit `(3, 3; 1)` Heffter space over `ZMod 7` is simple, witnessed by `(1, 2, 4)`. -/
theorem isSimple_zmodSevenHeffterSpace : zmodSevenHeffterSpace.IsSimple := by
  intro B hB; dsimp only [zmodSevenHeffterSpace] at hB
  rw [Finset.mem_singleton] at hB; subst hB
  refine (isSimpleBlock_iff_of_card_eq (by decide : ({1, 2, 4} : Finset (ZMod 7)).card = 3)).mpr ?_
  refine ⟨![1, 2, 4], by decide, ?_, by decide⟩
  ext x; simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Finset.mem_coe]; revert x; decide
end HeffterSpace

end Papers.arxiv_2408_12412

end
