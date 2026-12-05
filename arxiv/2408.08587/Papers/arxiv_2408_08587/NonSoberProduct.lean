module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hualin Miao, Xiaoyong Xi, Xiaodong Jia,
   Qingguo Li, Dongsheng Zhao, "Products of two sober dcpo's need not be sober",
   arXiv:2408.08587, https://arxiv.org/abs/2408.08587. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_08587/README.md.
-/

public import Papers.arxiv_2408_08587.SoberDcpos

/-!
# Products of Sober DCPOs: Non-Sober Product `Σ(P₁ × P₂)` and Non-Reflectivity

This module completes Section 4 of `arXiv:2408.08587` ("Products of two sober dcpo's need not be
sober", Hualin Miao, Xiaoyong Xi, Xiaodong Jia, Qingguo Li, and Dongsheng Zhao, `CC0 1.0`):

1. **Product Scott closedness (`Proposition \ref{closed}`)**: `isClosed_withScott_prod_iff_slices`,
   showing a lower set in `L × M` is Scott-closed if and only if every horizontal and vertical
   directed slice contained in it has its supremum in it.
2. **The non-sober witness (`nonSoberWitness`, $A = \downarrow \{(a, a) \mid a \in \max B\}$)**:
   irreducibility (`isIrreducible_nonSoberWitness`, Claim 1), Scott closedness via horizontal and
   vertical slices (`isClosed_nonSoberWitness`, Claim 2), least upper bound `(top, top)` outside
   `nonSoberWitness`, and non-sobriety of `WithScott (DcpoP1 × DcpoP2)`
   (`not_quasiSober_withScott_dcpoP1_prod_dcpoP2`, `Theorem \ref{productisnotsober}`).
3. **Categorical consequences (final `Remark`)**: the full subcategory `Order.SoberDcpoCat` of
   sober dcpos is neither closed under binary products in `Order.DcpoCat`
   (`not_soberDcpoProperty_prod_dcpoP1_dcpoP2`, `not_soberDcpoProperty_categorical_prod`) nor
   reflective in `Order.DcpoCat` (`isEmpty_reflective_soberDcpo`, `not_isRightAdjoint_soberDcpo`,
   `not_adjunction_soberDcpo`).

## Main declarations

- `isClosed_withScott_prod_iff_slices`, `isClosed_withScott_prod_iff_slices_no_max`
- `nonSoberWitness`, `isLowerSet_nonSoberWitness`, `isIrreducible_nonSoberWitness`,
  `isClosed_nonSoberWitness`, `isLUB_nonSoberWitness`, `top_pair_not_mem_nonSoberWitness`
- `not_quasiSober_withScott_dcpoP1_prod_dcpoP2`, `not_soberSpace_withScott_dcpoP1_prod_dcpoP2`
- `not_soberDcpoProperty_prod_dcpoP1_dcpoP2`, `not_soberDcpoProperty_categorical_prod`,
  `isEmpty_reflective_soberDcpo`, `not_isRightAdjoint_soberDcpo`, `not_adjunction_soberDcpo`

## Source correspondence

- `products_of_sober_dcpos.tex` (`arXiv:2408.08587`, Section 4):
  - `Proposition \ref{closed}` (L543–L548): `isClosed_withScott_prod_iff_slices`
  - `Theorem \ref{productisnotsober}` (L554–L785): `nonSoberWitness`,
    `isIrreducible_nonSoberWitness` (Claim 1), `isClosed_nonSoberWitness` (Claim 2),
    `isLUB_nonSoberWitness`, `top_pair_not_mem_nonSoberWitness`,
    `not_quasiSober_withScott_dcpoP1_prod_dcpoP2`, `not_soberSpace_withScott_dcpoP1_prod_dcpoP2`
  - Unlabelled `Remark` (L787–L790): `not_soberDcpoProperty_prod_dcpoP1_dcpoP2`,
    `not_soberDcpoProperty_categorical_prod`, `isEmpty_reflective_soberDcpo`,
    `not_isRightAdjoint_soberDcpo`, `not_adjunction_soberDcpo`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_08587

open CategoryTheory CategoryTheory.Limits Set TopologicalSpace Topology

/-! ### 1. Product Scott Closedness via Slices (`Proposition \ref{closed}`) -/

section SliceCriterion

/-- A lower subset `A` of a product preorder `L × M` (in particular of a product of dcpos) is
closed in `WithScott (L × M)` if and only if every horizontal directed slice `{(xᵢ, y₀)}` and
every vertical directed slice `{(x₀, yⱼ)}` contained in `A` has its least upper bound in `A`. -/
theorem isClosed_withScott_prod_iff_slices {L M : Type*} [Preorder L] [Preorder M]
    {A : Set (L × M)} (hAlow : IsLowerSet A) :
    IsClosed (WithScott.toScott '' A : Set (WithScott (L × M))) ↔
      (∀ ⦃D : Set (L × M)⦄ ⦃y₀ : M⦄, D ⊆ A → D.Nonempty → DirectedOn (· ≤ ·) D →
        (∀ p ∈ D, p.2 = y₀) → ∀ ⦃u : L × M⦄, IsLUB D u → u ∈ A) ∧
      (∀ ⦃D : Set (L × M)⦄ ⦃x₀ : L⦄, D ⊆ A → D.Nonempty → DirectedOn (· ≤ ·) D →
        (∀ p ∈ D, p.1 = x₀) → ∀ ⦃u : L × M⦄, IsLUB D u → u ∈ A) := by
  have _ : IsScott (WithScott (L × M)) univ := ⟨rfl⟩
  have himg : (WithScott.toScott '' A : Set (WithScott (L × M))) = WithScott.ofScott ⁻¹' A := by
    ext p; simp
  constructor
  · intro hAcl
    rw [himg, IsScott.isClosed_iff_isLowerSet_and_dirSupClosed] at hAcl
    have hsup : ∀ ⦃D : Set (L × M)⦄, D ⊆ A → D.Nonempty → DirectedOn (· ≤ ·) D →
        ∀ ⦃u : L × M⦄, IsLUB D u → u ∈ A := by
      intro D hDA hDne hDdir u hu
      have hsub' : WithScott.toScott '' D ⊆ WithScott.ofScott ⁻¹' A := by
        rintro _ ⟨d, hd, rfl⟩; exact hDA hd
      have hne' : (WithScott.toScott '' D).Nonempty := hDne.image _
      have hdir' : DirectedOn (· ≤ ·) (WithScott.toScott '' D) := directedOn_image.mpr hDdir
      have hlub' : IsLUB (WithScott.toScott '' D) (WithScott.toScott u) :=
        ⟨by rintro _ ⟨d, hd, rfl⟩; exact hu.1 hd,
          fun b hb ↦ hu.2 fun d hd ↦ hb ⟨d, hd, rfl⟩⟩
      exact hAcl.2 hsub' hne' hdir' hlub'
    exact ⟨fun _ _ hDA hDne hDdir _ _ hu ↦ hsup hDA hDne hDdir hu,
      fun _ _ hDA hDne hDdir _ _ hu ↦ hsup hDA hDne hDdir hu⟩
  · rintro ⟨hleft, hright⟩
    rw [himg]
    exact IsScott.isClosed_prod_of_slices
      (@IsScott.mk (L × M) univ _ (Topology.scott (L × M) univ) rfl)
      (fun _ _ hab ha ↦ hAlow hab ha) hleft hright

/-- Non-trivial slice specialization of `isClosed_withScott_prod_iff_slices` on partial orders:
it suffices to check horizontal and vertical directed slices without a greatest element. -/
theorem isClosed_withScott_prod_iff_slices_no_max {L M : Type*} [PartialOrder L] [PartialOrder M]
    {A : Set (L × M)} (hAlow : IsLowerSet A) :
    IsClosed (WithScott.toScott '' A : Set (WithScott (L × M))) ↔
      (∀ ⦃D : Set (L × M)⦄ ⦃y₀ : M⦄, D ⊆ A → D.Nonempty → DirectedOn (· ≤ ·) D →
        (∀ p ∈ D, ∃ q ∈ D, p < q) → (∀ p ∈ D, p.2 = y₀) →
        ∀ ⦃u : L × M⦄, IsLUB D u → u ∈ A) ∧
      (∀ ⦃D : Set (L × M)⦄ ⦃x₀ : L⦄, D ⊆ A → D.Nonempty → DirectedOn (· ≤ ·) D →
        (∀ p ∈ D, ∃ q ∈ D, p < q) → (∀ p ∈ D, p.1 = x₀) →
        ∀ ⦃u : L × M⦄, IsLUB D u → u ∈ A) := by
  rw [isClosed_withScott_prod_iff_slices hAlow]
  refine ⟨fun ⟨hL, hR⟩ ↦
      ⟨fun D y₀ hDA hne hdir _ hslice u hu ↦ hL hDA hne hdir hslice hu,
        fun D x₀ hDA hne hdir _ hslice u hu ↦ hR hDA hne hdir hslice hu⟩,
    fun ⟨hL, hR⟩ ↦ ⟨fun D y₀ hDA hne hdir hslice u hu ↦ ?_,
      fun D x₀ hDA hne hdir hslice u hu ↦ ?_⟩⟩
  · by_cases hmax : ∃ p ∈ D, ∀ q ∈ D, q ≤ p
    · obtain ⟨p, hpD, hpmax⟩ := hmax
      have hup : u = p := hu.unique ⟨hpmax, fun _ hb ↦ hb hpD⟩
      exact hup ▸ hDA hpD
    · push Not at hmax
      refine hL hDA hne hdir (fun p hpD ↦ ?_) hslice hu
      obtain ⟨q, hqD, hnot⟩ := hmax p hpD
      obtain ⟨w, hwD, hpw, hqw⟩ := hdir p hpD q hqD
      exact ⟨w, hwD, lt_of_le_of_ne hpw fun heq ↦ hnot (heq ▸ hqw)⟩
  · by_cases hmax : ∃ p ∈ D, ∀ q ∈ D, q ≤ p
    · obtain ⟨p, hpD, hpmax⟩ := hmax
      have hup : u = p := hu.unique ⟨hpmax, fun _ hb ↦ hb hpD⟩
      exact hup ▸ hDA hpD
    · push Not at hmax
      refine hR hDA hne hdir (fun p hpD ↦ ?_) hslice hu
      obtain ⟨q, hqD, hnot⟩ := hmax p hpD
      obtain ⟨w, hwD, hpw, hqw⟩ := hdir p hpD q hqD
      exact ⟨w, hwD, lt_of_le_of_ne hpw fun heq ↦ hnot (heq ▸ hqw)⟩

end SliceCriterion

/-! ### 2. The Irreducible Scott-Closed Witness `nonSoberWitness` in `DcpoP1 × DcpoP2` -/

section NonSoberWitness

/-- The diagonal lower closure
$A = \downarrow \{(a, a) \mid a \in \max B\} \subseteq P_1 \times P_2$,
constructed in `Theorem \ref{productisnotsober}`. -/
def nonSoberWitness : Set (DcpoP1 × DcpoP2) :=
  {p : DcpoP1 × DcpoP2 | ∃ a : PosetB, IsMax a ∧ p.1 ≤ DcpoP1.base a ∧ p.2 ≤ DcpoP2.base a}

theorem nonSoberWitness_def (p : DcpoP1 × DcpoP2) :
    p ∈ nonSoberWitness ↔
      ∃ a : PosetB, IsMax a ∧ p.1 ≤ DcpoP1.base a ∧ p.2 ≤ DcpoP2.base a :=
  Iff.rfl

@[simp, grind =]
theorem mem_nonSoberWitness {p : DcpoP1 × DcpoP2} :
    p ∈ nonSoberWitness ↔
      ∃ a : PosetB, IsMax a ∧ p.1 ≤ DcpoP1.base a ∧ p.2 ≤ DcpoP2.base a :=
  Iff.rfl

/-- `nonSoberWitness` is a lower set in `DcpoP1 × DcpoP2`. -/
theorem isLowerSet_nonSoberWitness : IsLowerSet nonSoberWitness := by
  rintro p q hpq ⟨a, haMax, ha1, ha2⟩
  exact ⟨a, haMax, hpq.1.trans ha1, hpq.2.trans ha2⟩

private def diagTop (m n : ℕ) : DcpoP1 × DcpoP2 :=
  (DcpoP1.base ⟨m, n, PosetL.top⟩, DcpoP2.base ⟨m, n, PosetL.top⟩)

private def diagEmbed (m n : ℕ) (p : OrderedNatPair) (x : PosetM) : DcpoP1 × DcpoP2 :=
  (DcpoP1.base ⟨m, n, PosetL.embed p x⟩, DcpoP2.base ⟨m, n, PosetL.embed p x⟩)

private lemma diagTop_mem_nonSoberWitness (m n : ℕ) : diagTop m n ∈ nonSoberWitness :=
  ⟨⟨m, n, PosetL.top⟩, PosetB.isMax_iff_top.mpr rfl, le_rfl, le_rfl⟩

private lemma diagEmbed_lt_diagEmbed {m n : ℕ} {p : OrderedNatPair} {x y : PosetM} (h : x < y) :
    diagEmbed m n p x < diagEmbed m n p y := by
  have hB : (⟨m, n, PosetL.embed p x⟩ : PosetB) < ⟨m, n, PosetL.embed p y⟩ :=
    PosetB.rel1_lt ⟨rfl, rfl, PosetL.embed_lt_embed.mpr ⟨rfl, h⟩⟩
  exact ⟨⟨(DcpoP1.base_lt_base.mpr hB).le, (DcpoP2.base_lt_base.mpr hB).le⟩,
    fun ⟨hle, _⟩ ↦ lt_irrefl _ (lt_of_lt_of_le hB (DcpoP1.base_le_base.mp hle))⟩

private lemma isLUB_diagEmbed_range (m n : ℕ) (p : OrderedNatPair) (seq : ℕ → PosetM)
    (hseq : StrictMono seq) :
    IsLUB (Set.range fun k : ℕ ↦ diagEmbed m n p (seq k)) (diagTop m n) := by
  have hmono : Monotone fun k : ℕ ↦ diagEmbed m n p (seq k) := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (diagEmbed_lt_diagEmbed (hseq hlt)).le
  have hlub1 : IsLUB (Set.range fun k : ℕ ↦ DcpoP1.base ⟨m, n, PosetL.embed p (seq k)⟩)
      (DcpoP1.base ⟨m, n, PosetL.top⟩) := by
    let D₁ : Set DcpoP1 := Set.range fun k : ℕ ↦ DcpoP1.base ⟨m, n, PosetL.embed p (seq k)⟩
    have hD₁ne : D₁.Nonempty := Set.range_nonempty _
    have hD₁dir : DirectedOn (· ≤ ·) D₁ :=
      directedOn_range.mpr fun a b ↦ ⟨max a b,
        (hmono (le_max_left a b)).1, (hmono (le_max_right a b)).1⟩
    have hD₁nomax : ∀ u ∈ D₁, ∃ v ∈ D₁, u < v := by
      rintro _ ⟨k, rfl⟩
      exact ⟨_, ⟨k + 1, rfl⟩, DcpoP1.base_lt_base.mpr
        (PosetB.rel1_lt ⟨rfl, rfl, PosetL.embed_lt_embed.mpr ⟨rfl, hseq (Nat.lt_succ_self k)⟩⟩)⟩
    rcases DcpoP1.directed_no_max_classification hD₁ne hD₁dir hD₁nomax with
      ⟨_, _, _, hDeq, _⟩ | ⟨_, _, _, _, _, m₀, n₀, hlubD⟩
    · exfalso
      have hmem : DcpoP1.base ⟨m, n, PosetL.embed p (seq 0)⟩ ∈ D₁ := ⟨0, rfl⟩
      rw [hDeq] at hmem
      obtain ⟨_, _, heq⟩ := hmem
      cases heq
    · have hub : DcpoP1.base ⟨m, n, PosetL.top⟩ ∈ upperBounds D₁ := by
        rintro _ ⟨k, rfl⟩
        exact DcpoP1.base_le_base.mpr (PosetB.le_top_same_coord m n _)
      have hle : (⟨m₀, n₀, PosetL.top⟩ : PosetB) ≤ ⟨m, n, PosetL.top⟩ :=
        DcpoP1.base_le_base.mp (hlubD.2 hub)
      have heq : (⟨m₀, n₀, PosetL.top⟩ : PosetB) = ⟨m, n, PosetL.top⟩ := by
        rcases PosetB.le_def.mp hle with h | hstr
        · exact h
        · exact False.elim (PosetB.not_strictRel_of_top_left rfl hstr)
      exact heq ▸ hlubD
  have hlub2 : IsLUB (Set.range fun k : ℕ ↦ DcpoP2.base ⟨m, n, PosetL.embed p (seq k)⟩)
      (DcpoP2.base ⟨m, n, PosetL.top⟩) := by
    let D₂ : Set DcpoP2 := Set.range fun k : ℕ ↦ DcpoP2.base ⟨m, n, PosetL.embed p (seq k)⟩
    have hD₂ne : D₂.Nonempty := Set.range_nonempty _
    have hD₂dir : DirectedOn (· ≤ ·) D₂ :=
      directedOn_range.mpr fun a b ↦ ⟨max a b,
        (hmono (le_max_left a b)).2, (hmono (le_max_right a b)).2⟩
    have hD₂nomax : ∀ u ∈ D₂, ∃ v ∈ D₂, u < v := by
      rintro _ ⟨k, rfl⟩
      exact ⟨_, ⟨k + 1, rfl⟩, DcpoP2.base_lt_base.mpr
        (PosetB.rel1_lt ⟨rfl, rfl, PosetL.embed_lt_embed.mpr ⟨rfl, hseq (Nat.lt_succ_self k)⟩⟩)⟩
    rcases DcpoP2.directed_no_max_classification hD₂ne hD₂dir hD₂nomax with
      ⟨_, _, _, _, hDeq, _⟩ | ⟨_, _, _, _, _, m₀, n₀, hlubD⟩
    · exfalso
      have hmem : DcpoP2.base ⟨m, n, PosetL.embed p (seq 0)⟩ ∈ D₂ := ⟨0, rfl⟩
      rw [hDeq] at hmem
      obtain ⟨_, _, heq⟩ := hmem
      cases heq
    · have hub : DcpoP2.base ⟨m, n, PosetL.top⟩ ∈ upperBounds D₂ := by
        rintro _ ⟨k, rfl⟩
        exact DcpoP2.base_le_base.mpr (PosetB.le_top_same_coord m n _)
      have hle : (⟨m₀, n₀, PosetL.top⟩ : PosetB) ≤ ⟨m, n, PosetL.top⟩ :=
        DcpoP2.base_le_base.mp (hlubD.2 hub)
      have heq : (⟨m₀, n₀, PosetL.top⟩ : PosetB) = ⟨m, n, PosetL.top⟩ := by
        rcases PosetB.le_def.mp hle with h | hstr
        · exact h
        · exact False.elim (PosetB.not_strictRel_of_top_left rfl hstr)
      exact heq ▸ hlubD
  dsimp [diagTop]
  rw [isLUB_prod]
  refine ⟨?_, ?_⟩
  · convert hlub1 using 1
    ext x; simp [diagEmbed]
  · convert hlub2 using 1
    ext y; simp [diagEmbed]

private lemma diagEmbed_nat_hit {U : Set (DcpoP1 × DcpoP2)} (hUinacc : DirSupInacc U)
    {m n : ℕ} (p : OrderedNatPair) (hm : diagTop m n ∈ U) :
    ∃ k : ℕ, diagEmbed m n p (PosetM.nat k) ∈ U := by
  have hseq : StrictMono (fun k : ℕ ↦ PosetM.nat k) := fun _ _ h ↦ PosetM.nat_lt_nat.mpr h
  have hmono : Monotone fun k : ℕ ↦ diagEmbed m n p (PosetM.nat k) := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (diagEmbed_lt_diagEmbed (hseq hlt)).le
  have hdir : DirectedOn (· ≤ ·) (Set.range fun k : ℕ ↦ diagEmbed m n p (PosetM.nat k)) :=
    directedOn_range.mpr fun a b ↦ ⟨max a b, hmono (le_max_left a b), hmono (le_max_right a b)⟩
  obtain ⟨_, ⟨k, rfl⟩, hkU⟩ :=
    hUinacc (Set.range_nonempty _) hdir (isLUB_diagEmbed_range m n p _ hseq) hm
  exact ⟨k, hkU⟩

private lemma diagEmbed_rel2_step {U : Set (DcpoP1 × DcpoP2)} (hUup : IsUpperSet U)
    (hUinacc : DirSupInacc U) {m n : ℕ} (hm : diagTop m n ∈ U) :
    ∃ m' : ℕ, diagTop m' (n + 1) ∈ U := by
  let p : OrderedNatPair := ⟨m, m + 1, Nat.lt_succ_self m⟩
  let w : ℕ → PosetWord := Nat.rec (PosetWord.single 0) fun _ prev ↦ prev.snoc 0
  have hwstep : ∀ k : ℕ, w k < w (k + 1) := fun k ↦ PosetWord.lt_snoc (w k) 0
  have hwstrict : StrictMono w := strictMono_nat_of_lt_succ hwstep
  have hseq : StrictMono (fun k : ℕ ↦ PosetM.word (w k)) :=
    fun _ _ h ↦ PosetM.word_lt_word.mpr (hwstrict h)
  have hmono : Monotone fun k : ℕ ↦ diagEmbed m n p (PosetM.word (w k)) := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (diagEmbed_lt_diagEmbed (hseq hlt)).le
  have hdir : DirectedOn (· ≤ ·) (Set.range fun k : ℕ ↦ diagEmbed m n p (PosetM.word (w k))) :=
    directedOn_range.mpr fun a b ↦ ⟨max a b, hmono (le_max_left a b), hmono (le_max_right a b)⟩
  obtain ⟨_, ⟨k₀, rfl⟩, hk₀U⟩ :=
    hUinacc (Set.range_nonempty _) hdir (isLUB_diagEmbed_range m n p _ hseq) hm
  have hrel : (⟨m, n, PosetL.embed p (PosetM.word (w k₀))⟩ : PosetB) <
      ⟨fWord p (w k₀), n + 1, PosetL.top⟩ :=
    PosetB.rel2_lt ⟨p, n, w k₀, rfl, rfl⟩
  exact ⟨fWord p (w k₀),
    hUup ⟨(DcpoP1.base_lt_base.mpr hrel).le, (DcpoP2.base_lt_base.mpr hrel).le⟩ hk₀U⟩

private lemma diagTop_step_iter {U : Set (DcpoP1 × DcpoP2)} (hUup : IsUpperSet U)
    (hUinacc : DirSupInacc U) {m n : ℕ} (hm : diagTop m n ∈ U) (d : ℕ) :
    ∃ m' : ℕ, diagTop m' (n + d) ∈ U := by
  induction d with
  | zero => exact ⟨m, hm⟩
  | succ d ih =>
    obtain ⟨m₁, hm₁⟩ := ih
    obtain ⟨m₂, hm₂⟩ := diagEmbed_rel2_step hUup hUinacc hm₁
    exact ⟨m₂, by simpa [Nat.add_assoc] using hm₂⟩

private lemma diagTop_same_layer_inter {U V : Set (DcpoP1 × DcpoP2)}
    (hUup : IsUpperSet U) (hUinacc : DirSupInacc U)
    (hVup : IsUpperSet V) (hVinacc : DirSupInacc V)
    {m₁ m₂ n : ℕ} (hlt : m₁ < m₂) (hm₁ : diagTop m₁ n ∈ U) (hm₂ : diagTop m₂ n ∈ V) :
    ∃ m' : ℕ, diagTop m' (n + 1) ∈ U ∩ V := by
  let p : OrderedNatPair := ⟨m₁, m₂, hlt⟩
  obtain ⟨k₀, hk₀V⟩ := diagEmbed_nat_hit hVinacc p hm₂
  have hrel3 : (⟨m₂, n, PosetL.embed p (PosetM.nat k₀)⟩ : PosetB) <
      ⟨fWord p (PosetWord.single k₀), n + 1, PosetL.top⟩ :=
    PosetB.rel3_lt ⟨p, n, k₀, rfl, rfl⟩
  have hV0 : diagTop (fWord p (PosetWord.single k₀)) (n + 1) ∈ V :=
    hVup ⟨(DcpoP1.base_lt_base.mpr hrel3).le, (DcpoP2.base_lt_base.mpr hrel3).le⟩ hk₀V
  have hstep : ∀ s : PosetWord, diagTop (fWord p s) (n + 1) ∈ V →
      ∃ k : ℕ, diagTop (fWord p (s.snoc k)) (n + 1) ∈ V := by
    intro s hsV
    obtain ⟨k, hkV⟩ := diagEmbed_nat_hit hVinacc p hsV
    have hrel4 : (⟨fWord p s, n + 1, PosetL.embed p (PosetM.nat k)⟩ : PosetB) <
        ⟨fWord p (s.snoc k), n + 1, PosetL.top⟩ :=
      PosetB.rel4_lt ⟨p, n + 1, s, k, rfl, rfl⟩
    exact ⟨k, hVup ⟨(DcpoP1.base_lt_base.mpr hrel4).le, (DcpoP2.base_lt_base.mpr hrel4).le⟩ hkV⟩
  classical
  let w : ℕ → PosetWord := Nat.rec (PosetWord.single k₀) fun _ prev ↦
    if h : diagTop (fWord p prev) (n + 1) ∈ V then prev.snoc (Classical.choose (hstep prev h))
    else prev.snoc 0
  have hwV : ∀ r : ℕ, diagTop (fWord p (w r)) (n + 1) ∈ V := by
    intro r
    induction r with
    | zero => exact hV0
    | succ r ih =>
      change diagTop (fWord p (if h : diagTop (fWord p (w r)) (n + 1) ∈ V then
        (w r).snoc (Classical.choose (hstep (w r) h)) else (w r).snoc 0)) (n + 1) ∈ V
      simp only [ih, ↓reduceDIte]
      exact Classical.choose_spec (hstep (w r) ih)
  have hwstep : ∀ r : ℕ, w r < w (r + 1) := by
    intro r
    change w r < if h : diagTop (fWord p (w r)) (n + 1) ∈ V then
      (w r).snoc (Classical.choose (hstep (w r) h)) else (w r).snoc 0
    split_ifs <;> exact PosetWord.lt_snoc _ _
  have hwstrict : StrictMono w := strictMono_nat_of_lt_succ hwstep
  have hseq : StrictMono (fun r : ℕ ↦ PosetM.word (w r)) :=
    fun _ _ h ↦ PosetM.word_lt_word.mpr (hwstrict h)
  have hmono : Monotone fun r : ℕ ↦ diagEmbed m₁ n p (PosetM.word (w r)) := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt'
    · exact le_rfl
    · exact (diagEmbed_lt_diagEmbed (hseq hlt')).le
  have hdir : DirectedOn (· ≤ ·) (Set.range fun r : ℕ ↦ diagEmbed m₁ n p (PosetM.word (w r))) :=
    directedOn_range.mpr fun a b ↦ ⟨max a b, hmono (le_max_left a b), hmono (le_max_right a b)⟩
  obtain ⟨_, ⟨rStar, rfl⟩, hrStarU⟩ :=
    hUinacc (Set.range_nonempty _) hdir (isLUB_diagEmbed_range m₁ n p _ hseq) hm₁
  have hrel2 : (⟨m₁, n, PosetL.embed p (PosetM.word (w rStar))⟩ : PosetB) <
      ⟨fWord p (w rStar), n + 1, PosetL.top⟩ :=
    PosetB.rel2_lt ⟨p, n, w rStar, rfl, rfl⟩
  have hUres : diagTop (fWord p (w rStar)) (n + 1) ∈ U :=
    hUup ⟨(DcpoP1.base_lt_base.mpr hrel2).le, (DcpoP2.base_lt_base.mpr hrel2).le⟩ hrStarU
  exact ⟨fWord p (w rStar), hUres, hwV rStar⟩

/-- **Claim 1 of `Theorem \ref{productisnotsober}`**: `nonSoberWitness` is irreducible in
`WithScott (DcpoP1 × DcpoP2)`. -/
theorem isIrreducible_nonSoberWitness :
    IsIrreducible (WithScott.toScott '' nonSoberWitness : Set (WithScott (DcpoP1 × DcpoP2))) := by
  have _ : IsScott (WithScott (DcpoP1 × DcpoP2)) univ := ⟨rfl⟩
  refine ⟨⟨WithScott.toScott (diagTop 0 0), diagTop 0 0, diagTop_mem_nonSoberWitness 0 0, rfl⟩,
    ?_⟩
  intro U_sc V_sc hU_sc hV_sc hSU hSV
  let U : Set (DcpoP1 × DcpoP2) := WithScott.toScott ⁻¹' U_sc
  let V : Set (DcpoP1 × DcpoP2) := WithScott.toScott ⁻¹' V_sc
  have hUopen : IsUpperSet U ∧ DirSupInacc U := by
    have h := (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
      (α := WithScott (DcpoP1 × DcpoP2)) (D := univ)).mp hU_sc
    exact ⟨h.1, dirSupInaccOn_univ.mp h.2⟩
  have hVopen : IsUpperSet V ∧ DirSupInacc V := by
    have h := (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
      (α := WithScott (DcpoP1 × DcpoP2)) (D := univ)).mp hV_sc
    exact ⟨h.1, dirSupInaccOn_univ.mp h.2⟩
  obtain ⟨_, ⟨x₁, ⟨a₁, ha₁Max, hxa₁, hya₁⟩, rfl⟩, hx₁U⟩ := hSU
  obtain ⟨_, ⟨x₂, ⟨a₂, ha₂Max, hxa₂, hya₂⟩, rfl⟩, hx₂V⟩ := hSV
  have ha₁top : a₁ = ⟨a₁.fst, a₁.snd, PosetL.top⟩ :=
    PosetB.ext rfl rfl (PosetB.isMax_iff_top.mp ha₁Max)
  have ha₂top : a₂ = ⟨a₂.fst, a₂.snd, PosetL.top⟩ :=
    PosetB.ext rfl rfl (PosetB.isMax_iff_top.mp ha₂Max)
  have hm₁ : diagTop a₁.fst a₁.snd ∈ U :=
    hUopen.1 ⟨hxa₁.trans (DcpoP1.base_le_base.mpr (by rw [ha₁top])),
      hya₁.trans (DcpoP2.base_le_base.mpr (by rw [ha₁top]))⟩ hx₁U
  have hm₂ : diagTop a₂.fst a₂.snd ∈ V :=
    hVopen.1 ⟨hxa₂.trans (DcpoP1.base_le_base.mpr (by rw [ha₂top])),
      hya₂.trans (DcpoP2.base_le_base.mpr (by rw [ha₂top]))⟩ hx₂V
  have hsame : ∀ {m₁ m₂ n : ℕ}, diagTop m₁ n ∈ U → diagTop m₂ n ∈ V →
      (WithScott.toScott '' nonSoberWitness ∩ (U_sc ∩ V_sc)).Nonempty := by
    intro m₁ m₂ n h₁ h₂
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · obtain ⟨m', hm'⟩ := diagTop_same_layer_inter hUopen.1 hUopen.2 hVopen.1 hVopen.2 hlt h₁ h₂
      exact ⟨WithScott.toScott (diagTop m' (n + 1)),
        ⟨diagTop m' (n + 1), diagTop_mem_nonSoberWitness _ _, rfl⟩, hm'⟩
    · exact ⟨WithScott.toScott (diagTop m₁ n),
        ⟨diagTop m₁ n, diagTop_mem_nonSoberWitness _ _, rfl⟩, h₁, h₂⟩
    · obtain ⟨m', hm'⟩ := diagTop_same_layer_inter hVopen.1 hVopen.2 hUopen.1 hUopen.2 hgt h₂ h₁
      exact ⟨WithScott.toScott (diagTop m' (n + 1)),
        ⟨diagTop m' (n + 1), diagTop_mem_nonSoberWitness _ _, rfl⟩, hm'.2, hm'.1⟩
  rcases le_or_gt a₁.snd a₂.snd with hn | hn
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨m', hm'⟩ := diagTop_step_iter hUopen.1 hUopen.2 hm₁ d
    rw [← hd] at hm'
    exact hsame hm' hm₂
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn.le
    obtain ⟨m', hm'⟩ := diagTop_step_iter hVopen.1 hVopen.2 hm₂ d
    rw [← hd] at hm'
    exact hsame hm₁ hm'

private lemma le_top_posetB_cases {b₀ : PosetB} {m n : ℕ}
    (hle : b₀ ≤ ⟨m, n, PosetL.top⟩) :
    (m = b₀.fst ∧ n = b₀.snd) ∨
    (∃ (p : OrderedNatPair) (x₀ y : PosetWord),
      b₀.fst = p.fst ∧ n = b₀.snd + 1 ∧ m = fWord p y ∧
      b₀.trd = PosetL.embed p (PosetM.word x₀) ∧ x₀ ≤ y) ∨
    (∃ (p : OrderedNatPair) (x₀ y : ℕ),
      b₀.fst = p.snd ∧ n = b₀.snd + 1 ∧ m = fWord p (PosetWord.single y) ∧
      b₀.trd = PosetL.embed p (PosetM.nat x₀) ∧ x₀ ≤ y) ∨
    (∃ (p : OrderedNatPair) (s : PosetWord) (x₀ y : ℕ),
      b₀.fst = fWord p s ∧ n = b₀.snd ∧ m = fWord p (s.snoc y) ∧
      b₀.trd = PosetL.embed p (PosetM.nat x₀) ∧ x₀ ≤ y) := by
  rcases PosetB.le_def.mp hle with rfl | hstr
  · exact Or.inl ⟨rfl, rfl⟩
  · rcases hstr with ⟨h1, h2, _⟩ | h2 | h3 | h4 | h12 | h13 | h14
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · rcases b₀ with ⟨m₀, n₀, x₀⟩
      exact Or.inr (Or.inl (PosetB.rel2_or_comp_spec (Or.inl h2)))
    · rcases b₀ with ⟨m₀, n₀, x₀⟩
      exact Or.inr (Or.inr (Or.inl (PosetB.rel3_or_comp_spec (Or.inl h3))))
    · rcases b₀ with ⟨m₀, n₀, x₀⟩
      exact Or.inr (Or.inr (Or.inr (PosetB.rel4_or_comp_spec (Or.inl h4))))
    · rcases b₀ with ⟨m₀, n₀, x₀⟩
      exact Or.inr (Or.inl (PosetB.rel2_or_comp_spec (Or.inr h12)))
    · rcases b₀ with ⟨m₀, n₀, x₀⟩
      exact Or.inr (Or.inr (Or.inl (PosetB.rel3_or_comp_spec (Or.inr h13))))
    · rcases b₀ with ⟨m₀, n₀, x₀⟩
      exact Or.inr (Or.inr (Or.inr (PosetB.rel4_or_comp_spec (Or.inr h14))))

private lemma posetB_directed_lub_mem_of_common_upper {DB : Set PosetB} {b₀ : PosetB}
    (hDBne : DB.Nonempty) (hDBdir : DirectedOn (· ≤ ·) DB) (hDBnomax : ∀ u ∈ DB, ∃ v ∈ DB, u < v)
    {topB : PosetB} (hlub : IsLUB DB topB)
    (hcov : ∀ u ∈ DB, ∃ a : PosetB, IsMax a ∧ u ≤ a ∧ b₀ ≤ a) :
    ∃ a : PosetB, IsMax a ∧ topB ≤ a ∧ b₀ ≤ a := by
  by_cases htop : ∃ a : PosetB, IsMax a ∧ topB ≤ a ∧ b₀ ≤ a
  · exact htop
  exfalso
  obtain ⟨m₀, n₀, p₀, hfib, hMdir, hMnomax, hlubB⟩ :=
    PosetB.directed_no_max_classification hDBne hDBdir hDBnomax
  have htop_eq : topB = ⟨m₀, n₀, PosetL.top⟩ := hlub.unique hlubB
  subst htop_eq
  have hb₀_not : ¬ (b₀ ≤ ⟨m₀, n₀, PosetL.top⟩) := fun hb₀ ↦
    htop ⟨⟨m₀, n₀, PosetL.top⟩, PosetB.isMax_iff_top.mpr rfl, le_rfl, hb₀⟩
  have hne_coord : ∀ {u a : PosetB}, u ∈ DB → IsMax a → u ≤ a → b₀ ≤ a →
      (a.fst, a.snd) ≠ (m₀, n₀) := by
    intro u a _ haMax _ hba hcoord
    obtain ⟨h1, h2⟩ := Prod.mk.inj hcoord
    have haeq : a = ⟨m₀, n₀, PosetL.top⟩ := PosetB.ext h1 h2 (PosetB.isMax_iff_top.mp haMax)
    exact hb₀_not (haeq ▸ hba)
  obtain ⟨u₀, hu₀DB⟩ := hDBne
  obtain ⟨x₀, hx₀⟩ := hfib u₀ hu₀DB
  have hx₀M : (⟨m₀, n₀, PosetL.embed p₀ x₀⟩ : PosetB) ∈ DB := hx₀ ▸ hu₀DB
  rcases x₀ with ⟨k₀ | w₀⟩
  · have hnat_all : ∀ u ∈ DB, ∃ k : ℕ, u = ⟨m₀, n₀, PosetL.embed p₀ (PosetM.nat k)⟩ := by
      intro u hu
      obtain ⟨x, rfl⟩ := hfib u hu
      obtain ⟨w, _, hk₀w, hxw⟩ := hMdir (PosetM.nat k₀) hx₀M x hu
      rcases w with ⟨_ | _⟩
      · rcases x with ⟨k | _⟩
        · exact ⟨k, rfl⟩
        · exact False.elim (PosetM.not_word_le_nat hxw)
      · exact False.elim (PosetM.not_nat_le_word hk₀w)
    let DN : Set ℕ := {k : ℕ | (⟨m₀, n₀, PosetL.embed p₀ (PosetM.nat k)⟩ : PosetB) ∈ DB}
    have hDNunbdd : ∀ K : ℕ, ∃ k ∈ DN, K < k := by
      have hstep : ∀ k ∈ DN, ∃ k' ∈ DN, k < k' := by
        intro k hk
        obtain ⟨y, hyDB, hlt⟩ := hMnomax (PosetM.nat k) hk
        rcases y with ⟨k' | _⟩
        · exact ⟨k', hyDB, PosetM.nat_lt_nat.mp hlt⟩
        · exact False.elim (PosetM.not_nat_lt_word hlt)
      intro K
      induction K with
      | zero =>
        obtain ⟨k₁, hk₁, hlt⟩ := hstep k₀ hx₀M
        exact ⟨k₁, hk₁, lt_of_le_of_lt (Nat.zero_le k₀) hlt⟩
      | succ K ih =>
        obtain ⟨k, hk, hKk⟩ := ih
        obtain ⟨k', hk', hkk'⟩ := hstep k hk
        exact ⟨k', hk', lt_of_le_of_lt hKk hkk'⟩
    classical
    let B₁ : ℕ := if h : ∃ y : ℕ, b₀.fst = fWord p₀ (PosetWord.single y) then h.choose else 0
    let B₂ : ℕ :=
      if h : ∃ y : ℕ, b₀.trd = PosetL.embed p₀ (PosetM.word (PosetWord.single y))
      then h.choose else 0
    let B_snoc1 : ℕ :=
      if h : ∃ (s : PosetWord) (y : ℕ), m₀ = fWord p₀ s ∧ b₀.fst = fWord p₀ (s.snoc y)
      then h.choose_spec.choose else 0
    let B_snoc2 : ℕ :=
      if h : ∃ (s : PosetWord) (y : ℕ), m₀ = fWord p₀ s ∧
        b₀.trd = PosetL.embed p₀ (PosetM.word (s.snoc y))
      then h.choose_spec.choose else 0
    obtain ⟨k, hkDN, hKk⟩ := hDNunbdd (max (max B₁ B₂) (max B_snoc1 B_snoc2))
    obtain ⟨a, haMax, hua, hba⟩ := hcov _ hkDN
    have haTop : a.trd = PosetL.top := PosetB.isMax_iff_top.mp haMax
    have haeq : a = ⟨a.fst, a.snd, PosetL.top⟩ := PosetB.ext rfl rfl haTop
    have hcoord : (a.fst, a.snd) ≠ (m₀, n₀) := hne_coord hkDN haMax hua hba
    have hult : (⟨m₀, n₀, PosetL.embed p₀ (PosetM.nat k)⟩ : PosetB) <
        ⟨a.fst, a.snd, PosetL.top⟩ := by
      refine haeq ▸ lt_of_le_of_ne hua ?_
      intro heq
      have htrd : PosetL.embed p₀ (PosetM.nat k) = PosetL.top := by
        simpa using congrArg PosetB.trd (heq.trans haeq)
      cases htrd
    have hba' : b₀ ≤ ⟨a.fst, a.snd, PosetL.top⟩ := haeq ▸ hba
    by_cases hsnd : a.snd = n₀
    · have hmne : m₀ ≠ a.fst := fun h ↦ hcoord (Prod.ext h.symm hsnd)
      obtain ⟨s₀, _, y, h_nat, hm₀_s₀, haf, hky⟩ :=
        same_layer_lt_top_spec hmne (hsnd ▸ hult)
      have hky' : k ≤ y := by cases h_nat; exact hky
      rcases le_top_posetB_cases hba' with
        ⟨hb1, _⟩ | ⟨p', x', z', hb1, hsn', hzf, htr', hxz⟩ |
        ⟨p', _, z', _, _, hzf, _, _⟩ | ⟨p', s', _, z', hb1, hsn', hzf, htr', _⟩
      · have h_ex : ∃ (s : PosetWord) (y : ℕ), m₀ = fWord p₀ s ∧ b₀.fst = fWord p₀ (s.snoc y) :=
          ⟨s₀, y, hm₀_s₀, hb1.symm.trans haf⟩
        have hy_eq : B_snoc1 = y := by
          dsimp only [B_snoc1]
          simp only [h_ex, ↓reduceDIte]
          have hsp := h_ex.choose_spec.choose_spec
          have hsn_eq : h_ex.choose.snoc h_ex.choose_spec.choose = s₀.snoc y :=
            fWord_injective p₀ (hsp.2.symm.trans (hb1.symm.trans haf))
          exact (PosetWord.snoc_inj hsn_eq).2
        omega
      · obtain ⟨hp', hzw⟩ := fWord_eq_iff.mp (hzf.symm.trans haf)
        rw [hp'] at hb1 htr'
        rw [hzw] at hxz
        rcases PosetWord.le_snoc_iff.mp hxz with rfl | hx's₀
        · have h_ex : ∃ (s : PosetWord) (y : ℕ), m₀ = fWord p₀ s ∧
              b₀.trd = PosetL.embed p₀ (PosetM.word (s.snoc y)) := ⟨s₀, y, hm₀_s₀, htr'⟩
          have hy_eq : B_snoc2 = y := by
            dsimp only [B_snoc2]
            simp only [h_ex, ↓reduceDIte]
            have hsp := h_ex.choose_spec.choose_spec
            have htr_eq := hsp.2.symm.trans htr'
            have hsn_eq : h_ex.choose.snoc h_ex.choose_spec.choose = s₀.snoc y := by
              simpa [PosetL.embed.injEq, PosetM.word_inj] using htr_eq
            exact (PosetWord.snoc_inj hsn_eq).2
          omega
        · exfalso
          apply hb₀_not
          have hb_eq : b₀ = ⟨p₀.fst, b₀.snd, PosetL.embed p₀ (PosetM.word x')⟩ :=
            PosetB.ext hb1 rfl htr'
          have hn₀_eq : b₀.snd + 1 = n₀ := by omega
          rw [hb_eq, hm₀_s₀, ← hn₀_eq]
          rcases eq_or_lt_of_le hx's₀ with rfl | hxlt
          · exact (PosetB.rel2_lt ⟨p₀, b₀.snd, x', rfl, rfl⟩).le
          · exact ((PosetB.rel1_lt
              (u := ⟨p₀.fst, b₀.snd, PosetL.embed p₀ (PosetM.word x')⟩)
              (v := ⟨p₀.fst, b₀.snd, PosetL.embed p₀ (PosetM.word s₀)⟩)
              ⟨rfl, rfl, PosetL.embed_lt_embed.mpr ⟨rfl, PosetM.word_lt_word.mpr hxlt⟩⟩).trans
              (PosetB.rel2_lt ⟨p₀, b₀.snd, s₀, rfl, rfl⟩)).le
      · obtain ⟨_, hw⟩ := fWord_eq_iff.mp (hzf.symm.trans haf)
        have hlen := congrArg PosetWord.len hw
        simp only [PosetWord.single_len, PosetWord.snoc_len] at hlen
        have := PosetWord.one_le_len s₀
        omega
      · obtain ⟨hp', hzw⟩ := fWord_eq_iff.mp (hzf.symm.trans haf)
        rw [hp'] at hb1 htr'
        obtain ⟨hs_eq, _⟩ := PosetWord.snoc_inj hzw
        subst s'
        apply hb₀_not
        have hb_eq : b₀ = ⟨m₀, n₀, PosetL.embed p₀ (PosetM.nat _)⟩ :=
          PosetB.ext (hb1.trans hm₀_s₀.symm) (hsn'.symm.trans hsnd) htr'
        rw [hb_eq]
        exact PosetB.le_top_same_coord m₀ n₀ _
    · obtain ⟨_, h23⟩ := PosetB.rel23_or_comp_of_lt_ne_snd (Ne.symm hsnd) hult
      rcases h23 with h2 | h3
      · obtain ⟨_, _, _, _, _, _, heq, _⟩ := PosetB.rel2_or_comp_spec h2
        cases heq
      · obtain ⟨_, _, y, hm₀_p, ha_snd, haf, hx_eq, hky⟩ := PosetB.rel3_or_comp_spec h3
        cases hx_eq
        rcases le_top_posetB_cases hba' with
          ⟨hb1, _⟩ | ⟨p', x', z', _, _, hzf, htr', hxz⟩ |
          ⟨p', x', _, hb1, hsn', hzf, htr', _⟩ | ⟨p', s', _, _, _, _, hzf, _, _⟩
        · have h_ex : ∃ y : ℕ, b₀.fst = fWord p₀ (PosetWord.single y) := ⟨y, hb1.symm.trans haf⟩
          have hy_eq : B₁ = y := by
            dsimp only [B₁]
            simp only [h_ex, ↓reduceDIte]
            exact PosetWord.single_inj.mp (fWord_injective p₀ (h_ex.choose_spec.symm.trans
              (hb1.symm.trans haf)))
          omega
        · obtain ⟨hp', hzw⟩ := fWord_eq_iff.mp (hzf.symm.trans haf)
          rw [hp'] at htr'
          rw [hzw] at hxz
          have hx_single : x' = PosetWord.single y := PosetWord.le_single_iff.mp hxz
          subst x'
          have h_ex : ∃ y : ℕ, b₀.trd = PosetL.embed p₀ (PosetM.word (PosetWord.single y)) :=
            ⟨y, htr'⟩
          have hy_eq : B₂ = y := by
            dsimp only [B₂]
            simp only [h_ex, ↓reduceDIte]
            have heq := h_ex.choose_spec.symm.trans htr'
            have hweq : PosetWord.single h_ex.choose = PosetWord.single y := by
              simpa [PosetL.embed.injEq, PosetM.word_inj] using heq
            exact PosetWord.single_inj.mp hweq
          omega
        · obtain ⟨hp', _⟩ := fWord_eq_iff.mp (hzf.symm.trans haf)
          rw [hp'] at hb1 htr'
          apply hb₀_not
          have hb_eq : b₀ = ⟨m₀, n₀, PosetL.embed p₀ (PosetM.nat x')⟩ :=
            PosetB.ext (hb1.trans hm₀_p.symm) (by dsimp; omega) htr'
          rw [hb_eq]
          exact PosetB.le_top_same_coord m₀ n₀ _
        · obtain ⟨_, hzw⟩ := fWord_eq_iff.mp (hzf.symm.trans haf)
          have hlen := congrArg PosetWord.len hzw
          simp only [PosetWord.snoc_len, PosetWord.single_len] at hlen
          have := PosetWord.one_le_len s'
          omega
  · have hword_all : ∀ u ∈ DB, ∃ w : PosetWord, u = ⟨m₀, n₀, PosetL.embed p₀ (PosetM.word w)⟩ :=
      by
        intro u hu
        obtain ⟨x, rfl⟩ := hfib u hu
        obtain ⟨z, _, hw₀z, hxz⟩ := hMdir (PosetM.word w₀) hx₀M x hu
        rcases z with ⟨_ | _⟩
        · exact False.elim (PosetM.not_word_le_nat hw₀z)
        · rcases x with ⟨_ | w⟩
          · exact False.elim (PosetM.not_nat_le_word hxz)
          · exact ⟨w, rfl⟩
    let DW : Set PosetWord :=
      {w : PosetWord | (⟨m₀, n₀, PosetL.embed p₀ (PosetM.word w)⟩ : PosetB) ∈ DB}
    have hDWnomax : ∀ w ∈ DW, ∃ w' ∈ DW, w < w' := by
      intro w hw
      obtain ⟨y, hyDB, hlt⟩ := hMnomax (PosetM.word w) hw
      rcases y with ⟨_ | w'⟩
      · exact False.elim (PosetM.not_word_lt_nat hlt)
      · exact ⟨w', hyDB, PosetM.word_lt_word.mp hlt⟩
    classical
    let L₁ : ℕ := if h : ∃ y : PosetWord, b₀.fst = fWord p₀ y then h.choose.len else 0
    let L₂ : ℕ := if h : ∃ s : PosetWord, b₀.fst = fWord p₀ s then h.choose.len + 1 else 0
    obtain ⟨w, hwDW, hLlt⟩ :=
      PosetWord.len_unbounded_of_no_max ⟨w₀, hx₀M⟩ hDWnomax (max 1 (max L₁ L₂))
    obtain ⟨a, haMax, hua, hba⟩ := hcov _ hwDW
    have haTop : a.trd = PosetL.top := PosetB.isMax_iff_top.mp haMax
    have haeq : a = ⟨a.fst, a.snd, PosetL.top⟩ := PosetB.ext rfl rfl haTop
    have hcoord : (a.fst, a.snd) ≠ (m₀, n₀) := hne_coord hwDW haMax hua hba
    have hult : (⟨m₀, n₀, PosetL.embed p₀ (PosetM.word w)⟩ : PosetB) <
        ⟨a.fst, a.snd, PosetL.top⟩ := by
      refine haeq ▸ lt_of_le_of_ne hua ?_
      intro heq
      have htrd : PosetL.embed p₀ (PosetM.word w) = PosetL.top := by
        simpa using congrArg PosetB.trd (heq.trans haeq)
      cases htrd
    have hba' : b₀ ≤ ⟨a.fst, a.snd, PosetL.top⟩ := haeq ▸ hba
    have hsnd_ne : n₀ ≠ a.snd := by
      intro hsnd
      have hmne : m₀ ≠ a.fst := fun h ↦ hcoord (Prod.ext h.symm hsnd.symm)
      obtain ⟨_, _, _, heq, _⟩ := same_layer_lt_top_spec hmne (hsnd ▸ hult)
      cases heq
    obtain ⟨_, h23⟩ := PosetB.rel23_or_comp_of_lt_ne_snd hsnd_ne hult
    rcases h23 with h2 | h3
    · obtain ⟨p_w, x_w, y, hm₀_p, ha_snd, haf, hx_eq, hwy⟩ := PosetB.rel2_or_comp_spec h2
      obtain ⟨hp_w, hwx_eq⟩ : p₀ = p_w ∧ w = x_w := by
        simpa [PosetL.embed.injEq, PosetM.word_inj] using hx_eq
      rw [← hp_w] at hm₀_p haf
      rw [← hwx_eq] at hwy
      have hlen_wy : w.len ≤ y.len := List.IsPrefix.length_le (PosetWord.le_def.mp hwy)
      rcases le_top_posetB_cases hba' with
        ⟨hb1, _⟩ | ⟨p', x', z', hb1, hsn', hzf, htr', _⟩ |
        ⟨_, _, z', _, _, hzf, _, _⟩ | ⟨p', s', _, z', hb1, _, hzf, _, _⟩
      · have h_ex : ∃ y : PosetWord, b₀.fst = fWord p₀ y := ⟨y, hb1.symm.trans haf⟩
        have hlen₁ : y.len = L₁ := by
          dsimp only [L₁]
          simp only [h_ex, ↓reduceDIte]
          exact (congrArg PosetWord.len
            (fWord_injective p₀ (h_ex.choose_spec.symm.trans (hb1.symm.trans haf)))).symm
        omega
      · obtain ⟨hp', _⟩ := fWord_eq_iff.mp (hzf.symm.trans haf)
        rw [hp'] at hb1 htr'
        apply hb₀_not
        have hb_eq : b₀ = ⟨m₀, n₀, PosetL.embed p₀ (PosetM.word x')⟩ :=
          PosetB.ext (hb1.trans hm₀_p.symm) (by dsimp; omega) htr'
        rw [hb_eq]
        exact PosetB.le_top_same_coord m₀ n₀ _
      · obtain ⟨_, hw⟩ := fWord_eq_iff.mp (hzf.symm.trans haf)
        have hlen := congrArg PosetWord.len hw
        rw [PosetWord.single_len] at hlen
        omega
      · obtain ⟨hp', hzw⟩ := fWord_eq_iff.mp (hzf.symm.trans haf)
        rw [hp'] at hb1
        have h_ex : ∃ s : PosetWord, b₀.fst = fWord p₀ s := ⟨s', hb1⟩
        have hlen_y : y.len = s'.len + 1 := by
          have := congrArg PosetWord.len hzw
          simpa [PosetWord.snoc_len] using this.symm
        have hlen₂ : y.len = L₂ := by
          dsimp only [L₂]
          simp only [h_ex, ↓reduceDIte]
          have hs_eq : h_ex.choose = s' := fWord_injective p₀ (h_ex.choose_spec.symm.trans hb1)
          rw [hs_eq, hlen_y]
        omega
    · obtain ⟨_, _, _, _, _, _, heq, _⟩ := PosetB.rel3_or_comp_spec h3
      cases heq

private lemma not_top_le_base_p1 (a : PosetB) : ¬ (DcpoP1.top ≤ DcpoP1.base a) := by
  intro h
  cases le_antisymm (DcpoP1.le_top _) h

private lemma not_top_le_base_p2 (a : PosetB) : ¬ (DcpoP2.top ≤ DcpoP2.base a) := by
  intro h
  cases le_antisymm (DcpoP2.le_top _) h

/-- **Claim 2.1 of `Theorem \ref{productisnotsober}`**: every horizontal directed slice of
`nonSoberWitness` without a greatest element has its supremum in `nonSoberWitness`. -/
private lemma nonSoberWitness_left_slice {D : Set (DcpoP1 × DcpoP2)} {y₀ : DcpoP2}
    (hDA : D ⊆ nonSoberWitness) (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D)
    (hDnomax : ∀ p ∈ D, ∃ q ∈ D, p < q) (hslice : ∀ p ∈ D, p.2 = y₀)
    {u : DcpoP1 × DcpoP2} (hlub : IsLUB D u) : u ∈ nonSoberWitness := by
  let D₁ : Set DcpoP1 := Prod.fst '' D
  have hD₁ne : D₁.Nonempty := hDne.image Prod.fst
  have hD₁dir : DirectedOn (· ≤ ·) D₁ := directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h.1)
  have hD₁nomax : ∀ x ∈ D₁, ∃ x' ∈ D₁, x < x' := by
    rintro _ ⟨⟨x, y⟩, hxyD, rfl⟩
    obtain ⟨⟨x', y'⟩, hxy'D, hlt⟩ := hDnomax (x, y) hxyD
    have hy : y = y₀ := hslice (x, y) hxyD
    have hy' : y' = y₀ := hslice (x', y') hxy'D
    subst y y'
    refine ⟨x', ⟨(x', y₀), hxy'D, rfl⟩, lt_of_le_of_ne hlt.1.1 ?_⟩
    rintro rfl
    exact hlt.ne rfl
  have hu₂ : u.2 = y₀ := by
    have himg : Prod.snd '' D = {y₀} := by
      ext y
      constructor
      · rintro ⟨p, hpD, rfl⟩; exact hslice p hpD
      · rintro rfl; obtain ⟨p, hpD⟩ := hDne; exact ⟨p, hpD, hslice p hpD⟩
    have hlub2 : IsLUB (Prod.snd '' D) u.2 := (isLUB_prod.mp hlub).2
    rw [himg] at hlub2
    exact hlub2.unique isLUB_singleton
  have hlub1 : IsLUB D₁ u.1 := (isLUB_prod.mp hlub).1
  have hcov : ∀ x ∈ D₁, ∃ a : PosetB, IsMax a ∧ x ≤ DcpoP1.base a ∧ y₀ ≤ DcpoP2.base a := by
    rintro _ ⟨p, hpD, rfl⟩
    obtain ⟨a, haMax, ha1, ha2⟩ := hDA hpD
    exact ⟨a, haMax, ha1, hslice p hpD ▸ ha2⟩
  rcases DcpoP1.directed_no_max_classification hD₁ne hD₁dir hD₁nomax with
    ⟨f₀, N, hNinf, hDeq, _⟩ |
    ⟨DB, hDBne, hDBdir, hDBnomax, hDeq, m₀, n₀, hlubBase⟩
  · exfalso
    have hex : ∀ n ∈ N, ∃ a : PosetB, IsMax a ∧
        DcpoP1.seq f₀ n ≤ DcpoP1.base a ∧ y₀ ≤ DcpoP2.base a := by
      intro n hnN
      exact hcov (DcpoP1.seq f₀ n) (by rw [hDeq]; exact ⟨n, hnN, rfl⟩)
    cases y₀ with
    | top =>
      obtain ⟨n, hnN⟩ := hNinf.nonempty
      obtain ⟨a, _, _, htop⟩ := hex n hnN
      exact not_top_le_base_p2 a htop
    | seq g₀ n₀ k₀ =>
      obtain ⟨_, hnN, hnk⟩ := hNinf.exists_gt k₀
      obtain ⟨a, _, hseq, hy⟩ := hex _ hnN
      obtain ⟨r, hnr, rfl⟩ := DcpoP1.seq_le_base.mp hseq
      obtain ⟨_, _, ha_eq⟩ := DcpoP2.seq_le_base.mp hy
      have hrk : r = k₀ := congrArg PosetB.snd ha_eq
      omega
    | base b₀ =>
      obtain ⟨_, hnN, hnb⟩ := hNinf.exists_gt (b₀.snd + 1)
      obtain ⟨a, _, hseq, hy⟩ := hex _ hnN
      obtain ⟨r, hnr, rfl⟩ := DcpoP1.seq_le_base.mp hseq
      have hsnd := (PosetB.snd_le_and_le_succ_of_le (DcpoP2.base_le_base.mp hy)).2
      dsimp at hsnd
      omega
  · have hu₁ : u.1 = DcpoP1.base ⟨m₀, n₀, PosetL.top⟩ := hlub1.unique hlubBase
    have hu_eq : u = (DcpoP1.base ⟨m₀, n₀, PosetL.top⟩, y₀) := Prod.ext hu₁ hu₂
    rw [hu_eq]
    have hlubB : IsLUB DB ⟨m₀, n₀, PosetL.top⟩ := by
      refine ⟨fun b hb ↦ DcpoP1.base_le_base.mp (hlubBase.1 (by rw [hDeq]; exact ⟨b, hb, rfl⟩)),
        fun y hy ↦ DcpoP1.base_le_base.mp (hlubBase.2 ?_)⟩
      rw [hDeq]
      rintro _ ⟨b, hb, rfl⟩
      exact DcpoP1.base_le_base.mpr (hy hb)
    cases y₀ with
    | top =>
      exfalso
      obtain ⟨b₀, hb₀⟩ := hDBne
      obtain ⟨a, _, _, htop⟩ := hcov (DcpoP1.base b₀) (by rw [hDeq]; exact ⟨b₀, hb₀, rfl⟩)
      exact not_top_le_base_p2 a htop
    | seq g₀ nStar kStar =>
      obtain ⟨m₀', n₀', p₀, hfib, _, _, hlubB'⟩ :=
        PosetB.directed_no_max_classification hDBne hDBdir hDBnomax
      have hcoord_eq := hlubB.unique hlubB'
      have hm₀_eq : m₀' = m₀ := (congrArg PosetB.fst hcoord_eq).symm
      have hn₀_eq : n₀' = n₀ := (congrArg PosetB.snd hcoord_eq).symm
      subst m₀' n₀'
      by_cases hex_eq : ∃ u ∈ DB, ∃ a : PosetB, IsMax a ∧ u ≤ a ∧
          DcpoP2.seq g₀ nStar kStar ≤ DcpoP2.base a ∧ (a.fst, a.snd) = (m₀, n₀)
      · obtain ⟨_, _, a, haMax, _, hya, hcoord⟩ := hex_eq
        obtain ⟨h1, h2⟩ := Prod.mk.inj hcoord
        have haeq : a = ⟨m₀, n₀, PosetL.top⟩ :=
          PosetB.ext h1 h2 (PosetB.isMax_iff_top.mp haMax)
        exact ⟨a, haMax, DcpoP1.base_le_base.mpr (haeq ▸ le_rfl), hya⟩
      · push Not at hex_eq
        let rStar : ℕ := orderedNatPairEquiv.symm p₀
        let a_const : PosetB := ⟨g₀.toFun rStar, kStar, PosetL.top⟩
        have hconst_ub : a_const ∈ upperBounds DB := by
          intro u huDB
          obtain ⟨a, haMax, hua, hya⟩ :=
            hcov (DcpoP1.base u) (by rw [hDeq]; exact ⟨u, huDB, rfl⟩)
          have hba : u ≤ a := DcpoP1.base_le_base.mp hua
          obtain ⟨m, _, rfl⟩ := DcpoP2.seq_le_base.mp hya
          have hne_coord : (g₀.toFun m, kStar) ≠ (m₀, n₀) :=
            hex_eq u huDB ⟨g₀.toFun m, kStar, PosetL.top⟩ haMax hba hya
          obtain ⟨x, rfl⟩ := hfib u huDB
          have hult : (⟨m₀, n₀, PosetL.embed p₀ x⟩ : PosetB) <
              ⟨g₀.toFun m, kStar, PosetL.top⟩ := by
            refine lt_of_le_of_ne hba ?_
            intro heq
            have htrd : PosetL.embed p₀ x = PosetL.top := by simpa using congrArg PosetB.trd heq
            cases htrd
          have hmem : g₀.toFun m ∈ iPair p₀ := by
            by_cases hsnd : kStar = n₀
            · have hmne : m₀ ≠ g₀.toFun m := fun h ↦ hne_coord (Prod.ext h.symm hsnd)
              obtain ⟨s, _, y, _, _, hmf, _⟩ := same_layer_lt_top_spec hmne (hsnd ▸ hult)
              exact hmf ▸ fWord_mem_iPair p₀ (s.snoc y)
            · obtain ⟨_, h23⟩ := PosetB.rel23_or_comp_of_lt_ne_snd (Ne.symm hsnd) hult
              rcases h23 with h2 | h3
              · obtain ⟨_, _, y, _, _, hmf, hx_eq, _⟩ := PosetB.rel2_or_comp_spec h2
                cases hx_eq
                exact hmf ▸ fWord_mem_iPair p₀ y
              · obtain ⟨_, _, y, _, _, hmf, hx_eq, _⟩ := PosetB.rel3_or_comp_spec h3
                cases hx_eq
                exact hmf ▸ fWord_mem_iPair p₀ (PosetWord.single y)
          have hm_eq : m = rStar := by
            by_contra hne_m
            have hdisj : Disjoint (eSet m) (eSet rStar) := eSet_disjoint hne_m
            have hmem' : g₀.toFun m ∈ eSet rStar := by
              rwa [eSet_def, orderedNatPairEquiv.apply_symm_apply]
            exact (Set.disjoint_left.mp hdisj) (g₀.mem_eSet m) hmem'
          subst hm_eq
          exact hba
        obtain ⟨u₀, hu₀DB⟩ := hDBne
        obtain ⟨a₀, ha₀Max, hua₀, hya₀⟩ :=
          hcov (DcpoP1.base u₀) (by rw [hDeq]; exact ⟨u₀, hu₀DB, rfl⟩)
        have hba₀ : u₀ ≤ a₀ := DcpoP1.base_le_base.mp hua₀
        obtain ⟨m₀', _, rfl⟩ := DcpoP2.seq_le_base.mp hya₀
        have hne_coord₀ : (g₀.toFun m₀', kStar) ≠ (m₀, n₀) :=
          hex_eq u₀ hu₀DB _ ha₀Max hba₀ hya₀
        obtain ⟨x₀, rfl⟩ := hfib u₀ hu₀DB
        have hult₀ : (⟨m₀, n₀, PosetL.embed p₀ x₀⟩ : PosetB) <
            ⟨g₀.toFun m₀', kStar, PosetL.top⟩ := by
          refine lt_of_le_of_ne hba₀ ?_
          intro heq
          have htrd : PosetL.embed p₀ x₀ = PosetL.top := by simpa using congrArg PosetB.trd heq
          cases htrd
        have hmem₀ : g₀.toFun m₀' ∈ iPair p₀ := by
          by_cases hsnd : kStar = n₀
          · have hmne : m₀ ≠ g₀.toFun m₀' := fun h ↦ hne_coord₀ (Prod.ext h.symm hsnd)
            obtain ⟨s, _, y, _, _, hmf, _⟩ := same_layer_lt_top_spec hmne (hsnd ▸ hult₀)
            exact hmf ▸ fWord_mem_iPair p₀ (s.snoc y)
          · obtain ⟨_, h23⟩ := PosetB.rel23_or_comp_of_lt_ne_snd (Ne.symm hsnd) hult₀
            rcases h23 with h2 | h3
            · obtain ⟨_, _, y, _, _, hmf, hx_eq, _⟩ := PosetB.rel2_or_comp_spec h2
              cases hx_eq
              exact hmf ▸ fWord_mem_iPair p₀ y
            · obtain ⟨_, _, y, _, _, hmf, hx_eq, _⟩ := PosetB.rel3_or_comp_spec h3
              cases hx_eq
              exact hmf ▸ fWord_mem_iPair p₀ (PosetWord.single y)
        have hm₀'_eq : m₀' = rStar := by
          by_contra hne_m
          exact (Set.disjoint_left.mp (eSet_disjoint hne_m)) (g₀.mem_eSet m₀')
            (by rwa [eSet_def, orderedNatPairEquiv.apply_symm_apply])
        subst hm₀'_eq
        exact ⟨a_const, PosetB.isMax_iff_top.mpr rfl,
          DcpoP1.base_le_base.mpr (hlubB.2 hconst_ub), hya₀⟩
    | base b₀ =>
      have hcovB : ∀ u ∈ DB, ∃ a : PosetB, IsMax a ∧ u ≤ a ∧ b₀ ≤ a := by
        intro u huDB
        obtain ⟨a, haMax, hua, hya⟩ := hcov (DcpoP1.base u) (by rw [hDeq]; exact ⟨u, huDB, rfl⟩)
        exact ⟨a, haMax, DcpoP1.base_le_base.mp hua, DcpoP2.base_le_base.mp hya⟩
      obtain ⟨a, haMax, htopa, hb₀a⟩ :=
        posetB_directed_lub_mem_of_common_upper hDBne hDBdir hDBnomax hlubB hcovB
      exact ⟨a, haMax, DcpoP1.base_le_base.mpr htopa, DcpoP2.base_le_base.mpr hb₀a⟩

/-- **Claim 2.2 of `Theorem \ref{productisnotsober}`**: every vertical directed slice of
`nonSoberWitness` without a greatest element has its supremum in `nonSoberWitness`. -/
private lemma nonSoberWitness_right_slice {D : Set (DcpoP1 × DcpoP2)} {x₀ : DcpoP1}
    (hDA : D ⊆ nonSoberWitness) (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D)
    (hDnomax : ∀ p ∈ D, ∃ q ∈ D, p < q) (hslice : ∀ p ∈ D, p.1 = x₀)
    {u : DcpoP1 × DcpoP2} (hlub : IsLUB D u) : u ∈ nonSoberWitness := by
  let D₂ : Set DcpoP2 := Prod.snd '' D
  have hD₂ne : D₂.Nonempty := hDne.image Prod.snd
  have hD₂dir : DirectedOn (· ≤ ·) D₂ := directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h.2)
  have hD₂nomax : ∀ y ∈ D₂, ∃ y' ∈ D₂, y < y' := by
    rintro _ ⟨⟨x, y⟩, hxyD, rfl⟩
    obtain ⟨⟨x', y'⟩, hxy'D, hlt⟩ := hDnomax (x, y) hxyD
    have hx : x = x₀ := hslice (x, y) hxyD
    have hx' : x' = x₀ := hslice (x', y') hxy'D
    subst x x'
    refine ⟨y', ⟨(x₀, y'), hxy'D, rfl⟩, lt_of_le_of_ne hlt.1.2 ?_⟩
    rintro rfl
    exact hlt.ne rfl
  have hu₁ : u.1 = x₀ := by
    have himg : Prod.fst '' D = {x₀} := by
      ext x
      constructor
      · rintro ⟨p, hpD, rfl⟩; exact hslice p hpD
      · rintro rfl; obtain ⟨p, hpD⟩ := hDne; exact ⟨p, hpD, hslice p hpD⟩
    have hlub1 : IsLUB (Prod.fst '' D) u.1 := (isLUB_prod.mp hlub).1
    rw [himg] at hlub1
    exact hlub1.unique isLUB_singleton
  have hlub2 : IsLUB D₂ u.2 := (isLUB_prod.mp hlub).2
  have hcov : ∀ y ∈ D₂, ∃ a : PosetB, IsMax a ∧ x₀ ≤ DcpoP1.base a ∧ y ≤ DcpoP2.base a := by
    rintro _ ⟨p, hpD, rfl⟩
    obtain ⟨a, haMax, ha1, ha2⟩ := hDA hpD
    exact ⟨a, haMax, hslice p hpD ▸ ha1, ha2⟩
  rcases DcpoP2.directed_no_max_classification hD₂ne hD₂dir hD₂nomax with
    ⟨g₀, k₀, N, hNinf, hDeq, _⟩ |
    ⟨DB, hDBne, hDBdir, hDBnomax, hDeq, m₀, n₀, hlubBase⟩
  · exfalso
    have hex : ∀ idx ∈ N, ∃ a : PosetB, IsMax a ∧
        x₀ ≤ DcpoP1.base a ∧ DcpoP2.seq g₀ idx k₀ ≤ DcpoP2.base a := by
      intro idx hidxN
      exact hcov (DcpoP2.seq g₀ idx k₀) (by rw [hDeq]; exact ⟨idx, hidxN, rfl⟩)
    cases x₀ with
    | top =>
      obtain ⟨idx, hidxN⟩ := hNinf.nonempty
      obtain ⟨a, _, htop, _⟩ := hex idx hidxN
      exact not_top_le_base_p1 a htop
    | seq f₀ n₀ =>
      obtain ⟨idx₁, hidx₁, _⟩ := hNinf.exists_gt 0
      obtain ⟨a₁, _, hx₁, hy₁⟩ := hex idx₁ hidx₁
      obtain ⟨r₁, _, ha₁_eq⟩ := DcpoP1.seq_le_base.mp hx₁
      obtain ⟨m₁, _, hb₁_eq⟩ := DcpoP2.seq_le_base.mp hy₁
      have hr₁_eq : r₁ = k₀ := congrArg PosetB.snd (ha₁_eq.symm.trans hb₁_eq)
      have hf_eq₁ : g₀.toFun m₁ = f₀ k₀ := by
        simpa [hr₁_eq] using congrArg PosetB.fst (hb₁_eq.symm.trans ha₁_eq)
      obtain ⟨idx₂, hidx₂, hm₁_lt⟩ := hNinf.exists_gt m₁
      obtain ⟨a₂, _, hx₂, hy₂⟩ := hex idx₂ hidx₂
      obtain ⟨r₂, _, ha₂_eq⟩ := DcpoP1.seq_le_base.mp hx₂
      obtain ⟨m₂, hm₂_ge, hb₂_eq⟩ := DcpoP2.seq_le_base.mp hy₂
      have hr₂_eq : r₂ = k₀ := congrArg PosetB.snd (ha₂_eq.symm.trans hb₂_eq)
      have hf_eq₂ : g₀.toFun m₂ = f₀ k₀ := by
        simpa [hr₂_eq] using congrArg PosetB.fst (hb₂_eq.symm.trans ha₂_eq)
      have hne_m : m₁ ≠ m₂ := by omega
      exact (Set.disjoint_left.mp (eSet_disjoint hne_m)) (g₀.mem_eSet m₁)
        ((hf_eq₁.trans hf_eq₂.symm) ▸ g₀.mem_eSet m₂)
    | base b₀ =>
      have hinj_g : Function.Injective g₀.toFun := by
        intro m₁ m₂ heq
        by_contra hne_m
        exact (Set.disjoint_left.mp (eSet_disjoint hne_m)) (g₀.mem_eSet m₁)
          (heq ▸ g₀.mem_eSet m₂)
      have hfst_cases : ∀ idx ∈ N, ∃ m : ℕ, idx ≤ m ∧
          (g₀.toFun m = b₀.fst ∨
            ∃ (p : OrderedNatPair) (xm : PosetM),
              b₀.trd = PosetL.embed p xm ∧ g₀.toFun m ∈ iPair p) := by
        intro idx hidxN
        obtain ⟨_, _, hx, hy⟩ := hex idx hidxN
        obtain ⟨m, him, rfl⟩ := DcpoP2.seq_le_base.mp hy
        have hle : b₀ ≤ ⟨g₀.toFun m, k₀, PosetL.top⟩ := DcpoP1.base_le_base.mp hx
        refine ⟨m, him, ?_⟩
        rcases le_top_posetB_cases hle with
          ⟨h1, _⟩ | ⟨p, _, y, _, _, h1, htr, _⟩ |
          ⟨p, _, y, _, _, h1, htr, _⟩ | ⟨p, s, _, y, _, _, h1, htr, _⟩
        · exact Or.inl h1
        · exact Or.inr ⟨p, _, htr, h1 ▸ fWord_mem_iPair p y⟩
        · exact Or.inr ⟨p, _, htr, h1 ▸ fWord_mem_iPair p (PosetWord.single y)⟩
        · exact Or.inr ⟨p, _, htr, h1 ▸ fWord_mem_iPair p (s.snoc y)⟩
      rcases hb₀trd : b₀.trd with ⟨pStar, xmStar⟩ | _
      · let r₀ : ℕ := orderedNatPairEquiv.symm pStar
        obtain ⟨idx₁, hidx₁, hr₀_lt⟩ := hNinf.exists_gt r₀
        obtain ⟨m₁, hm₁_ge, hcase₁⟩ := hfst_cases idx₁ hidx₁
        have hm₁_fst : g₀.toFun m₁ = b₀.fst := by
          rcases hcase₁ with h | ⟨_, _, htr, hmem⟩
          · exact h
          · rw [hb₀trd] at htr
            cases htr
            exfalso
            have hm_ne : m₁ ≠ r₀ := by omega
            exact (Set.disjoint_left.mp (eSet_disjoint hm_ne)) (g₀.mem_eSet m₁)
              (by rwa [eSet_def, orderedNatPairEquiv.apply_symm_apply])
        obtain ⟨idx₂, hidx₂, hm₁_lt⟩ := hNinf.exists_gt (max m₁ r₀)
        obtain ⟨m₂, hm₂_ge, hcase₂⟩ := hfst_cases idx₂ hidx₂
        have hm₂_fst : g₀.toFun m₂ = b₀.fst := by
          rcases hcase₂ with h | ⟨_, _, htr, hmem⟩
          · exact h
          · rw [hb₀trd] at htr
            cases htr
            exfalso
            have hm_ne : m₂ ≠ r₀ := by omega
            exact (Set.disjoint_left.mp (eSet_disjoint hm_ne)) (g₀.mem_eSet m₂)
              (by rwa [eSet_def, orderedNatPairEquiv.apply_symm_apply])
        have hm_eq := hinj_g (hm₁_fst.trans hm₂_fst.symm)
        omega
      · obtain ⟨idx₁, hidx₁, _⟩ := hNinf.exists_gt 0
        obtain ⟨m₁, hm₁_ge, hcase₁⟩ := hfst_cases idx₁ hidx₁
        have hm₁_fst : g₀.toFun m₁ = b₀.fst := by
          rcases hcase₁ with h | ⟨_, _, htr, _⟩
          · exact h
          · rw [hb₀trd] at htr; cases htr
        obtain ⟨idx₂, hidx₂, hm₁_lt⟩ := hNinf.exists_gt m₁
        obtain ⟨m₂, hm₂_ge, hcase₂⟩ := hfst_cases idx₂ hidx₂
        have hm₂_fst : g₀.toFun m₂ = b₀.fst := by
          rcases hcase₂ with h | ⟨_, _, htr, _⟩
          · exact h
          · rw [hb₀trd] at htr; cases htr
        have hm_eq := hinj_g (hm₁_fst.trans hm₂_fst.symm)
        omega
  · have hu₂ : u.2 = DcpoP2.base ⟨m₀, n₀, PosetL.top⟩ := hlub2.unique hlubBase
    have hu_eq : u = (x₀, DcpoP2.base ⟨m₀, n₀, PosetL.top⟩) := Prod.ext hu₁ hu₂
    rw [hu_eq]
    have hlubB : IsLUB DB ⟨m₀, n₀, PosetL.top⟩ := by
      refine ⟨fun b hb ↦ DcpoP2.base_le_base.mp (hlubBase.1 (by rw [hDeq]; exact ⟨b, hb, rfl⟩)),
        fun y hy ↦ DcpoP2.base_le_base.mp (hlubBase.2 ?_)⟩
      rw [hDeq]
      rintro _ ⟨b, hb, rfl⟩
      exact DcpoP2.base_le_base.mpr (hy hb)
    cases x₀ with
    | top =>
      exfalso
      obtain ⟨b₀, hb₀⟩ := hDBne
      obtain ⟨a, _, htop, _⟩ := hcov (DcpoP2.base b₀) (by rw [hDeq]; exact ⟨b₀, hb₀, rfl⟩)
      exact not_top_le_base_p1 a htop
    | seq f₀ nStar =>
      let S : Set PosetB := (fun k : ℕ ↦ ⟨f₀ k, k, PosetL.top⟩) '' Set.Icc nStar (n₀ + 1)
      have hSfin : S.Finite := (Set.finite_Icc nStar (n₀ + 1)).image _
      have hDBsub : DB ⊆ ⋃ a ∈ S, Iic a := by
        intro u huDB
        obtain ⟨_, _, hx, hy⟩ := hcov (DcpoP2.base u) (by rw [hDeq]; exact ⟨u, huDB, rfl⟩)
        obtain ⟨k, hnk, rfl⟩ := DcpoP1.seq_le_base.mp hx
        have hua : u ≤ ⟨f₀ k, k, PosetL.top⟩ := DcpoP2.base_le_base.mp hy
        obtain ⟨m₀', n₀', p₀, hfib, _, _, hlubB'⟩ :=
          PosetB.directed_no_max_classification hDBne hDBdir hDBnomax
        have hcoord_eq := hlubB.unique hlubB'
        have hm₀_eq : m₀' = m₀ := (congrArg PosetB.fst hcoord_eq).symm
        have hn₀_eq : n₀' = n₀ := (congrArg PosetB.snd hcoord_eq).symm
        subst m₀' n₀'
        obtain ⟨x, rfl⟩ := hfib u huDB
        have hsnd := PosetB.snd_le_and_le_succ_of_le hua
        dsimp at hsnd
        exact mem_biUnion ⟨k, ⟨hnk, hsnd.2⟩, rfl⟩ (mem_Iic.mpr hua)
      have hcl : IsClosed (WithScott.toScott '' (⋃ a ∈ S, Iic a) : Set (WithScott PosetB)) :=
        isClosed_withScott_bUnion_Iic_of_finite hSfin
      have hmem := (isClosed_withScott_iff_no_max.mp hcl).2 hDBne hDBdir hDBnomax hDBsub hlubB
      simp only [mem_iUnion, mem_Iic, exists_prop] at hmem
      obtain ⟨a, ⟨k, ⟨hnk, _⟩, rfl⟩, hle⟩ := hmem
      exact ⟨⟨f₀ k, k, PosetL.top⟩, PosetB.isMax_iff_top.mpr rfl,
        DcpoP1.seq_le_base.mpr ⟨k, hnk, rfl⟩, DcpoP2.base_le_base.mpr hle⟩
    | base b₀ =>
      have hcovB : ∀ u ∈ DB, ∃ a : PosetB, IsMax a ∧ u ≤ a ∧ b₀ ≤ a := by
        intro u huDB
        obtain ⟨a, haMax, hxa, hua⟩ := hcov (DcpoP2.base u) (by rw [hDeq]; exact ⟨u, huDB, rfl⟩)
        exact ⟨a, haMax, DcpoP2.base_le_base.mp hua, DcpoP1.base_le_base.mp hxa⟩
      obtain ⟨a, haMax, htopa, hb₀a⟩ :=
        posetB_directed_lub_mem_of_common_upper hDBne hDBdir hDBnomax hlubB hcovB
      exact ⟨a, haMax, DcpoP1.base_le_base.mpr hb₀a, DcpoP2.base_le_base.mpr htopa⟩

/-- **Claim 2 of `Theorem \ref{productisnotsober}`**: `nonSoberWitness` is Scott-closed in
`WithScott (DcpoP1 × DcpoP2)`. -/
theorem isClosed_nonSoberWitness :
    IsClosed (WithScott.toScott '' nonSoberWitness : Set (WithScott (DcpoP1 × DcpoP2))) :=
  (isClosed_withScott_prod_iff_slices_no_max isLowerSet_nonSoberWitness).mpr
    ⟨fun _ _ hDA hDne hDdir hDnomax hslice _ hlub ↦
        nonSoberWitness_left_slice hDA hDne hDdir hDnomax hslice hlub,
      fun _ _ hDA hDne hDdir hDnomax hslice _ hlub ↦
        nonSoberWitness_right_slice hDA hDne hDdir hDnomax hslice hlub⟩

/-- The least upper bound of `nonSoberWitness` in `DcpoP1 × DcpoP2` is
`(DcpoP1.top, DcpoP2.top)`. -/
theorem isLUB_nonSoberWitness : IsLUB nonSoberWitness (DcpoP1.top, DcpoP2.top) := by
  refine ⟨fun _ _ ↦ ⟨DcpoP1.le_top _, DcpoP2.le_top _⟩, fun ⟨p₁, p₂⟩ hp ↦ ?_⟩
  have hmem₁ : diagTop 0 0 ∈ nonSoberWitness := diagTop_mem_nonSoberWitness 0 0
  have hmem₂ : diagTop 0 1 ∈ nonSoberWitness := diagTop_mem_nonSoberWitness 0 1
  have hp₁ : p₁ = DcpoP1.top := by
    have h₁ := (hp hmem₁).1
    have h₂ := (hp hmem₂).1
    cases p₁ with
    | top => rfl
    | seq _ _ => exact False.elim (DcpoP1.not_base_le_seq h₁)
    | base b =>
      exfalso
      have hb₁ : (⟨0, 0, PosetL.top⟩ : PosetB) ≤ b := DcpoP1.base_le_base.mp h₁
      have hb₂ : (⟨0, 1, PosetL.top⟩ : PosetB) ≤ b := DcpoP1.base_le_base.mp h₂
      have heq₁ : (⟨0, 0, PosetL.top⟩ : PosetB) = b := by
        rcases PosetB.le_def.mp hb₁ with h | hstr
        · exact h
        · exact False.elim (PosetB.not_strictRel_of_top_left rfl hstr)
      have heq₂ : (⟨0, 1, PosetL.top⟩ : PosetB) = b := by
        rcases PosetB.le_def.mp hb₂ with h | hstr
        · exact h
        · exact False.elim (PosetB.not_strictRel_of_top_left rfl hstr)
      have h01 := congrArg PosetB.snd (heq₁.trans heq₂.symm)
      dsimp at h01
      omega
  have hp₂ : p₂ = DcpoP2.top := by
    have h₁ := (hp hmem₁).2
    have h₂ := (hp hmem₂).2
    cases p₂ with
    | top => rfl
    | seq _ _ _ => exact False.elim (DcpoP2.not_base_le_seq h₁)
    | base b =>
      exfalso
      have hb₁ : (⟨0, 0, PosetL.top⟩ : PosetB) ≤ b := DcpoP2.base_le_base.mp h₁
      have hb₂ : (⟨0, 1, PosetL.top⟩ : PosetB) ≤ b := DcpoP2.base_le_base.mp h₂
      have heq₁ : (⟨0, 0, PosetL.top⟩ : PosetB) = b := by
        rcases PosetB.le_def.mp hb₁ with h | hstr
        · exact h
        · exact False.elim (PosetB.not_strictRel_of_top_left rfl hstr)
      have heq₂ : (⟨0, 1, PosetL.top⟩ : PosetB) = b := by
        rcases PosetB.le_def.mp hb₂ with h | hstr
        · exact h
        · exact False.elim (PosetB.not_strictRel_of_top_left rfl hstr)
      have h01 := congrArg PosetB.snd (heq₁.trans heq₂.symm)
      dsimp at h01
      omega
  rw [hp₁, hp₂]

/-- `(DcpoP1.top, DcpoP2.top)` does not belong to `nonSoberWitness`. -/
theorem top_pair_not_mem_nonSoberWitness : (DcpoP1.top, DcpoP2.top) ∉ nonSoberWitness := by
  rintro ⟨a, _, htop, _⟩
  exact not_top_le_base_p1 a htop

/-- **`Theorem \ref{productisnotsober}`**: the Scott space `Σ(P₁ × P₂)` of the order product of
the two sober dcpos `DcpoP1` and `DcpoP2` is not quasi-sober (hence not sober). -/
theorem not_quasiSober_withScott_dcpoP1_prod_dcpoP2 :
    ¬ QuasiSober (WithScott (DcpoP1 × DcpoP2)) := by
  intro hsober
  have _ : IsScott (WithScott (DcpoP1 × DcpoP2)) univ := ⟨rfl⟩
  obtain ⟨p_sc, hp_gen⟩ := hsober.sober isIrreducible_nonSoberWitness isClosed_nonSoberWitness
  rw [isGenericPoint_def, IsScott.closure_singleton] at hp_gen
  have heq : nonSoberWitness = Iic (WithScott.ofScott p_sc) := by
    ext q
    constructor
    · intro hq
      have hmem : WithScott.toScott q ∈ Iic p_sc := by
        rw [hp_gen]
        exact ⟨q, hq, rfl⟩
      exact hmem
    · intro hq
      have hmem : WithScott.toScott q ∈ WithScott.toScott '' nonSoberWitness := by
        rw [← hp_gen]
        exact hq
      obtain ⟨r, hr, hrq⟩ := hmem
      exact (WithScott.toScott.injective hrq) ▸ hr
  have hlub_p : IsLUB nonSoberWitness (WithScott.ofScott p_sc) := by
    rw [heq]
    exact isLUB_Iic
  have hp_top : WithScott.ofScott p_sc = (DcpoP1.top, DcpoP2.top) :=
    hlub_p.unique isLUB_nonSoberWitness
  apply top_pair_not_mem_nonSoberWitness
  rw [heq, ← hp_top]
  exact mem_Iic.mpr le_rfl

/-- The Scott space `Σ(P₁ × P₂)` is not sober (`QuasiSober` and `T0Space`). -/
theorem not_soberSpace_withScott_dcpoP1_prod_dcpoP2 :
    ¬ (QuasiSober (WithScott (DcpoP1 × DcpoP2)) ∧
      T0Space (WithScott (DcpoP1 × DcpoP2))) :=
  fun ⟨h, _⟩ ↦ not_quasiSober_withScott_dcpoP1_prod_dcpoP2 h

end NonSoberWitness

/-! ### 3. Categorical Consequences (`Remark`) -/

section CategoricalConsequences

/-- The full subcategory of sober dcpos inside `Order.DcpoCat` is not closed under binary order
products: `DcpoP1` and `DcpoP2` belong to `Order.soberDcpoProperty`, whereas `DcpoP1 × DcpoP2`
does not. -/
theorem not_soberDcpoProperty_prod_dcpoP1_dcpoP2 :
    Order.soberDcpoProperty (Order.DcpoCat.of DcpoP1) ∧
    Order.soberDcpoProperty (Order.DcpoCat.of DcpoP2) ∧
    ¬ Order.soberDcpoProperty (Order.DcpoCat.of (DcpoP1 × DcpoP2)) :=
  ⟨quasiSober_withScott_dcpoP1, quasiSober_withScott_dcpoP2,
    not_quasiSober_withScott_dcpoP1_prod_dcpoP2⟩

/-- In `Order.DcpoCat`, the subcategory of sober dcpos is not closed under categorical binary
products: any categorical binary product of `Order.DcpoCat.of DcpoP1` and
`Order.DcpoCat.of DcpoP2` fails `Order.soberDcpoProperty`. -/
theorem not_soberDcpoProperty_categorical_prod :
    ∃ P Q : Order.DcpoCat.{0},
      Order.soberDcpoProperty P ∧ Order.soberDcpoProperty Q ∧
        ∀ {c : BinaryFan P Q}, IsLimit c → ¬ Order.soberDcpoProperty c.pt := by
  refine ⟨Order.DcpoCat.of DcpoP1, Order.DcpoCat.of DcpoP2,
    quasiSober_withScott_dcpoP1, quasiSober_withScott_dcpoP2, fun {c} hc hs ↦ ?_⟩
  have e : c.pt ≅ Order.DcpoCat.of (DcpoP1 × DcpoP2) :=
    hc.conePointUniqueUpToIso (Order.DcpoCat.prodIsLimit _ _)
  exact not_quasiSober_withScott_dcpoP1_prod_dcpoP2 (Order.soberDcpoProperty.prop_of_iso e hs)

/-- The full subcategory `Order.SoberDcpoCat` is not reflective in `Order.DcpoCat`
(there is no `CategoryTheory.Reflective` instance on its inclusion functor). -/
theorem isEmpty_reflective_soberDcpo :
    IsEmpty (Reflective Order.soberDcpoProperty.{0}.ι) :=
  ⟨fun hRefl ↦ not_quasiSober_withScott_dcpoP1_prod_dcpoP2
    (Order.SoberDcpoCat.soberDcpoProperty_prod_of_reflective hRefl
      quasiSober_withScott_dcpoP1 quasiSober_withScott_dcpoP2)⟩

/-- The inclusion functor `Order.SoberDcpoCat ⥤ Order.DcpoCat` has no left adjoint. -/
theorem not_isRightAdjoint_soberDcpo :
    ¬ Order.soberDcpoProperty.{0}.ι.IsRightAdjoint := by
  intro hR
  let _ : Reflective Order.soberDcpoProperty.{0}.ι :=
    { L := Order.soberDcpoProperty.{0}.ι.leftAdjoint
      adj := Adjunction.ofIsRightAdjoint Order.soberDcpoProperty.{0}.ι }
  exact isEmpty_reflective_soberDcpo.false inferInstance

/-- No functor `L : Order.DcpoCat ⥤ Order.SoberDcpoCat` can be left adjoint to the inclusion of
sober dcpos. -/
theorem not_adjunction_soberDcpo (L : Order.DcpoCat.{0} ⥤ Order.SoberDcpoCat.{0}) :
    IsEmpty (L ⊣ Order.soberDcpoProperty.{0}.ι) :=
  ⟨fun adj ↦ not_isRightAdjoint_soberDcpo ⟨L, ⟨adj⟩⟩⟩

end CategoricalConsequences

end Papers.arxiv_2408_08587
