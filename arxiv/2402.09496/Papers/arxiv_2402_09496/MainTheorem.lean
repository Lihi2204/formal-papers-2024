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

public import Papers.arxiv_2402_09496.Basic
public import Mathlib.Logic.Relation

import Mathlib.Order.OrderIsoNat

/-!
# Permutability Characterization for 2-Uniform Tolerances on Posets

This module formalizes relational permutability (`Permute`) and Theorem 1 of
Ivan Chajda and Helmut Länger, *"A characterization of permutability of 2-uniform tolerances on
posets"* (`arXiv:2402.09496`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Relational permutability**:
  `Papers.arxiv_2402_09496.Permute`, `Papers.arxiv_2402_09496.permute_def`,
  `Papers.arxiv_2402_09496.permute_iff`, `Papers.arxiv_2402_09496.Permute.symm`,
  `Papers.arxiv_2402_09496.permute_comm`, `Papers.arxiv_2402_09496.dual_permute_iff`,
  `Papers.arxiv_2402_09496.Permute.dual`.
- **Main characterization**:
  `Papers.arxiv_2402_09496.amicable_of_permutes`,
  `Papers.arxiv_2402_09496.permutes_of_amicable`,
  `Papers.arxiv_2402_09496.permutes_iff_amicable`.

## Source correspondence

- `arXiv:2402.09496`, Section 2, relational composition `T ∘ S = S ∘ T` ->
  `Papers.arxiv_2402_09496.Permute` (via `Relation.Comp`).
- `arXiv:2402.09496`, Section 3, Theorem 1:
  - Forward implication (permuting `2`-uniform tolerances are amicable, without chain finiteness)
    -> `Papers.arxiv_2402_09496.amicable_of_permutes`.
  - Backward implication (amicable `2`-uniform tolerances on a poset with no infinite chains
    permute) -> `Papers.arxiv_2402_09496.permutes_of_amicable`.
  - Equivalence -> `Papers.arxiv_2402_09496.permutes_iff_amicable`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_09496

open Order

/-! ### Relational Permutability -/

section Permutability

/-- Two tolerances `T` and `S` on a poset `P` permute when their relational compositions
`Relation.Comp T S` and `Relation.Comp S T` coincide. -/
def Permute {P : Type*} [PartialOrder P] (T S : Tolerance P) : Prop :=
  Relation.Comp T S = Relation.Comp S T

/-- Definitional characterization of `Permute`. -/
theorem permute_def {P : Type*} [PartialOrder P] (T S : Tolerance P) :
    Permute T S ↔ Relation.Comp T S = Relation.Comp S T :=
  Iff.rfl

/-- Elementwise characterization of permutability of two tolerances. -/
theorem permute_iff {P : Type*} [PartialOrder P] (T S : Tolerance P) :
    Permute T S ↔ ∀ a b : P, (∃ c : P, T a c ∧ S c b) ↔ (∃ c : P, S a c ∧ T c b) := by
  rw [permute_def]
  constructor
  · intro h a b
    exact iff_of_eq (congr_fun (congr_fun h a) b)
  · intro h
    funext a b
    exact propext (h a b)

/-- Permutability of tolerances is symmetric. -/
theorem Permute.symm {P : Type*} [PartialOrder P] {T S : Tolerance P}
    (h : Permute T S) : Permute S T :=
  Eq.symm h

/-- Permutability of `T` and `S` is equivalent to permutability of `S` and `T`. -/
theorem permute_comm {P : Type*} [PartialOrder P] (T S : Tolerance P) :
    Permute T S ↔ Permute S T :=
  ⟨Permute.symm, Permute.symm⟩

/-- `T.dual` and `S.dual` permute on `Pᵒᵈ` iff `T` and `S` permute on `P`. -/
@[simp high]
theorem dual_permute_iff {P : Type*} [PartialOrder P] (T S : Tolerance P) :
    Permute T.dual S.dual ↔ Permute T S := by
  simp only [permute_iff, Tolerance.dual_apply, OrderDual.forall, OrderDual.exists,
    OrderDual.ofDual_toDual]

/-- Order-dual tolerances of permuting tolerances permute. -/
theorem Permute.dual {P : Type*} [PartialOrder P] {T S : Tolerance P}
    (h : Permute T S) : Permute T.dual S.dual :=
  (dual_permute_iff T S).mpr h

end Permutability

/-! ### Forward Direction: Permuting Implies Amicable -/

section Forward

private lemma isLUB_pair_of_ge {P : Type*} [PartialOrder P] {a b : P} (hba : b ≤ a) :
    IsLUB {a, b} a := by
  refine ⟨fun x hx ↦ ?_, fun c hc ↦ hc (Set.mem_insert a _)⟩
  rcases hx with rfl | rfl
  · exact le_rfl
  · exact hba

private lemma isLUB_pair_of_le {P : Type*} [PartialOrder P] {a b : P} (hab : a ≤ b) :
    IsLUB {a, b} b := by
  refine ⟨fun x hx ↦ ?_, fun c hc ↦ hc (Set.mem_insert_of_mem a (Set.mem_singleton b))⟩
  rcases hx with rfl | rfl
  · exact hab
  · exact le_rfl

private lemma not_rel_of_lt_of_lt {P : Type*} [PartialOrder P] {T : Tolerance P}
    (hT : T.IsTwoUniform) (hne : T ≠ ⊤) {x y z : P} (hxy : x < y) (hyz : y < z) :
    ¬ T x z := by
  intro hxz
  rcases lemma1_ii hT hne hxz with rfl | hcov | hcov
  · exact (hxy.trans hyz).ne rfl
  · exact hcov.2 hxy hyz
  · exact (hxy.trans hyz).asymm hcov.lt

private lemma amicableCond5_of_permutes {P : Type*} [PartialOrder P] {T S : Tolerance P}
    (hT : T.IsTwoUniform) (hS : S.IsTwoUniform) (hperm : Permute T S) :
    AmicableCond5 T S := by
  intro a b hab ⟨c, hca, hcb⟩
  have hac : a ≠ c := hca.1.ne'
  have hbc : b ≠ c := hcb.1.ne'
  have hTne : T ≠ ⊤ := hT.ne_top_of_three_distinct hab hbc hac
  have hSne : S ≠ ⊤ := hS.ne_top_of_three_distinct hab hbc hac
  have hnot_ab : ¬ (a ≤ b) := fun hle ↦
    hcb.1.2 hca.1.lt (lt_of_le_of_ne hle hab)
  have hnot_ba : ¬ (b ≤ a) := fun hle ↦
    hca.1.2 hcb.1.lt (lt_of_le_of_ne hle hab.symm)
  have hnotTab : ¬ T a b := by
    intro hTab
    rcases lemma1_ii hT hTne hTab with rfl | hcov | hcov
    · exact hab rfl
    · exact hnot_ab hcov.le
    · exact hnot_ba hcov.le
  have hnotSab : ¬ S a b := by
    intro hSab
    rcases lemma1_ii hS hSne hSab with rfl | hcov | hcov
    · exact hab rfl
    · exact hnot_ab hcov.le
    · exact hnot_ba hcov.le
  obtain ⟨d, had, hdb⟩ := ((permute_iff T S).mp hperm a b).mp ⟨c, T.symm hca.2, hcb.2⟩
  have hda_ne : d ≠ a := fun h ↦ hnotTab (h ▸ hdb)
  have hdb_ne : d ≠ b := fun h ↦ hnotSab (h ▸ had)
  have had_cov : a ⋖ d ∨ d ⋖ a := by
    rcases lemma1_ii hS hSne had with h | h | h
    · exact False.elim (hda_ne h.symm)
    · exact Or.inl h
    · exact Or.inr h
  have hdb_cov : d ⋖ b ∨ b ⋖ d := by
    rcases lemma1_ii hT hTne hdb with h | h | h
    · exact False.elim (hdb_ne h)
    · exact Or.inl h
    · exact Or.inr h
  rcases had_cov with had_cov | hda_cov <;> rcases hdb_cov with hdb_cov | hbd_cov
  · exact False.elim (hnot_ab (had_cov.le.trans hdb_cov.le))
  · exact ⟨d, ⟨had_cov, had⟩, ⟨hbd_cov, T.symm hdb⟩⟩
  · exact False.elim (hnotTab
      (T.lub_compat (T.symm hca.2) hdb (isLUB_pair_of_ge hda_cov.le) (isLUB_pair_of_le hcb.1.le)))
  · exact False.elim (hnot_ba (hbd_cov.le.trans hda_cov.le))

private lemma amicableCond6_of_permutes {P : Type*} [PartialOrder P] {T S : Tolerance P}
    (hT : T.IsTwoUniform) (hS : S.IsTwoUniform) (hperm : Permute T S) :
    AmicableCond6 T S := by
  intro a b hab ⟨c, hca, hcb⟩
  have h5 := amicableCond5_of_permutes hT.dual hS.dual hperm.dual
  obtain ⟨d, hda, hdb⟩ := h5 (OrderDual.toDual a) (OrderDual.toDual b)
    (OrderDual.toDual.injective.ne hab)
    ⟨OrderDual.toDual c,
      (Tolerance.dual_isLowerNeighbor_iff T (OrderDual.toDual c) (OrderDual.toDual a)).mpr hca,
      (Tolerance.dual_isLowerNeighbor_iff S (OrderDual.toDual c) (OrderDual.toDual b)).mpr hcb⟩
  exact ⟨OrderDual.ofDual d,
    (Tolerance.dual_isUpperNeighbor_iff S d (OrderDual.toDual a)).mp hda,
    (Tolerance.dual_isUpperNeighbor_iff T d (OrderDual.toDual b)).mp hdb⟩

private lemma amicableCond7_left {P : Type*} [PartialOrder P] {T S : Tolerance P}
    (hT : T.IsTwoUniform) (hS : S.IsTwoUniform) (hperm : Permute T S)
    {a b : P} (ha : IsTSTop T S a) (hb : T.IsUpperNeighbor b a) : IsTSTop T S b := by
  obtain ⟨_, d, _, hda⟩ := (isTSTop_iff_exists T S a).mp ha
  have hda_lt : d < a := hda.1.lt
  have hab_lt : a < b := hb.1.lt
  have hTne : T ≠ ⊤ :=
    hT.ne_top_of_three_distinct hda_lt.ne hab_lt.ne (hda_lt.trans hab_lt).ne
  have hSne : S ≠ ⊤ :=
    hS.ne_top_of_three_distinct hda_lt.ne hab_lt.ne (hda_lt.trans hab_lt).ne
  obtain ⟨e, hde, heb⟩ := ((permute_iff S T).mp hperm.symm d b).mp ⟨a, hda.2, hb.2⟩
  have heb_ne : e ≠ b := fun h ↦
    not_rel_of_lt_of_lt hT hTne hda_lt hab_lt (h ▸ hde)
  have heb_cov : e ⋖ b := by
    rcases lemma1_ii hS hSne heb with h | h | h
    · exact False.elim (heb_ne h)
    · exact h
    · exact False.elim
        (not_rel_of_lt_of_lt hT hTne (hda_lt.trans hab_lt) h.lt hde)
  exact (isTSTop_iff_exists T S b).mpr ⟨a, e, hb, ⟨heb_cov, heb⟩⟩

private lemma amicableCond7_of_permutes {P : Type*} [PartialOrder P] {T S : Tolerance P}
    (hT : T.IsTwoUniform) (hS : S.IsTwoUniform) (hperm : Permute T S) :
    AmicableCond7 T S := by
  intro a b ha hb
  rcases hb with hbT | hbS
  · exact amicableCond7_left hT hS hperm ha hbT
  · rw [isTSTop_comm] at ha ⊢
    exact amicableCond7_left hS hT hperm.symm ha hbS

private lemma amicableCond8_of_permutes {P : Type*} [PartialOrder P] {T S : Tolerance P}
    (hT : T.IsTwoUniform) (hS : S.IsTwoUniform) (hperm : Permute T S) :
    AmicableCond8 T S := by
  intro a b ha hb
  have h7 := amicableCond7_of_permutes hT.dual hS.dual hperm.dual
  have ha' : IsTSTop T.dual S.dual (OrderDual.toDual a) :=
    (dual_isTSTop_iff T S (OrderDual.toDual a)).mpr ha
  have hb' : T.dual.IsUpperNeighbor (OrderDual.toDual b) (OrderDual.toDual a) ∨
      S.dual.IsUpperNeighbor (OrderDual.toDual b) (OrderDual.toDual a) :=
    hb.imp
      (Tolerance.dual_isUpperNeighbor_iff T (OrderDual.toDual b) (OrderDual.toDual a)).mpr
      (Tolerance.dual_isUpperNeighbor_iff S (OrderDual.toDual b) (OrderDual.toDual a)).mpr
  exact (dual_isTSTop_iff T S (OrderDual.toDual b)).mp
    (h7 (OrderDual.toDual a) (OrderDual.toDual b) ha' hb')

/-- Any two permuting `2`-uniform tolerances on a poset `P` are amicable. -/
theorem amicable_of_permutes {P : Type*} [PartialOrder P] {T S : Tolerance P}
    (hT : T.IsTwoUniform) (hS : S.IsTwoUniform) (hperm : Permute T S) : Amicable T S := by
  rw [amicable_def]
  exact ⟨amicableCond5_of_permutes hT hS hperm, amicableCond6_of_permutes hT hS hperm,
    amicableCond7_of_permutes hT hS hperm, amicableCond8_of_permutes hT hS hperm⟩

end Forward

/-! ### Backward Direction: Amicable Implies Permuting under Chain Finiteness -/

section Backward

private lemma wellFounded_gt_of_chain_finite {P : Type*} [PartialOrder P]
    (hchain : ∀ C : Set P, IsChain (· ≤ ·) C → C.Finite) :
    WellFounded ((· > ·) : P → P → Prop) := by
  rw [RelEmbedding.wellFounded_iff_isEmpty]
  refine ⟨fun f ↦ ?_⟩
  have hf_mono : Monotone f := by
    intro m n hmn
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    · exact (f.map_rel_iff.mpr hlt).le
  have hf_chain : IsChain (· ≤ ·) (Set.range f) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _
    rcases le_total m n with hmn | hnm
    · exact Or.inl (hf_mono hmn)
    · exact Or.inr (hf_mono hnm)
  exact (Set.infinite_range_of_injective f.injective) (hchain (Set.range f) hf_chain)

private lemma chain_finite_dual {P : Type*} [PartialOrder P]
    (hchain : ∀ C : Set P, IsChain (· ≤ ·) C → C.Finite) :
    ∀ C : Set Pᵒᵈ, IsChain (· ≤ ·) C → C.Finite := by
  intro C hC
  have hC' : IsChain (· ≤ ·) (OrderDual.toDual ⁻¹' C) := by
    intro x hx y hy hxy
    rcases hC hx hy (OrderDual.toDual.injective.ne hxy) with hle | hle
    · exact Or.inr hle
    · exact Or.inl hle
  have hfin : (OrderDual.toDual ⁻¹' C).Finite := hchain _ hC'
  simpa only [Set.image_preimage_eq C OrderDual.toDual.surjective] using
    hfin.image OrderDual.toDual

private lemma isTSBottom_of_chain {P : Type*} [PartialOrder P]
    (hchain : ∀ C : Set P, IsChain (· ≤ ·) C → C.Finite) :
    ∀ z : P, ∀ {T S : Tolerance P}, T.IsTwoUniform → S.IsTwoUniform → Amicable T S →
      ∀ x y : P, T.IsUpperNeighbor y x → S.IsUpperNeighbor z y → IsTSBottom T S x := by
  intro z
  induction z using (wellFounded_gt_of_chain_finite hchain).induction with
  | h z ih =>
    intro T S hT hS hamic x y hyx hzy
    by_cases hw : ∃ w : P, T.IsUpperNeighbor w z
    · obtain ⟨w, hwz⟩ := hw
      have hy_bot : IsTSBottom S T y := ih w hwz.1.lt hS hT hamic.symm y z hzy hwz
      rw [isTSBottom_comm] at hy_bot
      exact hamic.cond8 y x hy_bot (Or.inl hyx)
    · have hTne : T ≠ ⊤ :=
        hT.ne_top_of_three_distinct hyx.1.ne hzy.1.ne (hyx.1.lt.trans hzy.1.lt).ne
      obtain ⟨d, hdz⟩ | ⟨w, hwz⟩ := hT.exists_lower_or_upper_neighbor hTne z
      · by_cases hdy : d = y
        · rw [hdy] at hdz
          have hy_bot : IsTSBottom T S y :=
            (isTSBottom_iff_exists T S y).mpr ⟨z, z, hdz, hzy⟩
          exact hamic.cond8 y x hy_bot (Or.inl hyx)
        · obtain ⟨e, hed, hey⟩ := hamic.cond6 d y hdy ⟨z, hdz, hzy⟩
          have hex : e = x := (lemma1_i hT y).1 e x hey hyx
          rw [hex] at hed
          exact (isTSBottom_iff_exists T S x).mpr ⟨y, d, hyx, hed⟩
      · exact False.elim (hw ⟨w, hwz⟩)

private lemma rel_comp_case3 {P : Type*} [PartialOrder P]
    (hchain : ∀ C : Set P, IsChain (· ≤ ·) C → C.Finite)
    {T S : Tolerance P} (hT : T.IsTwoUniform) (hS : S.IsTwoUniform)
    (hamic : Amicable T S) {a b c : P}
    (hac_cov : a ⋖ c) (hac : T a c) (hcb_cov : c ⋖ b) (hcb : S c b) :
    ∃ d : P, S a d ∧ T d b := by
  have hac_T : T.IsUpperNeighbor c a := ⟨hac_cov, hac⟩
  have hcb_S : S.IsUpperNeighbor b c := ⟨hcb_cov, hcb⟩
  have ha_bot : IsTSBottom T S a := isTSBottom_of_chain hchain b hT hS hamic a c hac_T hcb_S
  obtain ⟨_, f, _, haf⟩ := (isTSBottom_iff_exists T S a).mp ha_bot
  by_cases hfc : f = c
  · rw [hfc] at haf
    have hc_top : IsTSTop T S c := (isTSTop_iff_exists T S c).mpr ⟨a, a, hac_T, haf⟩
    have hb_top : IsTSTop T S b := hamic.cond7 c b hc_top (Or.inr hcb_S)
    obtain ⟨u, _, hub_T, _⟩ := (isTSTop_iff_exists T S b).mp hb_top
    by_cases huc : u = c
    · rw [huc] at hub_T
      exact ⟨c, haf.2, hub_T.2⟩
    · obtain ⟨d, hdu_S, hdc_T⟩ := hamic.cond6 u c huc ⟨b, hub_T, hcb_S⟩
      have hda : d = a := (lemma1_i hT c).1 d a hdc_T hac_T
      rw [hda] at hdu_S
      exact ⟨u, hdu_S.2, hub_T.2⟩
  · obtain ⟨d, hcd_S, hfd_T⟩ := hamic.cond5 c f (Ne.symm hfc) ⟨a, hac_T, haf⟩
    have hdb : d = b := (lemma1_i hS c).2 d b hcd_S hcb_S
    rw [hdb] at hfd_T
    exact ⟨f, haf.2, hfd_T.2⟩

private lemma rel_comp_subset {P : Type*} [PartialOrder P]
    (hchain : ∀ C : Set P, IsChain (· ≤ ·) C → C.Finite)
    {T S : Tolerance P} (hT : T.IsTwoUniform) (hS : S.IsTwoUniform)
    (hamic : Amicable T S) {a b c : P} (hac : T a c) (hcb : S c b) :
    ∃ d : P, S a d ∧ T d b := by
  by_cases hab : a = b
  · rw [hab]
    exact ⟨b, S.refl b, T.refl b⟩
  by_cases hca : c = a
  · rw [hca] at hcb
    exact ⟨b, hcb, T.refl b⟩
  by_cases hcb_eq : c = b
  · rw [hcb_eq] at hac
    exact ⟨a, S.refl a, hac⟩
  have hTne : T ≠ ⊤ := hT.ne_top_of_three_distinct hab (Ne.symm hcb_eq) (Ne.symm hca)
  have hSne : S ≠ ⊤ := hS.ne_top_of_three_distinct hab (Ne.symm hcb_eq) (Ne.symm hca)
  have hac_cov : a ⋖ c ∨ c ⋖ a := by
    rcases lemma1_ii hT hTne hac with h | h | h
    · exact False.elim (hca h.symm)
    · exact Or.inl h
    · exact Or.inr h
  have hcb_cov : c ⋖ b ∨ b ⋖ c := by
    rcases lemma1_ii hS hSne hcb with h | h | h
    · exact False.elim (hcb_eq h)
    · exact Or.inl h
    · exact Or.inr h
  rcases hac_cov with hac_cov | hca_cov <;> rcases hcb_cov with hcb_cov | hbc_cov
  · exact rel_comp_case3 hchain hT hS hamic hac_cov hac hcb_cov hcb
  · obtain ⟨d, hda_S, hdb_T⟩ :=
      hamic.cond6 a b hab ⟨c, ⟨hac_cov, hac⟩, ⟨hbc_cov, S.symm hcb⟩⟩
    exact ⟨d, S.symm hda_S.2, hdb_T.2⟩
  · obtain ⟨d, had_S, hbd_T⟩ :=
      hamic.cond5 a b hab ⟨c, ⟨hca_cov, T.symm hac⟩, ⟨hcb_cov, hcb⟩⟩
    exact ⟨d, had_S.2, T.symm hbd_T.2⟩
  · obtain ⟨d, had_S, hdb_T⟩ := rel_comp_case3 (chain_finite_dual hchain)
      hT.dual hS.dual hamic.dual (toDual_covBy_toDual_iff.mpr hca_cov) hac
      (toDual_covBy_toDual_iff.mpr hbc_cov) hcb
    exact ⟨OrderDual.ofDual d, had_S, hdb_T⟩

/-- Any two amicable `2`-uniform tolerances on a poset with no infinite chains permute. -/
theorem permutes_of_amicable {P : Type*} [PartialOrder P]
    (hchain : ∀ C : Set P, IsChain (· ≤ ·) C → C.Finite)
    {T S : Tolerance P} (hT : T.IsTwoUniform) (hS : S.IsTwoUniform)
    (hamic : Amicable T S) : Permute T S := by
  rw [permute_iff]
  intro a b
  constructor
  · rintro ⟨c, hac, hcb⟩
    exact rel_comp_subset hchain hT hS hamic hac hcb
  · rintro ⟨c, hac, hcb⟩
    exact rel_comp_subset hchain hS hT hamic.symm hac hcb

/-- **Characterization of permutability of 2-uniform tolerances on posets**:
On a poset with no infinite chains, two `2`-uniform tolerances permute if and only if they are
amicable. -/
theorem permutes_iff_amicable {P : Type*} [PartialOrder P]
    (hchain : ∀ C : Set P, IsChain (· ≤ ·) C → C.Finite)
    {T S : Tolerance P} (hT : T.IsTwoUniform) (hS : S.IsTwoUniform) :
    Permute T S ↔ Amicable T S :=
  ⟨fun h ↦ amicable_of_permutes hT hS h, fun h ↦ permutes_of_amicable hchain hT hS h⟩

end Backward

end Papers.arxiv_2402_09496
