module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Rozplokhas, "LEGO-like Small-Model
   Constructions for Åqvist's Logics", arXiv:2404.18205, https://arxiv.org/abs/2404.18205.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18205.Composite
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small Model Constructions for Logics E and F

This module formalizes Sections 3.1 and 3.2 of Dmitry Rozplokhas, *LEGO-like Small-Model
Constructions for Åqvist's Logics* (`arXiv:2404.18205`, `main.tex:995-1246`):

* Selection blocks (`selection`), Lemma `lem:cond_iv_for_selection`, orbits, clouds, and the
  quadratic-size small model construction `SMC^E` for logic **E**.
* Maximal sequences (`maxSeq`), Lemma `lem:chain_iv_safe`, rays (`ray`), Lemma
  `lem:chain_iv_covers_F`, and the quadratic-size acyclic-strict small model construction `SMC^F`
  for logic **F**.

## Main definitions

* `Papers.arxiv_2404_18205.selection`: `Sel_M(U, A)`, selecting one representative per
  condition satisfiable in `U`.
* `Papers.arxiv_2404_18205.orbit`, `cloud`, `smcE`: building blocks and composite construction
  `SMC^E(φ, M)`.
* `Papers.arxiv_2404_18205.disjSet`, `maxSeq`, `ray`, `smcF`: maximal-world chains and
  composite construction `SMC^F(φ, M)`.

## Main results

* `Papers.arxiv_2404_18205.antichain_selection_ivCovers` (`lem:cond_iv_for_selection`).
* `Papers.arxiv_2404_18205.smcE_countermodel`: `gen(SMC^E)` is a finite antisymmetric
  **E**-countermodel of cardinality `≤ 5 * |φ|²`.
* `Papers.arxiv_2404_18205.chain_maxSeq_isIVSafe` (`lem:chain_iv_safe`).
* `Papers.arxiv_2404_18205.ray_ivCovers` (`lem:chain_iv_covers_F`).
* `Papers.arxiv_2404_18205.smcF_countermodel`: `gen(SMC^F)` is a finite antisymmetric
  strict-acyclic **F**-countermodel of cardinality `≤ 3 * |φ|²`.
-/

public section

namespace Papers.arxiv_2404_18205

universe u v w

variable {Var : Type u} {W : Type v}

/-! ### Cardinality Helper for Finite Composite Constructions -/

/-- If `L` is finite and every block in `C` has finite world set of cardinality at most `bound l`,
then `GenWorld C` is finite and `Nat.card (GenWorld C) ≤ ∑ l, bound l`. -/
theorem finite_and_card_genWorld_le {L : Type w} [Fintype L]
    (C : CompositeConstruction W L) (bound : L → ℕ)
    (hfin : ∀ l : L, (C.labeling l).worlds.Finite)
    (hbound : ∀ l : L, Nat.card { w : W // w ∈ (C.labeling l).worlds } ≤ bound l) :
    Finite (GenWorld C) ∧ Nat.card (GenWorld C) ≤ ∑ l : L, bound l := by
  classical
  have : ∀ l : L, Finite { w : W // w ∈ (C.labeling l).worlds } :=
    fun l => (hfin l).to_subtype
  let _ : ∀ l : L, Fintype { w : W // w ∈ (C.labeling l).worlds } :=
    fun l => Fintype.ofFinite _
  have hfin_gen : Finite (GenWorld C) :=
    Finite.of_equiv _ (C.genWorldEquivSigma).symm
  refine ⟨hfin_gen, ?_⟩
  rw [Nat.card_congr C.genWorldEquivSigma, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_le_sum fun l _ => ?_
  simpa only [Nat.card_eq_fintype_card] using hbound l

/-- Cardinality of a subtype backed by a `Finset` equals the `Finset`'s cardinality. -/
theorem natCard_coe_finset (s : Finset W) :
    Nat.card { w : W // w ∈ (s : Set W) } = s.card := by
  rw [Nat.card_eq_fintype_card]
  have e : { w : W // w ∈ (s : Set W) } ≃ { w : W // w ∈ s } :=
    Equiv.subtypeEquivRight fun _ => Finset.mem_coe
  rw [Fintype.card_congr e, Fintype.card_coe]

/-- Cardinality of a subtype `{w // w ∈ l}` for a list `l` is at most `l.length`. -/
theorem natCard_list_mem_le (l : List W) :
    Nat.card { w : W // w ∈ ({ w | w ∈ l } : Set W) } ≤ l.length := by
  classical
  have heq : ({ w | w ∈ l } : Set W) = (l.toFinset : Set W) := by
    ext w
    simp
  rw [heq, natCard_coe_finset]
  exact List.toFinset_card_le l

/-- A list's element set is finite. -/
theorem set_finite_list_mem (l : List W) : ({ w | w ∈ l } : Set W).Finite := by
  classical
  have heq : ({ w | w ∈ l } : Set W) = (l.toFinset : Set W) := by
    ext w
    simp
  rw [heq]
  exact l.toFinset.finite_toSet

/-! ### Section 3.1: Selection and Small Model Construction for Logic E -/

/-- `Sel_M(U, A) = { rep(||α||^M ∩ U) | α ∈ A, ||α||^M ∩ U ≠ ∅ }` (`main.tex:1009-1011`). -/
noncomputable def selection (M : PreferenceModel Var W) (U : Set W)
    (A : Finset (Formula Var)) : Finset W := by
  classical
  exact (A.filter fun α => (M.truthSet α ∩ U).Nonempty).attach.image fun ⟨α, _⟩ =>
    if h : (M.truthSet α ∩ U).Nonempty then rep h else M.nonempty.some

/-- Every world in `Sel_M(U, A)` belongs to `U`. -/
theorem selection_subset {M : PreferenceModel Var W} {U : Set W} {A : Finset (Formula Var)}
    {w : W} (hw : w ∈ selection M U A) : w ∈ U := by
  classical
  simp only [selection, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hw
  obtain ⟨α, hα, rfl⟩ := hw
  have hne : (M.truthSet α ∩ U).Nonempty := (Finset.mem_filter.mp hα).2
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact (rep_mem hne).2

/-- If `α ∈ A` is satisfiable in `U`, then `Sel_M(U, A)` contains a world satisfying `α`. -/
theorem exists_selection_sat {M : PreferenceModel Var W} {U : Set W} {A : Finset (Formula Var)}
    {α : Formula Var} (hα : α ∈ A) (hne : (M.truthSet α ∩ U).Nonempty) :
    ∃ w ∈ selection M U A, M.Sat w α := by
  classical
  refine ⟨rep hne, ?_, (M.mem_truthSet_iff).mp (rep_mem hne).1⟩
  simp only [selection, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  refine ⟨α, Finset.mem_filter.mpr ⟨hα, hne⟩, ?_⟩
  rw [dite_eq_left_of_eq_true (eq_true hne)]

/-- `|Sel_M(U, A)| ≤ |A|`. -/
theorem card_selection_le (M : PreferenceModel Var W) (U : Set W) (A : Finset (Formula Var)) :
    (selection M U A).card ≤ A.card := by
  classical
  calc (selection M U A).card
      ≤ (A.filter fun α => (M.truthSet α ∩ U).Nonempty).attach.card := Finset.card_image_le
    _ = (A.filter fun α => (M.truthSet α ∩ U).Nonempty).card := Finset.card_attach
    _ ≤ A.card := Finset.card_filter_le _ _

/-- **Lemma (`lem:cond_iv_for_selection`, `main.tex:1015-1021`):**
If `Bet_≻(w) ⊆ U` for every `w ∈ W(B)`, then `antichain(Sel_M(U, Cond(φ)))` `(iv)`-covers `B`. -/
theorem antichain_selection_ivCovers [DecidableEq Var] {M : PreferenceModel Var W}
    {φ : Formula Var} {U : Set W} {B : Block W}
    (hsub : ∀ w ∈ B.worlds, M.betterThan w ⊆ U) :
    (Block.antichain (selection M U φ.conds : Set W)).IVCovers M φ B := by
  rw [Block.ivCovers_iff]
  intro w hw α hα hsat
  obtain ⟨u, hu_bet, hu_sat⟩ := (M.mem_satFormulas_iff).mp hsat
  have hne : (M.truthSet α ∩ U).Nonempty :=
    ⟨u, (M.mem_truthSet_iff).mpr hu_sat, hsub w hw hu_bet⟩
  obtain ⟨w', hw'_mem, hw'_sat⟩ := exists_selection_sat hα hne
  exact (M.mem_satFormulas_iff).mpr ⟨w', by rw [Block.antichain_worlds]; exact hw'_mem, hw'_sat⟩

/-- Orbit block `Orbit(M, φ, v) = antichain(Sel_M(Bet_≻(v), Cond(φ)))` (`main.tex:1024`). -/
noncomputable def orbit [DecidableEq Var] (M : PreferenceModel Var W) (φ : Formula Var) (v : W) :
    Block W :=
  Block.antichain (selection M (M.betterThan v) φ.conds : Set W)

/-- Cloud block `Cloud(M, φ) = antichain(Sel_M(W(M), Cond(φ)))` (`main.tex:1024`). -/
noncomputable def cloud [DecidableEq Var] (M : PreferenceModel Var W) (φ : Formula Var) :
    Block W :=
  Block.antichain (selection M Set.univ φ.conds : Set W)

/-- Block labels for `SMC^E(φ, M)`: `fal_v`, `orb_v` (`v ∈ Fal`), and `cloud_1, cloud_2, cloud_3`
(`main.tex:1100-1102`, `fig:small_model_constructions`a). -/
inductive LabelE (F : Finset W) : Type v where
  /-- Singleton falsifying block `fal_v`. -/
  | fal (v : F)
  /-- Orbit block `orb_v` covering `fal_v`. -/
  | orb (v : F)
  /-- Cloud blocks `cloud_1, cloud_2, cloud_3` indexed by `Fin 3`. -/
  | cloud (i : Fin 3)
  deriving DecidableEq

/-- Equivalence exhibiting `LabelE F` as `(F ⊕ F) ⊕ Fin 3`, witnessing finiteness. -/
def labelEEquiv (F : Finset W) : LabelE F ≃ (F ⊕ F) ⊕ Fin 3 where
  toFun
    | .fal v => Sum.inl (Sum.inl v)
    | .orb v => Sum.inl (Sum.inr v)
    | .cloud i => Sum.inr i
  invFun
    | Sum.inl (Sum.inl v) => .fal v
    | Sum.inl (Sum.inr v) => .orb v
    | Sum.inr i => .cloud i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (v | v) | i <;> rfl

/-- Preference relation `⪰_L` on block labels of `SMC^E(φ, M)` (`fig:small_model_constructions`a):
`orb_v ⪰_L fal_v`, `cloud_0 ⪰_L orb_v`, and the directed 3-cycle
`cloud_1 ⪰_L cloud_0`, `cloud_2 ⪰_L cloud_1`, `cloud_0 ⪰_L cloud_2`. -/
def labelPrefE {F : Finset W} : LabelE F → LabelE F → Prop
  | .orb v₁, .fal v₂ => v₁ = v₂
  | .cloud i, .orb _ => i = 0
  | .cloud j, .cloud i => (i.val + 1) % 3 = j.val
  | _, _ => False

/-- **Small Model Construction for Logic E** (`main.tex:1100-1102`). -/
noncomputable def smcE [DecidableEq Var] (φ : Formula Var) (M : PreferenceModel Var W)
    (hM : ¬M.Validates φ) : CompositeConstruction W (LabelE (fal φ M hM)) where
  labelPref := labelPrefE
  labeling
    | .fal v => Block.antichain {v.val}
    | .orb v => orbit M φ v.val
    | .cloud _ => cloud M φ

private theorem labelPrefE_asymm {F : Finset W} {l₁ l₂ : LabelE F}
    (h : labelPrefE l₁ l₂) : ¬labelPrefE l₂ l₁ := by
  cases l₁ with
  | fal _ => cases l₂ <;> cases h
  | orb _ =>
    cases l₂ with
    | fal _ => exact not_false
    | orb _ => cases h
    | cloud _ => cases h
  | cloud i =>
    cases l₂ with
    | fal _ => cases h
    | orb _ => exact not_false
    | cloud j =>
      simp only [labelPrefE] at h ⊢
      have hi := i.isLt
      have hj := j.isLt
      omega

/-- **Theorem (`main.tex:1104-1121`):**
If `M` is an **E**-countermodel for `φ`, then `gen(SMC^E(φ, M))` is a finite antisymmetric
**E**-countermodel for `φ` with `|W(gen(SMC^E(φ, M)))| ≤ 5 * |φ|²`. -/
theorem smcE_countermodel [DecidableEq Var] {φ : Formula Var} {M : PreferenceModel Var W}
    (hM : ¬M.Validates φ) :
    ∃ hne : Nonempty (GenWorld (smcE φ M hM)),
      IsCountermodel .E φ ((smcE φ M hM).gen M hne) ∧
      ((smcE φ M hM).gen M hne).IsAntisymmetric ∧
      Finite (GenWorld (smcE φ M hM)) ∧
      Nat.card (GenWorld (smcE φ M hM)) ≤ 5 * φ.size ^ 2 := by
  let C := smcE φ M hM
  have hirrefl : ∀ l, ¬C.labelPref l l := fun l h => labelPrefE_asymm h h
  have hstrict : ∀ l₁ l₂, C.labelStrictPref l₁ l₂ ↔ labelPrefE l₁ l₂ := fun l₁ l₂ => by
    rw [C.labelStrictPref_iff]
    exact ⟨And.left, fun h => ⟨h, labelPrefE_asymm h⟩⟩
  have hcc : ∃ hne : Nonempty (GenWorld C), ¬(C.gen M hne).Validates φ := by
    refine composite_countermodel_conditions hM C hirrefl ?_ ?_
    · -- Condition (a)
      intro v hv
      refine ⟨.fal ⟨v, hv⟩, by simp [C, smcE, Block.antichain_worlds], Block.isFlat_antichain _, ?_⟩
      intro b' hb'
      rw [hstrict] at hb'
      cases b' with
      | fal _ => cases hb'
      | cloud _ => cases hb'
      | orb u =>
        simp only [labelPrefE] at hb'
        subst hb'
        rw [Block.isIIISuitable_iff]
        intro w hw u' hu'
        simp only [C, smcE, Block.antichain_worlds, Set.mem_singleton_iff] at hw
        subst hw
        simp only [C, smcE, orbit, Block.antichain_worlds, Finset.mem_coe] at hu'
        exact selection_subset hu'
    · -- Condition (b)
      intro b
      cases b with
      | fal v =>
        refine Or.inr ⟨.orb v, (hstrict _ _).mpr rfl, ?_⟩
        apply antichain_selection_ivCovers
        intro w hw
        simp only [C, smcE, Block.antichain_worlds, Set.mem_singleton_iff] at hw
        subst hw
        exact Set.Subset.rfl
      | orb v =>
        refine Or.inr ⟨.cloud 0, (hstrict _ _).mpr rfl, ?_⟩
        apply antichain_selection_ivCovers
        intro _ _ _ _
        trivial
      | cloud i =>
        let next : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
        refine Or.inr ⟨.cloud next, (hstrict _ _).mpr rfl, ?_⟩
        apply antichain_selection_ivCovers
        intro _ _ _ _
        trivial
  obtain ⟨hne, hnotval⟩ := hcc
  have hanti : (C.gen M hne).IsAntisymmetric := by
    rw [PreferenceModel.isAntisymmetric_iff]
    intro x y hxy hyx
    rw [C.gen_pref_iff] at hxy hyx
    rcases hxy with h1 | ⟨heq, h1⟩
    · rcases hyx with h2 | ⟨heq, _⟩
      · exact absurd h2 (labelPrefE_asymm h1)
      · exact absurd (heq ▸ h1) (hirrefl x.label)
    · rcases hyx with h2 | ⟨_, _⟩
      · exact absurd (heq ▸ h2) (hirrefl x.label)
      · exfalso
        cases hx : x.label <;> simp only [C, smcE, hx, orbit, cloud, Block.antichain_pref] at h1
  have : Fintype (LabelE (fal φ M hM)) := Fintype.ofEquiv _ (labelEEquiv (fal φ M hM)).symm
  let bound : LabelE (fal φ M hM) → ℕ
    | .fal _ => 1
    | .orb _ => φ.conds.card
    | .cloud _ => φ.conds.card
  have hfin_card := finite_and_card_genWorld_le C bound
    (fun l => by
      cases l with
      | fal v => simp [C, smcE, Block.antichain_worlds]
      | orb v => simp [C, smcE, orbit, Block.antichain_worlds, Finset.finite_toSet]
      | cloud i => simp [C, smcE, cloud, Block.antichain_worlds, Finset.finite_toSet])
    (fun l => by
      cases l with
      | fal v =>
        change Nat.card { w : W // w ∈ (Block.antichain {v.val}).worlds } ≤ 1
        rw [Block.antichain_worlds]
        have h1 : ({v.val} : Set W) = (({v.val} : Finset W) : Set W) := by simp
        rw [h1, natCard_coe_finset, Finset.card_singleton]
      | orb v =>
        change Nat.card { w : W // w ∈ (orbit M φ v.val).worlds } ≤ φ.conds.card
        rw [orbit, Block.antichain_worlds, natCard_coe_finset]
        exact card_selection_le M (M.betterThan v.val) φ.conds
      | cloud i =>
        change Nat.card { w : W // w ∈ (cloud M φ).worlds } ≤ φ.conds.card
        rw [cloud, Block.antichain_worlds, natCard_coe_finset]
        exact card_selection_le M Set.univ φ.conds)
  refine ⟨hne, (isCountermodel_iff .E φ _).mpr ⟨(PreferenceModel.satisfiesLogic_E _).mpr trivial,
    hnotval⟩, hanti, hfin_card.1, ?_⟩
  have hsum : (∑ l : LabelE (fal φ M hM), bound l) =
      (fal φ M hM).card + (fal φ M hM).card * φ.conds.card + 3 * φ.conds.card := by
    rw [← Equiv.sum_comp (labelEEquiv (fal φ M hM)).symm]
    simp only [Fintype.sum_sum_type, labelEEquiv, Equiv.coe_fn_symm_mk, bound,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_id, mul_one]
  have hfal_le : (fal φ M hM).card ≤ φ.size := card_fal_le_size hM
  have hcond_le : φ.conds.card ≤ φ.size := Formula.card_conds_le_size φ
  have hmul : (fal φ M hM).card * φ.conds.card ≤ φ.size * φ.size :=
    Nat.mul_le_mul hfal_le hcond_le
  calc Nat.card (GenWorld C)
      ≤ ∑ l : LabelE (fal φ M hM), bound l := hfin_card.2
    _ = (fal φ M hM).card + (fal φ M hM).card * φ.conds.card + 3 * φ.conds.card := hsum
    _ ≤ φ.size + φ.size * φ.size + 3 * φ.size := by omega
    _ = φ.size * φ.size + 4 * φ.size := by omega
    _ ≤ φ.size * φ.size + 4 * (φ.size * φ.size) := by
        have : φ.size ≤ φ.size * φ.size := Nat.le_mul_self φ.size
        omega
    _ = 5 * φ.size ^ 2 := by ring

/-! ### Section 3.2: Maximal Sequences and Small Model Construction for Logic F -/

/-- `D(U, A) = U ∩ max(||⋁_{α ∈ A} α||^M)` (`main.tex:1183`). -/
def disjSet (M : PreferenceModel Var W) (U : Set W) (A : Finset (Formula Var)) : Set W :=
  U ∩ M.maximalSet (⋃ α ∈ A, M.truthSet α)

theorem mem_disjSet_iff {M : PreferenceModel Var W} {U : Set W} {A : Finset (Formula Var)}
    {w : W} :
    w ∈ disjSet M U A ↔ w ∈ U ∧ w ∈ M.maximalSet (⋃ α ∈ A, M.truthSet α) := Iff.rfl

/-- Remaining conditions `A_{i+1} = { α ∈ A_i | M, d(U, A_i) ⊭ α }` (`main.tex:1183`). -/
noncomputable def maxSeqNext (M : PreferenceModel Var W) (U : Set W) (A : Finset (Formula Var))
    (hne : (disjSet M U A).Nonempty) : Finset (Formula Var) := by
  classical
  exact A.filter fun α => ¬M.Sat (rep hne) α

/-- Membership characterization for `maxSeqNext`. -/
theorem mem_maxSeqNext_iff {M : PreferenceModel Var W} {U : Set W} {A : Finset (Formula Var)}
    (hne : (disjSet M U A).Nonempty) {α : Formula Var} :
    α ∈ maxSeqNext M U A hne ↔ α ∈ A ∧ ¬M.Sat (rep hne) α := by
  classical
  simp [maxSeqNext]

/-- At each step of `MaxSeq`, the set of remaining conditions strictly shrinks. -/
theorem card_maxSeqNext_lt {M : PreferenceModel Var W} {U : Set W} {A : Finset (Formula Var)}
    (hne : (disjSet M U A).Nonempty) : (maxSeqNext M U A hne).card < A.card := by
  have hd_mem : rep hne ∈ ⋃ α ∈ A, M.truthSet α :=
    ((M.mem_maximalSet_iff).mp (rep_mem hne).2).1
  rw [Set.mem_iUnion₂] at hd_mem
  obtain ⟨α₀, hα₀A, hα₀d⟩ := hd_mem
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq => ?_⟩)
  · intro α hα
    exact ((mem_maxSeqNext_iff hne).mp hα).1
  · have hα₀' : α₀ ∈ maxSeqNext M U A hne := heq.symm ▸ hα₀A
    exact ((mem_maxSeqNext_iff hne).mp hα₀').2 ((M.mem_truthSet_iff).mp hα₀d)

/-- `MaxSeq_M(U, A)`: iteratively selects a maximal world `d ∈ D(U, A)` for the disjunction of
remaining conditions `A`, removes all conditions satisfied by `d`, and repeats
(`main.tex:1175-1184`). -/
noncomputable def maxSeq (M : PreferenceModel Var W) (U : Set W) (A : Finset (Formula Var)) :
    List W := by
  classical
  exact if A = ∅ then []
  else if hne : (disjSet M U A).Nonempty then
    have _ := card_maxSeqNext_lt hne
    rep hne :: maxSeq M U (maxSeqNext M U A hne)
  else []
termination_by A.card

/-- Unfolding equation for `maxSeq` when `A = ∅`. -/
theorem maxSeq_empty (M : PreferenceModel Var W) (U : Set W) :
    maxSeq M U ∅ = [] := by
  rw [maxSeq]
  simp

/-- Unfolding equation for `maxSeq` when `D(U, A)` is empty. -/
theorem maxSeq_of_not_nonempty {M : PreferenceModel Var W} {U : Set W} {A : Finset (Formula Var)}
    (h : ¬(disjSet M U A).Nonempty) : maxSeq M U A = [] := by
  rw [maxSeq]
  by_cases hA : A = ∅
  · simp [hA]
  · simp [hA, h]

/-- Unfolding equation for `maxSeq` when `A ≠ ∅` and `D(U, A)` is nonempty. -/
theorem maxSeq_cons {M : PreferenceModel Var W} {U : Set W} {A : Finset (Formula Var)}
    (hA : A ≠ ∅) (hne : (disjSet M U A).Nonempty) :
    maxSeq M U A = rep hne :: maxSeq M U (maxSeqNext M U A hne) := by
  conv_lhs => rw [maxSeq]
  simp only [hA, ↓reduceIte, dite_eq_left_of_eq_true (eq_true hne)]

/-- Every world in `MaxSeq_M(U, A)` belongs to `U`. -/
theorem maxSeq_subset {M : PreferenceModel Var W} {U : Set W} {A : Finset (Formula Var)} :
    ∀ w ∈ maxSeq M U A, w ∈ U := by
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases hA : A = ∅
    · subst hA; simp [maxSeq_empty]
    · by_cases hne : (disjSet M U A).Nonempty
      · rw [maxSeq_cons hA hne]
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact (rep_mem hne).1
        · exact ih (maxSeqNext M U A hne).card (hcard ▸ card_maxSeqNext_lt hne) rfl w hw'
      · rw [maxSeq_of_not_nonempty hne]
        simp

/-- Every world in `MaxSeq_M(U, A)` satisfies at least one formula in `A`. -/
theorem maxSeq_sat_some {M : PreferenceModel Var W} {U : Set W} {A : Finset (Formula Var)} :
    ∀ w ∈ maxSeq M U A, ∃ α ∈ A, M.Sat w α := by
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases hA : A = ∅
    · subst hA; simp [maxSeq_empty]
    · by_cases hne : (disjSet M U A).Nonempty
      · rw [maxSeq_cons hA hne]
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · have hd_mem := ((M.mem_maximalSet_iff).mp (rep_mem hne).2).1
          rw [Set.mem_iUnion₂] at hd_mem
          obtain ⟨α₀, hα₀A, hα₀d⟩ := hd_mem
          exact ⟨α₀, hα₀A, (M.mem_truthSet_iff).mp hα₀d⟩
        · obtain ⟨α, hα', hαw⟩ :=
            ih (maxSeqNext M U A hne).card (hcard ▸ card_maxSeqNext_lt hne) rfl w hw'
          exact ⟨α, ((mem_maxSeqNext_iff hne).mp hα').1, hαw⟩
      · rw [maxSeq_of_not_nonempty hne]
        simp

/-- `MaxSeq_M(U, A)` has length at most `|A|` (`main.tex:1186`). -/
theorem maxSeq_length_le (M : PreferenceModel Var W) (U : Set W) (A : Finset (Formula Var)) :
    (maxSeq M U A).length ≤ A.card := by
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases hA : A = ∅
    · subst hA; simp [maxSeq_empty]
    · by_cases hne : (disjSet M U A).Nonempty
      · rw [maxSeq_cons hA hne, List.length_cons]
        have hlt := card_maxSeqNext_lt hne
        have hrec := ih (maxSeqNext M U A hne).card (hcard ▸ hlt) _ rfl
        omega
      · rw [maxSeq_of_not_nonempty hne]
        simp

/-- `MaxSeq_M(U, A)` has no duplicate worlds. -/
theorem maxSeq_nodup (M : PreferenceModel Var W) (U : Set W) (A : Finset (Formula Var)) :
    (maxSeq M U A).Nodup := by
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases hA : A = ∅
    · subst hA; simp [maxSeq_empty]
    · by_cases hne : (disjSet M U A).Nonempty
      · rw [maxSeq_cons hA hne, List.nodup_cons]
        refine ⟨fun hmem => ?_,
          ih (maxSeqNext M U A hne).card (hcard ▸ card_maxSeqNext_lt hne) _ rfl⟩
        obtain ⟨α, hα', hsat⟩ := maxSeq_sat_some (rep hne) hmem
        exact ((mem_maxSeqNext_iff hne).mp hα').2 hsat
      · rw [maxSeq_of_not_nonempty hne]
        exact List.nodup_nil

private theorem chain_maxSeq_isIVSafe_aux (M : PreferenceModel Var W) (U : Set W)
    (A : Finset (Formula Var)) :
    ∀ w ∈ maxSeq M U A, ∀ α ∈ A, (∃ u : W, M.strictPref u w ∧ M.Sat u α) →
      ∃ w' ∈ maxSeq M U A, (Block.chain (maxSeq M U A)).strictPref w' w ∧ M.Sat w' α := by
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases hA : A = ∅
    · subst hA; simp [maxSeq_empty]
    · by_cases hne : (disjSet M U A).Nonempty
      · have hnd_all := maxSeq_nodup M U A
        rw [maxSeq_cons hA hne] at hnd_all ⊢
        have hnd_tail : (maxSeq M U (maxSeqNext M U A hne)).Nodup :=
          (List.nodup_cons.mp hnd_all).2
        intro w hw α hα ⟨u, hu_st, hu_sat⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · exfalso
          have hd_max := (M.mem_maximalSet_iff).mp (rep_mem hne).2
          have hu_in : u ∈ ⋃ β ∈ A, M.truthSet β :=
            Set.mem_iUnion₂.mpr ⟨α, hα, (M.mem_truthSet_iff).mpr hu_sat⟩
          exact hd_max.2 u hu_in hu_st
        · by_cases hdsat : M.Sat (rep hne) α
          · obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hw'
            refine ⟨rep hne, List.mem_cons_self, ?_, hdsat⟩
            rw [Block.chain_strictPref_iff hnd_all]
            refine ⟨0, j + 1, Nat.zero_lt_succ j, rfl, ?_⟩
            simp [List.getElem?_eq_getElem hj_lt]
          · have hα' : α ∈ maxSeqNext M U A hne := (mem_maxSeqNext_iff hne).mpr ⟨hα, hdsat⟩
            obtain ⟨w', hw'_mem, hw'_st, hw'_sat⟩ :=
              ih (maxSeqNext M U A hne).card (hcard ▸ card_maxSeqNext_lt hne) _ rfl
                w hw' α hα' ⟨u, hu_st, hu_sat⟩
            rw [Block.chain_strictPref_iff hnd_tail] at hw'_st
            obtain ⟨i, j, hij, hi, hj⟩ := hw'_st
            refine ⟨w', List.mem_cons_of_mem _ hw'_mem, ?_, hw'_sat⟩
            rw [Block.chain_strictPref_iff hnd_all]
            exact ⟨i + 1, j + 1, Nat.succ_lt_succ hij, hi, hj⟩
      · rw [maxSeq_of_not_nonempty hne]
        simp

/-- **Lemma (`lem:chain_iv_safe`, `main.tex:1188-1195`):**
`chain(MaxSeq_M(U, Cond(φ)))` is `(iv)`-safe for every `U ⊆ W(M)`. -/
theorem chain_maxSeq_isIVSafe [DecidableEq Var] (M : PreferenceModel Var W) (U : Set W)
    (φ : Formula Var) :
    (Block.chain (maxSeq M U φ.conds)).IsIVSafe M φ := by
  rw [Block.isIVSafe_iff]
  intro w hw α hα hsat
  obtain ⟨u, hu_bet, hu_sat⟩ := (M.mem_satFormulas_iff).mp hsat
  rw [Block.chain_worlds] at hw ⊢
  exact chain_maxSeq_isIVSafe_aux M U φ.conds w hw α hα
    ⟨u, (M.mem_betterThan_iff).mp hu_bet, hu_sat⟩

/-- Ray block `Ray(M, φ) = chain(MaxSeq_M(W(M), Cond(φ)))` (`main.tex:1197`). -/
noncomputable def ray [DecidableEq Var] (M : PreferenceModel Var W) (φ : Formula Var) : Block W :=
  Block.chain (maxSeq M Set.univ φ.conds)

private theorem exists_maxSeq_sat_of_limited {M : PreferenceModel Var W} (hlim : M.IsLimited)
    (A : Finset (Formula Var)) :
    ∀ α ∈ A, (M.truthSet α).Nonempty → ∃ z ∈ maxSeq M Set.univ A, M.Sat z α := by
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    intro α hα ⟨u, hu⟩
    have hA_ne : A ≠ ∅ := Finset.ne_empty_of_mem hα
    obtain ⟨ψ, hψ⟩ := M.exists_formula_truthSet_biUnion ⟨α, hα⟩
    have hψ_ne : (M.truthSet ψ).Nonempty := by
      rw [hψ]
      exact ⟨u, Set.mem_iUnion₂.mpr ⟨α, hα, hu⟩⟩
    obtain ⟨m, hm⟩ := (M.isLimited_iff).mp hlim ψ hψ_ne
    rw [hψ] at hm
    have hne : (disjSet M Set.univ A).Nonempty := ⟨m, trivial, hm⟩
    rw [maxSeq_cons hA_ne hne]
    by_cases hsat : M.Sat (rep hne) α
    · exact ⟨rep hne, List.mem_cons_self, hsat⟩
    · have hα' : α ∈ maxSeqNext M Set.univ A hne := (mem_maxSeqNext_iff hne).mpr ⟨hα, hsat⟩
      obtain ⟨z, hz, hzsat⟩ :=
        ih (maxSeqNext M Set.univ A hne).card (hcard ▸ card_maxSeqNext_lt hne) _ rfl α hα' ⟨u, hu⟩
      exact ⟨z, List.mem_cons_of_mem _ hz, hzsat⟩

/-- **Lemma (`lem:chain_iv_covers_F`, `main.tex:1214-1220`):**
For a limited model `M`, `Ray(M, φ)` `(iv)`-covers any block `B`. -/
theorem ray_ivCovers [DecidableEq Var] {M : PreferenceModel Var W} (hlim : M.IsLimited)
    (φ : Formula Var) (B : Block W) :
    (ray M φ).IVCovers M φ B := by
  rw [Block.ivCovers_iff]
  intro w _ α hα hsat
  obtain ⟨u, _, hu_sat⟩ := (M.mem_satFormulas_iff).mp hsat
  obtain ⟨z, hz, hz_sat⟩ := exists_maxSeq_sat_of_limited hlim φ.conds α hα
    ⟨u, (M.mem_truthSet_iff).mpr hu_sat⟩
  exact (M.mem_satFormulas_iff).mpr ⟨z, by rw [ray, Block.chain_worlds]; exact hz, hz_sat⟩

/-- Block labels for `SMC^F(φ, M)`: `fal_v`, `orb_v` (`v ∈ Fal`), and `ray`
(`main.tex:1235-1236`, `fig:small_model_constructions`b). -/
inductive LabelF (F : Finset W) : Type v where
  /-- Singleton falsifying block `fal_v`. -/
  | fal (v : F)
  /-- Orbit block `orb_v` covering `fal_v`. -/
  | orb (v : F)
  /-- Global maximal chain block `ray`. -/
  | ray
  deriving DecidableEq

/-- Equivalence exhibiting `LabelF F` as `(F ⊕ F) ⊕ Unit`. -/
def labelFEquiv (F : Finset W) : LabelF F ≃ (F ⊕ F) ⊕ Unit where
  toFun
    | .fal v => Sum.inl (Sum.inl v)
    | .orb v => Sum.inl (Sum.inr v)
    | .ray => Sum.inr ()
  invFun
    | Sum.inl (Sum.inl v) => .fal v
    | Sum.inl (Sum.inr v) => .orb v
    | Sum.inr () => .ray
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (v | v) | ⟨⟩ <;> rfl

/-- Preference relation `⪰_L` on block labels of `SMC^F(φ, M)` (`fig:small_model_constructions`b):
`orb_v ⪰_L fal_v` and `ray ⪰_L orb_v`. -/
def labelPrefF {F : Finset W} : LabelF F → LabelF F → Prop
  | .orb v₁, .fal v₂ => v₁ = v₂
  | .ray, .orb _ => True
  | _, _ => False

/-- **Small Model Construction for Logic F** (`main.tex:1235-1236`). -/
noncomputable def smcF [DecidableEq Var] (φ : Formula Var) (M : PreferenceModel Var W)
    (hM : ¬M.Validates φ) : CompositeConstruction W (LabelF (fal φ M hM)) where
  labelPref := labelPrefF
  labeling
    | .fal v => Block.antichain {v.val}
    | .orb v => orbit M φ v.val
    | .ray => ray M φ

private theorem labelPrefF_asymm {F : Finset W} {l₁ l₂ : LabelF F}
    (h : labelPrefF l₁ l₂) : ¬labelPrefF l₂ l₁ := by
  cases l₁ <;> cases l₂ <;> simp only [labelPrefF] at h ⊢ <;> exact not_false

private def labelRankF {F : Finset W} : LabelF F → ℕ
  | .fal _ => 2
  | .orb _ => 1
  | .ray => 0

private noncomputable def idxIn (S : List W) (w : W) : ℕ := by
  classical
  exact if h : w ∈ S then (List.mem_iff_getElem.mp h).choose else 0

private theorem idxIn_eq_of_getElem? {S : List W} (hnd : S.Nodup) {i : ℕ} {w : W}
    (hi : S[i]? = some w) : idxIn S w = i := by
  classical
  have hi_lt : i < S.length := by
    by_contra h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hi
    cases hi
  have hget : S[i] = w := by
    have : some S[i] = some w := by rw [← List.getElem?_eq_getElem hi_lt]; exact hi
    exact Option.some.inj this
  have hmem : w ∈ S := List.mem_iff_getElem.mpr ⟨i, hi_lt, hget⟩
  simp only [idxIn, dite_eq_left_of_eq_true (eq_true hmem)]
  have heq := (List.mem_iff_getElem.mp hmem).choose_spec.choose_spec
  exact (List.Nodup.getElem_inj_iff hnd).mp (heq.trans hget.symm)

/-- **Theorem (`main.tex:1238-1246`):**
If `M` is an **F**-countermodel for `φ`, then `gen(SMC^F(φ, M))` is a finite, antisymmetric,
strict-acyclic **F**-countermodel for `φ` with `|W(gen(SMC^F(φ, M)))| ≤ 3 * |φ|²`. -/
theorem smcF_countermodel [DecidableEq Var] {φ : Formula Var} {M : PreferenceModel Var W}
    (hlim : M.IsLimited) (hM : ¬M.Validates φ) :
    ∃ hne : Nonempty (GenWorld (smcF φ M hM)),
      IsCountermodel .F φ ((smcF φ M hM).gen M hne) ∧
      ((smcF φ M hM).gen M hne).IsStrictAcyclic ∧
      ((smcF φ M hM).gen M hne).IsAntisymmetric ∧
      Finite (GenWorld (smcF φ M hM)) ∧
      Nat.card (GenWorld (smcF φ M hM)) ≤ 3 * φ.size ^ 2 := by
  let C := smcF φ M hM
  have hirrefl : ∀ l, ¬C.labelPref l l := fun l h => labelPrefF_asymm h h
  have hstrict : ∀ l₁ l₂, C.labelStrictPref l₁ l₂ ↔ labelPrefF l₁ l₂ := fun l₁ l₂ => by
    rw [C.labelStrictPref_iff]
    exact ⟨And.left, fun h => ⟨h, labelPrefF_asymm h⟩⟩
  have hnd_ray : (maxSeq M Set.univ φ.conds).Nodup := maxSeq_nodup M Set.univ φ.conds
  have hcc : ∃ hne : Nonempty (GenWorld C), ¬(C.gen M hne).Validates φ := by
    refine composite_countermodel_conditions hM C hirrefl ?_ ?_
    · -- Condition (a)
      intro v hv
      refine ⟨.fal ⟨v, hv⟩, by simp [C, smcF, Block.antichain_worlds], Block.isFlat_antichain _, ?_⟩
      intro b' hb'
      rw [hstrict] at hb'
      cases b' with
      | fal _ => cases hb'
      | ray => cases hb'
      | orb u =>
        simp only [labelPrefF] at hb'
        subst hb'
        rw [Block.isIIISuitable_iff]
        intro w hw u' hu'
        simp only [C, smcF, Block.antichain_worlds, Set.mem_singleton_iff] at hw
        subst hw
        simp only [C, smcF, orbit, Block.antichain_worlds, Finset.mem_coe] at hu'
        exact selection_subset hu'
    · -- Condition (b)
      intro b
      cases b with
      | fal v =>
        refine Or.inr ⟨.orb v, (hstrict _ _).mpr rfl, ?_⟩
        apply antichain_selection_ivCovers
        intro w hw
        simp only [C, smcF, Block.antichain_worlds, Set.mem_singleton_iff] at hw
        subst hw
        exact Set.Subset.rfl
      | orb v =>
        refine Or.inr ⟨.ray, (hstrict _ _).mpr trivial, ray_ivCovers hlim φ _⟩
      | ray =>
        exact Or.inl (chain_maxSeq_isIVSafe M Set.univ φ)
  obtain ⟨hne, hnotval⟩ := hcc
  -- Antisymmetry of `gen(SMC^F)`.
  have hanti : (C.gen M hne).IsAntisymmetric := by
    rw [PreferenceModel.isAntisymmetric_iff]
    intro x y hxy hyx
    rw [C.gen_pref_iff] at hxy hyx
    rcases hxy with h1 | ⟨heq, h1⟩
    · rcases hyx with h2 | ⟨heq, _⟩
      · exact absurd h2 (labelPrefF_asymm h1)
      · exact absurd (heq ▸ h1) (hirrefl x.label)
    · rcases hyx with h2 | ⟨_, h2⟩
      · exact absurd (heq ▸ h2) (hirrefl x.label)
      · refine GenWorld.ext heq ?_
        cases hx : x.label with
        | fal v =>
          have : (Block.antichain {v.val}).pref x.world y.world := by simpa [C, smcF, hx] using h1
          exact absurd this (by rw [Block.antichain_pref]; exact not_false)
        | orb v =>
          have : (orbit M φ v.val).pref x.world y.world := by simpa [C, smcF, hx] using h1
          exact absurd this (by rw [orbit, Block.antichain_pref]; exact not_false)
        | ray =>
          have hy : y.label = .ray := heq.symm.trans hx
          have h1' : (ray M φ).pref x.world y.world := by simpa [C, smcF, hx] using h1
          have h2' : (ray M φ).pref y.world x.world := by simpa [C, smcF, hy] using h2
          exact Block.chain_pref_antisymm hnd_ray h1' h2'
  -- Strict acyclicity of `gen(SMC^F)` via lexicographic rank `(labelRankF, idxIn)`.
  let rank : GenWorld C → ℕ × ℕ := fun x =>
    (labelRankF x.label, idxIn (maxSeq M Set.univ φ.conds) x.world)
  have hrank_lt : ∀ x y : GenWorld C,
      (C.gen M hne).strictPref x y → Prod.Lex (· < ·) (· < ·) (rank x) (rank y) := by
    intro x y hxy
    by_cases hlbl : x.label = y.label
    · have hst := ((C.gen_strictPref_of_eq M hne hlbl).mp hxy).2
      cases hx : x.label with
      | fal v =>
        exfalso
        have h1 : (Block.antichain {v.val}).pref x.world y.world := by
          simpa [C, smcF, hx] using ((Block.strictPref_iff _).mp hst).1
        rw [Block.antichain_pref] at h1
        exact h1
      | orb v =>
        exfalso
        have h1 : (orbit M φ v.val).pref x.world y.world := by
          simpa [C, smcF, hx] using ((Block.strictPref_iff _).mp hst).1
        rw [orbit, Block.antichain_pref] at h1
        exact h1
      | ray =>
        have hy : y.label = .ray := hlbl.symm.trans hx
        have hst' : (Block.chain (maxSeq M Set.univ φ.conds)).strictPref x.world y.world := by
          simpa [C, smcF, hx, ray] using hst
        obtain ⟨i, j, hij, hi, hj⟩ := (Block.chain_strictPref_iff hnd_ray).mp hst'
        have hi_eq := idxIn_eq_of_getElem? hnd_ray hi
        have hj_eq := idxIn_eq_of_getElem? hnd_ray hj
        change Prod.Lex (· < ·) (· < ·) (labelRankF x.label, idxIn _ x.world)
          (labelRankF y.label, idxIn _ y.world)
        rw [hx, hy, hi_eq, hj_eq]
        exact Prod.Lex.right (labelRankF .ray) hij
    · have hst := (hstrict _ _).mp ((C.gen_strictPref_of_ne M hne hlbl).mp hxy)
      cases hx : x.label <;> cases hy : y.label <;> simp only [hx, hy, labelPrefF] at hst
      · exact Prod.Lex.left _ _ (by simp [labelRankF, hx, hy])
      · exact Prod.Lex.left _ _ (by simp [labelRankF, hx, hy])
  have hsa : (C.gen M hne).IsStrictAcyclic := by
    rw [PreferenceModel.isStrictAcyclic_iff]
    intro x hxx
    have hlex_trans : ∀ {a b c : ℕ × ℕ},
        Prod.Lex (· < ·) (· < ·) a b → Prod.Lex (· < ·) (· < ·) b c →
          Prod.Lex (· < ·) (· < ·) a c := by
      intro a b c hab hbc
      cases hab with
      | left _ _ h1 =>
        cases hbc with
        | left _ _ h2 => exact Prod.Lex.left _ _ (lt_trans h1 h2)
        | right _ _ => exact Prod.Lex.left _ _ h1
      | right _ h1 =>
        cases hbc with
        | left _ _ h2 => exact Prod.Lex.left _ _ h2
        | right _ h2 => exact Prod.Lex.right _ (lt_trans h1 h2)
    have htrans_lex : ∀ a b, Relation.TransGen (C.gen M hne).strictPref a b →
        Prod.Lex (· < ·) (· < ·) (rank a) (rank b) := by
      intro a b h
      induction h with
      | single hab => exact hrank_lt _ _ hab
      | tail _ hbc ih => exact hlex_trans ih (hrank_lt _ _ hbc)
    have hself := htrans_lex x x hxx
    cases hself with
    | left _ _ h => exact lt_irrefl _ h
    | right _ h => exact lt_irrefl _ h
  -- Finiteness and quadratic cardinality bound.
  have : Fintype (LabelF (fal φ M hM)) := Fintype.ofEquiv _ (labelFEquiv (fal φ M hM)).symm
  let bound : LabelF (fal φ M hM) → ℕ
    | .fal _ => 1
    | .orb _ => φ.conds.card
    | .ray => φ.conds.card
  have hfin_card := finite_and_card_genWorld_le C bound
    (fun l => by
      cases l with
      | fal v => simp [C, smcF, Block.antichain_worlds]
      | orb v => simp [C, smcF, orbit, Block.antichain_worlds, Finset.finite_toSet]
      | ray => simp [C, smcF, ray, Block.chain_worlds])
    (fun l => by
      cases l with
      | fal v =>
        change Nat.card { w : W // w ∈ (Block.antichain {v.val}).worlds } ≤ 1
        rw [Block.antichain_worlds]
        have h1 : ({v.val} : Set W) = (({v.val} : Finset W) : Set W) := by simp
        rw [h1, natCard_coe_finset, Finset.card_singleton]
      | orb v =>
        change Nat.card { w : W // w ∈ (orbit M φ v.val).worlds } ≤ φ.conds.card
        rw [orbit, Block.antichain_worlds, natCard_coe_finset]
        exact card_selection_le M (M.betterThan v.val) φ.conds
      | ray =>
        change Nat.card { w : W // w ∈ (ray M φ).worlds } ≤ φ.conds.card
        rw [ray, Block.chain_worlds]
        exact (natCard_list_mem_le _).trans (maxSeq_length_le M Set.univ φ.conds))
  have : Finite (GenWorld C) := hfin_card.1
  have hlim_gen : (C.gen M hne).IsLimited :=
    PreferenceModel.isLimited_of_finite_strictAcyclic hsa
  refine ⟨hne, (isCountermodel_iff .F φ _).mpr ⟨(PreferenceModel.satisfiesLogic_F _).mpr hlim_gen,
    hnotval⟩, hsa, hanti, hfin_card.1, ?_⟩
  have hsum : (∑ l : LabelF (fal φ M hM), bound l) =
      (fal φ M hM).card + (fal φ M hM).card * φ.conds.card + φ.conds.card := by
    rw [← Equiv.sum_comp (labelFEquiv (fal φ M hM)).symm]
    simp only [Fintype.sum_sum_type, labelFEquiv, Equiv.coe_fn_symm_mk, bound,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, Fintype.card_unique, nsmul_eq_mul,
      Nat.cast_id, mul_one, one_mul]
  have hfal_le : (fal φ M hM).card ≤ φ.size := card_fal_le_size hM
  have hcond_le : φ.conds.card ≤ φ.size := Formula.card_conds_le_size φ
  have hmul : (fal φ M hM).card * φ.conds.card ≤ φ.size * φ.size :=
    Nat.mul_le_mul hfal_le hcond_le
  calc Nat.card (GenWorld C)
      ≤ ∑ l : LabelF (fal φ M hM), bound l := hfin_card.2
    _ = (fal φ M hM).card + (fal φ M hM).card * φ.conds.card + φ.conds.card := hsum
    _ ≤ φ.size + φ.size * φ.size + φ.size := by omega
    _ = φ.size * φ.size + 2 * φ.size := by omega
    _ ≤ φ.size * φ.size + 2 * (φ.size * φ.size) := by
        have : φ.size ≤ φ.size * φ.size := Nat.le_mul_self φ.size
        omega
    _ = 3 * φ.size ^ 2 := by ring

end Papers.arxiv_2404_18205
