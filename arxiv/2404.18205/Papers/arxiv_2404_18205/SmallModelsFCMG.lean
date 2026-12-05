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

public import Papers.arxiv_2404_18205.SmallModelsEF
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small Model Constructions for Logics F+(CM) and G

This module formalizes Sections 3.3 and 3.4 of Dmitry Rozplokhas, *LEGO-like Small-Model
Constructions for Åqvist's Logics* (`arXiv:2404.18205`, `main.tex:1263-1494`):

* Chain-orbits (`rayOrb`), Lemma `lem:chain_iv_covers_FCM`, and the quadratic-size transitive
  antisymmetric small model construction `SMC^{F+(CM)}` for logic **F+(CM)**.
* Stratifications (`IsStratification`), existence and uniqueness for transitive total relations
  (`existsUnique_stratification`), Lemma `lem:chain_iv_covers_G`, and the quadratic-size
  transitive total small model construction `SMC^G` for logic **G**.

## Main definitions

* `Papers.arxiv_2404_18205.rayOrb`, `smcFCM`: chain-orbits and composite construction
  `SMC^{F+(CM)}(φ, M)`.
* `Papers.arxiv_2404_18205.IsStratification`, `stratification`: stratification of a finite set
  of worlds under a transitive total preference relation.
* `Papers.arxiv_2404_18205.smcG`: composite construction `SMC^G(φ, M)`.

## Main results

* `Papers.arxiv_2404_18205.rayOrb_ivCovers_singleton` (`lem:chain_iv_covers_FCM`).
* `Papers.arxiv_2404_18205.smcFCM_countermodel`: `gen(SMC^{F+(CM)})` is a finite transitive
  antisymmetric **F+(CM)**-countermodel of cardinality `≤ 2 * |φ|²`.
* `Papers.arxiv_2404_18205.existsUnique_stratification`: unique stratification of any finite set
  under a transitive total preference relation (`main.tex:1412-1417`).
* `Papers.arxiv_2404_18205.rayOrb_ivCovers_clique` (`lem:chain_iv_covers_G`).
* `Papers.arxiv_2404_18205.smcG_countermodel`: `gen(SMC^G)` is a finite transitive total
  **G**-countermodel of cardinality `≤ 2 * |φ|²`.
-/

public section

namespace Papers.arxiv_2404_18205

universe u v

variable {Var : Type u} {W : Type v}

/-! ### Section 3.3: Small Model Construction for Logic F+(CM) -/

/-- Chain-orbit `RayOrb(M, φ, v) = chain(MaxSeq_M(Bet_≻(v), Cond(φ)))` (`main.tex:1278`). -/
noncomputable def rayOrb [DecidableEq Var] (M : PreferenceModel Var W) (φ : Formula Var) (v : W) :
    Block W :=
  Block.chain (maxSeq M (M.betterThan v) φ.conds)

private theorem exists_maxSeq_betterThan_sat {M : PreferenceModel Var W} (htrans : M.IsTransitive)
    (hsmooth : M.IsSmooth) (v : W) (A : Finset (Formula Var)) :
    ∀ α ∈ A, (∃ u : W, M.strictPref u v ∧ M.Sat u α) →
      ∃ z ∈ maxSeq M (M.betterThan v) A, M.Sat z α := by
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    intro α hα ⟨u, huv, hu_sat⟩
    have hA_ne : A ≠ ∅ := Finset.ne_empty_of_mem hα
    obtain ⟨ψ, hψ⟩ := M.exists_formula_truthSet_biUnion ⟨α, hα⟩
    have hu_ψ : u ∈ M.truthSet ψ := by
      rw [hψ]
      exact Set.mem_iUnion₂.mpr ⟨α, hα, (M.mem_truthSet_iff).mpr hu_sat⟩
    obtain ⟨u', hu'_max, hu'_rel⟩ := (M.isSmooth_iff).mp hsmooth ψ u hu_ψ
    rw [hψ] at hu'_max
    have hu'_bet : u' ∈ M.betterThan v := by
      rw [M.mem_betterThan_iff]
      rcases hu'_rel with rfl | hu'u
      · exact huv
      · exact PreferenceModel.strictPref_trans_of_isTransitive htrans hu'u huv
    have hne : (disjSet M (M.betterThan v) A).Nonempty :=
      ⟨u', (mem_disjSet_iff).mpr ⟨hu'_bet, hu'_max⟩⟩
    rw [maxSeq_cons hA_ne hne]
    by_cases hsat : M.Sat (rep hne) α
    · exact ⟨rep hne, List.mem_cons_self, hsat⟩
    · have hα' : α ∈ maxSeqNext M (M.betterThan v) A hne :=
        (mem_maxSeqNext_iff hne).mpr ⟨hα, hsat⟩
      obtain ⟨z, hz, hz_sat⟩ :=
        ih (maxSeqNext M (M.betterThan v) A hne).card (hcard ▸ card_maxSeqNext_lt hne) _ rfl
          α hα' ⟨u, huv, hu_sat⟩
      exact ⟨z, List.mem_cons_of_mem _ hz, hz_sat⟩

/-- **Lemma (`lem:chain_iv_covers_FCM`, `main.tex:1330-1338`):**
For a transitive and smooth model `M`, `RayOrb(M, φ, v)` `(iv)`-covers `antichain({v})`. -/
theorem rayOrb_ivCovers_singleton [DecidableEq Var] {M : PreferenceModel Var W}
    (htrans : M.IsTransitive) (hsmooth : M.IsSmooth) (φ : Formula Var) (v : W) :
    (rayOrb M φ v).IVCovers M φ (Block.antichain {v}) := by
  rw [Block.ivCovers_iff]
  intro w hw α hα hsat
  simp only [Block.antichain_worlds, Set.mem_singleton_iff] at hw
  subst hw
  obtain ⟨u, hu_bet, hu_sat⟩ := (M.mem_satFormulas_iff).mp hsat
  obtain ⟨z, hz, hz_sat⟩ := exists_maxSeq_betterThan_sat htrans hsmooth w φ.conds α hα
    ⟨u, (M.mem_betterThan_iff).mp hu_bet, hu_sat⟩
  exact (M.mem_satFormulas_iff).mpr ⟨z, by rw [rayOrb, Block.chain_worlds]; exact hz, hz_sat⟩

/-- Block labels for `SMC^{F+(CM)}(φ, M)`: `fal_v` and `c-ray_v` (`v ∈ Fal`)
(`main.tex:1353-1355`, `fig:small_model_constructions`c). -/
inductive LabelFCM (F : Finset W) : Type v where
  /-- Singleton falsifying block `fal_v`. -/
  | fal (v : F)
  /-- Individual chain-orbit block `c-ray_v`. -/
  | cRay (v : F)
  deriving DecidableEq

/-- Equivalence exhibiting `LabelFCM F` as `F ⊕ F`. -/
def labelFCMEquiv (F : Finset W) : LabelFCM F ≃ F ⊕ F where
  toFun
    | .fal v => Sum.inl v
    | .cRay v => Sum.inr v
  invFun
    | Sum.inl v => .fal v
    | Sum.inr v => .cRay v
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Preference relation `⪰_L` on block labels of `SMC^{F+(CM)}(φ, M)`:
`c-ray_v ⪰_L fal_v` (`fig:small_model_constructions`c). -/
def labelPrefFCM {F : Finset W} : LabelFCM F → LabelFCM F → Prop
  | .cRay v₁, .fal v₂ => v₁ = v₂
  | _, _ => False

/-- **Small Model Construction for Logic F+(CM)** (`main.tex:1353-1355`). -/
noncomputable def smcFCM [DecidableEq Var] (φ : Formula Var) (M : PreferenceModel Var W)
    (hM : ¬M.Validates φ) : CompositeConstruction W (LabelFCM (fal φ M hM)) where
  labelPref := labelPrefFCM
  labeling
    | .fal v => Block.antichain {v.val}
    | .cRay v => rayOrb M φ v.val

private theorem labelPrefFCM_asymm {F : Finset W} {l₁ l₂ : LabelFCM F}
    (h : labelPrefFCM l₁ l₂) : ¬labelPrefFCM l₂ l₁ := by
  cases l₁ <;> cases l₂ <;> simp only [labelPrefFCM] at h ⊢
  exact not_false

/-- **Theorem (`main.tex:1357-1365`):**
If `M` is an **F+(CM)**-countermodel for `φ`, then `gen(SMC^{F+(CM)}(φ, M))` is a finite,
transitive, antisymmetric **F+(CM)**-countermodel for `φ` with
`|W(gen(SMC^{F+(CM)}(φ, M)))| ≤ 2 * |φ|²`. -/
theorem smcFCM_countermodel [DecidableEq Var] {φ : Formula Var} {M : PreferenceModel Var W}
    (hsmooth : M.IsSmooth) (htrans : M.IsTransitive) (hM : ¬M.Validates φ) :
    ∃ hne : Nonempty (GenWorld (smcFCM φ M hM)),
      IsCountermodel .FCM φ ((smcFCM φ M hM).gen M hne) ∧
      ((smcFCM φ M hM).gen M hne).IsTransitive ∧
      ((smcFCM φ M hM).gen M hne).IsAntisymmetric ∧
      Finite (GenWorld (smcFCM φ M hM)) ∧
      Nat.card (GenWorld (smcFCM φ M hM)) ≤ 2 * φ.size ^ 2 := by
  let C := smcFCM φ M hM
  have hirrefl : ∀ l, ¬C.labelPref l l := fun l h => labelPrefFCM_asymm h h
  have hstrict : ∀ l₁ l₂, C.labelStrictPref l₁ l₂ ↔ labelPrefFCM l₁ l₂ := fun l₁ l₂ => by
    rw [C.labelStrictPref_iff]
    exact ⟨And.left, fun h => ⟨h, labelPrefFCM_asymm h⟩⟩
  have hcc : ∃ hne : Nonempty (GenWorld C), ¬(C.gen M hne).Validates φ := by
    refine composite_countermodel_conditions hM C hirrefl ?_ ?_
    · -- Condition (a)
      intro v hv
      refine ⟨.fal ⟨v, hv⟩, by simp [C, smcFCM, Block.antichain_worlds], Block.isFlat_antichain _,
        ?_⟩
      intro b' hb'
      rw [hstrict] at hb'
      cases b' with
      | fal _ => cases hb'
      | cRay u =>
        simp only [labelPrefFCM] at hb'
        subst hb'
        rw [Block.isIIISuitable_iff]
        intro w hw u' hu'
        simp only [C, smcFCM, Block.antichain_worlds, Set.mem_singleton_iff] at hw
        subst hw
        simp only [C, smcFCM, rayOrb, Block.chain_worlds, Set.mem_ofPred_eq] at hu'
        exact maxSeq_subset u' hu'
    · -- Condition (b)
      intro b
      cases b with
      | fal v =>
        exact Or.inr ⟨.cRay v, (hstrict _ _).mpr rfl,
          rayOrb_ivCovers_singleton htrans hsmooth φ v.val⟩
      | cRay v =>
        exact Or.inl (chain_maxSeq_isIVSafe M (M.betterThan v.val) φ)
  obtain ⟨hne, hnotval⟩ := hcc
  -- Transitivity of `gen(SMC^{F+(CM)})`.
  have htrans_gen : (C.gen M hne).IsTransitive := by
    rw [PreferenceModel.isTransitive_iff]
    intro x y z hxy hyz
    rw [C.gen_pref_iff] at hxy hyz ⊢
    rcases hxy with h1 | ⟨heq1, h1⟩
    · rcases hyz with h2 | ⟨heq2, _⟩
      · exfalso
        cases hx : x.label <;> cases hy : y.label <;> cases hz : z.label <;>
          simp only [C, smcFCM, hx, hy, hz, labelPrefFCM] at h1 h2
      · exact Or.inl (heq2 ▸ h1)
    · rcases hyz with h2 | ⟨heq2, h2⟩
      · exact Or.inl (heq1.symm ▸ h2)
      · refine Or.inr ⟨heq1.trans heq2, ?_⟩
        cases hx : x.label with
        | fal v =>
          have : (Block.antichain {v.val}).pref x.world y.world := by
            simpa [C, smcFCM, hx] using h1
          rw [Block.antichain_pref] at this
          exact this.elim
        | cRay v =>
          have hy : y.label = .cRay v := heq1.symm.trans hx
          have h1' : (rayOrb M φ v.val).pref x.world y.world := by simpa [C, smcFCM, hx] using h1
          have h2' : (rayOrb M φ v.val).pref y.world z.world := by simpa [C, smcFCM, hy] using h2
          have h3 := Block.chain_pref_trans (maxSeq_nodup M (M.betterThan v.val) φ.conds) h1' h2'
          simpa [C, smcFCM, hx, rayOrb] using h3
  -- Antisymmetry of `gen(SMC^{F+(CM)})`.
  have hanti_gen : (C.gen M hne).IsAntisymmetric := by
    rw [PreferenceModel.isAntisymmetric_iff]
    intro x y hxy hyx
    rw [C.gen_pref_iff] at hxy hyx
    rcases hxy with h1 | ⟨heq, h1⟩
    · rcases hyx with h2 | ⟨heq, _⟩
      · exact absurd h2 (labelPrefFCM_asymm h1)
      · exact absurd (heq ▸ h1) (hirrefl x.label)
    · rcases hyx with h2 | ⟨_, h2⟩
      · exact absurd (heq ▸ h2) (hirrefl x.label)
      · refine GenWorld.ext heq ?_
        cases hx : x.label with
        | fal v =>
          have : (Block.antichain {v.val}).pref x.world y.world := by
            simpa [C, smcFCM, hx] using h1
          rw [Block.antichain_pref] at this
          exact this.elim
        | cRay v =>
          have hy : y.label = .cRay v := heq.symm.trans hx
          have h1' : (rayOrb M φ v.val).pref x.world y.world := by simpa [C, smcFCM, hx] using h1
          have h2' : (rayOrb M φ v.val).pref y.world x.world := by simpa [C, smcFCM, hy] using h2
          exact Block.chain_pref_antisymm (maxSeq_nodup M (M.betterThan v.val) φ.conds) h1' h2'
  -- Finiteness and quadratic cardinality bound.
  have : Fintype (LabelFCM (fal φ M hM)) := Fintype.ofEquiv _ (labelFCMEquiv (fal φ M hM)).symm
  let bound : LabelFCM (fal φ M hM) → ℕ
    | .fal _ => 1
    | .cRay _ => φ.conds.card
  have hfin_card := finite_and_card_genWorld_le C bound
    (fun l => by
      cases l with
      | fal v => simp [C, smcFCM, Block.antichain_worlds]
      | cRay v => simp [C, smcFCM, rayOrb, Block.chain_worlds])
    (fun l => by
      cases l with
      | fal v =>
        change Nat.card { w : W // w ∈ (Block.antichain {v.val}).worlds } ≤ 1
        rw [Block.antichain_worlds]
        have h1 : ({v.val} : Set W) = (({v.val} : Finset W) : Set W) := by simp
        rw [h1, natCard_coe_finset, Finset.card_singleton]
      | cRay v =>
        change Nat.card { w : W // w ∈ (rayOrb M φ v.val).worlds } ≤ φ.conds.card
        rw [rayOrb, Block.chain_worlds]
        exact (natCard_list_mem_le _).trans (maxSeq_length_le M (M.betterThan v.val) φ.conds))
  have : Finite (GenWorld C) := hfin_card.1
  have hsmooth_gen : (C.gen M hne).IsSmooth :=
    PreferenceModel.isSmooth_of_finite_transitive htrans_gen
  refine ⟨hne, (isCountermodel_iff .FCM φ _).mpr
    ⟨(PreferenceModel.satisfiesLogic_FCM _).mpr ⟨hsmooth_gen, htrans_gen⟩, hnotval⟩,
    htrans_gen, hanti_gen, hfin_card.1, ?_⟩
  have hsum : (∑ l : LabelFCM (fal φ M hM), bound l) =
      (fal φ M hM).card + (fal φ M hM).card * φ.conds.card := by
    rw [← Equiv.sum_comp (labelFCMEquiv (fal φ M hM)).symm]
    simp only [Fintype.sum_sum_type, labelFCMEquiv, Equiv.coe_fn_symm_mk, bound,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, Nat.cast_id, mul_one]
  have hfal_le : (fal φ M hM).card ≤ φ.size := card_fal_le_size hM
  have hcond_le : φ.conds.card ≤ φ.size := Formula.card_conds_le_size φ
  have hmul : (fal φ M hM).card * φ.conds.card ≤ φ.size * φ.size :=
    Nat.mul_le_mul hfal_le hcond_le
  calc Nat.card (GenWorld C)
      ≤ ∑ l : LabelFCM (fal φ M hM), bound l := hfin_card.2
    _ = (fal φ M hM).card + (fal φ M hM).card * φ.conds.card := hsum
    _ ≤ φ.size + φ.size * φ.size := by omega
    _ ≤ φ.size * φ.size + φ.size * φ.size := by
        have : φ.size ≤ φ.size * φ.size := Nat.le_mul_self φ.size
        omega
    _ = 2 * φ.size ^ 2 := by ring

/-! ### Section 3.4: Stratification and Small Model Construction for Logic G -/

/-- A *stratification* of a finite set `U ⊆ W` with respect to `M` is a list `[S₁, …, Sₙ]` of
pairwise disjoint nonempty subsets whose union is `U` such that `uᵢ ⪰ uⱼ ↔ i ≥ j` for all
`uᵢ ∈ Sᵢ, uⱼ ∈ Sⱼ` (`main.tex:1406-1408`). -/
structure IsStratification (M : PreferenceModel Var W) (U : Finset W)
    (S : List (Finset W)) : Prop where
  /-- Every stratum is nonempty. -/
  nonempty : ∀ T ∈ S, T.Nonempty
  /-- Distinct strata are pairwise disjoint. -/
  disjoint : ∀ i j (hi : i < S.length) (hj : j < S.length), i ≠ j → Disjoint S[i] S[j]
  /-- The union of the strata equals `U`. -/
  cover : ∀ w : W, w ∈ U ↔ ∃ T ∈ S, w ∈ T
  /-- Worlds in higher-indexed strata are at least as preferred as worlds in lower-indexed ones. -/
  order : ∀ i j (hi : i < S.length) (hj : j < S.length),
    ∀ u ∈ S[i], ∀ v ∈ S[j], M.pref u v ↔ j ≤ i

private theorem exists_worst_mem {M : PreferenceModel Var W} (htrans : M.IsTransitive)
    (htot : M.IsTotal) {U : Finset W} (hU : U.Nonempty) :
    ∃ u₀ ∈ U, ∀ v ∈ U, M.pref v u₀ := by
  classical
  induction U using Finset.induction_on with
  | empty => exact absurd hU Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hms, hm⟩ := ih hs
      rcases (M.isTotal_iff).mp htot a m with ham | hma
      · refine ⟨m, Finset.mem_insert_of_mem hms, fun v hv => ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hvs
        · exact ham
        · exact hm v hvs
      · refine ⟨a, Finset.mem_insert_self a s, fun v hv => ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hvs
        · exact ((M.isTotal_iff).mp htot v v).elim id id
        · exact (M.isTransitive_iff).mp htrans v m a (hm v hvs) hma
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      refine ⟨a, Finset.mem_singleton_self a, fun v hv => ?_⟩
      rw [Finset.mem_singleton.mp hv]
      exact ((M.isTotal_iff).mp htot a a).elim id id

private theorem exists_stratification {M : PreferenceModel Var W} (htrans : M.IsTransitive)
    (htot : M.IsTotal) (U : Finset W) : ∃ S : List (Finset W), IsStratification M U S := by
  classical
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    by_cases hU : U.Nonempty
    · obtain ⟨u₀, hu₀U, hu₀_worst⟩ := exists_worst_mem htrans htot hU
      let S₀ : Finset W := U.filter fun u => M.pref u₀ u ∧ M.pref u u₀
      let U' : Finset W := U.filter fun u => ¬(M.pref u₀ u ∧ M.pref u u₀)
      have hu₀_S₀ : u₀ ∈ S₀ := by
        refine Finset.mem_filter.mpr ⟨hu₀U, ?_, ?_⟩ <;> exact hu₀_worst u₀ hu₀U
      have hU'_lt : U'.card < n := by
        rw [← hcard]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,
          fun heq => ?_⟩)
        have hmem : u₀ ∈ U' := heq.symm ▸ hu₀U
        exact (Finset.mem_filter.mp hmem).2 ⟨hu₀_worst u₀ hu₀U, hu₀_worst u₀ hu₀U⟩
      obtain ⟨rest, hrest⟩ := ih U'.card hU'_lt U' rfl
      refine ⟨S₀ :: rest, ?_, ?_, ?_, ?_⟩
      · intro T hT
        rcases List.mem_cons.mp hT with rfl | hT'
        · exact ⟨u₀, hu₀_S₀⟩
        · exact hrest.nonempty T hT'
      · intro i j hi hj hij
        cases i with
        | zero =>
          cases j with
          | zero => exact absurd rfl hij
          | succ j' =>
            rw [Finset.disjoint_left]
            intro w hw0 hwj
            have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
            have hwU' : w ∈ U' := (hrest.cover w).mpr ⟨rest[j']'hj', List.getElem_mem hj', hwj⟩
            exact (Finset.mem_filter.mp hwU').2 (Finset.mem_filter.mp hw0).2
        | succ i' =>
          cases j with
          | zero =>
            rw [Finset.disjoint_left]
            intro w hwi hw0
            have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
            have hwU' : w ∈ U' := (hrest.cover w).mpr ⟨rest[i']'hi', List.getElem_mem hi', hwi⟩
            exact (Finset.mem_filter.mp hwU').2 (Finset.mem_filter.mp hw0).2
          | succ j' =>
            exact hrest.disjoint i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
              (fun h => hij (congrArg Nat.succ h))
      · intro w
        constructor
        · intro hwU
          by_cases hEq : M.pref u₀ w ∧ M.pref w u₀
          · exact ⟨S₀, List.mem_cons_self, Finset.mem_filter.mpr ⟨hwU, hEq⟩⟩
          · obtain ⟨T, hT, hwT⟩ := (hrest.cover w).mp (Finset.mem_filter.mpr ⟨hwU, hEq⟩)
            exact ⟨T, List.mem_cons_of_mem S₀ hT, hwT⟩
        · rintro ⟨T, hT, hwT⟩
          rcases List.mem_cons.mp hT with rfl | hT'
          · exact (Finset.mem_filter.mp hwT).1
          · exact (Finset.mem_filter.mp ((hrest.cover w).mpr ⟨T, hT', hwT⟩)).1
      · intro i j hi hj u hu v hv
        cases i with
        | zero =>
          have hu_spec := Finset.mem_filter.mp hu
          cases j with
          | zero =>
            have hv_spec := Finset.mem_filter.mp hv
            exact iff_of_true ((M.isTransitive_iff).mp htrans u u₀ v hu_spec.2.2 hv_spec.2.1)
              le_rfl
          | succ j' =>
            have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
            have hvU' : v ∈ U' := (hrest.cover v).mpr ⟨rest[j']'hj', List.getElem_mem hj', hv⟩
            have hv_spec := Finset.mem_filter.mp hvU'
            refine iff_of_false ?_ (Nat.not_succ_le_zero j')
            intro huv
            exact hv_spec.2 ⟨(M.isTransitive_iff).mp htrans u₀ u v hu_spec.2.1 huv,
              hu₀_worst v hv_spec.1⟩
        | succ i' =>
          cases j with
          | zero =>
            have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
            have huU' : u ∈ U' := (hrest.cover u).mpr ⟨rest[i']'hi', List.getElem_mem hi', hu⟩
            have hu_spec := Finset.mem_filter.mp huU'
            have hv_spec := Finset.mem_filter.mp hv
            exact iff_of_true
              ((M.isTransitive_iff).mp htrans u u₀ v (hu₀_worst u hu_spec.1) hv_spec.2.1)
              (Nat.zero_le _)
          | succ j' =>
            simpa only [Nat.succ_le_succ_iff] using
              hrest.order i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) u hu v hv
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      subst hU
      refine ⟨[], ⟨fun _ h => ?_, fun _ _ hi => ?_, by simp, fun _ _ hi => ?_⟩⟩
      · cases h
      · cases hi
      · cases hi

private theorem unique_stratification {M : PreferenceModel Var W} {U : Finset W}
    {S₁ S₂ : List (Finset W)} (h₁ : IsStratification M U S₁) (h₂ : IsStratification M U S₂) :
    S₁ = S₂ := by
  classical
  induction S₁ generalizing U S₂ with
  | nil =>
    cases S₂ with
    | nil => rfl
    | cons T rest =>
      obtain ⟨w, hwT⟩ := h₂.nonempty T List.mem_cons_self
      have hwU : w ∈ U := (h₂.cover w).mpr ⟨T, List.mem_cons_self, hwT⟩
      obtain ⟨_, hmem, _⟩ := (h₁.cover w).mp hwU
      cases hmem
  | cons A rest₁ ih =>
    cases S₂ with
    | nil =>
      obtain ⟨w, hwA⟩ := h₁.nonempty A List.mem_cons_self
      have hwU : w ∈ U := (h₁.cover w).mpr ⟨A, List.mem_cons_self, hwA⟩
      obtain ⟨_, hmem, _⟩ := (h₂.cover w).mp hwU
      cases hmem
    | cons B rest₂ =>
      have hAB : A = B := by
        ext x
        constructor
        · intro hxA
          have hxU : x ∈ U := (h₁.cover x).mpr ⟨A, List.mem_cons_self, hxA⟩
          obtain ⟨T, hT, hxT⟩ := (h₂.cover x).mp hxU
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hT
          obtain ⟨y, hyB⟩ := h₂.nonempty B List.mem_cons_self
          have hyU : y ∈ U := (h₂.cover y).mpr ⟨B, List.mem_cons_self, hyB⟩
          obtain ⟨S, hS, hyS⟩ := (h₁.cover y).mp hyU
          obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hS
          have hyx : M.pref y x :=
            (h₁.order m 0 hm (Nat.zero_lt_succ _) y hyS x hxA).mpr (Nat.zero_le m)
          have hk0 : k ≤ 0 := (h₂.order 0 k (Nat.zero_lt_succ _) hk y hyB x hxT).mp hyx
          have hkeq : k = 0 := Nat.eq_zero_of_le_zero hk0
          subst hkeq
          exact hxT
        · intro hxB
          have hxU : x ∈ U := (h₂.cover x).mpr ⟨B, List.mem_cons_self, hxB⟩
          obtain ⟨T, hT, hxT⟩ := (h₁.cover x).mp hxU
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hT
          obtain ⟨y, hyA⟩ := h₁.nonempty A List.mem_cons_self
          have hyU : y ∈ U := (h₁.cover y).mpr ⟨A, List.mem_cons_self, hyA⟩
          obtain ⟨S, hS, hyS⟩ := (h₂.cover y).mp hyU
          obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hS
          have hyx : M.pref y x :=
            (h₂.order m 0 hm (Nat.zero_lt_succ _) y hyS x hxB).mpr (Nat.zero_le m)
          have hk0 : k ≤ 0 := (h₁.order 0 k (Nat.zero_lt_succ _) hk y hyA x hxT).mp hyx
          have hkeq : k = 0 := Nat.eq_zero_of_le_zero hk0
          subst hkeq
          exact hxT
      subst hAB
      congr 1
      have hrest₁ : IsStratification M (U \ A) rest₁ := by
        refine ⟨fun T hT => h₁.nonempty T (List.mem_cons_of_mem A hT),
          fun i j hi hj hij => h₁.disjoint (i + 1) (j + 1) (Nat.succ_lt_succ hi)
            (Nat.succ_lt_succ hj) (fun h => hij (Nat.succ.inj h)),
          fun w => ?_,
          fun i j hi hj u hu v hv => by
            simpa only [Nat.succ_le_succ_iff] using
              h₁.order (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) u hu v hv⟩
        constructor
        · intro hw
          obtain ⟨hwU, hwA⟩ := Finset.mem_sdiff.mp hw
          obtain ⟨T, hT, hwT⟩ := (h₁.cover w).mp hwU
          rcases List.mem_cons.mp hT with rfl | hT'
          · exact absurd hwT hwA
          · exact ⟨T, hT', hwT⟩
        · rintro ⟨T, hT, hwT⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hT
          refine Finset.mem_sdiff.mpr ⟨(h₁.cover w).mpr ⟨rest₁[i], List.mem_cons_of_mem A hT, hwT⟩,
            ?_⟩
          intro hwA
          exact Finset.disjoint_left.mp
            (h₁.disjoint 0 (i + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hi)
              (Nat.zero_ne_add_one i))
            hwA hwT
      have hrest₂ : IsStratification M (U \ A) rest₂ := by
        refine ⟨fun T hT => h₂.nonempty T (List.mem_cons_of_mem A hT),
          fun i j hi hj hij => h₂.disjoint (i + 1) (j + 1) (Nat.succ_lt_succ hi)
            (Nat.succ_lt_succ hj) (fun h => hij (Nat.succ.inj h)),
          fun w => ?_,
          fun i j hi hj u hu v hv => by
            simpa only [Nat.succ_le_succ_iff] using
              h₂.order (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) u hu v hv⟩
        constructor
        · intro hw
          obtain ⟨hwU, hwA⟩ := Finset.mem_sdiff.mp hw
          obtain ⟨T, hT, hwT⟩ := (h₂.cover w).mp hwU
          rcases List.mem_cons.mp hT with rfl | hT'
          · exact absurd hwT hwA
          · exact ⟨T, hT', hwT⟩
        · rintro ⟨T, hT, hwT⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hT
          refine Finset.mem_sdiff.mpr ⟨(h₂.cover w).mpr ⟨rest₂[i], List.mem_cons_of_mem A hT, hwT⟩,
            ?_⟩
          intro hwA
          exact Finset.disjoint_left.mp
            (h₂.disjoint 0 (i + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hi)
              (Nat.zero_ne_add_one i))
            hwA hwT
      exact ih hrest₁ hrest₂

/-- **Lemma (`main.tex:1412-1417`):**
If `⪰` is transitive and total, there exists a unique stratification of any finite subset `U`. -/
theorem existsUnique_stratification {M : PreferenceModel Var W} (htrans : M.IsTransitive)
    (htot : M.IsTotal) (U : Finset W) : ∃! S : List (Finset W), IsStratification M U S := by
  obtain ⟨S, hS⟩ := exists_stratification htrans htot U
  exact ⟨S, hS, fun S' hS' => unique_stratification hS' hS⟩

/-- The unique stratification of `U` with respect to a transitive total preference model `M`. -/
noncomputable def stratification {M : PreferenceModel Var W} (htrans : M.IsTransitive)
    (htot : M.IsTotal) (U : Finset W) : List (Finset W) :=
  (existsUnique_stratification htrans htot U).choose

/-- `stratification htrans htot U` is indeed a stratification of `U`. -/
theorem stratification_spec {M : PreferenceModel Var W} (htrans : M.IsTransitive)
    (htot : M.IsTotal) (U : Finset W) :
    IsStratification M U (stratification htrans htot U) :=
  (existsUnique_stratification htrans htot U).choose_spec.1

/-- The sum of cardinalities of strata in a stratification equals `|U|`. -/
theorem stratification_sum_card {M : PreferenceModel Var W} {U : Finset W}
    {S : List (Finset W)} (hS : IsStratification M U S) :
    (∑ i : Fin S.length, S[i.val].card) = U.card := by
  classical
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin S.length)) : Set (Fin S.length))
      (fun i => S[i.val]) := by
    intro i _ j _ hij
    exact hS.disjoint i.val j.val i.isLt j.isLt (fun h => hij (Fin.ext h))
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext w
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  rw [hS.cover w]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨S[i.val], List.getElem_mem i.isLt, hi⟩
  · rintro ⟨T, hT, hwT⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hT
    exact ⟨⟨i, hi⟩, hwT⟩

/-- A stratification of `U` has length at most `|U|`. -/
theorem stratification_length_le_card {M : PreferenceModel Var W} {U : Finset W}
    {S : List (Finset W)} (hS : IsStratification M U S) : S.length ≤ U.card := by
  rw [← stratification_sum_card hS]
  calc S.length = ∑ _i : Fin S.length, 1 := by simp
    _ ≤ ∑ i : Fin S.length, S[i.val].card := Finset.sum_le_sum fun i _ =>
        Finset.one_le_card.mpr (hS.nonempty S[i.val] (List.getElem_mem i.isLt))

/-- **Lemma (`lem:chain_iv_covers_G`, `main.tex:1438-1444`):**
For a transitive and smooth model `M` and nonempty `S ⊆ W` whose elements are pairwise
`⪰`-equivalent, `RayOrb(M, φ, rep(S))` `(iv)`-covers `clique(S)`. -/
theorem rayOrb_ivCovers_clique [DecidableEq Var] {M : PreferenceModel Var W}
    (htrans : M.IsTransitive) (hsmooth : M.IsSmooth) (φ : Formula Var) {S : Set W}
    (hS : S.Nonempty) (hequiv : ∀ u ∈ S, ∀ u' ∈ S, M.pref u u') :
    (rayOrb M φ (rep hS)).IVCovers M φ (Block.clique S) := by
  rw [Block.ivCovers_iff]
  intro w hw α hα hsat
  rw [Block.clique_worlds] at hw
  obtain ⟨u, hu_bet, hu_sat⟩ := (M.mem_satFormulas_iff).mp hsat
  have hu_st : M.strictPref u (rep hS) :=
    PreferenceModel.strictPref_of_strictPref_of_pref htrans ((M.mem_betterThan_iff).mp hu_bet)
      (hequiv w hw (rep hS) (rep_mem hS))
  have hcov := rayOrb_ivCovers_singleton htrans hsmooth φ (rep hS)
  exact (Block.ivCovers_iff M φ).mp hcov (rep hS)
    (by simp [Block.antichain_worlds]) α hα
    ((M.mem_satFormulas_iff).mpr ⟨u, (M.mem_betterThan_iff).mpr hu_st, hu_sat⟩)

/-- Block labels for `SMC^G(φ, M)`: `group_{S_i}` and `g-ray_{S_i}` (`0 ≤ i < n`)
(`main.tex:1465-1468`, `fig:small_model_constructions`d). -/
inductive LabelG (n : ℕ) : Type where
  /-- Clique block `group_{S_i}` for the `i`-th stratum `S_i`. -/
  | group (i : Fin n)
  /-- Chain-orbit block `g-ray_{S_i}` placed immediately above `group_{S_i}`. -/
  | gRay (i : Fin n)
  deriving DecidableEq

/-- Equivalence exhibiting `LabelG n` as `Fin n ⊕ Fin n`. -/
def labelGEquiv (n : ℕ) : LabelG n ≃ Fin n ⊕ Fin n where
  toFun
    | .group i => Sum.inl i
    | .gRay i => Sum.inr i
  invFun
    | Sum.inl i => .group i
    | Sum.inr i => .gRay i
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Linear position of a `LabelG` block in `group_0 ≺ g-ray_0 ≺ group_1 ≺ g-ray_1 ≺ …`. -/
def labelPosG {n : ℕ} : LabelG n → ℕ
  | .group i => 2 * i.val
  | .gRay i => 2 * i.val + 1

private theorem labelPosG_injective {n : ℕ} : Function.Injective (@labelPosG n) := by
  intro a b h
  cases a <;> cases b <;> simp only [labelPosG] at h
  · exact congrArg LabelG.group (Fin.ext (by omega))
  · omega
  · omega
  · exact congrArg LabelG.gRay (Fin.ext (by omega))

/-- Strict linear preference relation `⪰_L` on block labels of `SMC^G(φ, M)`:
`group_{S_1} ≺_L g-ray_{S_1} ≺_L … ≺_L group_{S_n} ≺_L g-ray_{S_n}` (`main.tex:1467`). -/
def labelPrefG {n : ℕ} (l₁ l₂ : LabelG n) : Prop :=
  labelPosG l₂ < labelPosG l₁

/-- **Small Model Construction for Logic G** (`main.tex:1465-1468`). -/
noncomputable def smcG [DecidableEq Var] (φ : Formula Var) {M : PreferenceModel Var W}
    (htrans : M.IsTransitive) (htot : M.IsTotal) (hM : ¬M.Validates φ) :
    CompositeConstruction W (LabelG (stratification htrans htot (fal φ M hM)).length) :=
  let S := stratification htrans htot (fal φ M hM)
  let hS := stratification_spec htrans htot (fal φ M hM)
  { labelPref := labelPrefG
    labeling := fun
      | .group i => Block.clique (S[i.val] : Set W)
      | .gRay i =>
        have hne : (S[i.val] : Set W).Nonempty := hS.nonempty S[i.val] (List.getElem_mem i.isLt)
        rayOrb M φ (rep hne) }

/-- **Theorem (`main.tex:1470-1484`):**
If `M` is a **G**-countermodel for `φ`, then `gen(SMC^G(φ, M))` is a finite, transitive, total
**G**-countermodel for `φ` with `|W(gen(SMC^G(φ, M)))| ≤ 2 * |φ|²`. -/
theorem smcG_countermodel [DecidableEq Var] {φ : Formula Var} {M : PreferenceModel Var W}
    (hsmooth : M.IsSmooth) (htrans : M.IsTransitive) (htot : M.IsTotal) (hM : ¬M.Validates φ) :
    ∃ hne : Nonempty (GenWorld (smcG φ htrans htot hM)),
      IsCountermodel .G φ ((smcG φ htrans htot hM).gen M hne) ∧
      ((smcG φ htrans htot hM).gen M hne).IsTransitive ∧
      ((smcG φ htrans htot hM).gen M hne).IsTotal ∧
      Finite (GenWorld (smcG φ htrans htot hM)) ∧
      Nat.card (GenWorld (smcG φ htrans htot hM)) ≤ 2 * φ.size ^ 2 := by
  let S := stratification htrans htot (fal φ M hM)
  have hS : IsStratification M (fal φ M hM) S := stratification_spec htrans htot (fal φ M hM)
  let C := smcG φ htrans htot hM
  have hirrefl : ∀ l, ¬C.labelPref l l := fun l h => lt_irrefl (labelPosG l) h
  have hstrict : ∀ l₁ l₂, C.labelStrictPref l₁ l₂ ↔ labelPosG l₂ < labelPosG l₁ := fun l₁ l₂ => by
    rw [C.labelStrictPref_iff]
    exact ⟨And.left, fun h => ⟨h, lt_asymm h⟩⟩
  have hcc : ∃ hne : Nonempty (GenWorld C), ¬(C.gen M hne).Validates φ := by
    refine composite_countermodel_conditions hM C hirrefl ?_ ?_
    · -- Condition (a)
      intro v hv
      obtain ⟨T, hT, hvT⟩ := (hS.cover v).mp hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hT
      refine ⟨.group ⟨i, hi⟩, ?_, Block.isFlat_clique _, ?_⟩
      · simp only [C, smcG, Block.clique_worlds, Finset.mem_coe]
        exact hvT
      intro b' hb'
      rw [hstrict] at hb'
      rw [Block.isIIISuitable_iff]
      intro w hw u hu
      simp only [C, smcG, Block.clique_worlds, Finset.mem_coe] at hw
      rw [M.mem_betterThan_iff]
      cases b' with
      | group j =>
        simp only [labelPosG] at hb'
        have hij : i < j.val := by omega
        simp only [C, smcG, Block.clique_worlds, Finset.mem_coe] at hu
        rw [M.strictPref_iff]
        exact ⟨(hS.order j.val i j.isLt hi u hu w hw).mpr hij.le,
          fun hwu => absurd ((hS.order i j.val hi j.isLt w hw u hu).mp hwu) (Nat.not_le.mpr hij)⟩
      | gRay j =>
        simp only [labelPosG] at hb'
        have hij : i ≤ j.val := by omega
        have hne_j : (S[j.val] : Set W).Nonempty := hS.nonempty S[j.val] (List.getElem_mem j.isLt)
        have hu_mem : u ∈ maxSeq M (M.betterThan (rep hne_j)) φ.conds := by
          simpa [C, smcG, rayOrb, Block.chain_worlds] using hu
        have hu_bet : M.strictPref u (rep hne_j) :=
          (M.mem_betterThan_iff).mp (maxSeq_subset u hu_mem)
        have hrep_pref : M.pref (rep hne_j) w :=
          (hS.order j.val i j.isLt hi (rep hne_j) (rep_mem hne_j) w hw).mpr hij
        exact PreferenceModel.strictPref_of_strictPref_of_pref htrans hu_bet hrep_pref
    · -- Condition (b)
      intro b
      cases b with
      | group i =>
        have hne_i : (S[i.val] : Set W).Nonempty := hS.nonempty S[i.val] (List.getElem_mem i.isLt)
        refine Or.inr ⟨.gRay i, (hstrict _ _).mpr (by simp [labelPosG]), ?_⟩
        exact rayOrb_ivCovers_clique htrans hsmooth φ hne_i fun u hu u' hu' =>
          (hS.order i.val i.val i.isLt i.isLt u hu u' hu').mpr le_rfl
      | gRay i =>
        have hne_i : (S[i.val] : Set W).Nonempty := hS.nonempty S[i.val] (List.getElem_mem i.isLt)
        exact Or.inl (chain_maxSeq_isIVSafe M (M.betterThan (rep hne_i)) φ)
  obtain ⟨hne, hnotval⟩ := hcc
  -- Transitivity of `gen(SMC^G)`.
  have htrans_gen : (C.gen M hne).IsTransitive := by
    rw [PreferenceModel.isTransitive_iff]
    intro x y z hxy hyz
    rw [C.gen_pref_iff] at hxy hyz ⊢
    rcases hxy with h1 | ⟨heq1, h1⟩
    · rcases hyz with h2 | ⟨heq2, _⟩
      · exact Or.inl (lt_trans h2 h1)
      · exact Or.inl (heq2 ▸ h1)
    · rcases hyz with h2 | ⟨heq2, h2⟩
      · exact Or.inl (heq1.symm ▸ h2)
      · refine Or.inr ⟨heq1.trans heq2, ?_⟩
        cases hx : x.label with
        | group i =>
          have hy : y.label = .group i := heq1.symm.trans hx
          have h1' : (Block.clique (S[i.val] : Set W)).pref x.world y.world := by
            simpa [C, smcG, hx] using h1
          have h2' : (Block.clique (S[i.val] : Set W)).pref y.world z.world := by
            simpa [C, smcG, hy] using h2
          rw [Block.clique_pref_iff] at h1' h2'
          have h3 : (Block.clique (S[i.val] : Set W)).pref x.world z.world :=
            (Block.clique_pref_iff _).mpr ⟨h1'.1, h2'.2⟩
          simpa [C, smcG, hx] using h3
        | gRay i =>
          have hy : y.label = .gRay i := heq1.symm.trans hx
          have hne_i : (S[i.val] : Set W).Nonempty :=
            hS.nonempty S[i.val] (List.getElem_mem i.isLt)
          have h1' : (rayOrb M φ (rep hne_i)).pref x.world y.world := by
            simpa [C, smcG, hx] using h1
          have h2' : (rayOrb M φ (rep hne_i)).pref y.world z.world := by
            simpa [C, smcG, hy] using h2
          have h3 := Block.chain_pref_trans (maxSeq_nodup M (M.betterThan (rep hne_i)) φ.conds)
            h1' h2'
          simpa [C, smcG, hx, rayOrb] using h3
  -- Totality of `gen(SMC^G)`.
  have htot_gen : (C.gen M hne).IsTotal := by
    rw [PreferenceModel.isTotal_iff]
    intro x y
    by_cases hlbl : x.label = y.label
    · cases hx : x.label with
      | group i =>
        have hy : y.label = .group i := hlbl.symm.trans hx
        have hxm : x.world ∈ (S[i.val] : Set W) := by
          simpa [C, smcG, hx, Block.clique_worlds] using x.mem
        have hym : y.world ∈ (S[i.val] : Set W) := by
          simpa [C, smcG, hy, Block.clique_worlds] using y.mem
        refine Or.inl ((C.gen_pref_iff M hne).mpr (Or.inr ⟨hlbl, ?_⟩))
        have hcl : (Block.clique (S[i.val] : Set W)).pref x.world y.world :=
          (Block.clique_pref_iff _).mpr ⟨hxm, hym⟩
        simpa [C, smcG, hx] using hcl
      | gRay i =>
        have hy : y.label = .gRay i := hlbl.symm.trans hx
        have hne_i : (S[i.val] : Set W).Nonempty :=
          hS.nonempty S[i.val] (List.getElem_mem i.isLt)
        have hxm : x.world ∈ (rayOrb M φ (rep hne_i)).worlds := by
          simpa [C, smcG, hx] using x.mem
        have hym : y.world ∈ (rayOrb M φ (rep hne_i)).worlds := by
          simpa [C, smcG, hy] using y.mem
        rcases Block.chain_pref_total hxm hym with hxy | hyx
        · refine Or.inl ((C.gen_pref_iff M hne).mpr (Or.inr ⟨hlbl, ?_⟩))
          simpa [C, smcG, hx, rayOrb] using hxy
        · refine Or.inr ((C.gen_pref_iff M hne).mpr (Or.inr ⟨hlbl.symm, ?_⟩))
          simpa [C, smcG, hy, rayOrb] using hyx
    · have hne_pos : labelPosG x.label ≠ labelPosG y.label :=
        fun h => hlbl (labelPosG_injective h)
      rcases lt_or_gt_of_ne hne_pos with hlt | hgt
      · exact Or.inr ((C.gen_pref_iff M hne).mpr (Or.inl hlt))
      · exact Or.inl ((C.gen_pref_iff M hne).mpr (Or.inl hgt))
  -- Finiteness and quadratic cardinality bound.
  have : Fintype (LabelG S.length) := Fintype.ofEquiv _ (labelGEquiv S.length).symm
  let bound : LabelG S.length → ℕ
    | .group i => S[i.val].card
    | .gRay _ => φ.conds.card
  have hfin_card := finite_and_card_genWorld_le C bound
    (fun l => by
      cases l with
      | group i => simp [C, smcG, Block.clique_worlds, Finset.finite_toSet]
      | gRay i => simp [C, smcG, rayOrb, Block.chain_worlds])
    (fun l => by
      cases l with
      | group i =>
        change Nat.card { w : W // w ∈ (Block.clique (S[i.val] : Set W)).worlds } ≤ S[i.val].card
        rw [Block.clique_worlds, natCard_coe_finset]
      | gRay i =>
        have hne_i : (S[i.val] : Set W).Nonempty :=
          hS.nonempty S[i.val] (List.getElem_mem i.isLt)
        change Nat.card { w : W // w ∈ (rayOrb M φ (rep hne_i)).worlds } ≤ φ.conds.card
        rw [rayOrb, Block.chain_worlds]
        exact (natCard_list_mem_le _).trans (maxSeq_length_le M (M.betterThan (rep hne_i)) φ.conds))
  have : Finite (GenWorld C) := hfin_card.1
  have hsmooth_gen : (C.gen M hne).IsSmooth :=
    PreferenceModel.isSmooth_of_finite_transitive htrans_gen
  refine ⟨hne, (isCountermodel_iff .G φ _).mpr
    ⟨(PreferenceModel.satisfiesLogic_G _).mpr ⟨hsmooth_gen, htrans_gen, htot_gen⟩, hnotval⟩,
    htrans_gen, htot_gen, hfin_card.1, ?_⟩
  have hsum : (∑ l : LabelG S.length, bound l) =
      (fal φ M hM).card + S.length * φ.conds.card := by
    rw [← Equiv.sum_comp (labelGEquiv S.length).symm]
    simp only [Fintype.sum_sum_type, labelGEquiv, Equiv.coe_fn_symm_mk, bound,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    rw [stratification_sum_card hS]
  have hlen_le : S.length ≤ (fal φ M hM).card := stratification_length_le_card hS
  have hfal_le : (fal φ M hM).card ≤ φ.size := card_fal_le_size hM
  have hcond_le : φ.conds.card ≤ φ.size := Formula.card_conds_le_size φ
  have hmul : S.length * φ.conds.card ≤ φ.size * φ.size :=
    Nat.mul_le_mul (hlen_le.trans hfal_le) hcond_le
  calc Nat.card (GenWorld C)
      ≤ ∑ l : LabelG S.length, bound l := hfin_card.2
    _ = (fal φ M hM).card + S.length * φ.conds.card := hsum
    _ ≤ φ.size + φ.size * φ.size := by omega
    _ ≤ φ.size * φ.size + φ.size * φ.size := by
        have : φ.size ≤ φ.size * φ.size := Nat.le_mul_self φ.size
        omega
    _ = 2 * φ.size ^ 2 := by ring

end Papers.arxiv_2404_18205
