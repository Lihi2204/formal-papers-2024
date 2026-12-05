module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svyatoslav Gryaznov, Navid Talebanfard,
   "Bounded-Depth Frege Lower Bounds for Random 3-CNFs via Deterministic Restrictions",
   arXiv:2403.02275, https://arxiv.org/abs/2403.02275. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02275.FormulaAssignment
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Semantic Proofs from Formula Restrictions (Lemma 11)

Formalizes **Lemma 11** (`thm:semantic proofs from restriction`, `new1.tex:237-241, 578-620`) of
S. Gryaznov and N. Talebanfard, *Bounded-Depth Frege Lower Bounds for Random 3-CNFs via
Deterministic
Restrictions* (`arXiv:2403.02275`):

* Applying a formula assignment `σ` to the merged lines of a Shoenfield proof `π` from `ℱ` yields a
  binary (`c = 2`) semantic derivation of every `(merge T)|_σ` (`T ∈ π`) from
  `{(merge A)|_σ | A ∈ ℱ} ∪ 𝒜_σ` of width at most `max (w(π|_σ)) (w(𝒜_σ))`.
* Combined with `varSubstOfPairs`, this also applies to any variable-restricted Shoenfield proof
  `π|_ρ|_σ`.
-/

public section

namespace Papers.arxiv_2403_02275

open Cslib.Logic.PL Finset FormulaAssignment

variable {V : Type*} [DecidableEq V]

/-! ### Variable restrictions commute with `merge` and `subst` -/

/-- Binary-formula substitution associated to a partial variable assignment `ρ`. -/
@[expose] noncomputable def varSubstOfPairs (ρ : Finset (V × Bool)) : V → BFormula V := fun v =>
  @dite _ (∃ b, (v, b) ∈ ρ) (Classical.propDecidable _)
    (fun h => BFormula.const h.choose) (fun _ => BFormula.var v)

/-- A variable formula assignment has no disjunctions in its domain, so `restrict` commutes
strictly with `mkOr2` (even when producing `const true`). -/
theorem restrict_ofVarPairs_mkOr2 (ρ : Finset (V × Bool))
    (hfun : ∀ v a b, (v, a) ∈ ρ → (v, b) ∈ ρ → a = b)
    {C D : MFormula V} (hC : C.IsNormal) (hD : D.IsNormal) :
    restrict (ofVarPairs ρ hfun) (MFormula.mkOr2 C D) =
      MFormula.mkOr2 (restrict (ofVarPairs ρ hfun) C) (restrict (ofVarPairs ρ hfun) D) := by
  let σ := ofVarPairs ρ hfun
  rw [restrict_mkOr2 σ hC hD]
  rcases restrict_eq_self_or_weakening_of_disjuncts_fixed σ
      (MFormula.isNormal_mkOr2 (isNormal_restrict σ C) (isNormal_restrict σ D))
      (disjuncts_fixed_mkOr2_restrict σ C D) with heq | ⟨-, ds, -, hds_mem, -⟩
  · exact heq
  · exfalso
    obtain ⟨⟨v, b⟩, -, heq⟩ := Finset.mem_image.1 hds_mem
    simp at heq

/-- Merging a variable-substituted binary formula equals restricting the merged formula by the
corresponding variable `FormulaAssignment`. -/
theorem merge_subst_varSubstOfPairs (ρ : Finset (V × Bool))
    (hfun : ∀ v a b, (v, a) ∈ ρ → (v, b) ∈ ρ → a = b) (f : BFormula V) :
    MFormula.merge (f.subst (varSubstOfPairs ρ)) =
      restrict (ofVarPairs ρ hfun) (MFormula.merge f) := by
  induction f with
  | const b => simp [restrict_const]
  | var v =>
    classical
    simp only [BFormula.subst_var_apply, varSubstOfPairs, MFormula.merge_var]
    by_cases hex : ∃ b, (v, b) ∈ ρ
    · simp only [hex, ↓reduceDIte, MFormula.merge_const]
      exact (restrict_var_of_mem _
        (Finset.mem_image.2 ⟨(v, hex.choose), hex.choose_spec, rfl⟩)).symm
    · simp only [hex, ↓reduceDIte, MFormula.merge_var]
      symm
      apply restrict_var_of_notMem
      intro b hmem
      obtain ⟨⟨v', b'⟩, hmem', heq⟩ := Finset.mem_image.1 hmem
      simp only [Prod.mk.injEq, MFormula.var.injEq] at heq
      exact hex ⟨b', heq.1 ▸ hmem'⟩
  | neg a ih =>
    simp only [BFormula.subst_neg, MFormula.merge_neg, ih, restrict_mkNeg]
  | or a b iha ihb =>
    simp only [BFormula.subst_or, MFormula.merge_or, iha, ihb,
      restrict_ofVarPairs_mkOr2 ρ hfun (MFormula.isNormal_merge a) (MFormula.isNormal_merge b)]

/-- Width of a list of merged formulas (`max_{C ∈ π} #C.vars`). -/
def mProofWidth (π : List (MFormula V)) : ℕ :=
  π.foldr (fun C acc => max #C.vars acc) 0

theorem card_vars_le_mProofWidth {π : List (MFormula V)} {C : MFormula V} (hC : C ∈ π) :
    #C.vars ≤ mProofWidth π := by
  induction π with
  | nil => simp at hC
  | cons a rest ih =>
    rcases List.mem_cons.1 hC with rfl | hC
    · exact le_max_left _ _
    · exact (ih hC).trans (le_max_right _ _)

theorem mProofWidth_le {π : List (MFormula V)} {w : ℕ} (h : ∀ C ∈ π, #C.vars ≤ w) :
    mProofWidth π ≤ w := by
  induction π with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    exact max_le (h a List.mem_cons_self) (ih fun C hC => h C (List.mem_cons_of_mem _ hC))

/-- Width of the axiom set `𝒜_σ` (`max_{A ∈ 𝒜_σ} #A.vars`). -/
def axiomSetWidth (σ : FormulaAssignment V) : ℕ :=
  σ.axiomSet.sup fun A => #A.vars

theorem card_vars_le_axiomSetWidth (σ : FormulaAssignment V) {A : MFormula V}
    (hA : A ∈ σ.axiomSet) : #A.vars ≤ axiomSetWidth σ :=
  Finset.le_sup (f := fun A : MFormula V => #A.vars) hA

theorem axiomSetWidth_le (σ : FormulaAssignment V) {w : ℕ}
    (h : ∀ p ∈ σ.pairs, #p.1.vars ≤ w) : axiomSetWidth σ ≤ w := by
  apply Finset.sup_le
  intro A hA
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hA
  cases hb : p.2 with
  | true => simpa [signedFormula, hb] using h p hp
  | false => simpa [signedFormula, hb, MFormula.vars_mkNeg] using h p hp

/-- Helper: if `X` and `Y` are normal formulas with neither equal to `const true`, then
`mkOr2 X Y ≠ const true`. -/
private theorem mkOr2_ne_const_true {X Y : MFormula V} (hX : X.IsNormal) (hY : Y.IsNormal)
    (hXne : X ≠ .const true) (hYne : Y ≠ .const true) :
    MFormula.mkOr2 X Y ≠ .const true := by
  intro hE
  have hnt : MFormula.const true ∉ ({X, Y} : Finset (MFormula V)).biUnion MFormula.disjuncts := by
    intro ht
    obtain ⟨s, hs, hst⟩ := Finset.mem_biUnion.1 ht
    have hsn_ne : s.IsNormal ∧ s ≠ .const true := by
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact ⟨hX, hXne⟩
      · exact Finset.mem_singleton.1 hs ▸ ⟨hY, hYne⟩
    cases s with
    | const b =>
      cases b
      · simp at hst
      · exact hsn_ne.2 rfl
    | var _ | neg _ => simp at hst
    | disj us =>
      simp only [MFormula.disjuncts_disj, List.mem_toFinset] at hst
      have := (hsn_ne.1.disj_mem hst).2; simp at this
  have hd := MFormula.disjuncts_mkOr_of_not_mem (fun s hs => by
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact hX
    · exact Finset.mem_singleton.1 hs ▸ hY) hnt
  change (MFormula.mkOr2 X Y).disjuncts = _ at hd
  rw [hE] at hd
  exact hnt (hd ▸ Finset.mem_singleton_self _)

/-- **Lemma 11 (`thm:semantic proofs from restriction`, `new1.tex:237-241, 578-620`)**:
Applying a formula assignment `σ` to the merged lines of a Shoenfield proof `π` from `ℱ` yields a
binary (`c = 2`) semantic derivation of every `(merge T)|_σ` (`T ∈ π`) from
`{ (merge A)|_σ | A ∈ ℱ } ∪ 𝒜_σ` of semantic width at most `max (w(π|_σ)) (w(𝒜_σ))`. -/
theorem semantic_derivation_of_shoenfield_restrict
    {ℱ : Set (BFormula V)} {π : List (BFormula V)}
    (hπ : IsFregeProof shoenfieldRules ℱ π) (σ : FormulaAssignment V) :
    let ℱσ : Set (Set (V → Bool)) :=
      (fun A => (restrict σ (MFormula.merge A)).models) '' ℱ ∪
        (fun D => D.models) '' (↑σ.axiomSet : Set (MFormula V))
    let π_m : List (MFormula V) := π.map (fun T => restrict σ (MFormula.merge T))
    ∃ (n : ℕ) (T : Fin n → Set (V → Bool)),
      IsAritySemanticDerivation 2 ℱσ T ∧
      (∀ f ∈ π, ∃ j : Fin n, T j = (restrict σ (MFormula.merge f)).models) ∧
      (∀ j : Fin n, semWidth (T j) ≤ max (mProofWidth π_m) (axiomSetWidth σ)) := by
  classical
  intro ℱσ π_m
  let axList : List (MFormula V) := σ.axiomSet.toList
  let π_sem : List (Set (V → Bool)) :=
    (axList.map MFormula.models) ++ (π_m.map MFormula.models)
  have hax_mem : ∀ D ∈ σ.axiomSet, ∃ j : Fin π_sem.length,
      j.1 < axList.length ∧ π_sem[j.1] = D.models := by
    intro D hD
    have hmem : D.models ∈ axList.map MFormula.models :=
      List.mem_map.2 ⟨D, Finset.mem_toList.2 hD, rfl⟩
    obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem hmem
    have hj_ax : j < axList.length := by simpa using hj
    refine ⟨⟨j, by simp [π_sem]; omega⟩, hj_ax, ?_⟩
    rw [List.getElem_append_left hj]; exact hjEq
  have hline_eq : ∀ (k : ℕ) (hk : k < π.length),
      π_sem[axList.length + k]'(by simp [π_sem, π_m]; omega) =
        (restrict σ (MFormula.merge π[k])).models := by
    intro k hk
    have hge : (axList.map MFormula.models).length ≤ axList.length + k := by simp
    rw [List.getElem_append_right hge]
    simp [π_m]
  refine ⟨π_sem.length, fun j => π_sem[j.1], ?_, ?_, ?_⟩
  · intro ⟨idx, hidx⟩
    by_cases hlt : idx < axList.length
    · left
      have hlt' : idx < (axList.map MFormula.models).length := by simpa using hlt
      dsimp only
      rw [List.getElem_append_left hlt', List.getElem_map]
      exact Or.inr ⟨axList[idx], Finset.mem_toList.1 (List.getElem_mem hlt), rfl⟩
    · have hge : axList.length ≤ idx := Nat.le_of_not_lt hlt
      let k := idx - axList.length
      have hk : k < π.length := by simp [π_sem, π_m] at hidx; omega
      have hidx_eq : idx = axList.length + k := by omega
      have hget : π_sem[idx] = (restrict σ (MFormula.merge π[k])).models := by
        simpa [← hidx_eq] using hline_eq k hk
      dsimp only
      rw [hget]
      rcases hπ ⟨k, hk⟩ with hmemℱ | ⟨r, hr, α, hconcl, hprem⟩
      · left
        exact Or.inl ⟨π[k], hmemℱ, rfl⟩
      · have tautStep : ∀ C : MFormula V, (∀ β, C.eval β = true) →
            ∃ S : Finset (Fin π_sem.length), #S ≤ 2 ∧
              (∀ i ∈ S, i < ⟨idx, hidx⟩) ∧ (⋂ j ∈ S, π_sem[j.1]) ⊆ C.models := fun C hC =>
          ⟨∅, by simp, by simp, fun β _ => hC β⟩
        have lineStep1 : ∀ (j : Fin π.length), j < ⟨k, hk⟩ →
            (restrict σ (MFormula.merge π[j.1])).models ⊆
              (restrict σ (MFormula.merge π[k])).models →
            ∃ S : Finset (Fin π_sem.length), #S ≤ 2 ∧ (∀ i ∈ S, i < ⟨idx, hidx⟩) ∧
              (⋂ m ∈ S, π_sem[m.1]) ⊆ (restrict σ (MFormula.merge π[k])).models := by
          intro j hjk hsub
          have hjidx : axList.length + j.1 < idx := by have : j.1 < k := hjk; omega
          have hjlen : axList.length + j.1 < π_sem.length := lt_trans hjidx hidx
          refine ⟨{⟨axList.length + j.1, hjlen⟩}, by simp, ?_, ?_⟩
          · intro i hi; rw [Finset.mem_singleton.1 hi]; exact hjidx
          · intro β hβ
            have hmem := Set.mem_iInter₂.1 hβ ⟨axList.length + j.1, hjlen⟩
              (Finset.mem_singleton_self _)
            rw [hline_eq j.1 j.2] at hmem
            exact hsub hmem
        right
        rw [mem_shoenfieldRules_iff] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- Rule 1: Excluded middle `⊢ ¬p ∨ p`
          rw [hconcl]
          let A := MFormula.merge (α 0)
          have hA : A.IsNormal := MFormula.isNormal_merge _
          change ∃ S : Finset (Fin π_sem.length), #S ≤ 2 ∧ (∀ i ∈ S, i < ⟨idx, hidx⟩) ∧
            (⋂ j ∈ S, π_sem[j.1]) ⊆ (restrict σ (MFormula.mkOr2 (MFormula.mkNeg A) A)).models
          apply tautStep
          intro β
          by_cases hc : (restrict σ (MFormula.mkOr2 (MFormula.mkNeg A) A)).isConst = true
          · cases hres : restrict σ (MFormula.mkOr2 (MFormula.mkNeg A) A) with
            | const b =>
              cases b
              · exfalso
                have ⟨h1, h2⟩ := restrict_eq_false_of_restrict_mkOr2_false σ
                  (MFormula.isNormal_mkNeg hA) hA hres
                rw [restrict_mkNeg, h2] at h1
                simp at h1
              · simp
            | var _ | neg _ | disj _ => simp [hres] at hc
          · rw [Bool.not_eq_true] at hc
            rw [restrict_mkOr2_of_not_isConst σ (MFormula.isNormal_mkNeg hA) hA hc,
              MFormula.eval_mkOr2, restrict_mkNeg, MFormula.eval_mkNeg]
            cases (restrict σ A).eval β <;> rfl
        · -- Rule 2: Weakening `p ⊢ q ∨ p`
          obtain ⟨j, hjk, hjEq⟩ := hprem (BFormula.var 0) List.mem_cons_self
          apply lineStep1 j hjk
          rw [hconcl, hjEq]
          let A := MFormula.merge (α 0)
          let B := MFormula.merge (α 1)
          have hA := MFormula.isNormal_merge (α 0)
          have hB := MFormula.isNormal_merge (α 1)
          change (restrict σ A).models ⊆ (restrict σ (MFormula.mkOr2 B A)).models
          by_cases hc : (restrict σ (MFormula.mkOr2 B A)).isConst = true
          · cases hres : restrict σ (MFormula.mkOr2 B A) with
            | const b =>
              cases b
              · have ⟨_, hA0⟩ := restrict_eq_false_of_restrict_mkOr2_false σ hB hA hres
                intro β hβ; rw [hA0] at hβ; simp at hβ
              · intro _ _; simp
            | var _ | neg _ | disj _ => simp [hres] at hc
          · rw [Bool.not_eq_true] at hc
            rw [restrict_mkOr2_of_not_isConst σ hB hA hc]
            intro β hβ
            simp only [MFormula.mem_models, MFormula.eval_mkOr2, Bool.or_eq_true] at hβ ⊢
            exact Or.inr hβ
        · -- Rule 3: Cut `p ∨ q, ¬p ∨ r ⊢ q ∨ r`
          obtain ⟨j₁, hj₁k, hj₁Eq⟩ :=
            hprem ((BFormula.var 0).or (BFormula.var 1)) List.mem_cons_self
          obtain ⟨j₂, hj₂k, hj₂Eq⟩ := hprem ((BFormula.var 0).neg.or (BFormula.var 2))
            (List.mem_cons_of_mem _ List.mem_cons_self)
          let A := MFormula.merge (α 0)
          let B := MFormula.merge (α 1)
          let C := MFormula.merge (α 2)
          have hA := MFormula.isNormal_merge (α 0)
          have hB := MFormula.isNormal_merge (α 1)
          have hC := MFormula.isNormal_merge (α 2)
          have hconcl_m : MFormula.merge π[k] = MFormula.mkOr2 B C := by rw [hconcl]; rfl
          have hj₁_m : MFormula.merge π[j₁.1] = MFormula.mkOr2 A B := by rw [hj₁Eq]; rfl
          have hj₂_m : MFormula.merge π[j₂.1] = MFormula.mkOr2 (MFormula.mkNeg A) C := by
            rw [hj₂Eq]; rfl
          by_cases hT1 : restrict σ (MFormula.merge π[k]) = .const true
          · apply tautStep; intro _; rw [hT1]; simp
          by_cases h10 : restrict σ (MFormula.merge π[j₁.1]) = .const false
          · apply lineStep1 j₁ hj₁k
            rw [h10]; intro β hβ; simp at hβ
          by_cases h20 : restrict σ (MFormula.merge π[j₂.1]) = .const false
          · apply lineStep1 j₂ hj₂k
            rw [h20]; intro β hβ; simp at hβ
          by_cases hT0 : restrict σ (MFormula.merge π[k]) = .const false
          · have hBC0 := restrict_eq_false_of_restrict_mkOr2_false σ hB hC (hconcl_m ▸ hT0)
            have h1_eq : restrict σ (MFormula.merge π[j₁.1]) = restrict σ A := by
              rw [hj₁_m, restrict_mkOr2 σ hA hB, hBC0.1,
                MFormula.mkOr2_const_false_right (isNormal_restrict σ A), restrict_idempotent]
            have h2_eq : restrict σ (MFormula.merge π[j₂.1]) = MFormula.mkNeg (restrict σ A) := by
              rw [hj₂_m, restrict_mkOr2 σ (MFormula.isNormal_mkNeg hA) hC, hBC0.2, restrict_mkNeg,
                MFormula.mkOr2_const_false_right (MFormula.isNormal_mkNeg (isNormal_restrict σ A)),
                ← restrict_mkNeg, restrict_idempotent, restrict_mkNeg]
            have hj₁idx : axList.length + j₁.1 < idx := by have : j₁.1 < k := hj₁k; omega
            have hj₂idx : axList.length + j₂.1 < idx := by have : j₂.1 < k := hj₂k; omega
            have hj₁len : axList.length + j₁.1 < π_sem.length := lt_trans hj₁idx hidx
            have hj₂len : axList.length + j₂.1 < π_sem.length := lt_trans hj₂idx hidx
            refine ⟨{⟨axList.length + j₁.1, hj₁len⟩, ⟨axList.length + j₂.1, hj₂len⟩},
              Finset.card_le_two, ?_, ?_⟩
            · intro i hi
              rcases Finset.mem_insert.1 hi with rfl | hi
              · exact hj₁idx
              · rw [Finset.mem_singleton.1 hi]; exact hj₂idx
            · intro β hβ
              have h1 := Set.mem_iInter₂.1 hβ ⟨axList.length +
                j₁.1, hj₁len⟩ (Finset.mem_insert_self _ _)
              have h2 := Set.mem_iInter₂.1 hβ ⟨axList.length + j₂.1, hj₂len⟩
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              rw [hline_eq j₁.1 j₁.2, h1_eq] at h1
              rw [hline_eq j₂.1 j₂.2, h2_eq] at h2
              simp only [MFormula.mem_models, MFormula.eval_mkNeg] at h1 h2
              rw [h1] at h2; simp at h2
          have hTnc : (restrict σ (MFormula.mkOr2 B C)).isConst = false := by
            rw [← hconcl_m]
            cases hres : restrict σ (MFormula.merge π[k]) with
            | const b =>
              cases b
              · exact absurd hres hT0
              · exact absurd hres hT1
            | var _ | neg _ | disj _ => rfl
          have hTeq : restrict σ (MFormula.merge π[k]) =
              MFormula.mkOr2 (restrict σ B) (restrict σ C) := by
            rw [hconcl_m, restrict_mkOr2_of_not_isConst σ hB hC hTnc]
          by_cases hA0 : restrict σ A = .const false
          · apply lineStep1 j₁ hj₁k
            have h1_eq : restrict σ (MFormula.merge π[j₁.1]) = restrict σ B := by
              rw [hj₁_m, restrict_mkOr2 σ hA hB, hA0,
                MFormula.mkOr2_const_false_left (isNormal_restrict σ B), restrict_idempotent]
            rw [h1_eq, hTeq]
            intro β hβ
            simp only [MFormula.mem_models, MFormula.eval_mkOr2, Bool.or_eq_true] at hβ ⊢
            exact Or.inl hβ
          by_cases hA1 : restrict σ A = .const true
          · apply lineStep1 j₂ hj₂k
            have h2_eq : restrict σ (MFormula.merge π[j₂.1]) = restrict σ C := by
              rw [hj₂_m, restrict_mkOr2 σ (MFormula.isNormal_mkNeg hA) hC, restrict_mkNeg, hA1,
                MFormula.mkNeg_const, Bool.not_true,
                MFormula.mkOr2_const_false_left (isNormal_restrict σ C),
                restrict_idempotent]
            rw [h2_eq, hTeq]
            intro β hβ
            simp only [MFormula.mem_models, MFormula.eval_mkOr2, Bool.or_eq_true] at hβ ⊢
            exact Or.inr hβ
          have hBne1 : restrict σ B ≠ .const true := fun h => by
            rw [h, MFormula.mkOr2_const_true_left] at hTeq; exact hT1 hTeq
          have hCne1 : restrict σ C ≠ .const true := fun h => by
            rw [h, MFormula.mkOr2_const_true_right] at hTeq; exact hT1 hTeq
          have hnegAne1 : MFormula.mkNeg (restrict σ A) ≠ .const true := by
            cases hAr : restrict σ A with
            | const b =>
              cases b
              · exact absurd hAr hA0
              · exact absurd hAr hA1
            | var _ | neg _ | disj _ => simp
          have hP1 : ∃ p₁ : Fin π_sem.length, p₁ < ⟨idx, hidx⟩ ∧
              π_sem[p₁.1] ⊆ (MFormula.mkOr2 (restrict σ A) (restrict σ B)).models := by
            by_cases h11 : restrict σ (MFormula.merge π[j₁.1]) = .const true
            · obtain ⟨D₁, hD₁, hD₁sub⟩ := exists_axiom_models_subset_of_restrict_mkOr2_true σ hA hB
                (hj₁_m ▸ h11)
                (mkOr2_ne_const_true (isNormal_restrict σ A) (isNormal_restrict σ B) hA1 hBne1)
              obtain ⟨j, hjlt, hjEq⟩ := hax_mem D₁ hD₁
              exact ⟨j, show j.1 < idx from lt_of_lt_of_le hjlt hge, hjEq ▸ hD₁sub⟩
            · have h1nc : (restrict σ (MFormula.mkOr2 A B)).isConst = false := by
                rw [← hj₁_m]
                cases hres : restrict σ (MFormula.merge π[j₁.1]) with
                | const b =>
                  cases b
                  · exact absurd hres h10
                  · exact absurd hres h11
                | var _ | neg _ | disj _ => rfl
              have hj₁idx : axList.length + j₁.1 < idx := by have : j₁.1 < k := hj₁k; omega
              refine ⟨⟨axList.length + j₁.1, lt_trans hj₁idx hidx⟩, hj₁idx, ?_⟩
              rw [hline_eq j₁.1 j₁.2, hj₁_m, restrict_mkOr2_of_not_isConst σ hA hB h1nc]
          have hP2 : ∃ p₂ : Fin π_sem.length, p₂ < ⟨idx, hidx⟩ ∧
              π_sem[p₂.1] ⊆
                (MFormula.mkOr2 (MFormula.mkNeg (restrict σ A)) (restrict σ C)).models := by
            by_cases h21 : restrict σ (MFormula.merge π[j₂.1]) = .const true
            · obtain ⟨D₂, hD₂, hD₂sub⟩ := exists_axiom_models_subset_of_restrict_mkOr2_true σ
                (MFormula.isNormal_mkNeg hA) hC (hj₂_m ▸ h21)
                (by
                  rw [restrict_mkNeg]
                  exact mkOr2_ne_const_true (MFormula.isNormal_mkNeg (isNormal_restrict σ A))
                    (isNormal_restrict σ C) hnegAne1 hCne1)
              obtain ⟨j, hjlt, hjEq⟩ := hax_mem D₂ hD₂
              refine ⟨j, show j.1 < idx from lt_of_lt_of_le hjlt hge, ?_⟩
              rw [hjEq]; rwa [restrict_mkNeg] at hD₂sub
            · have h2nc : (restrict σ (MFormula.mkOr2 (MFormula.mkNeg A) C)).isConst = false := by
                rw [← hj₂_m]
                cases hres : restrict σ (MFormula.merge π[j₂.1]) with
                | const b =>
                  cases b
                  · exact absurd hres h20
                  · exact absurd hres h21
                | var _ | neg _ | disj _ => rfl
              have hj₂idx : axList.length + j₂.1 < idx := by have : j₂.1 < k := hj₂k; omega
              refine ⟨⟨axList.length + j₂.1, lt_trans hj₂idx hidx⟩, hj₂idx, ?_⟩
              rw [hline_eq j₂.1 j₂.2, hj₂_m,
                restrict_mkOr2_of_not_isConst σ (MFormula.isNormal_mkNeg hA) hC h2nc,
                restrict_mkNeg]
          obtain ⟨p₁, hp₁lt, hp₁⟩ := hP1
          obtain ⟨p₂, hp₂lt, hp₂⟩ := hP2
          refine ⟨{p₁, p₂}, Finset.card_le_two, ?_, ?_⟩
          · intro i hi
            rcases Finset.mem_insert.1 hi with rfl | hi
            · exact hp₁lt
            · rw [Finset.mem_singleton.1 hi]; exact hp₂lt
          · intro β hβ
            have h1 := hp₁ (Set.mem_iInter₂.1 hβ p₁ (Finset.mem_insert_self _ _))
            have h2 := hp₂ (Set.mem_iInter₂.1 hβ p₂
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            rw [hTeq]
            simp only [MFormula.mem_models, MFormula.eval_mkOr2, MFormula.eval_mkNeg,
              Bool.or_eq_true] at h1 h2 ⊢
            cases hAev : (restrict σ A).eval β with
            | false =>
              simp only [hAev, Bool.false_eq_true, false_or] at h1
              exact Or.inl h1
            | true =>
              simp only [hAev, Bool.not_true, Bool.false_eq_true, false_or] at h2
              exact Or.inr h2
        · -- Rule 4: Contraction `p ∨ p ⊢ p`
          obtain ⟨j, hjk, hjEq⟩ := hprem ((BFormula.var 0).or (BFormula.var 0)) List.mem_cons_self
          apply lineStep1 j hjk
          rw [hconcl, hjEq]
          change
            (restrict σ (MFormula.mkOr2 (MFormula.merge (α 0)) (MFormula.merge (α 0)))).models ⊆
            (restrict σ (MFormula.merge (α 0))).models
          rw [MFormula.mkOr2_idem (MFormula.isNormal_merge _)]
        · -- Rule 5: Associativity `(p ∨ q) ∨ r ⊢ p ∨ (q ∨ r)`
          obtain ⟨j, hjk, hjEq⟩ := hprem
            (((BFormula.var 0).or (BFormula.var 1)).or (BFormula.var 2)) List.mem_cons_self
          apply lineStep1 j hjk
          rw [hconcl, hjEq]
          change (restrict σ (MFormula.mkOr2 (MFormula.mkOr2 (MFormula.merge (α 0))
              (MFormula.merge (α 1))) (MFormula.merge (α 2)))).models ⊆
            (restrict σ (MFormula.mkOr2 (MFormula.merge (α 0))
              (MFormula.mkOr2 (MFormula.merge (α 1)) (MFormula.merge (α 2))))).models
          rw [MFormula.mkOr2_assoc (MFormula.isNormal_merge _) (MFormula.isNormal_merge _)
            (MFormula.isNormal_merge _)]
        · -- Rule 6: `⊢ 1`
          rw [hconcl]
          apply tautStep; intro _
          simp [restrict_const]
        · -- Rule 7: `⊢ ¬0`
          rw [hconcl]
          apply tautStep; intro _
          simp [restrict_const]
  · intro f hf
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hf
    exact ⟨⟨axList.length + k, by simp [π_sem, π_m]; omega⟩, hline_eq k hk⟩
  · intro j
    dsimp only
    have hS : π_sem[j.1] ∈ π_sem := List.getElem_mem j.2
    rcases List.mem_append.1 hS with hSax | hSm
    · obtain ⟨D, hD, heq⟩ := List.mem_map.1 hSax
      rw [← heq]
      exact (semWidth_le_of_dependsOnSet (MFormula.dependsOnSet_models D)).trans
        ((card_vars_le_axiomSetWidth σ (Finset.mem_toList.1 hD)).trans (le_max_right _ _))
    · obtain ⟨C, hC, heq⟩ := List.mem_map.1 hSm
      rw [← heq]
      exact (semWidth_le_of_dependsOnSet (MFormula.dependsOnSet_models C)).trans
        ((card_vars_le_mProofWidth hC).trans (le_max_left _ _))

/-- Corollary for a variable-restricted Shoenfield refutation `π|_ρ|_σ`: produces a binary
semantic refutation from `{ (merge A)|_ρ|_σ | A ∈ ℱ } ∪ 𝒜_σ` of width
`≤ max (w(π|_ρ|_σ)) (w(𝒜_σ))`. -/
theorem semantic_refutation_of_shoenfield_var_formula_restrict
    {ℱ : Set (BFormula V)} {π : List (BFormula V)}
    (hπ : IsFregeRefutation shoenfieldRules ℱ π)
    (ρ : Finset (V × Bool)) (hfun : ∀ v a b, (v, a) ∈ ρ → (v, b) ∈ ρ → a = b)
    (σ : FormulaAssignment V) :
    let ℱρσ : Set (Set (V → Bool)) :=
      (fun A => (restrict σ (restrict (ofVarPairs ρ hfun) (MFormula.merge A))).models) '' ℱ ∪
        (fun D => D.models) '' (↑σ.axiomSet : Set (MFormula V))
    let π_m : List (MFormula V) :=
      π.map (fun T => restrict σ (restrict (ofVarPairs ρ hfun) (MFormula.merge T)))
    ∃ (n : ℕ) (T : Fin n → Set (V → Bool)),
      IsAritySemanticRefutation 2 ℱρσ T ∧
      (∀ j : Fin n, semWidth (T j) ≤ max (mProofWidth π_m) (axiomSetWidth σ)) := by
  intro ℱρσ π_m
  let πρ := π.map (BFormula.subst (varSubstOfPairs ρ))
  have hπρ : IsFregeProof shoenfieldRules
      ((fun A : BFormula V => A.subst (varSubstOfPairs ρ)) '' ℱ) πρ := hπ.1.subst _
  obtain ⟨n, T, hder, hmem, hw⟩ := semantic_derivation_of_shoenfield_restrict hπρ σ
  have hℱeq : ((fun A => (restrict σ (MFormula.merge A)).models) ''
        ((fun A : BFormula V => A.subst (varSubstOfPairs ρ)) '' ℱ) ∪
        (fun D => D.models) '' (↑σ.axiomSet : Set (MFormula V))) = ℱρσ := by
    ext S; simp only [ℱρσ, Set.mem_union, Set.mem_image]
    constructor
    · rintro (⟨_, ⟨A, hA, rfl⟩, rfl⟩ | h)
      · left; exact ⟨A, hA, by rw [merge_subst_varSubstOfPairs ρ hfun A]⟩
      · exact Or.inr h
    · rintro (⟨A, hA, rfl⟩ | h)
      · left
        exact ⟨A.subst (varSubstOfPairs ρ), ⟨A, hA, rfl⟩,
          by rw [merge_subst_varSubstOfPairs ρ hfun A]⟩
      · exact Or.inr h
  have hπmeq : πρ.map (fun T => restrict σ (MFormula.merge T)) = π_m := by
    simp only [πρ, π_m, List.map_map]
    congr 1; funext T
    exact congrArg (restrict σ) (merge_subst_varSubstOfPairs ρ hfun T)
  refine ⟨n, T, ⟨hℱeq ▸ hder, ?_⟩, hπmeq ▸ hw⟩
  have hbot_in : BFormula.const false ∈ πρ :=
    List.mem_map.2 ⟨BFormula.const false, hπ.2, rfl⟩
  obtain ⟨j, hjEq⟩ := hmem (BFormula.const false) hbot_in
  have hempty : (restrict σ (MFormula.merge (BFormula.const false : BFormula V))).models = ∅ := by
    ext α; simp [restrict_const]
  exact ⟨j, hjEq.trans hempty⟩

end Papers.arxiv_2403_02275
