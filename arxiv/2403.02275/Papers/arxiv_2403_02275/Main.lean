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

public import Papers.arxiv_2403_02275.RegularizationAsymptotic
public import Papers.arxiv_2403_02275.SemanticRestriction
public import Papers.arxiv_2403_02275.Random3CNF
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Main Theorem: Bounded-Depth Frege Lower Bounds for Random 3-CNFs

Formalizes **Theorem 1 (`thm:main theorem`)** of S. Gryaznov and N. Talebanfard, *Bounded-Depth
Frege Lower Bounds for Random 3-CNFs via Deterministic Restrictions* (`arXiv:2403.02275`,
`new1.tex:88-90, 377-388`):

* `semantic_refutation_compose`: splices binary semantic derivations of auxiliary axioms into a
  binary semantic refutation while preserving the width bound.
* `threeClause_restrict_isForced`: shows each 3-clause of a 3-CNF `F` becomes forced to `true`
  w.r.t. `(ThreeCNF.toLinearSystem F).restrictOnV ρ` under `(ρ, σ)`.
* `shoenfield_subformula_lower_bound_of_boundaryExpander` and
  `frege_steps_lower_bound_of_boundaryExpander`: deterministic superlinear lower bounds on
  unsatisfiable boundary-expanding 3-CNFs for Shoenfield's system and for arbitrary Frege systems
  `P` (via Propositions 3 & 4, Regularization Lemma, Lemma 11, Proposition 17, Lemma 2, Lemma 16).
* **Theorem 1 (`main_theorem`, `main_theorem_shoenfield`)**: for any Frege system `P`, any
  `C ≥ 8 * Real.log 2`, and any `k : ℕ`, with high probability a uniformly random 3-CNF with
  `⌈C * n⌉` clauses is unsatisfiable and every depth-`k` `P`-Frege refutation requires
  `Ω(n^{1 + ε_k})` steps, where `ε_k = 2^{-\Theta(k)}` (`1 / 2^{k+1}` for Shoenfield's system when
  `1 ≤ k`).
* Non-degenerate joint non-vacuity witnesses for the main hypotheses (`witness_boundaryExpander`,
  `witness_live_and_forced`, `witness_formulaAssignment_regular`).
-/

public section

namespace Papers.arxiv_2403_02275

open Cslib Cslib.Logic.PL Filter Finset FormulaAssignment

/-! ### Composing binary semantic derivations -/

section SemanticComposition

variable {V : Type*}

/-- List-level view of an arity-2 semantic derivation from `ℱ` of width at most `W`. -/
private def IsListSemDeriv (ℱ : Set (Set (V → Bool))) (W : ℕ) (L : List (Set (V → Bool))) : Prop :=
  IsAritySemanticDerivation 2 ℱ (fun i : Fin L.length => L[i.1]) ∧
    ∀ i : Fin L.length, semWidth L[i.1] ≤ W

private theorem isListSemDeriv_nil (ℱ : Set (Set (V → Bool))) (W : ℕ) :
    IsListSemDeriv ℱ W [] :=
  ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

private theorem isListSemDeriv_append {ℱ : Set (Set (V → Bool))} {W : ℕ}
    {L₁ L₂ : List (Set (V → Bool))}
    (h₁ : IsListSemDeriv ℱ W L₁) (h₂ : IsListSemDeriv ℱ W L₂) :
    IsListSemDeriv ℱ W (L₁ ++ L₂) := by
  refine ⟨fun ⟨idx, hidx⟩ => ?_, fun ⟨idx, hidx⟩ => ?_⟩
  · dsimp only
    by_cases hlt : idx < L₁.length
    · rw [List.getElem_append_left hlt]
      rcases h₁.1 ⟨idx, hlt⟩ with hax | ⟨S, hSc, hSlt, hSsub⟩
      · exact Or.inl hax
      · right
        let emb : Fin L₁.length ↪ Fin (L₁ ++ L₂).length :=
          ⟨fun j => ⟨j.1, lt_of_lt_of_le j.2 (by simp)⟩,
            fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        refine ⟨S.map emb, by simpa using hSc, ?_, ?_⟩
        · intro i hi
          obtain ⟨j, hjS, rfl⟩ := Finset.mem_map.1 hi
          exact hSlt j hjS
        · intro x hx
          apply hSsub
          refine Set.mem_iInter₂.2 fun j hjS => ?_
          have hmem := Set.mem_iInter₂.1 hx (emb j) (Finset.mem_map.2 ⟨j, hjS, rfl⟩)
          change x ∈ (L₁ ++ L₂)[j.1] at hmem
          rwa [List.getElem_append_left j.2] at hmem
    · have hge : L₁.length ≤ idx := Nat.le_of_not_lt hlt
      have hidx₂ : idx - L₁.length < L₂.length := by simp at hidx; omega
      rw [List.getElem_append_right hge]
      rcases h₂.1 ⟨idx - L₁.length, hidx₂⟩ with hax | ⟨S, hSc, hSlt, hSsub⟩
      · exact Or.inl hax
      · right
        let emb : Fin L₂.length ↪ Fin (L₁ ++ L₂).length :=
          ⟨fun j => ⟨L₁.length + j.1, by simp⟩,
            fun _ _ h => Fin.ext (by
              have := congrArg Fin.val h; dsimp at this; omega)⟩
        refine ⟨S.map emb, by simpa using hSc, ?_, ?_⟩
        · intro i hi
          obtain ⟨j, hjS, rfl⟩ := Finset.mem_map.1 hi
          have hjlt : j.1 < idx - L₁.length := hSlt j hjS
          change L₁.length + j.1 < idx
          omega
        · intro x hx
          apply hSsub
          refine Set.mem_iInter₂.2 fun j hjS => ?_
          have hmem := Set.mem_iInter₂.1 hx (emb j) (Finset.mem_map.2 ⟨j, hjS, rfl⟩)
          change x ∈ (L₁ ++ L₂)[L₁.length + j.1] at hmem
          simpa [List.getElem_append_right (Nat.le_add_right L₁.length j.1)] using hmem
  · dsimp only
    by_cases hlt : idx < L₁.length
    · rw [List.getElem_append_left hlt]; exact h₁.2 ⟨idx, hlt⟩
    · have hge : L₁.length ≤ idx := Nat.le_of_not_lt hlt
      have hidx₂ : idx - L₁.length < L₂.length := by simp at hidx; omega
      rw [List.getElem_append_right hge]; exact h₂.2 ⟨idx - L₁.length, hidx₂⟩

/-- **Composition of binary semantic refutations**: if `(n, T)` is a binary semantic refutation
from `ℱ₁` of width `≤ W`, and every `S ∈ ℱ₁` admits a binary semantic derivation from `ℱ₀` of
width `≤ W`, then there exists a binary semantic refutation `(N, T')` from `ℱ₀` of width `≤ W`. -/
theorem semantic_refutation_compose {ℱ₀ ℱ₁ : Set (Set (V → Bool))} {W n : ℕ}
    {T : Fin n → Set (V → Bool)}
    (href : IsAritySemanticRefutation 2 ℱ₁ T)
    (hTw : ∀ i : Fin n, semWidth (T i) ≤ W)
    (hder : ∀ S ∈ ℱ₁, ∃ (m : ℕ) (D : Fin m → Set (V → Bool)),
      IsAritySemanticDerivation 2 ℱ₀ D ∧ (∃ j : Fin m, D j = S) ∧
        ∀ j : Fin m, semWidth (D j) ≤ W) :
    ∃ (N : ℕ) (T' : Fin N → Set (V → Bool)),
      IsAritySemanticRefutation 2 ℱ₀ T' ∧ ∀ j : Fin N, semWidth (T' j) ≤ W := by
  classical
  -- Build a single prefix list `pref` deriving every `T i ∈ ℱ₁` from `ℱ₀`.
  have hpref_ex : ∀ l : List (Fin n),
      ∃ pref : List (Set (V → Bool)),
        IsListSemDeriv ℱ₀ W pref ∧ ∀ i ∈ l, T i ∈ ℱ₁ → T i ∈ pref := by
    intro l
    induction l with
    | nil => exact ⟨[], isListSemDeriv_nil ℱ₀ W, fun _ h => by simp at h⟩
    | cons a rest ih =>
      obtain ⟨pref, hpref, hmem⟩ := ih
      by_cases ha : T a ∈ ℱ₁
      · obtain ⟨m, D, hD, ⟨j₀, hj₀⟩, hDw⟩ := hder (T a) ha
        let LD : List (Set (V → Bool)) := List.ofFn D
        have hLD : IsListSemDeriv ℱ₀ W LD := by
          refine ⟨fun ⟨idx, hidx⟩ => ?_, fun ⟨idx, hidx⟩ => ?_⟩
          · have hidx' : idx < m := by simpa [LD] using hidx
            dsimp only
            rw [show LD[idx] = D ⟨idx, hidx'⟩ by simp [LD]]
            rcases hD ⟨idx, hidx'⟩ with hax | ⟨S, hSc, hSlt, hSsub⟩
            · exact Or.inl hax
            · right
              let emb : Fin m ↪ Fin LD.length :=
                ⟨fun j => ⟨j.1, by simp [LD]⟩,
                  fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
              refine ⟨S.map emb, by simpa using hSc, ?_, ?_⟩
              · intro i hi
                obtain ⟨j, hjS, rfl⟩ := Finset.mem_map.1 hi
                exact hSlt j hjS
              · intro x hx
                apply hSsub
                refine Set.mem_iInter₂.2 fun j hjS => ?_
                have hmem' := Set.mem_iInter₂.1 hx (emb j) (Finset.mem_map.2 ⟨j, hjS, rfl⟩)
                change x ∈ LD[j.1]'(emb j).2 at hmem'
                simpa [LD] using hmem'
          · have hidx' : idx < m := by simpa [LD] using hidx
            simpa [LD] using hDw ⟨idx, hidx'⟩
        refine ⟨pref ++ LD, isListSemDeriv_append hpref hLD, fun i hi hTi => ?_⟩
        rcases List.mem_cons.1 hi with rfl | hirest
        · exact List.mem_append_right _ (by rw [← hj₀]; exact List.mem_ofFn.2 ⟨j₀, rfl⟩)
        · exact List.mem_append_left _ (hmem i hirest hTi)
      · refine ⟨pref, hpref, fun i hi hTi => ?_⟩
        rcases List.mem_cons.1 hi with rfl | hirest
        · exact absurd hTi ha
        · exact hmem i hirest hTi
  obtain ⟨pref, hpref, hpref_mem⟩ := hpref_ex (List.finRange n)
  let full : List (Set (V → Bool)) := pref ++ List.ofFn T
  have hfull_der : IsAritySemanticDerivation 2 ℱ₀ (fun i : Fin full.length => full[i.1]) := by
    intro ⟨idx, hidx⟩
    dsimp only
    by_cases hlt : idx < pref.length
    · rw [List.getElem_append_left hlt]
      rcases hpref.1 ⟨idx, hlt⟩ with hax | ⟨S, hSc, hSlt, hSsub⟩
      · exact Or.inl hax
      · right
        let emb : Fin pref.length ↪ Fin full.length :=
          ⟨fun j => ⟨j.1, lt_of_lt_of_le j.2 (by simp [full])⟩,
            fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        refine ⟨S.map emb, by simpa using hSc, ?_, ?_⟩
        · intro i hi
          obtain ⟨j, hjS, rfl⟩ := Finset.mem_map.1 hi
          exact hSlt j hjS
        · intro x hx
          apply hSsub
          refine Set.mem_iInter₂.2 fun j hjS => ?_
          have hmem' := Set.mem_iInter₂.1 hx (emb j) (Finset.mem_map.2 ⟨j, hjS, rfl⟩)
          change x ∈ full[j.1]'(emb j).2 at hmem'
          simpa [full, List.getElem_append_left j.2] using hmem'
    · have hge : pref.length ≤ idx := Nat.le_of_not_lt hlt
      have hi : idx - pref.length < n := by simp [full] at hidx; omega
      have heq_line : full[idx] = T ⟨idx - pref.length, hi⟩ := by
        simp [full, List.getElem_append_right hge]
      rw [heq_line]
      rcases href.1 ⟨idx - pref.length, hi⟩ with hax | ⟨S, hSc, hSlt, hSsub⟩
      · right
        have hmem_pref : T ⟨idx - pref.length, hi⟩ ∈ pref :=
          hpref_mem ⟨idx - pref.length, hi⟩ (List.mem_finRange _) hax
        obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem hmem_pref
        have hjlt : j < idx := lt_of_lt_of_le hj hge
        refine ⟨{⟨j, lt_trans hjlt hidx⟩}, by simp, ?_, ?_⟩
        · intro a ha; rw [Finset.mem_singleton.1 ha]; exact hjlt
        · intro x hx
          have h1 := Set.mem_iInter₂.1 hx ⟨j, lt_trans hjlt hidx⟩ (Finset.mem_singleton_self _)
          simpa [full, List.getElem_append_left hj, hjEq] using h1
      · right
        let emb : Fin n ↪ Fin full.length :=
          ⟨fun j => ⟨pref.length + j.1, by simp [full]⟩,
            fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
        refine ⟨S.map emb, by simpa using hSc, ?_, ?_⟩
        · intro i hi'
          obtain ⟨j, hjS, rfl⟩ := Finset.mem_map.1 hi'
          have hjlt : j.1 < idx - pref.length := hSlt j hjS
          change pref.length + j.1 < idx
          omega
        · intro x hx
          apply hSsub
          refine Set.mem_iInter₂.2 fun j hjS => ?_
          have hmem' := Set.mem_iInter₂.1 hx (emb j) (Finset.mem_map.2 ⟨j, hjS, rfl⟩)
          change x ∈ full[pref.length + j.1]'(emb j).2 at hmem'
          simpa [full, List.getElem_append_right (Nat.le_add_right pref.length j.1)] using hmem'
  obtain ⟨j₀, hj₀⟩ := href.2
  refine ⟨full.length, fun i => full[i.1], ⟨hfull_der, ?_⟩, ?_⟩
  · refine ⟨⟨pref.length + j₀.1, by simp [full]⟩, ?_⟩
    simpa [full, List.getElem_append_right (Nat.le_add_right pref.length j₀.1)] using hj₀
  · intro ⟨idx, hidx⟩
    dsimp only
    by_cases hlt : idx < pref.length
    · rw [List.getElem_append_left hlt]; exact hpref.2 ⟨idx, hlt⟩
    · have hge : pref.length ≤ idx := Nat.le_of_not_lt hlt
      have hi : idx - pref.length < n := by simp [full] at hidx; omega
      simpa [full, List.getElem_append_right hge] using hTw ⟨idx - pref.length, hi⟩

end SemanticComposition

/-! ### Deterministic lower bounds on boundary-expanding 3-CNFs -/

section DeterministicLowerBounds

/-- Every 3-clause of `F`, merged and restricted by `(ρ, σ)`, is forced to `true` w.r.t.
`(ThreeCNF.toLinearSystem F).restrictOnV ρ` and depends on at most `3` variables outside `ρ.dom`. -/
theorem threeClause_restrict_isForced {n m : ℕ} (F : Fin m → ThreeClause n)
    {r c : ℝ} (hc : 0 < c) (hr2 : 2 ≤ r) (h3w : (3 : ℝ) ≤ (c / 2) * r / 2)
    {ρ : VarAssign (Fin n)} (hDNF : (ThreeCNF.toLinearSystem F).DoesNotFalsify ρ)
    (hSw : ((ThreeCNF.toLinearSystem F).restrictOnV ρ).IsWeaklyExpanding r 3 (c / 2))
    {σ : FormulaAssignment (Fin n)}
    (hσ : ∀ p ∈ σ.pairs, ((ThreeCNF.toLinearSystem F).restrictOnV ρ).IsForced r p.1 p.2)
    (i : Fin m) :
    let M := MFormula.merge (BFormula.clauseToBFormula (F i).toClause)
    let R := restrict σ (ρ.restrictFormula M)
    Disjoint R.vars ρ.dom ∧ #R.vars ≤ 3 ∧
      ((ThreeCNF.toLinearSystem F).restrictOnV ρ).IsForced r R true := by
  classical
  set S := ThreeCNF.toLinearSystem F
  set M := MFormula.merge (BFormula.clauseToBFormula (F i).toClause)
  set Mρ := ρ.restrictFormula M
  set R := restrict σ Mρ
  have hM_vars_sub : M.vars ⊆ (F i).vars := by
    refine (MFormula.vars_merge_subset _).trans ?_
    rw [BFormula.vars_clauseToBFormula, ThreeClause.vars_toClause]
  have hM_card : #M.vars ≤ 3 :=
    (Finset.card_le_card hM_vars_sub).trans_eq (F i).card_vars
  have hMρ_card : #Mρ.vars ≤ 3 :=
    (Finset.card_le_card (vars_restrict_subset _ M)).trans hM_card
  have hR_card : #R.vars ≤ 3 :=
    (Finset.card_le_card (vars_restrict_subset σ Mρ)).trans hMρ_card
  have hR_disj : Disjoint R.vars ρ.dom := by
    have hsub : R.vars ⊆ M.vars \ ρ.dom :=
      (vars_restrict_subset σ Mρ).trans (VarAssign.vars_restrictFormula_subset ρ M)
    exact Finset.disjoint_left.2 fun v hv => (Finset.mem_sdiff.1 (hsub hv)).2
  have hMρ_w : (#Mρ.vars : ℝ) ≤ (c / 2) * r / 2 :=
    (Nat.cast_le.2 hMρ_card).trans h3w
  have hMρ_forced : (S.restrictOnV ρ).IsForced r Mρ true := by
    by_cases hrem : i ∈ S.incidenceGraph.leftRemaining ρ.dom
    · apply isForced_of_unsat_small hSw (by positivity) (by linarith) hMρ_w
        (I := {⟨i, hrem⟩}) (by simp; linarith)
      intro x hxI
      have hsat_i :=
        (S.eq_restrictOnV_iff ρ ⟨i, hrem⟩ x).1 (hxI ⟨i, hrem⟩ (Finset.mem_singleton_self _))
      have hev : Mρ.eval x = true := by
        rw [ρ.eval_restrictFormula, MFormula.eval_merge, BFormula.eval_clauseToBFormula]
        exact (F i).eval_toClause_of_parityEq hsat_i
      simp [hev]
    · apply isForced_of_unsat_small hSw (by positivity) (by linarith) hMρ_w
        (I := ∅) (by simp; linarith)
      intro x _
      have hsub : (S.eqs i).vars ⊆ ρ.dom := by
        intro v hv
        by_contra hvnot
        apply hrem
        rw [BipartiteRel.mem_leftRemaining]
        intro hsub'
        exact hvnot (hsub' (S.incidenceGraph.mem_neighbors.2 ⟨i, Finset.mem_singleton_self i, hv⟩))
      have hcongr : parityOn (S.eqs i).vars (ρ.patch x) = parityOn (S.eqs i).vars ρ.val :=
        parityOn_congr fun v hv => VarAssign.patch_of_mem (hsub hv)
      have hsat_i : parityOn (S.eqs i).vars (ρ.patch x) = (S.eqs i).rhs := hcongr ▸ hDNF i hsub
      have hev : Mρ.eval x = true := by
        rw [ρ.eval_restrictFormula, MFormula.eval_merge, BFormula.eval_clauseToBFormula]
        exact (F i).eval_toClause_of_parityEq hsat_i
      simp [hev]
  have hR_forced : (S.restrictOnV ρ).IsForced r R true :=
    isForced_restrict_of_all_forced hSw (by positivity) (by linarith) hMρ_w hMρ_forced hσ
  exact ⟨hR_disj, hR_card, hR_forced⟩

/-- **Deterministic Shoenfield subformula lower bound on boundary-expanding 3-CNFs**
(`new1.tex:383-388`): for `1 ≤ k`, `β > 0`, `c > 0`, `K > 0`, for all sufficiently large `n`,
every depth-`k` Shoenfield refutation of an unsatisfiable `(r, 3, c)`-boundary-expanding 3-CNF
(`r ≥ β * n`) has strictly more than `K * n^{1 + 1 / 2^{k+1}}` distinct subformulas. -/
theorem shoenfield_subformula_lower_bound_of_boundaryExpander {k : ℕ} (hk : 1 ≤ k)
    {β c K : ℝ} (hβ : 0 < β) (hc : 0 < c) (hK : 0 < K) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∀ {m : ℕ} (F : Fin m → ThreeClause n) {r : ℝ},
        β * (n : ℝ) ≤ r →
        (ThreeCNF.toLinearSystem F).IsBoundaryExpanding r 3 c →
        (∀ α : Fin n → Bool, (ThreeCNF.toCNF F).eval α = false) →
        ∀ π : List (BFormula (Fin n)),
          IsFregeRefutation shoenfieldRules (BFormula.cnfToBFormulaSet (ThreeCNF.toCNF F)) π →
          proofAltDepth π ≤ k →
          K * (n : ℝ) ^ (1 + (1 : ℝ) / (2 : ℝ) ^ (k + 1)) < (proofSubformulaCount π : ℝ) := by
  obtain ⟨N₀, hreg_all⟩ := regularization_lemma hk hβ hc hK 3
  refine ⟨N₀, fun n hn m F r hr_ge hS hunsat_cnf π hπ hdepth => ?_⟩
  by_contra hle
  push Not at hle
  set S := ThreeCNF.toLinearSystem F
  have hunsat_S : ¬ S.IsSatisfiable := ThreeCNF.unsat_linearSystem_of_unsat_toCNF F hunsat_cnf
  obtain ⟨ρ, σ, hr2, h3_le_prod, hDNF, hSw, hσ, hExt_all, -, hProd_lt, hvars⟩ :=
    hreg_all n hn S hr_ge hS hunsat_S π hle
  -- Step 1: Apply Lemma 11 (`semantic_refutation_of_shoenfield_var_formula_restrict`).
  obtain ⟨n₁, T₁, href₁, hT₁w⟩ :=
    semantic_refutation_of_shoenfield_var_formula_restrict hπ ρ.toPairs ρ.toPairs_functional σ
  -- Bound the width of `T₁` by `prodD (stdThreshold k n) k`.
  have hn1_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hprod_le_one : ∀ (d : ℕ → ℕ), (∀ j, d j ≤ 1) → ∀ r, prodD d r ≤ 1 := by
      intro d hd r
      induction r with
      | zero => simp
      | succ r' ih =>
        rw [prodD_succ]
        exact (Nat.mul_le_mul ih (hd (r' + 1))).trans (by omega)
    have := hprod_le_one (stdThreshold k 0) (stdThreshold_zero_n_le_one k) k
    omega
  have hπm_w : mProofWidth (π.map fun T =>
      restrict σ (restrict (ofVarPairs ρ.toPairs ρ.toPairs_functional) (MFormula.merge T))) ≤
      prodD (stdThreshold k n) k := by
    apply mProofWidth_le
    intro C hC
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hC
    have hfM : MFormula.merge f ∈ proofMSubformulas π :=
      Finset.mem_biUnion.2 ⟨MFormula.merge f, List.mem_toFinset.2 (List.mem_map_of_mem hf),
        (MFormula.merge f).self_mem_subformulas⟩
    have hfd : (MFormula.merge f).orDepth ≤ k :=
      (MFormula.orDepth_merge_le f).trans ((f.orDepth_le_altDepth).trans
        ((altDepth_le_proofAltDepth hf).trans hdepth))
    have h1 := hvars (MFormula.merge f) hfM hfd
    have h2 := prodD_mono (stdThreshold_pos k (n := n) hn1_pos) hfd
    exact h1.trans h2
  have hax_w : axiomSetWidth σ ≤ prodD (stdThreshold k n) k :=
    axiomSetWidth_le σ fun p hp => (hσ p hp).2.1
  -- Step 2: Derive every axiom of `ℱρσ` from `cnfModels (S.restrictOnV ρ).canonicalCNF` in width
  -- `< c * r / 8`.
  have h3w : (3 : ℝ) ≤ (c / 2) * r / 2 := by
    have h3r : (3 : ℝ) ≤ (prodD (stdThreshold k n) k : ℝ) := by exact_mod_cast h3_le_prod
    linarith
  let W_nat : ℕ := Nat.ceil (c * r / 8) - 1
  have hW_lt : (W_nat : ℝ) < c * r / 8 := by
    have hpos : 0 < c * r / 8 := by positivity
    have hceil_pos : 1 ≤ Nat.ceil (c * r / 8) := Nat.one_le_iff_ne_zero.2 (by
      intro h0
      have := Nat.ceil_eq_zero.1 h0
      linarith)
    have hlt := Nat.ceil_lt_add_one hpos.le
    have hsub : (W_nat : ℝ) = (Nat.ceil (c * r / 8) : ℝ) - 1 := by
      simp only [W_nat]; rw [Nat.cast_sub hceil_pos]; simp
    linarith
  have hle_W : ∀ x : ℕ, (x : ℝ) < c * r / 8 → x ≤ W_nat := by
    intro x hx
    have hlt : x < Nat.ceil (c * r / 8) := Nat.lt_ceil.2 hx
    omega
  have hT₁_W : ∀ j : Fin n₁, semWidth (T₁ j) ≤ W_nat := fun j =>
    (hT₁w j).trans ((max_le hπm_w hax_w).trans (hle_W _ hProd_lt))
  have hder_ax : ∀ A ∈
      ((fun A => (restrict σ (restrict (ofVarPairs ρ.toPairs ρ.toPairs_functional)
        (MFormula.merge A))).models) '' BFormula.cnfToBFormulaSet (ThreeCNF.toCNF F) ∪
        (fun D => D.models) '' (↑σ.axiomSet : Set (MFormula (Fin n)))),
      ∃ (m' : ℕ) (D : Fin m' → Set (Fin n → Bool)),
        IsAritySemanticDerivation 2 (cnfModels (S.restrictOnV ρ).canonicalCNF) D ∧
        (∃ j : Fin m', D j = A) ∧ ∀ j : Fin m', semWidth (D j) ≤ W_nat := by
    rintro A (⟨B, hB, rfl⟩ | ⟨D, hD, rfl⟩)
    · obtain ⟨cl, hcl, rfl⟩ := hB
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hcl
      obtain ⟨hRdisj, hRcard, hRforced⟩ :=
        threeClause_restrict_isForced F hc hr2 h3w hDNF hSw (fun p hp => (hσ p hp).2.2.1) i
      obtain ⟨m', D, hDder, hDmem, hDw⟩ := semantic_derivation_of_isForced hRforced
      have hExt_lt := hExt_all _ hRdisj (hRcard.trans h3_le_prod)
      refine ⟨m', D, hDder, ?_, fun j => (hDw j).trans (hle_W _ hExt_lt)⟩
      simpa [signedFormula, VarAssign.restrictFormula_eq, VarAssign.toFormulaAssignment_eq]
        using hDmem
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hD
      obtain ⟨-, -, hpforced, hpExt⟩ := hσ p hp
      obtain ⟨m', D, hDder, hDmem, hDw⟩ := semantic_derivation_of_isForced hpforced
      exact ⟨m', D, hDder, hDmem, fun j => (hDw j).trans (hle_W _ hpExt)⟩
  -- Step 3: Compose into a binary semantic refutation of `(S.restrictOnV ρ).canonicalCNF` of width
  -- `≤ W_nat`, convert to Resolution of width `≤ 2 * W_nat` (Lemma 2), and contradict Lemma 16!
  obtain ⟨N, T', href', hT'w⟩ := semantic_refutation_compose href₁ hT₁_W hder_ax
  have hT'_deps : ∀ j : Fin N, ∃ U : Finset (Fin n), #U ≤ W_nat ∧ DependsOnSet (T' j) U :=
    fun j => exists_dependsOnSet_card_le ⟨Finset.univ, fun σ τ h => by
      have heq : σ = τ := funext fun v => h v (Finset.mem_univ v)
      subst heq; rfl⟩ (hT'w j)
  have hres := exists_resolution_refutation_of_semantic href' hT'_deps
  have hunsat_Sρ : ¬ (S.restrictOnV ρ).IsSatisfiable := S.unsat_restrictOnV hDNF hunsat_S
  have hlb := LinearSystem.weak_expanding_resolution_width_ge hSw (by positivity) (by linarith)
    hunsat_Sρ hres
  have h2W : (2 * W_nat : ℝ) < c * r / 4 := by linarith
  have hlb' : c * r / 4 ≤ (2 * W_nat : ℝ) := by
    have : (c / 2) * r / 2 = c * r / 4 := by ring
    have hcast : ((2 * W_nat : ℕ) : ℝ) = 2 * (W_nat : ℝ) := by push_cast; ring
    linarith
  linarith

/-- **Deterministic step lower bound for any Frege system `P` on boundary-expanding 3-CNFs**:
for every Frege system `P`, `k : ℕ`, `C_cl > 0`, `β > 0`, `c > 0`, there exist `ε > 0`
(`= 1 / 2^{max (k + c_P) 1 + 1}`, where `c_P` depends only on `P`) and `N₀ : ℕ` such that for
every `n ≥ N₀` and every unsatisfiable `(r, 3, c)`-boundary-expanding 3-CNF `F` with
`⌈C_cl * n⌉` clauses (`r ≥ β * n`), every depth-`k` `P`-Frege refutation `π` of `F` requires
at least `n^{1 + ε}` steps. -/
theorem frege_steps_lower_bound_of_boundaryExpander (P : FregeSystem) (k : ℕ)
    {C_cl β c : ℝ} (hC_cl : 0 < C_cl) (hβ : 0 < β) (hc : 0 < c) :
    ∃ (c_P N₀ : ℕ),
      let ε : ℝ := (1 : ℝ) / (2 : ℝ) ^ (max (k + c_P) 1 + 1)
      ∀ (n : ℕ), N₀ ≤ n →
        ∀ (F : Fin (Nat.ceil (C_cl * (n : ℝ))) → ThreeClause n) {r : ℝ},
          β * (n : ℝ) ≤ r →
          (ThreeCNF.toLinearSystem F).IsBoundaryExpanding r 3 c →
          (∀ α : Fin n → Bool, (ThreeCNF.toCNF F).eval α = false) →
          ∀ π : List (BFormula (Fin n)),
            IsFregeRefutation P.rules (BFormula.cnfToBFormulaSet (ThreeCNF.toCNF F)) π →
            proofAltDepth π ≤ k →
            (n : ℝ) ^ (1 + ε) ≤ (proofSteps π : ℝ) := by
  obtain ⟨c_d, c_κ, _, hc_κ, _, hsim⟩ := frege_linear_simulation P shoenfieldSystem
  obtain ⟨C_sh, hC_sh, hunif⟩ := frege_subformula_bound_of_steps shoenfieldSystem
  let k' : ℕ := max (k + c_d) 1
  have hk' : 1 ≤ k' := le_max_right _ _
  let ε : ℝ := (1 : ℝ) / (2 : ℝ) ^ (k' + 1)
  have hε_pos : 0 < ε := by positivity
  let K : ℝ := (C_sh : ℝ) * (c_κ : ℝ) + 10 * (C_cl + 1) + 3
  have hK_pos : 0 < K := by positivity
  obtain ⟨N₁, hlb⟩ := shoenfield_subformula_lower_bound_of_boundaryExpander hk' hβ hc hK_pos
  refine ⟨c_d, max N₁ 2, fun n hn F r hr_ge hS hunsat π hπ hdepth => ?_⟩
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_pow : (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have h1_le_pow : (1 : ℝ) ≤ (n : ℝ) ^ (1 + ε) := hn1.trans hn_pow
  by_contra hlt
  push Not at hlt
  -- Step 1: Simulate `π` in Shoenfield's system (Proposition 4).
  obtain ⟨π₁, hπ₁_proof, hπ₁_mem, hπ₁_d, hπ₁_steps, -⟩ := hsim hπ.1
  have hπ₁_ref :
      IsFregeRefutation shoenfieldSystem.rules (BFormula.cnfToBFormulaSet (ThreeCNF.toCNF F)) π₁ :=
    ⟨hπ₁_proof, hπ₁_mem _ hπ.2⟩
  -- Step 2: Apply DAG unification (Proposition 3) in Shoenfield's system.
  obtain ⟨π₂, hπ₂_ref, hπ₂_d, hπ₂_steps, hπ₂_sub⟩ := hunif (ThreeCNF.is3CNF F) hπ₁_ref
  rw [shoenfieldSystem_rules] at hπ₂_ref
  have hπ₂_depth : proofAltDepth π₂ ≤ k' :=
    hπ₂_d.trans (hπ₁_d.trans ((Nat.add_le_add_right hdepth c_d).trans (le_max_left _ _)))
  have hsub_le : (proofSubformulaCount π₂ : ℝ) ≤ K * (n : ℝ) ^ (1 + ε) := by
    have h1 : (proofSubformulaCount π₂ : ℝ) ≤
        (C_sh : ℝ) * (proofSteps π₁ : ℝ) + 10 * ((ThreeCNF.toCNF F).length : ℝ) + 2 := by
      exact_mod_cast hπ₂_sub
    have h2 : (proofSteps π₁ : ℝ) ≤ (c_κ : ℝ) * (proofSteps π : ℝ) := by
      exact_mod_cast hπ₁_steps
    have hlen : ((ThreeCNF.toCNF F).length : ℝ) ≤ (C_cl + 1) * (n : ℝ) := by
      rw [ThreeCNF.length_toCNF]
      have hceil : (Nat.ceil (C_cl * (n : ℝ)) : ℝ) < C_cl * (n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    have h3 : (C_sh : ℝ) * (proofSteps π₁ : ℝ) ≤
        (C_sh : ℝ) * (c_κ : ℝ) * (n : ℝ) ^ (1 + ε) := by
      calc (C_sh : ℝ) * (proofSteps π₁ : ℝ)
          ≤ (C_sh : ℝ) * ((c_κ : ℝ) * (proofSteps π : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        _ ≤ (C_sh : ℝ) * ((c_κ : ℝ) * (n : ℝ) ^ (1 + ε)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        _ = (C_sh : ℝ) * (c_κ : ℝ) * (n : ℝ) ^ (1 + ε) := by ring
    have h4 : 10 * ((ThreeCNF.toCNF F).length : ℝ) ≤ 10 * (C_cl + 1) * (n : ℝ) ^ (1 + ε) := by
      nlinarith
    have h5 : (2 : ℝ) ≤ 3 * (n : ℝ) ^ (1 + ε) := by linarith
    simp only [K]
    linarith
  have hgt := hlb n hnN₁ F hr_ge hS hunsat π₂ hπ₂_ref hπ₂_depth
  linarith

end DeterministicLowerBounds

/-! ### Main Theorem (`thm:main theorem`, `new1.tex:88-90`) -/

section MainTheorem

/-- **Theorem 1 (`thm:main theorem`, `new1.tex:88-90, 377-388`)**:
For any Frege proof system `P`, any clause density `C ≥ 8 * Real.log 2`, and any natural number
`k`, there exists a constant `c_P : ℕ` (depending only on `P`) such that with
`ε_k = 1 / 2 ^ (max (k + c_P) 1 + 1) = 2^{-\Theta(k)}`, with high probability (probability tending
to `1` as `n → ∞`) a uniformly random 3-CNF `F` on `n` variables with `⌈C * n⌉` clauses is
unsatisfiable and EVERY depth-`k` `P`-Frege refutation of `F` requires at least `n^{1 + ε_k}`
steps. -/
theorem main_theorem (P : FregeSystem) {C : ℝ} (hC : 8 * Real.log 2 ≤ C) (k : ℕ) :
    ∃ c_P : ℕ,
      let ε_k : ℝ := (1 : ℝ) / (2 : ℝ) ^ (max (k + c_P) 1 + 1)
      0 < ε_k ∧
      Tendsto (fun n : ℕ =>
        let m := Nat.ceil (C * (n : ℝ))
        uniformProb (n := n) (m := m) fun F =>
          (∀ α : Fin n → Bool, (ThreeCNF.toCNF F).eval α = false) ∧
          ∀ π : List (BFormula (Fin n)),
            IsFregeRefutation P.rules (BFormula.cnfToBFormulaSet (ThreeCNF.toCNF F)) π →
            proofAltDepth π ≤ k →
            (n : ℝ) ^ (1 + ε_k) ≤ (proofSteps π : ℝ))
        atTop (nhds 1) := by
  have hCpos : 0 < C := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith
  obtain ⟨δ, hδpos, hwhp⟩ := random3CNF_unsat_and_boundaryExpander_whp hC
  let β : ℝ := δ / 2
  have hβpos : 0 < β := by positivity
  obtain ⟨c_P, N₀, hdet⟩ :=
    frege_steps_lower_bound_of_boundaryExpander P k hCpos hβpos (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨c_P, by positivity, ?_⟩
  let N₁ : ℕ := max N₀ (Nat.ceil (2 / δ) + 1)
  have hle_ev : ∀ᶠ n : ℕ in atTop,
      uniformProb (n := n) (m := Nat.ceil (C * (n : ℝ))) (fun F =>
        (∀ α : Fin n → Bool, (ThreeCNF.toCNF F).eval α = false) ∧
        (ThreeCNF.toLinearSystem F).IsBoundaryExpanding (Nat.floor (δ * (n : ℝ))) 3 (1 / 2)) ≤
      uniformProb (n := n) (m := Nat.ceil (C * (n : ℝ))) (fun F =>
        (∀ α : Fin n → Bool, (ThreeCNF.toCNF F).eval α = false) ∧
        ∀ π : List (BFormula (Fin n)),
          IsFregeRefutation P.rules (BFormula.cnfToBFormulaSet (ThreeCNF.toCNF F)) π →
          proofAltDepth π ≤ k →
          (n : ℝ) ^ (1 + (1 : ℝ) / (2 : ℝ) ^ (max (k + c_P) 1 + 1)) ≤ (proofSteps π : ℝ)) := by
    filter_upwards [eventually_ge_atTop N₁] with n hn
    have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hnd : (2 : ℝ) / δ < (n : ℝ) := by
      have h1 : Nat.ceil (2 / δ) + 1 ≤ n := le_trans (le_max_right _ _) hn
      have h2 : (2 : ℝ) / δ ≤ (Nat.ceil (2 / δ) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (2 / δ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    have hr_ge : β * (n : ℝ) ≤ (Nat.floor (δ * (n : ℝ)) : ℝ) := by
      have h1 : 2 < δ * (n : ℝ) := (div_lt_iff₀' hδpos).1 hnd
      have hfl : δ * (n : ℝ) - 1 < (Nat.floor (δ * (n : ℝ)) : ℝ) := by
        linarith [Nat.lt_floor_add_one (δ * (n : ℝ))]
      simp only [β]
      linarith
    apply uniformProb_mono
    rintro F ⟨hunsat, hexp⟩
    exact ⟨hunsat, fun π hπ hdepth => hdet n hnN₀ F hr_ge hexp hunsat π hπ hdepth⟩
  have hle_one : ∀ᶠ n : ℕ in atTop,
      uniformProb (n := n) (m := Nat.ceil (C * (n : ℝ))) (fun F =>
        (∀ α : Fin n → Bool, (ThreeCNF.toCNF F).eval α = false) ∧
        ∀ π : List (BFormula (Fin n)),
          IsFregeRefutation P.rules (BFormula.cnfToBFormulaSet (ThreeCNF.toCNF F)) π →
          proofAltDepth π ≤ k →
          (n : ℝ) ^ (1 + (1 : ℝ) / (2 : ℝ) ^ (max (k + c_P) 1 + 1)) ≤ (proofSteps π : ℝ)) ≤ 1 :=
    Eventually.of_forall fun _ => uniformProb_le_one _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hwhp tendsto_const_nhds hle_ev hle_one

/-- **Theorem 1 specialized to Shoenfield's system (`c_P = 0`)**: gives the exact explicit
exponent `ε_k = 1 / 2 ^ (k + 1)` for every `1 ≤ k`. -/
theorem main_theorem_shoenfield {C : ℝ} (hC : 8 * Real.log 2 ≤ C) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ =>
      let m := Nat.ceil (C * (n : ℝ))
      uniformProb (n := n) (m := m) fun F =>
        (∀ α : Fin n → Bool, (ThreeCNF.toCNF F).eval α = false) ∧
        ∀ π : List (BFormula (Fin n)),
          IsFregeRefutation shoenfieldRules (BFormula.cnfToBFormulaSet (ThreeCNF.toCNF F)) π →
          proofAltDepth π ≤ k →
          (n : ℝ) ^ (1 + (1 : ℝ) / (2 : ℝ) ^ (k + 1)) ≤ (proofSteps π : ℝ))
      atTop (nhds 1) := by
  have hCpos : 0 < C := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith
  obtain ⟨δ, hδpos, hwhp⟩ := random3CNF_unsat_and_boundaryExpander_whp hC
  obtain ⟨C_sh, _, hunif⟩ := frege_subformula_bound_of_steps shoenfieldSystem
  let β : ℝ := δ / 2
  have hβpos : 0 < β := by positivity
  let ε : ℝ := (1 : ℝ) / (2 : ℝ) ^ (k + 1)
  have hε_pos : 0 < ε := by positivity
  let K : ℝ := (C_sh : ℝ) + 10 * (C + 1) + 3
  have hK_pos : 0 < K := by positivity
  obtain ⟨N₀, hlb⟩ :=
    shoenfield_subformula_lower_bound_of_boundaryExpander hk hβpos
      (by norm_num : (0 : ℝ) < 1 / 2) hK_pos
  let N₁ : ℕ := max (max N₀ 2) (Nat.ceil (2 / δ) + 1)
  have hle_ev : ∀ᶠ n : ℕ in atTop,
      uniformProb (n := n) (m := Nat.ceil (C * (n : ℝ))) (fun F =>
        (∀ α : Fin n → Bool, (ThreeCNF.toCNF F).eval α = false) ∧
        (ThreeCNF.toLinearSystem F).IsBoundaryExpanding (Nat.floor (δ * (n : ℝ))) 3 (1 / 2)) ≤
      uniformProb (n := n) (m := Nat.ceil (C * (n : ℝ))) (fun F =>
        (∀ α : Fin n → Bool, (ThreeCNF.toCNF F).eval α = false) ∧
        ∀ π : List (BFormula (Fin n)),
          IsFregeRefutation shoenfieldRules (BFormula.cnfToBFormulaSet (ThreeCNF.toCNF F)) π →
          proofAltDepth π ≤ k →
          (n : ℝ) ^ (1 + ε) ≤ (proofSteps π : ℝ)) := by
    filter_upwards [eventually_ge_atTop N₁] with n hn
    have hnN₀ : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hn_pow : (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by
      conv_lhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have h1_le_pow : (1 : ℝ) ≤ (n : ℝ) ^ (1 + ε) := hn1.trans hn_pow
    have hnd : (2 : ℝ) / δ < (n : ℝ) := by
      have h1 : Nat.ceil (2 / δ) + 1 ≤ n := le_trans (le_max_right _ _) hn
      have h2 : (2 : ℝ) / δ ≤ (Nat.ceil (2 / δ) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (2 / δ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    have hr_ge : β * (n : ℝ) ≤ (Nat.floor (δ * (n : ℝ)) : ℝ) := by
      have h1 : 2 < δ * (n : ℝ) := (div_lt_iff₀' hδpos).1 hnd
      have hfl : δ * (n : ℝ) - 1 < (Nat.floor (δ * (n : ℝ)) : ℝ) := by
        linarith [Nat.lt_floor_add_one (δ * (n : ℝ))]
      simp only [β]
      linarith
    apply uniformProb_mono
    rintro F ⟨hunsat, hexp⟩
    refine ⟨hunsat, fun π hπ hdepth => ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨π', hπ'_ref, hπ'_d, hπ'_steps, hπ'_sub⟩ :=
      hunif (ThreeCNF.is3CNF F) (by rwa [shoenfieldSystem_rules])
    rw [shoenfieldSystem_rules] at hπ'_ref
    have hsub_le : (proofSubformulaCount π' : ℝ) ≤ K * (n : ℝ) ^ (1 + ε) := by
      have h1 : (proofSubformulaCount π' : ℝ) ≤
          (C_sh : ℝ) * (proofSteps π : ℝ) + 10 * ((ThreeCNF.toCNF F).length : ℝ) + 2 := by
        exact_mod_cast hπ'_sub
      have hlen : ((ThreeCNF.toCNF F).length : ℝ) ≤ (C + 1) * (n : ℝ) := by
        rw [ThreeCNF.length_toCNF]
        have hceil : (Nat.ceil (C * (n : ℝ)) : ℝ) < C * (n : ℝ) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        linarith
      simp only [K]
      nlinarith
    have hgt := hlb n hnN₀ F hr_ge hexp hunsat π' hπ'_ref (hπ'_d.trans hdepth)
    linarith
  have hle_one : ∀ᶠ n : ℕ in atTop,
      uniformProb (n := n) (m := Nat.ceil (C * (n : ℝ))) (fun F =>
        (∀ α : Fin n → Bool, (ThreeCNF.toCNF F).eval α = false) ∧
        ∀ π : List (BFormula (Fin n)),
          IsFregeRefutation shoenfieldRules (BFormula.cnfToBFormulaSet (ThreeCNF.toCNF F)) π →
          proofAltDepth π ≤ k →
          (n : ℝ) ^ (1 + ε) ≤ (proofSteps π : ℝ)) ≤ 1 :=
    Eventually.of_forall fun _ => uniformProb_le_one _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hwhp tendsto_const_nhds hle_ev hle_one

end MainTheorem

/-! ### Non-degenerate joint non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Concrete non-degenerate `(2, 3, 1)`-boundary-expanding 3-XOR linear system on `Fin 4` with two
equations `x₀ ⊕ x₁ ⊕ x₂ = false` and `x₁ ⊕ x₂ ⊕ x₃ = false`, simultaneously witnessing
`IsBoundaryExpanding`, `IsWeaklyExpanding`, `IsLive`, `IsForced`, `FregeSystem`, and nontrivial
`FormulaAssignment`. -/
theorem witness_joint_nonvacuity :
    ∃ (S : LinearSystem (Fin 2) (Fin 4)) (P : FregeSystem) (σ : FormulaAssignment (Fin 4)),
      P.rules.length = 7 ∧
      S.IsBoundaryExpanding 2 3 1 ∧
      S.IsWeaklyExpanding 2 3 1 ∧
      S.IsLive 2 (.var 0) ∧
      S.IsForced 2 (.const true) true ∧
      σ.pairs.card = 2 := by
  let S : LinearSystem (Fin 2) (Fin 4) :=
    { eqs := fun i =>
        if i = 0 then ⟨{0, 1, 2}, false⟩ else ⟨{1, 2, 3}, false⟩ }
  have hS_bd : S.IsBoundaryExpanding 2 3 1 := by
    refine ⟨fun i => ?_, fun I _ => ?_⟩
    · have hnb : S.incidenceGraph.neighbors {i} = (S.eqs i).vars := by
        ext v; simp [BipartiteRel.mem_neighbors, LinearSystem.incidenceGraph_adj]
      rw [hnb]
      fin_cases i <;> decide
    · have hcardI : #I ≤ 2 := by
        have := Finset.card_le_univ I; simpa using this
      have hbd_card : #I ≤ #(S.incidenceGraph.boundary I) := by
        have h0 : I = ∅ ∨ I = {0} ∨ I = {1} ∨ I = {0, 1} := by
          by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
          · right; right; right; ext x; fin_cases x <;> simp [h0, h1]
          · right; left; ext x; fin_cases x <;> simp [h0, h1]
          · right; right; left; ext x; fin_cases x <;> simp [h0, h1]
          · left; ext x; fin_cases x <;> simp [h0, h1]
        rcases h0 with rfl | rfl | rfl | rfl
        · simp
        · have heq : S.incidenceGraph.boundary {0} = ({0, 1, 2} : Finset (Fin 4)) := by
            ext v
            rw [S.incidenceGraph.boundary_singleton, BipartiteRel.mem_neighbors]
            simp [S, LinearSystem.incidenceGraph_adj]
          rw [heq]; decide
        · have heq : S.incidenceGraph.boundary {1} = ({1, 2, 3} : Finset (Fin 4)) := by
            ext v
            rw [S.incidenceGraph.boundary_singleton, BipartiteRel.mem_neighbors]
            simp [S, LinearSystem.incidenceGraph_adj]
          rw [heq]; decide
        · have h0in : (0 : Fin 4) ∈ S.incidenceGraph.boundary {0, 1} := by
            rw [BipartiteRel.mem_boundary]
            refine ⟨0, ⟨by simp, by simp [S, LinearSystem.incidenceGraph_adj]⟩,
              fun j ⟨hj, hadj⟩ => ?_⟩
            fin_cases j
            · rfl
            · simp [S, LinearSystem.incidenceGraph_adj] at hadj
          have h3in : (3 : Fin 4) ∈ S.incidenceGraph.boundary {0, 1} := by
            rw [BipartiteRel.mem_boundary]
            refine ⟨1, ⟨by simp, by simp [S, LinearSystem.incidenceGraph_adj]⟩,
              fun j ⟨hj, hadj⟩ => ?_⟩
            fin_cases j
            · simp [S, LinearSystem.incidenceGraph_adj] at hadj
            · rfl
          have hsub : ({0, 3} : Finset (Fin 4)) ⊆ S.incidenceGraph.boundary {0, 1} := by
            intro v hv; rcases Finset.mem_insert.1 hv with rfl | hv
            · exact h0in
            · rw [Finset.mem_singleton.1 hv]; exact h3in
          have hle := Finset.card_le_card hsub
          have h2 : #({0, 3} : Finset (Fin 4)) = 2 := by decide
          have h2' : #({0, 1} : Finset (Fin 2)) = 2 := by decide
          omega
      simpa using (Nat.cast_le (α := ℝ)).2 hbd_card
  have hlive0 : S.IsLive 2 (.var 0) := by
    rw [S.isLive_iff_exists]
    refine ⟨⟨fun v => v = 0 || v = 1 || v = 3, fun i _ => ?_, by simp⟩,
      ⟨fun _ => false, fun i _ => ?_, by simp⟩⟩
    · fin_cases i <;> decide
    · fin_cases i <;> decide
  have hforced1 : S.IsForced 2 (.const true) true := fun _ _ => by simp
  let d12 : MFormula (Fin 4) := MFormula.mkOr2 (.var 1) (.var 2)
  have hd12_disj : ∃ cs, d12 = .disj cs := by
    let pair12 : Finset (MFormula (Fin 4)) := {MFormula.var 1, MFormula.var 2}
    have hbi : pair12.biUnion MFormula.disjuncts = pair12 := by
      ext x
      simp only [Finset.mem_biUnion, pair12, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl | rfl, hx⟩ <;>
          simp only [MFormula.disjuncts_var, Finset.mem_singleton] at hx <;> simp [hx]
      · rintro (rfl | rfl)
        · exact ⟨MFormula.var 1, Or.inl rfl, by simp⟩
        · exact ⟨MFormula.var 2, Or.inr rfl, by simp⟩
    have hcard : #(pair12.biUnion MFormula.disjuncts) = 2 := by
      rw [hbi]
      exact Finset.card_pair (by intro h; cases h)
    have hnot1 : MFormula.const true ∉ pair12.biUnion MFormula.disjuncts := by
      rw [hbi]; simp [pair12]
    have hne0 : pair12.biUnion MFormula.disjuncts ≠ ∅ := by
      intro h; rw [h] at hcard; simp at hcard
    have hne1 : #(pair12.biUnion MFormula.disjuncts) ≠ 1 := by omega
    exact ⟨_, MFormula.mkOr_eq_disj hnot1 hne0 hne1⟩
  let σ : FormulaAssignment (Fin 4) :=
    { pairs := {(.var 0, false), (d12, true)}
      functional := by
        intro C a b ha hb
        have hne : MFormula.var (0 : Fin 4) ≠ d12 := by
          obtain ⟨cs, hcs⟩ := hd12_disj; rw [hcs]; intro h; cases h
        rcases Finset.mem_insert.1 ha with h1 | h1 <;>
          rcases Finset.mem_insert.1 hb with h2 | h2
        · simp only [Prod.mk.injEq] at h1 h2; exact h1.2.trans h2.2.symm
        · rw [Finset.mem_singleton] at h2
          simp only [Prod.mk.injEq] at h1 h2; exact absurd (h1.1.symm.trans h2.1) hne
        · rw [Finset.mem_singleton] at h1
          simp only [Prod.mk.injEq] at h1 h2; exact absurd (h2.1.symm.trans h1.1) hne
        · rw [Finset.mem_singleton] at h1 h2
          simp only [Prod.mk.injEq] at h1 h2; exact h1.2.trans h2.2.symm
      normal_dom := by
        intro p hp
        rcases Finset.mem_insert.1 hp with rfl | hp
        · exact MFormula.IsNormal.var 0
        · rw [Finset.mem_singleton.1 hp]
          exact MFormula.isNormal_mkOr2 (MFormula.IsNormal.var 1) (MFormula.IsNormal.var 2)
      valid_top := by
        intro p hp
        rcases Finset.mem_insert.1 hp with rfl | hp
        · exact Or.inl ⟨0, rfl⟩
        · rw [Finset.mem_singleton.1 hp]
          obtain ⟨cs, hcs⟩ := hd12_disj
          exact Or.inr ⟨cs, hcs, rfl⟩ }
  have hσ_card : σ.pairs.card = 2 := by
    apply Finset.card_pair
    intro h
    obtain ⟨cs, hcs⟩ := hd12_disj
    have h1 := (Prod.mk.inj h).1
    rw [hcs] at h1; cases h1
  exact ⟨S, shoenfieldSystem, σ, by rw [shoenfieldSystem_rules, shoenfieldRules_length], hS_bd,
    hS_bd.isWeakExpander (by norm_num), hlive0, hforced1, hσ_card⟩

end NonVacuityWitnesses

end Papers.arxiv_2403_02275
