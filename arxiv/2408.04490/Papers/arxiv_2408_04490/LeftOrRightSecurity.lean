module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satish Kumar, Harshdeep Singh, Indivar
   Gupta, Ashok Ji Gupta, "Symmetric Encryption Scheme Based on Quasigroup Using Chained Mode of
   Operation", arXiv:2408.04490 (v1), https://arxiv.org/abs/2408.04490. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2408_04490.SecurityGames
public import Papers.arxiv_2408_04490.SebqScheme
public import Papers.arxiv_2408_04490.SecurityAnalysis

/-!
# Left-or-Right IND-CPA and IND-CCA Security Reductions for SEBQ

Formalization of the Left-or-Right indistinguishability observation (`interactnlmsample.tex`, line
941) and generic `IndCpa → LorCpa` / `IndCca → LorCca` reductions for Section
`\ref{sec:security analysis of MOBQ}` of Kumar, Singh, Gupta, and Gupta, *"Symmetric Encryption
Scheme Based on Quasigroup Using Chained Mode of Operation"* (`arXiv:2408.04490v1`), in Lean with
standard Lean axioms:

1. **Adaptive Program Combinators**: `OracleProg.bind` and `OracleProg.mapQuery` together with
   exact execution and query-complexity lemmas.
2. **IND-to-LOR Reductions**: `indCpaToLorCpa` and `indCcaToLorCca`, preserving distinguishing
   advantages identically (`lorCpaAdv_indCpaToLorCpa`, `lorCcaAdv_indCcaToLorCca`) with `+ 1`
   encryption query for the challenge oracle and `0` extra decryption queries.
3. **SEBQ Left-or-Right Insecurity Corollaries**:
   - `sebqLorCcaAdv`, `sebqLorCca_adv_eq_one` (`l = 1`, `1` LOR query, `2^k - 1` decryption queries,
     advantage `1`).
   - `sebqMultiBlockLorCcaAdv`, `sebqMultiBlockLorCca_adv_eq_one` (general `k ≥ 1, l ≥ 1, n ≥ 1`,
     `1` LOR query, `2^k - 1` decryption queries, advantage `1`).
   - `sebqRepeatedLorCpaAdv`, `sebqRepeatedLorCpa_adv_eq`, `sebqRepeatedLorCpa_adv_tendsto`.

## Formalization Notes
None (see `SecurityAnalysis.lean`, `TildeSebqSecurity.lean`, and `README.md#formalization-notes`).
-/

namespace Papers.arxiv_2408_04490

@[expose] public section

open scoped Papers.arxiv_2408_04490

/-! ### Program Bind & Query-Mapping Combinators -/

section ProgramCombinators

/-- Sequential composition (monadic bind) of adaptive `OracleProg` computations. -/
def OracleProg.bind {Query Resp α β : Type*} :
    OracleProg Query Resp α → (α → OracleProg Query Resp β) → OracleProg Query Resp β
  | .pure a, f => f a
  | .query q k, f => OracleProg.query q fun r ↦ (k r).bind f

@[simp] lemma OracleProg.bind_pure {Query Resp α β : Type*} (a : α)
    (f : α → OracleProg Query Resp β) :
    (OracleProg.pure a : OracleProg Query Resp α).bind f = f a := rfl

@[simp] lemma OracleProg.bind_query {Query Resp α β : Type*} (q : Query)
    (k : Resp → OracleProg Query Resp α) (f : α → OracleProg Query Resp β) :
    (OracleProg.query q k).bind f = OracleProg.query q fun r ↦ (k r).bind f := rfl

lemma oracleProg_run_bind {Query Resp α β : Type*} (O : Query → PMF Resp) :
    ∀ (p : OracleProg Query Resp α) (f : α → OracleProg Query Resp β),
      (p.bind f).run O = (p.run O).bind fun a ↦ (f a).run O
  | .pure _, _ => by simp
  | .query q k, f => by
    simp only [OracleProg.bind_query, OracleProg.run_query, PMF.bind_bind]
    exact congrArg (PMF.bind (O q)) (funext fun r ↦ oracleProg_run_bind O (k r) f)

lemma oracleProg_runWithState_bind {Query Resp α β S : Type*} (O : S → Query → PMF (Resp × S)) :
    ∀ (p : OracleProg Query Resp α) (f : α → OracleProg Query Resp β) (s : S),
      (p.bind f).runWithState O s =
        (p.runWithState O s).bind fun y ↦ (f y.1).runWithState O y.2
  | .pure _, _, _ => by simp
  | .query q k, f, s => by
    simp only [OracleProg.bind_query, OracleProg.runWithState_query, PMF.bind_bind]
    exact congrArg (PMF.bind (O s q))
      (funext fun rs ↦ oracleProg_runWithState_bind O (k rs.1) f rs.2)

private lemma oracleProg_queryCountWith_bind {Query Resp α β : Type*} (cont : β → ℕ) :
    ∀ (p : OracleProg Query Resp α) (f : α → OracleProg Query Resp β),
      (p.bind f).queryCountWith cont = p.queryCountWith fun a ↦ (f a).queryCountWith cont
  | .pure _, _ => rfl
  | .query _ k, f => by
    simp only [OracleProg.bind_query, OracleProg.queryCountWith_query]
    exact congrArg (1 + iSup ·) (funext fun r ↦ oracleProg_queryCountWith_bind cont (k r) f)

private lemma oracleProg_encQueriesWith_bind {P C Resp α β : Type*} (cont : β → ℕ) :
    ∀ (p : OracleProg (P ⊕ C) Resp α) (f : α → OracleProg (P ⊕ C) Resp β),
      (p.bind f).encQueriesWith cont = p.encQueriesWith fun a ↦ (f a).encQueriesWith cont
  | .pure _, _ => rfl
  | .query (.inl _) k, f => by
    simp only [OracleProg.bind_query, OracleProg.encQueriesWith_inl]
    exact congrArg (1 + iSup ·) (funext fun r ↦ oracleProg_encQueriesWith_bind cont (k r) f)
  | .query (.inr _) k, f => by
    simp only [OracleProg.bind_query, OracleProg.encQueriesWith_inr]
    exact congrArg iSup (funext fun r ↦ oracleProg_encQueriesWith_bind cont (k r) f)

private lemma oracleProg_decQueriesWith_bind {P C Resp α β : Type*} (cont : β → ℕ) :
    ∀ (p : OracleProg (P ⊕ C) Resp α) (f : α → OracleProg (P ⊕ C) Resp β),
      (p.bind f).decQueriesWith cont = p.decQueriesWith fun a ↦ (f a).decQueriesWith cont
  | .pure _, _ => rfl
  | .query (.inl _) k, f => by
    simp only [OracleProg.bind_query, OracleProg.decQueriesWith_inl]
    exact congrArg iSup (funext fun r ↦ oracleProg_decQueriesWith_bind cont (k r) f)
  | .query (.inr _) k, f => by
    simp only [OracleProg.bind_query, OracleProg.decQueriesWith_inr]
    exact congrArg (1 + iSup ·) (funext fun r ↦ oracleProg_decQueriesWith_bind cont (k r) f)

/-- Map the query type of an adaptive `OracleProg`. -/
def OracleProg.mapQuery {Q₁ Q₂ Resp Out : Type*} (g : Q₁ → Q₂) :
    OracleProg Q₁ Resp Out → OracleProg Q₂ Resp Out
  | .pure out => OracleProg.pure out
  | .query q k => OracleProg.query (g q) fun r ↦ (k r).mapQuery g

@[simp] lemma OracleProg.mapQuery_pure {Q₁ Q₂ Resp Out : Type*} (g : Q₁ → Q₂) (out : Out) :
    (OracleProg.pure out : OracleProg Q₁ Resp Out).mapQuery g = OracleProg.pure out := rfl

@[simp] lemma OracleProg.mapQuery_query {Q₁ Q₂ Resp Out : Type*} (g : Q₁ → Q₂) (q : Q₁)
    (k : Resp → OracleProg Q₁ Resp Out) :
    (OracleProg.query q k).mapQuery g = OracleProg.query (g q) fun r ↦ (k r).mapQuery g := rfl

lemma oracleProg_run_mapQuery {Q₁ Q₂ Resp Out : Type*} (g : Q₁ → Q₂) (O : Q₂ → PMF Resp) :
    ∀ p : OracleProg Q₁ Resp Out, (p.mapQuery g).run O = p.run (O ∘ g)
  | .pure _ => rfl
  | .query q k => by
    simp only [OracleProg.mapQuery_query, OracleProg.run_query, Function.comp_apply]
    exact congrArg (PMF.bind (O (g q))) (funext fun r ↦ oracleProg_run_mapQuery g O (k r))

lemma oracleProg_queryCountWith_mapQuery {Q₁ Q₂ Resp Out : Type*} (g : Q₁ → Q₂) (cont : Out → ℕ) :
    ∀ p : OracleProg Q₁ Resp Out, (p.mapQuery g).queryCountWith cont = p.queryCountWith cont
  | .pure _ => rfl
  | .query _ k => by
    simp only [OracleProg.mapQuery_query, OracleProg.queryCountWith_query]
    exact congrArg (1 + iSup ·) (funext fun r ↦ oracleProg_queryCountWith_mapQuery g cont (k r))

end ProgramCombinators

/-! ### Generic IND-to-LOR Reductions -/

section IndToLor

/-- Lift an `IndCpaAdversary` to a `LorCpaAdversary` with `1` additional query (the challenge
pair) by simulating every Stage-1 and Stage-2 encryption query `m` as `LR(m, m, b)`. -/
def indCpaToLorCpa {Plaintext Ciphertext : Type*} {len : Plaintext → ℕ}
    (A : IndCpaAdversary Plaintext Ciphertext len) :
    LorCpaAdversary Plaintext Ciphertext len where
  prog :=
    (A.stage1.mapQuery fun m ↦ ⟨(m, m), rfl⟩).bind fun x ↦
      OracleProg.query x.1 fun cStar ↦ (x.2 cStar).mapQuery fun m ↦ ⟨(m, m), rfl⟩

lemma indCpaToLorCpa_def {Plaintext Ciphertext : Type*} {len : Plaintext → ℕ}
    (A : IndCpaAdversary Plaintext Ciphertext len) : indCpaToLorCpa A =
    ⟨(A.stage1.mapQuery fun m ↦ ⟨(m, m), rfl⟩).bind fun x ↦
      OracleProg.query x.1 fun cStar ↦ (x.2 cStar).mapQuery fun m ↦ ⟨(m, m), rfl⟩⟩ := rfl

private lemma iSup_add_one_eq_of_nonempty {α : Type*} [Nonempty α] [Finite α] (f : α → ℕ) :
    (⨆ r, (f r + 1)) = (⨆ r, f r) + 1 := by
  have hle : (⨆ r, (f r + 1)) ≤ (⨆ r, f r) + 1 := ciSup_le fun r ↦
    Nat.add_le_add_right (le_ciSup (Set.Finite.bddAbove (Set.finite_range f)) r) 1
  have hm : 1 ≤ ⨆ r, (f r + 1) := by
    obtain ⟨r₀⟩ := ‹Nonempty α›
    exact (Nat.le_add_left 1 _).trans
      (le_ciSup (Set.Finite.bddAbove (Set.finite_range fun r ↦ f r + 1)) r₀)
  have hge : (⨆ r, f r) ≤ (⨆ r, (f r + 1)) - 1 := ciSup_le fun r ↦ by
    have hr := le_ciSup (Set.Finite.bddAbove (Set.finite_range fun r ↦ f r + 1)) r
    omega
  omega

/-- For nonempty finite `Ciphertext`, `indCpaToLorCpa A` makes exactly `A.encQueryBound + 1`
left-or-right oracle queries. -/
theorem indCpaToLorCpa_encQueryBound {Plaintext Ciphertext : Type*} {len : Plaintext → ℕ}
    [Nonempty Ciphertext] [Finite Ciphertext] (A : IndCpaAdversary Plaintext Ciphertext len) :
    (indCpaToLorCpa A).encQueryBound = A.encQueryBound + 1 := by
  rw [LorCpaAdversary.encQueryBound_def, OracleProg.queryCount_def, indCpaToLorCpa_def,
    oracleProg_queryCountWith_bind, oracleProg_queryCountWith_mapQuery,
    IndCpaAdversary.encQueryBound_def]
  have hf : (fun x : {p : Plaintext × Plaintext // len p.1 = len p.2} ×
      (Ciphertext → OracleProg Plaintext Ciphertext Bool) ↦
      (OracleProg.query x.1 fun cStar ↦
        (x.2 cStar).mapQuery fun m ↦ ⟨(m, m), rfl⟩).queryCountWith fun _ ↦ 0) =
      fun x ↦ (⨆ cStar, (x.2 cStar).queryCount) + 1 := funext fun x ↦ by
    simp only [OracleProg.queryCountWith_query, Nat.add_comm 1]
    congr 1; exact congrArg iSup (funext fun cStar ↦ oracleProg_queryCountWith_mapQuery _ _ _)
  rw [hf]
  have hadd : ∀ (p : OracleProg Plaintext Ciphertext
      ({p : Plaintext × Plaintext // len p.1 = len p.2} ×
        (Ciphertext → OracleProg Plaintext Ciphertext Bool)))
      (g : _ → ℕ),
      p.queryCountWith (fun x ↦ g x + 1) = p.queryCountWith g + 1 := by
    intro p g; induction p with
    | pure _ => rfl
    | query _ k ih =>
      simp only [OracleProg.queryCountWith_query]
      have hih : (fun r ↦ (k r).queryCountWith (fun x ↦ g x + 1)) =
          fun r ↦ (k r).queryCountWith g + 1 := funext fun r ↦ ih r
      rw [hih, iSup_add_one_eq_of_nonempty, Nat.add_assoc]
  exact hadd A.stage1 _

/-- Exact experiment preservation for `indCpaToLorCpa`. -/
theorem lorCpaExp_indCpaToLorCpa {Key Plaintext Ciphertext : Type*}
    (S : SymmEncScheme Key Plaintext Ciphertext) (len : Plaintext → ℕ) (b : Bool)
    (A : IndCpaAdversary Plaintext Ciphertext len) :
    lorCpaExp S len b (indCpaToLorCpa A) = indCpaExp S len b A := by
  rw [lorCpaExp_def, indCpaExp_def]; congr 1; funext k
  rw [indCpaToLorCpa_def, oracleProg_run_bind, oracleProg_run_mapQuery]
  have ho : ((fun p : {p : Plaintext × Plaintext // len p.1 = len p.2} ↦
      S.enc k (if b then p.1.2 else p.1.1)) ∘ fun m ↦ ⟨(m, m), rfl⟩) = S.enc k :=
    funext fun m ↦ by cases b <;> rfl
  rw [ho]; congr 1; funext x
  rw [OracleProg.run_query]; congr 1; funext cStar
  rw [oracleProg_run_mapQuery, ho]

/-- Exact IND-CPA to LOR-CPA advantage preservation. -/
theorem lorCpaAdv_indCpaToLorCpa {Key Plaintext Ciphertext : Type*}
    (S : SymmEncScheme Key Plaintext Ciphertext) (len : Plaintext → ℕ)
    (A : IndCpaAdversary Plaintext Ciphertext len) :
    lorCpaAdv S len (indCpaToLorCpa A) = indCpaAdv S len A := by
  rw [lorCpaAdv_def, indCpaAdv_def, lorCpaExp_indCpaToLorCpa, lorCpaExp_indCpaToLorCpa]

/-- Lift an `IndCcaAdversary` to a `LorCcaAdversary` by routing every encryption query `m` to
`Sum.inl ⟨(m, m), rfl⟩`, running the challenge query on `x.1`, and running Stage 2. -/
def indCcaToLorCca {Plaintext Ciphertext : Type*} {len : Plaintext → ℕ}
    (A : IndCcaAdversary Plaintext Ciphertext len) :
    LorCcaAdversary Plaintext Ciphertext len where
  prog :=
    let mapQ := Sum.map
      (fun m ↦ (⟨(m, m), rfl⟩ : {p : Plaintext × Plaintext // len p.1 = len p.2})) id
    (A.stage1.mapQuery mapQ).bind fun x ↦
      OracleProg.query (Sum.inl x.1) fun resp ↦
        match resp with
        | .inl cStar => (x.2 cStar).mapQuery mapQ
        | .inr _ => OracleProg.pure false

lemma indCcaToLorCca_def {Plaintext Ciphertext : Type*} {len : Plaintext → ℕ}
    (A : IndCcaAdversary Plaintext Ciphertext len) : indCcaToLorCca A =
    ⟨let mapQ := Sum.map
      (fun m ↦ (⟨(m, m), rfl⟩ : {p : Plaintext × Plaintext // len p.1 = len p.2})) id
     (A.stage1.mapQuery mapQ).bind fun x ↦
      OracleProg.query (Sum.inl x.1) fun resp ↦
        match resp with
        | .inl cStar => (x.2 cStar).mapQuery mapQ
        | .inr _ => OracleProg.pure false⟩ := rfl

private lemma oracleProg_encQueriesWith_mapQuery_sum {P₁ P₂ C Resp Out : Type*} (f : P₁ → P₂)
    (cont : Out → ℕ) :
    ∀ p : OracleProg (P₁ ⊕ C) Resp Out,
      (p.mapQuery (Sum.map f id)).encQueriesWith cont = p.encQueriesWith cont
  | .pure _ => rfl
  | .query (.inl _) k => by
    simp only [OracleProg.mapQuery_query, Sum.map_inl, OracleProg.encQueriesWith_inl]
    exact congrArg (1 + iSup ·)
      (funext fun r ↦ oracleProg_encQueriesWith_mapQuery_sum f cont (k r))
  | .query (.inr _) k => by
    simp only [OracleProg.mapQuery_query, Sum.map_inr, id_eq, OracleProg.encQueriesWith_inr]
    exact congrArg iSup (funext fun r ↦ oracleProg_encQueriesWith_mapQuery_sum f cont (k r))

private lemma oracleProg_decQueriesWith_mapQuery_sum {P₁ P₂ C Resp Out : Type*} (f : P₁ → P₂)
    (cont : Out → ℕ) :
    ∀ p : OracleProg (P₁ ⊕ C) Resp Out,
      (p.mapQuery (Sum.map f id)).decQueriesWith cont = p.decQueriesWith cont
  | .pure _ => rfl
  | .query (.inl _) k => by
    simp only [OracleProg.mapQuery_query, Sum.map_inl, OracleProg.decQueriesWith_inl]
    exact congrArg iSup (funext fun r ↦ oracleProg_decQueriesWith_mapQuery_sum f cont (k r))
  | .query (.inr _) k => by
    simp only [OracleProg.mapQuery_query, Sum.map_inr, id_eq, OracleProg.decQueriesWith_inr]
    exact congrArg (1 + iSup ·)
      (funext fun r ↦ oracleProg_decQueriesWith_mapQuery_sum f cont (k r))

/-- Under finite `Plaintext` and `Ciphertext`, `indCcaToLorCca A` preserves encryption query
complexity up to the `+ 1` challenge query. -/
theorem indCcaToLorCca_encQueryBound {Plaintext Ciphertext : Type*} {len : Plaintext → ℕ}
    [Finite Plaintext] [Finite Ciphertext] (A : IndCcaAdversary Plaintext Ciphertext len) :
    (indCcaToLorCca A).encQueryBound ≤ A.encQueryBound + 1 := by
  have hmono : ∀ (p : OracleProg (Plaintext ⊕ Ciphertext) (Ciphertext ⊕ Option Plaintext)
      ({p : Plaintext × Plaintext // len p.1 = len p.2} ×
        (Ciphertext → OracleProg (Plaintext ⊕ Ciphertext) (Ciphertext ⊕ Option Plaintext) Bool)))
      (c₁ c₂ : _ → ℕ), (∀ x, c₁ x ≤ c₂ x + 1) →
      p.encQueriesWith c₁ ≤ p.encQueriesWith c₂ + 1 := by
    intro p; induction p with
    | pure a => intro _ _ hc; exact hc a
    | query q k ih =>
      intro c₁ c₂ hc; rcases q with m | c
      · simp only [OracleProg.encQueriesWith_inl]
        have hsup : ⨆ r, (k r).encQueriesWith c₁ ≤ (⨆ r, (k r).encQueriesWith c₂) + 1 :=
          ciSup_le fun r ↦ (ih r c₁ c₂ hc).trans (Nat.add_le_add_right
            (le_ciSup (Set.Finite.bddAbove (Set.finite_range fun r ↦ (k r).encQueriesWith c₂)) r) 1)
        omega
      · simp only [OracleProg.encQueriesWith_inr]
        exact ciSup_le fun r ↦ (ih r c₁ c₂ hc).trans (Nat.add_le_add_right
          (le_ciSup (Set.Finite.bddAbove (Set.finite_range fun r ↦ (k r).encQueriesWith c₂)) r) 1)
  rw [LorCcaAdversary.encQueryBound_def, OracleProg.encQueries_def, indCcaToLorCca_def,
    oracleProg_encQueriesWith_bind, oracleProg_encQueriesWith_mapQuery_sum,
    IndCcaAdversary.encQueryBound_def]
  refine hmono A.stage1 _ _ fun x ↦ ?_
  simp only [OracleProg.encQueriesWith_inl]
  rw [Nat.add_comm 1]
  refine Nat.add_le_add_right ?_ 1
  refine ciSup_le ?_
  rintro (cStar | _)
  · rw [oracleProg_encQueriesWith_mapQuery_sum]
    exact le_ciSup (Set.Finite.bddAbove (Set.finite_range fun c ↦ (x.2 c).encQueries)) cStar
  · simp

/-- Under finite `Plaintext` and `Ciphertext`, `indCcaToLorCca A` adds `0` extra decryption
queries. -/
theorem indCcaToLorCca_decQueryBound {Plaintext Ciphertext : Type*} {len : Plaintext → ℕ}
    [Finite Plaintext] [Finite Ciphertext] (A : IndCcaAdversary Plaintext Ciphertext len) :
    (indCcaToLorCca A).decQueryBound ≤ A.decQueryBound := by
  have hmono : ∀ (p : OracleProg (Plaintext ⊕ Ciphertext) (Ciphertext ⊕ Option Plaintext)
      ({p : Plaintext × Plaintext // len p.1 = len p.2} ×
        (Ciphertext → OracleProg (Plaintext ⊕ Ciphertext) (Ciphertext ⊕ Option Plaintext) Bool)))
      (c₁ c₂ : _ → ℕ), (∀ x, c₁ x ≤ c₂ x) →
      p.decQueriesWith c₁ ≤ p.decQueriesWith c₂ := by
    intro p; induction p with
    | pure a => intro _ _ hc; exact hc a
    | query q k ih =>
      intro c₁ c₂ hc; rcases q with m | c
      · simp only [OracleProg.decQueriesWith_inl]
        exact ciSup_le fun r ↦ (ih r c₁ c₂ hc).trans
          (le_ciSup (Set.Finite.bddAbove (Set.finite_range fun r ↦ (k r).decQueriesWith c₂)) r)
      · simp only [OracleProg.decQueriesWith_inr]
        exact Nat.add_le_add_left (ciSup_le fun r ↦ (ih r c₁ c₂ hc).trans
          (le_ciSup (Set.Finite.bddAbove (Set.finite_range fun r ↦ (k r).decQueriesWith c₂)) r)) 1
  rw [LorCcaAdversary.decQueryBound_def, OracleProg.decQueries_def, indCcaToLorCca_def,
    oracleProg_decQueriesWith_bind, oracleProg_decQueriesWith_mapQuery_sum,
    IndCcaAdversary.decQueryBound_def]
  refine hmono A.stage1 _ _ fun x ↦ ?_
  simp only [OracleProg.decQueriesWith_inl]
  refine ciSup_le ?_
  rintro (cStar | _)
  · rw [oracleProg_decQueriesWith_mapQuery_sum]
    exact le_ciSup (Set.Finite.bddAbove (Set.finite_range fun c ↦ (x.2 c).decQueries)) cStar
  · simp

private lemma runWithState_mapQuery_lorCcaOracle {Key Plaintext Ciphertext α : Type*}
    (S : SymmEncScheme Key Plaintext Ciphertext) (len : Plaintext → ℕ) (k : Key) (b : Bool) :
    ∀ (p : OracleProg (Plaintext ⊕ Ciphertext) (Ciphertext ⊕ Option Plaintext) α)
      (encOutputs : Finset Ciphertext),
      ((p.mapQuery (Sum.map (fun m ↦ (⟨(m, m), rfl⟩ :
        {p : Plaintext × Plaintext // len p.1 = len p.2})) id)).runWithState
        (lorCcaOracle S len k b) encOutputs) = p.runWithState (ccaOracle S k) encOutputs
  | .pure _, _ => rfl
  | .query (.inl m) _, encOutputs => by
    have ho : lorCcaOracle S len k b encOutputs (.inl ⟨(m, m), rfl⟩) =
        ccaOracle S k encOutputs (.inl m) := by
      rw [lorCcaOracle_inl, ccaOracle_inl]; cases b <;> rfl
    rw [OracleProg.mapQuery_query, Sum.map_inl, OracleProg.runWithState_query,
      OracleProg.runWithState_query, ho]
    exact congrArg (PMF.bind _) (funext fun rs ↦ runWithState_mapQuery_lorCcaOracle S len k b _ _)
  | .query (.inr c) _, encOutputs => by
    have ho : lorCcaOracle S len k b encOutputs (.inr c) =
        ccaOracle S k encOutputs (.inr c) := rfl
    rw [OracleProg.mapQuery_query, Sum.map_inr, id_eq, OracleProg.runWithState_query,
      OracleProg.runWithState_query, ho]
    exact congrArg (PMF.bind _) (funext fun rs ↦ runWithState_mapQuery_lorCcaOracle S len k b _ _)

/-- Exact experiment preservation for `indCcaToLorCca`. -/
theorem lorCcaExp_indCcaToLorCca {Key Plaintext Ciphertext : Type*}
    (S : SymmEncScheme Key Plaintext Ciphertext) (len : Plaintext → ℕ) (b : Bool)
    (A : IndCcaAdversary Plaintext Ciphertext len) :
    lorCcaExp S len b (indCcaToLorCca A) = indCcaExp S len b A := by
  rw [lorCcaExp_def, indCcaExp_def]; congr 1; funext k
  rw [indCcaToLorCca_def, oracleProg_runWithState_bind, runWithState_mapQuery_lorCcaOracle,
    PMF.map_bind]
  congr 1; funext ⟨⟨challengePair, stage2⟩, encOutputs⟩
  rw [OracleProg.runWithState_query]
  have hl : lorCcaOracle S len k b encOutputs (Sum.inl challengePair) =
      have : DecidableEq Ciphertext := Classical.typeDecidableEq Ciphertext
      (S.enc k (if b then challengePair.1.2 else challengePair.1.1)).map fun cStar ↦
        (Sum.inl cStar, insert cStar encOutputs) := rfl
  rw [hl, PMF.bind_map, PMF.map_bind]; congr 1; funext cStar
  exact congrArg (PMF.map Prod.fst) (runWithState_mapQuery_lorCcaOracle S len k b _ _)

/-- Exact IND-CCA to LOR-CCA advantage preservation. -/
theorem lorCcaAdv_indCcaToLorCca {Key Plaintext Ciphertext : Type*}
    (S : SymmEncScheme Key Plaintext Ciphertext) (len : Plaintext → ℕ)
    (A : IndCcaAdversary Plaintext Ciphertext len) :
    lorCcaAdv S len (indCcaToLorCca A) = indCcaAdv S len A := by
  rw [lorCcaAdv_def, indCcaAdv_def, lorCcaExp_indCcaToLorCca, lorCcaExp_indCcaToLorCca]

end IndToLor

/-! ### SEBQ Left-or-Right Security Corollaries (`interactnlmsample.tex:941`) -/

section SebqLorCorollaries

/-- Explicit LOR-CCA adversary against single-block SEBQ (`l = 1`) via `indCcaToLorCca`. -/
noncomputable def sebqLorCcaAdv (k n : ℕ) (hk : 0 < k) :
    LorCcaAdversary (SebqPlaintext k 1) (SebqCiphertext k 1 n) (fun _ ↦ 1) :=
  indCcaToLorCca (sebqIndCcaAdv k n hk)

theorem sebqLorCcaAdv_encQueryBound (k n : ℕ) (hk : 0 < k) :
    (sebqLorCcaAdv k n hk).encQueryBound ≤ 1 := by
  rw [sebqLorCcaAdv]
  exact (indCcaToLorCca_encQueryBound (sebqIndCcaAdv k n hk)).trans
    (by rw [sebqIndCcaAdv_encQueryBound])

theorem sebqLorCcaAdv_decQueryBound (k n : ℕ) (hk : 0 < k) :
    (sebqLorCcaAdv k n hk).decQueryBound ≤ 2 ^ k - 1 := by
  rw [sebqLorCcaAdv]
  exact (indCcaToLorCca_decQueryBound (sebqIndCcaAdv k n hk)).trans
    (sebqIndCcaAdv_decQueryBound_le k n hk)

/-- Left-or-Right CCA2 insecurity observation (`interactnlmsample.tex:941`, `l = 1`):
`lorCcaAdv (sebqScheme k 1 n) (fun _ ↦ 1) (sebqLorCcaAdv k n hk) = 1`. -/
theorem sebqLorCca_adv_eq_one (k n : ℕ) (hk : 0 < k) (hn : 0 < n) :
    lorCcaAdv (sebqScheme k 1 n) (fun _ ↦ 1) (sebqLorCcaAdv k n hk) = 1 := by
  rw [sebqLorCcaAdv, lorCcaAdv_indCcaToLorCca, sebqIndCca_adv_eq_one k n hk hn]

/-- General multi-block LOR-CCA adversary against `sebqScheme k l n` via `indCcaToLorCca`. -/
noncomputable def sebqMultiBlockLorCcaAdv (k l n : ℕ) (hk : 0 < k) (hl : 0 < l) :
    LorCcaAdversary (SebqPlaintext k l) (SebqCiphertext k l n) (fun _ ↦ l) :=
  indCcaToLorCca (sebqMultiBlockIndCcaAdv k l n hk hl)

theorem sebqMultiBlockLorCcaAdv_encQueryBound (k l n : ℕ) (hk : 0 < k) (hl : 0 < l) :
    (sebqMultiBlockLorCcaAdv k l n hk hl).encQueryBound ≤ 1 := by
  rw [sebqMultiBlockLorCcaAdv]
  exact (indCcaToLorCca_encQueryBound (sebqMultiBlockIndCcaAdv k l n hk hl)).trans
    (by rw [sebqMultiBlockIndCcaAdv_encQueryBound])

theorem sebqMultiBlockLorCcaAdv_decQueryBound (k l n : ℕ) (hk : 0 < k) (hl : 0 < l) :
    (sebqMultiBlockLorCcaAdv k l n hk hl).decQueryBound ≤ 2 ^ k - 1 := by
  rw [sebqMultiBlockLorCcaAdv]
  exact (indCcaToLorCca_decQueryBound (sebqMultiBlockIndCcaAdv k l n hk hl)).trans
    (sebqMultiBlockIndCcaAdv_decQueryBound k l n hk hl).le

/-- Left-or-Right CCA2 insecurity observation (`interactnlmsample.tex:941`, general `k, l, n ≥ 1`):
`lorCcaAdv (sebqScheme k l n) (fun _ ↦ l) (sebqMultiBlockLorCcaAdv k l n hk hl) = 1`. -/
theorem sebqMultiBlockLorCca_adv_eq_one (k l n : ℕ) (hk : 0 < k) (hl : 0 < l) (hn : 0 < n) :
    lorCcaAdv (sebqScheme k l n) (fun _ ↦ l) (sebqMultiBlockLorCcaAdv k l n hk hl) = 1 := by
  rw [sebqMultiBlockLorCcaAdv, lorCcaAdv_indCcaToLorCca,
    sebqMultiBlockIndCca_adv_eq_one k l n hk hl hn]

/-- Repeated-message LOR-CPA adversary against `sebqScheme k l n` via `indCpaToLorCpa`. -/
def sebqRepeatedLorCpaAdv (k l n q : ℕ) (hk : 0 < k) :
    LorCpaAdversary (SebqPlaintext k l) (SebqCiphertext k l n) (fun _ ↦ l) :=
  indCpaToLorCpa (sebqRepeatedCpaAdv k l n q hk)

theorem sebqRepeatedLorCpaAdv_encQueryBound (k l n q : ℕ) (hk : 0 < k) :
    (sebqRepeatedLorCpaAdv k l n q hk).encQueryBound = q + 1 := by
  rw [sebqRepeatedLorCpaAdv, indCpaToLorCpa_encQueryBound, sebqRepeatedCpaAdv_encQueryBound]

theorem sebqRepeatedLorCpa_adv_eq (k l n q : ℕ) (hk : 0 < k) (hl : 0 < l) :
    lorCpaAdv (sebqScheme k l n) (fun _ ↦ l) (sebqRepeatedLorCpaAdv k l n q hk) =
      1 - (1 - ((2 ^ (n * k) : ℕ) : ℝ)⁻¹) ^ q := by
  rw [sebqRepeatedLorCpaAdv, lorCpaAdv_indCpaToLorCpa, sebqRepeatedCpa_adv_eq k l n q hk hl]

theorem sebqRepeatedLorCpa_adv_tendsto (k l n : ℕ) (hk : 0 < k) (hl : 0 < l) (hn : 0 < n) :
    Filter.Tendsto
      (fun q ↦ lorCpaAdv (sebqScheme k l n) (fun _ ↦ l) (sebqRepeatedLorCpaAdv k l n q hk))
      Filter.atTop (nhds 1) := by
  simp_rw [sebqRepeatedLorCpaAdv, lorCpaAdv_indCpaToLorCpa]
  exact sebqRepeatedCpa_adv_tendsto k l n hk hl hn

end SebqLorCorollaries

end

end Papers.arxiv_2408_04490
