module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Buss, Emre Yolcu, "Regular resolution
   effectively simulates resolution", arXiv:2402.15871, https://arxiv.org/abs/2402.15871.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF.ModelCount
public import Papers.arxiv_2402_15871.Resolution
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.Ring

/-!
# Regular Resolution Effectively Simulates Resolution (Theorem 3.1)

This module formalizes the core formula transformation and proof translation of Section 3 of
Sam Buss and Emre Yolcu, "Regular resolution effectively simulates resolution" (`arXiv:2402.15871`),
specifically Theorem 3.1 (`thm:regular-effectively-general`).

Given a CNF formula `φ` over `ℕ` and a height parameter `h : ℕ`, the transformation
`bussYolcuFormula φ h` adjoins auxiliary equivalence chains `W[x, 1] ↔ W[x, 2] ↔ ⋯ ↔ W[x, h] = x`
(encoded as binary 2-clauses) for every variable `x` of `φ`. The resulting formula is
equisatisfiable with `φ`, and any general resolution refutation of `φ` of size `s` and height at
most `h` translates into a regular resolution refutation of `bussYolcuFormula φ h` of size at most
`6 * h * n * s` (for `1 ≤ h` and `1 ≤ n`, where `n = φ.numVars`) and height at most `h * n`.

## Main definitions

* `Papers.arxiv_2402_15871.freshBase`: base index strictly above all variables of `φ`.
* `Papers.arxiv_2402_15871.levelVar`: encoding of the auxiliary variable `W[x, j]` with
  `W[x, h] = x`.
* `Papers.arxiv_2402_15871.addedTwoClauses`: the `2 * (h - 1) * φ.numVars` equivalence 2-clauses.
* `Papers.arxiv_2402_15871.bussYolcuFormula`: the formula transformation `f(φ, h)`.

## Main results

* `Papers.arxiv_2402_15871.satisfiable_bussYolcuFormula_iff`: `bussYolcuFormula φ h` is
  satisfiable iff `φ` is satisfiable.
* `Papers.arxiv_2402_15871.exists_regular_refutation_bussYolcuFormula`: any resolution refutation
  of `φ` of size `s` and height `≤ h` yields a regular resolution refutation of
  `bussYolcuFormula φ h` of size `≤ max 1 (6 * h * φ.numVars * s)` and height `≤ h * φ.numVars`.
* `Papers.arxiv_2402_15871.theorem_3_1`: exact quantitative statement of Theorem 3.1 for
  refutations of positive height `h ≥ 1`.
-/

public section

namespace Papers.arxiv_2402_15871

open Cslib.Logic.PL

private theorem le_sum_of_mem_nat {l : List ℕ} {v : ℕ} (hv : v ∈ l) : v ≤ l.sum := by
  induction l with
  | nil => cases hv
  | cons a t ih =>
    rcases List.mem_cons.1 hv with rfl | ht
    · simp only [List.sum_cons]; omega
    · have := ih ht; simp only [List.sum_cons]; omega

private theorem bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> first | rfl | exact absurd rfl h

/-! ### The Buss–Yolcu formula transformation -/

/-- A variable index strictly greater than every variable occurring in `φ`. -/
@[expose] def freshBase (φ : CNF ℕ) : ℕ :=
  φ.vars.sum + 1

/-- Encoding of the layered variable `W[x, j]` for `1 ≤ j ≤ h`, identifying `W[x, h]` with `x`. -/
@[expose] def levelVar (φ : CNF ℕ) (h x j : ℕ) : ℕ :=
  if j = h then x else freshBase φ + φ.distinctVars.idxOf x * h + j

/-- The auxiliary 2-clauses expressing `W[x, j] ↔ W[x, j + 1]` for every variable `x` of `φ` and
every `1 ≤ j < h`. -/
@[expose] def addedTwoClauses (φ : CNF ℕ) (h : ℕ) : CNF ℕ :=
  φ.distinctVars.flatMap fun x =>
    (List.range (h - 1)).flatMap fun j =>
      [[(levelVar φ h x (j + 1), false), (levelVar φ h x (j + 2), true)],
       [(levelVar φ h x (j + 1), true), (levelVar φ h x (j + 2), false)]]

/-- The Buss–Yolcu formula transformation `f(φ, h)` (Theorem 3.1). -/
@[expose] def bussYolcuFormula (φ : CNF ℕ) (h : ℕ) : CNF ℕ :=
  φ ++ addedTwoClauses φ h

/-- Recovering the original variable `x` from a layered variable `W[x, j]`. -/
@[expose] def unliftVar (φ : CNF ℕ) (h v : ℕ) : ℕ :=
  if v < freshBase φ then v else φ.distinctVars.getD ((v - freshBase φ) / h) 0

/-- Recovering the level `j` from a layered variable `W[x, j]`. -/
@[expose] def unliftLev (φ : CNF ℕ) (h v : ℕ) : ℕ :=
  if v < freshBase φ then h else (v - freshBase φ) % h

/-- Every variable occurring in `φ` is strictly below `freshBase φ`. -/
theorem lt_freshBase_of_mem_vars {φ : CNF ℕ} {v : ℕ} (hv : v ∈ φ.vars) : v < freshBase φ := by
  have hle : v ≤ φ.vars.sum := le_sum_of_mem_nat hv
  simp only [freshBase]
  omega

/-- Every variable in `φ.distinctVars` is strictly below `freshBase φ`. -/
theorem lt_freshBase_of_mem_distinctVars {φ : CNF ℕ} {v : ℕ} (hv : v ∈ φ.distinctVars) :
    v < freshBase φ :=
  lt_freshBase_of_mem_vars (CNF.mem_distinctVars.1 hv)

/-- At level `h`, `levelVar` is the identity on variables. -/
@[simp] theorem levelVar_top (φ : CNF ℕ) (h x : ℕ) : levelVar φ h x h = x := by
  simp [levelVar]

/-- Below level `h`, `levelVar` equals the shifted index `freshBase φ + idx * h + j`. -/
theorem levelVar_of_ne {φ : CNF ℕ} {h x j : ℕ} (hj : j ≠ h) :
    levelVar φ h x j = freshBase φ + φ.distinctVars.idxOf x * h + j := by
  simp [levelVar, hj]

/-- Membership characterization for `addedTwoClauses`. -/
theorem mem_addedTwoClauses {φ : CNF ℕ} {h : ℕ} {c : Clause ℕ} :
    c ∈ addedTwoClauses φ h ↔
      ∃ x ∈ φ.distinctVars, ∃ j < h - 1,
        c = [(levelVar φ h x (j + 1), false), (levelVar φ h x (j + 2), true)] ∨
        c = [(levelVar φ h x (j + 1), true), (levelVar φ h x (j + 2), false)] := by
  simp [addedTwoClauses]

/-- Decomposition of `bussYolcuFormula φ h` as `φ ++ addedTwoClauses φ h`. -/
theorem bussYolcuFormula_eq_append (φ : CNF ℕ) (h : ℕ) :
    bussYolcuFormula φ h = φ ++ addedTwoClauses φ h := rfl

/-- Below level `h`, `levelVar` lies at or above `freshBase φ`. -/
theorem freshBase_le_levelVar {φ : CNF ℕ} {h x j : ℕ} (hj : j ≠ h) :
    freshBase φ ≤ levelVar φ h x j := by
  simp only [levelVar, hj, ↓reduceIte]
  omega

/-- `unliftVar` recovers `x` from `levelVar φ h x j` whenever `x ∈ φ.distinctVars` and
`1 ≤ j ≤ h`. -/
theorem unliftVar_levelVar {φ : CNF ℕ} {h x j : ℕ} (hx : x ∈ φ.distinctVars)
    (hj1 : 1 ≤ j) (hj2 : j ≤ h) : unliftVar φ h (levelVar φ h x j) = x := by
  by_cases hjeq : j = h
  · subst hjeq
    have hlt := lt_freshBase_of_mem_distinctVars hx
    simp [unliftVar, levelVar, hlt]
  · have hjlt : j < h := lt_of_le_of_ne hj2 hjeq
    have hge : ¬ levelVar φ h x j < freshBase φ := not_lt.2 (freshBase_le_levelVar hjeq)
    have hsub : levelVar φ h x j - freshBase φ = φ.distinctVars.idxOf x * h + j := by
      simp only [levelVar, hjeq, ↓reduceIte]; omega
    have hdiv : (φ.distinctVars.idxOf x * h + j) / h = φ.distinctVars.idxOf x := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt hjlt, Nat.zero_add]
    have hidx : φ.distinctVars.idxOf x < φ.distinctVars.length :=
      List.idxOf_lt_length_iff.2 hx
    simp only [unliftVar, hge, ↓reduceIte, hsub, hdiv, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hidx, Option.getD_some, List.getElem_idxOf]

/-- `unliftLev` recovers `j` from `levelVar φ h x j` whenever `x ∈ φ.distinctVars` and
`1 ≤ j ≤ h`. -/
theorem unliftLev_levelVar {φ : CNF ℕ} {h x j : ℕ} (hx : x ∈ φ.distinctVars)
    (hj1 : 1 ≤ j) (hj2 : j ≤ h) : unliftLev φ h (levelVar φ h x j) = j := by
  by_cases hjeq : j = h
  · subst hjeq
    have hlt := lt_freshBase_of_mem_distinctVars hx
    simp [unliftLev, levelVar, hlt]
  · have hjlt : j < h := lt_of_le_of_ne hj2 hjeq
    have hge : ¬ levelVar φ h x j < freshBase φ := not_lt.2 (freshBase_le_levelVar hjeq)
    have hsub : levelVar φ h x j - freshBase φ = φ.distinctVars.idxOf x * h + j := by
      simp only [levelVar, hjeq, ↓reduceIte]; omega
    have hmod : (φ.distinctVars.idxOf x * h + j) % h = j := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjlt]
    simp only [unliftLev, hge, ↓reduceIte, hsub, hmod]

/-- `levelVar φ h` is injective on `φ.distinctVars × {1, …, h}`. -/
theorem levelVar_inj {φ : CNF ℕ} {h x₁ x₂ j₁ j₂ : ℕ}
    (hx₁ : x₁ ∈ φ.distinctVars) (hx₂ : x₂ ∈ φ.distinctVars)
    (hj₁ : 1 ≤ j₁) (hj₁' : j₁ ≤ h) (hj₂ : 1 ≤ j₂) (hj₂' : j₂ ≤ h)
    (heq : levelVar φ h x₁ j₁ = levelVar φ h x₂ j₂) : x₁ = x₂ ∧ j₁ = j₂ := by
  constructor
  · rw [← unliftVar_levelVar hx₁ hj₁ hj₁', ← unliftVar_levelVar hx₂ hj₂ hj₂', heq]
  · rw [← unliftLev_levelVar hx₁ hj₁ hj₁', ← unliftLev_levelVar hx₂ hj₂ hj₂', heq]

/-- **Satisfiability equivalence** of `bussYolcuFormula φ h` and `φ`. -/
theorem satisfiable_bussYolcuFormula_iff (φ : CNF ℕ) (h : ℕ) :
    (bussYolcuFormula φ h).Satisfiable ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [bussYolcuFormula, CNF.eval_append, Bool.and_eq_true] at hσ
    exact ⟨σ, hσ.1⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨fun v => σ (unliftVar φ h v), ?_⟩
    rw [bussYolcuFormula, CNF.eval_append, Bool.and_eq_true]
    constructor
    · rw [CNF.eval_congr (τ := σ) fun v hv => by
        simp [unliftVar, lt_freshBase_of_mem_vars hv]]
      exact hσ
    · rw [addedTwoClauses, CNF.eval_flatMap_eq_true_iff]
      intro x hx
      rw [CNF.eval_flatMap_eq_true_iff]
      intro j hj
      rw [List.mem_range] at hj
      have h1 : unliftVar φ h (levelVar φ h x (j + 1)) = x :=
        unliftVar_levelVar hx (by omega) (by omega)
      have h2 : unliftVar φ h (levelVar φ h x (j + 2)) = x :=
        unliftVar_levelVar hx (by omega) (by omega)
      cases hσx : σ x <;> simp [CNF.eval, Clause.eval, Literal.eval, h1, h2, hσx]

/-- Length of `addedTwoClauses φ h`: `2 * (h - 1) * φ.numVars`. -/
theorem length_addedTwoClauses (φ : CNF ℕ) (h : ℕ) :
    (addedTwoClauses φ h).length = 2 * (h - 1) * φ.numVars := by
  have hinner : ∀ x : ℕ, ((List.range (h - 1)).flatMap fun j =>
      [[(levelVar φ h x (j + 1), false), (levelVar φ h x (j + 2), true)],
       [(levelVar φ h x (j + 1), true), (levelVar φ h x (j + 2), false)]]).length =
      2 * (h - 1) := by
    intro x
    rw [List.length_flatMap]
    simp [List.map_const', List.sum_replicate, Nat.mul_comm]
  rw [addedTwoClauses, List.length_flatMap]
  simp [hinner, CNF.length_distinctVars, Nat.mul_comm]

/-! ### Irregularity counts and per-variable levels -/

/-- The maximum number of resolutions on variable `x` along any directed path ending at step `k`. -/
private def irregCount (steps : List (ResStep ℕ)) (k x : ℕ) : ℕ :=
  match steps[k]?.map ResStep.just with
  | some (.resolve i j y) =>
    if _ : i < k ∧ j < k then
      (if y = x then 1 else 0) + max (irregCount steps i x) (irregCount steps j x)
    else 0
  | _ => 0
termination_by k

private theorem irregCount_init {steps : List (ResStep ℕ)} {k x : ℕ} (hk : k < steps.length)
    (hj : steps[k].just = .init) : irregCount steps k x = 0 := by
  rw [irregCount]
  simp [List.getElem?_eq_getElem hk, hj]

private theorem irregCount_resolve {steps : List (ResStep ℕ)} {k i j y x : ℕ}
    (hk : k < steps.length) (hj : steps[k].just = .resolve i j y) (hi : i < k) (hjk : j < k) :
    irregCount steps k x =
      (if y = x then 1 else 0) + max (irregCount steps i x) (irregCount steps j x) := by
  rw [irregCount]
  simp [List.getElem?_eq_getElem hk, hj, hi, hjk]

private theorem irregCount_le_nodeHeight {φ : CNF ℕ} {steps : List (ResStep ℕ)}
    (hdag : IsResDAG φ steps) (k : ℕ) (hk : k < steps.length) (x : ℕ) :
    irregCount steps k x ≤ nodeHeight steps k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨_, hval⟩ := hdag k hk
    cases hj : steps[k].just with
    | init =>
      rw [irregCount_init hk hj, nodeHeight_init hk hj]
    | resolve i j y =>
      rw [hj] at hval
      obtain ⟨hi, hjk, -⟩ := hval
      rw [irregCount_resolve hk hj hi hjk, nodeHeight_resolve hk hj hi hjk]
      have h1 := ih i hi (hi.trans hk)
      have h2 := ih j hjk (hjk.trans hk)
      split_ifs <;> omega

private theorem irregCount_lt_of_mem_clause {φ : CNF ℕ} {steps : List (ResStep ℕ)}
    (hdag : IsResDAG φ steps) {h : ℕ} (hh : 1 ≤ h) (hheight : derivationHeight steps ≤ h)
    {k : ℕ} (hk : k < steps.length) {l : Literal ℕ} (hl : l ∈ steps[k].clause) :
    irregCount steps k l.1 < h := by
  obtain ⟨_, hval⟩ := hdag k hk
  cases hj : steps[k].just with
  | init =>
    rw [irregCount_init hk hj]
    omega
  | resolve i j y =>
    rw [hj] at hval
    obtain ⟨hi, hjk, hres⟩ := hval
    have hne : y ≠ l.1 := fun heq =>
      hres.not_mem_vars (Clause.mem_vars.2 ⟨l.2, heq ▸ hl⟩)
    rw [irregCount_resolve hk hj hi hjk, ite_eq_right hne, Nat.zero_add]
    have hnh : nodeHeight steps k ≤ h := (nodeHeight_le_derivationHeight hk).trans hheight
    rw [nodeHeight_resolve hk hj hi hjk] at hnh
    have hi_le := irregCount_le_nodeHeight hdag i (hi.trans hk) l.1
    have hj_le := irregCount_le_nodeHeight hdag j (hjk.trans hk) l.1
    omega

/-- The target level `L_k(x) := h - irregCount steps k x` of variable `x` at step `k`. -/
private def levelOf (steps : List (ResStep ℕ)) (h k x : ℕ) : ℕ :=
  h - irregCount steps k x

private theorem levelOf_init {steps : List (ResStep ℕ)} {h k x : ℕ} (hk : k < steps.length)
    (hj : steps[k].just = .init) : levelOf steps h k x = h := by
  simp [levelOf, irregCount_init hk hj]

private theorem levelOf_le_h (steps : List (ResStep ℕ)) (h k x : ℕ) :
    levelOf steps h k x ≤ h :=
  Nat.sub_le _ _

private theorem one_le_levelOf_of_mem {φ : CNF ℕ} {steps : List (ResStep ℕ)}
    (hdag : IsResDAG φ steps) {h : ℕ} (hh : 1 ≤ h) (hheight : derivationHeight steps ≤ h)
    {k : ℕ} (hk : k < steps.length) {l : Literal ℕ} (hl : l ∈ steps[k].clause) :
    1 ≤ levelOf steps h k l.1 := by
  have hlt := irregCount_lt_of_mem_clause hdag hh hheight hk hl
  simp only [levelOf]
  omega

/-! ### Lifting clauses and the potential-based regularity invariant -/

/-- Lift a clause `c` under level assignment `L`: replace each `(x, b)` by `(W[x, L x], b)`. -/
private def liftClause (φ : CNF ℕ) (h : ℕ) (L : ℕ → ℕ) (c : Clause ℕ) : Clause ℕ :=
  c.map fun l => (levelVar φ h l.1 (L l.1), l.2)

/-- Unlift a clause over layered variables back to base literals `(unliftVar v, b)`. -/
private def unliftClause (φ : CNF ℕ) (h : ℕ) (c : Clause ℕ) : Clause ℕ :=
  c.map fun l => (unliftVar φ h l.1, l.2)

private theorem unliftClause_liftClause {φ : CNF ℕ} {h : ℕ} {L : ℕ → ℕ} {c : Clause ℕ}
    (hvars : ∀ l ∈ c, l.1 ∈ φ.distinctVars)
    (hL : ∀ l ∈ c, 1 ≤ L l.1 ∧ L l.1 ≤ h) :
    unliftClause φ h (liftClause φ h L c) = c := by
  induction c with
  | nil => rfl
  | cons l cs ih =>
    simp only [liftClause, unliftClause, List.map_cons, List.cons.injEq]
    have hl := hL l List.mem_cons_self
    have hv := hvars l List.mem_cons_self
    refine ⟨Prod.ext (unliftVar_levelVar hv hl.1 hl.2) rfl,
      ih (fun l' hl' => hvars l' (List.mem_cons_of_mem _ hl'))
        (fun l' hl' => hL l' (List.mem_cons_of_mem _ hl'))⟩

private theorem unliftClause_toFinset_congr {φ : CNF ℕ} {h : ℕ} {c₁ c₂ : Clause ℕ}
    (heq : c₁.toFinset = c₂.toFinset) :
    (unliftClause φ h c₁).toFinset = (unliftClause φ h c₂).toFinset := by
  ext l
  simp only [unliftClause, List.mem_toFinset, List.mem_map]
  constructor <;> rintro ⟨a, ha, rfl⟩
  · exact ⟨a, List.mem_toFinset.1 (heq ▸ List.mem_toFinset.2 ha), rfl⟩
  · exact ⟨a, List.mem_toFinset.1 (heq.symm ▸ List.mem_toFinset.2 ha), rfl⟩

private theorem isTautology_iff_toFinset {V : Type*} [DecidableEq V] {c₁ c₂ : Clause V}
    (heq : c₁.toFinset = c₂.toFinset) : Clause.IsTautology c₁ ↔ Clause.IsTautology c₂ := by
  constructor <;> rintro ⟨x, h1, h2⟩
  · exact ⟨x, List.mem_toFinset.1 (heq ▸ List.mem_toFinset.2 h1),
      List.mem_toFinset.1 (heq ▸ List.mem_toFinset.2 h2)⟩
  · exact ⟨x, List.mem_toFinset.1 (heq.symm ▸ List.mem_toFinset.2 h1),
      List.mem_toFinset.1 (heq.symm ▸ List.mem_toFinset.2 h2)⟩

/-- Potential function `Φ(S, z)` used to certify regularity after deduplication. -/
private noncomputable def byPotential (φ : CNF ℕ) (h : ℕ) (steps₀ : List (ResStep ℕ))
    (S : Finset (Literal ℕ)) (z : ℕ) : ℕ :=
  let Sz := S.filter fun l => unliftVar φ h l.1 = z
  if Sz.Nonempty then
    Sz.sup fun l => unliftLev φ h l.1
  else
    let base := S.image fun l => (unliftVar φ h l.1, l.2)
    @dite _ (∃ k : ℕ, ∃ hk : k < steps₀.length, (steps₀[k]'hk).clause.toFinset = base)
      (Classical.propDecidable _)
      (fun hex => levelOf steps₀ h (@Nat.find _ (Classical.decPred _) hex) z)
      (fun _ => 0)

/-- Exact value of `byPotential` on any lifted non-tautological clause of a distinct-clause
refutation `steps₀`. -/
private theorem byPotential_liftClause {φ : CNF ℕ} {h : ℕ} {steps₀ : List (ResStep ℕ)}
    (hdist : ∀ i j (hi : i < steps₀.length) (hj : j < steps₀.length),
      Clause.SetEq steps₀[i].clause steps₀[j].clause → i = j)
    {k : ℕ} (hk : k < steps₀.length)
    (hvars : ∀ l ∈ steps₀[k].clause, l.1 ∈ φ.distinctVars)
    {L : ℕ → ℕ} (hL : ∀ l ∈ steps₀[k].clause, 1 ≤ L l.1 ∧ L l.1 ≤ h)
    {E : Clause ℕ} (hE : E.toFinset = (liftClause φ h L steps₀[k].clause).toFinset)
    (z : ℕ) :
    byPotential φ h steps₀ E.toFinset z =
      if z ∈ Clause.vars steps₀[k].clause then L z else levelOf steps₀ h k z := by
  classical
  rw [hE]
  simp only [byPotential]
  set S := (liftClause φ h L steps₀[k].clause).toFinset
  set Sz := S.filter fun l => unliftVar φ h l.1 = z
  have hmem_Sz : ∀ l, l ∈ Sz ↔
      ∃ l₀ ∈ steps₀[k].clause, l = (levelVar φ h l₀.1 (L l₀.1), l₀.2) ∧ l₀.1 = z := by
    intro l
    simp only [Sz, S, Finset.mem_filter, List.mem_toFinset, liftClause, List.mem_map]
    constructor
    · rintro ⟨⟨l₀, hl₀, rfl⟩, huv⟩
      have hv := hvars l₀ hl₀
      have hll := hL l₀ hl₀
      rw [unliftVar_levelVar hv hll.1 hll.2] at huv
      exact ⟨l₀, hl₀, rfl, huv⟩
    · rintro ⟨l₀, hl₀, rfl, hxeq⟩
      have hv := hvars l₀ hl₀
      have hll := hL l₀ hl₀
      exact ⟨⟨l₀, hl₀, rfl⟩, by rw [unliftVar_levelVar hv hll.1 hll.2, hxeq]⟩
  by_cases hz : z ∈ Clause.vars steps₀[k].clause
  · rw [ite_eq_left hz]
    obtain ⟨b, hb⟩ := Clause.mem_vars.1 hz
    have hne : Sz.Nonempty :=
      ⟨(levelVar φ h z (L z), b), (hmem_Sz _).2 ⟨(z, b), hb, rfl, rfl⟩⟩
    rw [ite_eq_left hne]
    apply le_antisymm
    · refine Finset.sup_le fun l hl => ?_
      obtain ⟨l₀, hl₀, rfl, hxeq⟩ := (hmem_Sz l).1 hl
      have hv := hvars l₀ hl₀
      have hll := hL l₀ hl₀
      rw [unliftLev_levelVar hv hll.1 hll.2, hxeq]
    · have hmem : (levelVar φ h z (L z), b) ∈ Sz :=
        (hmem_Sz _).2 ⟨(z, b), hb, rfl, rfl⟩
      have hv := hvars (z, b) hb
      have hll := hL (z, b) hb
      calc L z = unliftLev φ h (levelVar φ h z (L z)) := (unliftLev_levelVar hv hll.1 hll.2).symm
        _ ≤ Sz.sup fun l => unliftLev φ h l.1 :=
          Finset.le_sup (f := fun l : Literal ℕ => unliftLev φ h l.1) hmem
  · rw [ite_eq_right hz]
    have hemp : ¬ Sz.Nonempty := by
      rintro ⟨l, hl⟩
      obtain ⟨l₀, hl₀, -, hxeq⟩ := (hmem_Sz l).1 hl
      exact hz (Clause.mem_vars.2 ⟨l₀.2, hxeq ▸ hl₀⟩)
    rw [ite_eq_right hemp]
    have hbase : (S.image fun l => (unliftVar φ h l.1, l.2)) = steps₀[k].clause.toFinset := by
      ext l
      simp only [Finset.mem_image, S, List.mem_toFinset, liftClause, List.mem_map]
      constructor
      · rintro ⟨_, ⟨l₀, hl₀, rfl⟩, rfl⟩
        have hv := hvars l₀ hl₀
        have hll := hL l₀ hl₀
        rwa [unliftVar_levelVar hv hll.1 hll.2]
      · intro hl
        have hv := hvars l hl
        have hll := hL l hl
        exact ⟨(levelVar φ h l.1 (L l.1), l.2), ⟨l, hl, rfl⟩,
          Prod.ext (unliftVar_levelVar hv hll.1 hll.2) rfl⟩
    have hex : ∃ m : ℕ, ∃ hm : m < steps₀.length,
        (steps₀[m]'hm).clause.toFinset = S.image fun l => (unliftVar φ h l.1, l.2) :=
      ⟨k, hk, hbase.symm⟩
    rw [dite_eq_left hex]
    have hfind_eq : @Nat.find _ (Classical.decPred _) hex = k := by
      obtain ⟨hm, hmeq⟩ := @Nat.find_spec _ (Classical.decPred _) hex
      exact hdist (@Nat.find _ (Classical.decPred _) hex) k hm hk
        (Clause.setEq_iff_toFinset_eq.2 (hmeq.trans hbase))
    rw [hfind_eq]

/-- Invariant maintained while building the layered resolution DAG for `bussYolcuFormula φ h`. -/
private structure LayeredDAGInv (φ : CNF ℕ) (h : ℕ) (steps₀ : List (ResStep ℕ))
    (dag : List (ResStep ℕ)) : Prop where
  isDAG : IsResDAG (bussYolcuFormula φ h) dag
  twoClause_pos : ∀ x ∈ φ.distinctVars, ∀ m, 1 ≤ m → m < h →
    ∃ (idx : ℕ) (hidx : idx < dag.length),
      (dag[idx]'hidx).clause = [(levelVar φ h x m, false), (levelVar φ h x (m + 1), true)]
  twoClause_neg : ∀ x ∈ φ.distinctVars, ∀ m, 1 ≤ m → m < h →
    ∃ (idx : ℕ) (hidx : idx < dag.length),
      (dag[idx]'hidx).clause = [(levelVar φ h x m, true), (levelVar φ h x (m + 1), false)]
  pivot_valid : ∀ p (hp : p < dag.length) (v : ℕ), stepPivot dag p = some v →
    ∃ x ∈ φ.distinctVars, ∃ m, 1 ≤ m ∧ m ≤ h ∧ v = levelVar φ h x m
  nonTaut_res : ∀ p (hp : p < dag.length), stepPivot dag p ≠ none →
    ¬ Clause.IsTautology (unliftClause φ h dag[p].clause)
  phi_step : ∀ p (hp : p < dag.length) (v : ℕ), stepPivot dag p = some v →
    byPotential φ h steps₀ dag[p].clause.toFinset (unliftVar φ h v) < unliftLev φ h v
  phi_edge : ∀ u p (he : StepEdge dag u p) (v : ℕ), stepPivot dag p = some v →
    ¬ Clause.IsTautology (unliftClause φ h (dag[u]'he.left_lt).clause) →
    (∀ z, byPotential φ h steps₀ (dag[p]'he.right_lt).clause.toFinset z ≤
      byPotential φ h steps₀ (dag[u]'he.left_lt).clause.toFinset z) ∧
    unliftLev φ h v ≤ byPotential φ h steps₀ (dag[u]'he.left_lt).clause.toFinset (unliftVar φ h v)

/-- Appending an initial clause of `φ` preserves `LayeredDAGInv`. -/
private theorem LayeredDAGInv.append_init {φ : CNF ℕ} {h : ℕ} {steps₀ : List (ResStep ℕ)}
    {dag : List (ResStep ℕ)} (inv : LayeredDAGInv φ h steps₀ dag)
    {c : Clause ℕ} (hc : ∃ d ∈ φ, Clause.SetEq d c) :
    LayeredDAGInv φ h steps₀ (dag ++ [⟨c, .init⟩]) := by
  have hlen : (dag ++ [ResStep.mk c .init]).length = dag.length + 1 := by simp
  refine LayeredDAGInv.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k hk
    by_cases hkd : k < dag.length
    · obtain ⟨_, hval⟩ := inv.isDAG k hkd
      refine ⟨hk, ?_⟩
      rw [List.getElem_append_left hkd]
      cases hj : dag[k].just with
      | init => simpa [hj] using hval
      | resolve i j y =>
        rw [hj] at hval
        obtain ⟨hi, hjk, hres⟩ := hval
        refine ⟨hi, hjk, ?_⟩
        simpa [List.getElem_append_left (hi.trans hkd),
          List.getElem_append_left (hjk.trans hkd)] using hres
    · have hkeq : k = dag.length := by omega
      subst hkeq
      refine ⟨hk, ?_⟩
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
      obtain ⟨d, hd, hset⟩ := hc
      exact ⟨d, List.mem_append_left _ hd, hset⟩
  · intro x hx m hm1 hm2
    obtain ⟨idx, hidx, hcl⟩ := inv.twoClause_pos x hx m hm1 hm2
    exact ⟨idx, by omega, by rwa [List.getElem_append_left hidx]⟩
  · intro x hx m hm1 hm2
    obtain ⟨idx, hidx, hcl⟩ := inv.twoClause_neg x hx m hm1 hm2
    exact ⟨idx, by omega, by rwa [List.getElem_append_left hidx]⟩
  · intro p hp v hpiv
    by_cases hpd : p < dag.length
    · rw [stepPivot_eq_just_pivot hp, List.getElem_append_left hpd,
        ← stepPivot_eq_just_pivot hpd] at hpiv
      exact inv.pivot_valid p hpd v hpiv
    · have hpeq : p = dag.length := by omega
      subst hpeq
      rw [stepPivot_eq_just_pivot hp] at hpiv
      simp at hpiv
  · intro p hp hpiv
    by_cases hpd : p < dag.length
    · rw [stepPivot_eq_just_pivot hp, List.getElem_append_left hpd,
        ← stepPivot_eq_just_pivot hpd] at hpiv
      rw [List.getElem_append_left hpd]
      exact inv.nonTaut_res p hpd hpiv
    · have hpeq : p = dag.length := by omega
      subst hpeq
      rw [stepPivot_eq_just_pivot hp] at hpiv
      simp at hpiv
  · intro p hp v hpiv
    by_cases hpd : p < dag.length
    · rw [stepPivot_eq_just_pivot hp, List.getElem_append_left hpd,
        ← stepPivot_eq_just_pivot hpd] at hpiv
      rw [List.getElem_append_left hpd]
      exact inv.phi_step p hpd v hpiv
    · have hpeq : p = dag.length := by omega
      subst hpeq
      rw [stepPivot_eq_just_pivot hp] at hpiv
      simp at hpiv
  · intro u p he v hpiv hnt
    by_cases hpd : p < dag.length
    · have hud : u < dag.length := he.1.trans hpd
      have he' : StepEdge dag u p := by
        obtain ⟨hup, _, j, y, hj | hj⟩ := he
        · rw [List.getElem_append_left hpd] at hj; exact ⟨hup, hpd, j, y, Or.inl hj⟩
        · rw [List.getElem_append_left hpd] at hj; exact ⟨hup, hpd, j, y, Or.inr hj⟩
      rw [stepPivot_eq_just_pivot he.right_lt, List.getElem_append_left hpd,
        ← stepPivot_eq_just_pivot hpd] at hpiv
      rw [List.getElem_append_left hud] at hnt
      simpa [List.getElem_append_left hud, List.getElem_append_left hpd] using
        inv.phi_edge u p he' v hpiv hnt
    · have hp : p < (dag ++ [ResStep.mk c .init]).length := he.right_lt
      have hpeq : p = dag.length := by omega
      subst hpeq
      rw [stepPivot_eq_just_pivot he.right_lt] at hpiv
      simp at hpiv

/-- Appending a valid resolution step preserves `LayeredDAGInv`. -/
private theorem LayeredDAGInv.append_resolve {φ : CNF ℕ} {h : ℕ} {steps₀ : List (ResStep ℕ)}
    {dag : List (ResStep ℕ)} (inv : LayeredDAGInv φ h steps₀ dag)
    {i j x m : ℕ} {r : Clause ℕ}
    (hi : i < dag.length) (hj : j < dag.length)
    (hx : x ∈ φ.distinctVars) (hm1 : 1 ≤ m) (hm2 : m ≤ h)
    (hres : IsResolvent dag[i].clause dag[j].clause r (levelVar φ h x m))
    (hnt_r : ¬ Clause.IsTautology (unliftClause φ h r))
    (hphi_r : byPotential φ h steps₀ r.toFinset x < m)
    (hphi_i : ¬ Clause.IsTautology (unliftClause φ h dag[i].clause) →
      (∀ z, byPotential φ h steps₀ r.toFinset z ≤ byPotential φ h steps₀ dag[i].clause.toFinset z) ∧
      m ≤ byPotential φ h steps₀ dag[i].clause.toFinset x)
    (hphi_j : ¬ Clause.IsTautology (unliftClause φ h dag[j].clause) →
      (∀ z, byPotential φ h steps₀ r.toFinset z ≤ byPotential φ h steps₀ dag[j].clause.toFinset z) ∧
      m ≤ byPotential φ h steps₀ dag[j].clause.toFinset x) :
    LayeredDAGInv φ h steps₀ (dag ++ [⟨r, .resolve i j (levelVar φ h x m)⟩]) := by
  set piv := levelVar φ h x m
  have huv : unliftVar φ h piv = x := unliftVar_levelVar hx hm1 hm2
  have hul : unliftLev φ h piv = m := unliftLev_levelVar hx hm1 hm2
  have hlen : (dag ++ [ResStep.mk r (.resolve i j piv)]).length = dag.length + 1 := by simp
  refine LayeredDAGInv.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k hk
    by_cases hkd : k < dag.length
    · obtain ⟨_, hval⟩ := inv.isDAG k hkd
      refine ⟨hk, ?_⟩
      rw [List.getElem_append_left hkd]
      cases hj' : dag[k].just with
      | init => simpa [hj'] using hval
      | resolve a b y =>
        rw [hj'] at hval
        obtain ⟨ha, hb, hr⟩ := hval
        refine ⟨ha, hb, ?_⟩
        simpa [List.getElem_append_left (ha.trans hkd),
          List.getElem_append_left (hb.trans hkd)] using hr
    · have hkeq : k = dag.length := by omega
      subst hkeq
      refine ⟨hk, ?_⟩
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
      refine ⟨hi, hj, ?_⟩
      simpa [List.getElem_append_left hi, List.getElem_append_left hj] using hres
  · intro x' hx' m' hm1' hm2'
    obtain ⟨idx, hidx, hcl⟩ := inv.twoClause_pos x' hx' m' hm1' hm2'
    exact ⟨idx, by omega, by rwa [List.getElem_append_left hidx]⟩
  · intro x' hx' m' hm1' hm2'
    obtain ⟨idx, hidx, hcl⟩ := inv.twoClause_neg x' hx' m' hm1' hm2'
    exact ⟨idx, by omega, by rwa [List.getElem_append_left hidx]⟩
  · intro p hp v hpiv
    by_cases hpd : p < dag.length
    · rw [stepPivot_eq_just_pivot hp, List.getElem_append_left hpd,
        ← stepPivot_eq_just_pivot hpd] at hpiv
      exact inv.pivot_valid p hpd v hpiv
    · have hpeq : p = dag.length := by omega
      subst hpeq
      rw [stepPivot_eq_just_pivot hp] at hpiv
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
        ResJust.pivot_resolve, Option.some.injEq] at hpiv
      exact ⟨x, hx, m, hm1, hm2, hpiv.symm⟩
  · intro p hp hpiv
    by_cases hpd : p < dag.length
    · rw [stepPivot_eq_just_pivot hp, List.getElem_append_left hpd,
        ← stepPivot_eq_just_pivot hpd] at hpiv
      rw [List.getElem_append_left hpd]
      exact inv.nonTaut_res p hpd hpiv
    · have hpeq : p = dag.length := by omega
      subst hpeq
      simpa using hnt_r
  · intro p hp v hpiv
    by_cases hpd : p < dag.length
    · rw [stepPivot_eq_just_pivot hp, List.getElem_append_left hpd,
        ← stepPivot_eq_just_pivot hpd] at hpiv
      rw [List.getElem_append_left hpd]
      exact inv.phi_step p hpd v hpiv
    · have hpeq : p = dag.length := by omega
      subst hpeq
      rw [stepPivot_eq_just_pivot hp] at hpiv
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
        ResJust.pivot_resolve, Option.some.injEq] at hpiv
      subst hpiv
      simpa [huv, hul] using hphi_r
  · intro u p he v hpiv hnt
    by_cases hpd : p < dag.length
    · have hud : u < dag.length := he.1.trans hpd
      have he' : StepEdge dag u p := by
        obtain ⟨hup, _, b, y, hjb | hjb⟩ := he
        · rw [List.getElem_append_left hpd] at hjb; exact ⟨hup, hpd, b, y, Or.inl hjb⟩
        · rw [List.getElem_append_left hpd] at hjb; exact ⟨hup, hpd, b, y, Or.inr hjb⟩
      rw [stepPivot_eq_just_pivot he.right_lt, List.getElem_append_left hpd,
        ← stepPivot_eq_just_pivot hpd] at hpiv
      rw [List.getElem_append_left hud] at hnt
      simpa [List.getElem_append_left hud, List.getElem_append_left hpd] using
        inv.phi_edge u p he' v hpiv hnt
    · have hp : p < (dag ++ [ResStep.mk r (.resolve i j piv)]).length := he.right_lt
      have hpeq : p = dag.length := by omega
      subst hpeq
      have hud : u < dag.length := he.1
      rw [stepPivot_eq_just_pivot he.right_lt] at hpiv
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
        ResJust.pivot_resolve, Option.some.injEq] at hpiv
      subst hpiv
      obtain ⟨_, _, b, y, hjb | hjb⟩ := he
      · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
          ResJust.resolve.injEq] at hjb
        obtain ⟨rfl, _, _⟩ := hjb
        rw [List.getElem_append_left hi] at hnt
        simpa [List.getElem_append_left hi, huv, hul] using hphi_i hnt
      · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
          ResJust.resolve.injEq] at hjb
        obtain ⟨_, rfl, _⟩ := hjb
        rw [List.getElem_append_left hj] at hnt
        simpa [List.getElem_append_left hj, huv, hul] using hphi_j hnt

/-- Lower a single literal `(x, b)` in a lifted clause of `steps₀[k]` from level `L x` down to
target level `t` (`1 ≤ t ≤ L x`) in `L x - t` resolution steps. -/
private theorem lower_one_lit {φ : CNF ℕ} {h : ℕ} {steps₀ : List (ResStep ℕ)}
    (hdist : ∀ i j (hi : i < steps₀.length) (hj : j < steps₀.length),
      Clause.SetEq steps₀[i].clause steps₀[j].clause → i = j)
    (hvars_all : ∀ k (hk : k < steps₀.length), ∀ l ∈ steps₀[k].clause, l.1 ∈ φ.distinctVars)
    (hnt_all : ∀ k (hk : k < steps₀.length), ¬ Clause.IsTautology steps₀[k].clause)
    {k : ℕ} (hk : k < steps₀.length)
    {x : ℕ} {b : Bool} (hxb : (x, b) ∈ steps₀[k].clause)
    {t : ℕ} (ht1 : 1 ≤ t) :
    ∀ (d : ℕ) (dag : List (ResStep ℕ)) (idx : ℕ) (L : ℕ → ℕ),
      LayeredDAGInv φ h steps₀ dag →
      ∀ (hidx : idx < dag.length),
      (∀ l ∈ steps₀[k].clause, 1 ≤ L l.1 ∧ L l.1 ≤ h) →
      L x = t + d →
      (dag[idx]'hidx).clause.toFinset =
        (liftClause φ h L steps₀[k].clause).toFinset →
      ∃ (dag' : List (ResStep ℕ)) (idx' : ℕ) (hlen_ge : dag.length ≤ dag'.length)
          (hidx' : idx' < dag'.length),
        LayeredDAGInv φ h steps₀ dag' ∧
        dag'.length ≤ dag.length + d ∧
        (∀ p (hp : p < dag.length), dag'[p]'(hp.trans_le hlen_ge) = dag[p]) ∧
        (dag'[idx']'hidx').clause.toFinset =
          (liftClause φ h (Function.update L x t) steps₀[k].clause).toFinset := by
  intro d
  induction d with
  | zero =>
    intro dag idx L inv hidx hL hLx hcl
    have hupd : Function.update L x t = L := by
      funext z
      by_cases hzx : z = x
      · subst hzx; simp [hLx]
      · simp [Function.update_of_ne hzx]
    exact ⟨dag, idx, le_rfl, hidx, inv, by omega, fun _ _ => rfl, by rwa [hupd]⟩
  | succ d ih =>
    intro dag idx L inv hidx hL hLx hcl
    have hx_mem : x ∈ φ.distinctVars := hvars_all k hk (x, b) hxb
    have hLx_le : L x ≤ h := (hL (x, b) hxb).2
    let m := t + d
    have hm1 : 1 ≤ m := by omega
    have hm_lt : m < h := by omega
    have hm1_le : m + 1 ≤ h := by omega
    have hLx_eq : L x = m + 1 := by omega
    let L' := Function.update L x m
    have hL' : ∀ l ∈ steps₀[k].clause, 1 ≤ L' l.1 ∧ L' l.1 ≤ h := by
      intro l hl
      by_cases hzx : l.1 = x
      · simp [L', hzx]; omega
      · simp only [L', Function.update_of_ne hzx]; exact hL l hl
    have hne_w : levelVar φ h x m ≠ levelVar φ h x (m + 1) := by
      intro heq
      have := (levelVar_inj hx_mem hx_mem hm1 hm_lt.le (by omega) hm1_le heq).2
      omega
    have hmem_idx : ∀ l, l ∈ dag[idx].clause ↔
        ∃ l₀ ∈ steps₀[k].clause, l = (levelVar φ h l₀.1 (L l₀.1), l₀.2) := by
      intro l
      rw [← List.mem_toFinset, hcl, List.mem_toFinset, liftClause, List.mem_map]
      exact exists_congr fun _ => and_congr_right fun _ => eq_comm
    have hhas : (levelVar φ h x (m + 1), b) ∈ dag[idx].clause :=
      (hmem_idx _).2 ⟨(x, b), hxb, by rw [hLx_eq]⟩
    have hno_opp : (levelVar φ h x (m + 1), !b) ∉ dag[idx].clause := by
      intro hmem
      obtain ⟨⟨v₀, b₀⟩, hl₀, heq⟩ := (hmem_idx _).1 hmem
      have hfst : levelVar φ h x (m + 1) = levelVar φ h v₀ (L v₀) := congrArg Prod.fst heq
      have hsnd : (!b) = b₀ := congrArg Prod.snd heq
      have hv_eq : x = v₀ := (levelVar_inj hx_mem (hvars_all k hk (v₀, b₀) hl₀) (by omega) hm1_le
        (hL (v₀, b₀) hl₀).1 (hL (v₀, b₀) hl₀).2 hfst).1
      subst hv_eq; subst hsnd
      cases b
      · exact hnt_all k hk ⟨x, hl₀, hxb⟩
      · exact hnt_all k hk ⟨x, hxb, hl₀⟩
    have hpol_eq_b : ∀ {l₀ : Literal ℕ}, l₀ ∈ steps₀[k].clause → l₀.1 = x → l₀.2 = b := by
      intro ⟨v₀, b₀⟩ hl₀ hzx
      dsimp only at hzx ⊢; subst v₀
      by_contra hnb
      have hb0 : b₀ = !b := bool_eq_not_of_ne hnb
      subst hb0
      cases b
      · exact hnt_all k hk ⟨x, hl₀, hxb⟩
      · exact hnt_all k hk ⟨x, hxb, hl₀⟩
    have hstep : ∃ (dag₁ : List (ResStep ℕ)) (hlen₁ : dag₁.length = dag.length + 1),
        LayeredDAGInv φ h steps₀ dag₁ ∧
        (∀ p (hp : p < dag.length), dag₁[p]'(by omega) = dag[p]) ∧
        (dag₁[dag.length]'(by omega)).clause.toFinset =
          (liftClause φ h L' steps₀[k].clause).toFinset := by
      have hres_set : ∀ (r : Clause ℕ),
          (∀ l, l ∈ r ↔ (l ∈ dag[idx].clause ∧ l ≠ (levelVar φ h x (m + 1), b)) ∨
            l = (levelVar φ h x m, b)) →
          r.toFinset = (liftClause φ h L' steps₀[k].clause).toFinset := by
        intro r hr
        ext l
        simp only [List.mem_toFinset, hr, hmem_idx, liftClause, List.mem_map]
        constructor
        · rintro (⟨⟨l₀, hl₀, rfl⟩, hne⟩ | rfl)
          · refine ⟨l₀, hl₀, ?_⟩
            by_cases hzx : l₀.1 = x
            · exfalso
              have hbe : l₀.2 = b := hpol_eq_b hl₀ hzx
              apply hne
              rw [hzx, hLx_eq, hbe]
            · simp [L', Function.update_of_ne hzx]
          · exact ⟨(x, b), hxb, by simp [L']⟩
        · rintro ⟨l₀, hl₀, rfl⟩
          by_cases hzx : l₀.1 = x
          · have hbe : l₀.2 = b := hpol_eq_b hl₀ hzx
            exact Or.inr (by simp [L', hzx, hbe])
          · refine Or.inl ⟨⟨l₀, hl₀, by simp [L', Function.update_of_ne hzx]⟩, ?_⟩
            intro heq
            have hfst : levelVar φ h l₀.1 (L' l₀.1) = levelVar φ h x (m + 1) :=
              congrArg Prod.fst heq
            have h1 := (levelVar_inj (hvars_all k hk l₀ hl₀) hx_mem
              (hL' l₀ hl₀).1 (hL' l₀ hl₀).2 (by omega) hm1_le hfst).1
            exact hzx h1
      have hcommon : ∀ (r : Clause ℕ),
          r.toFinset = (liftClause φ h L' steps₀[k].clause).toFinset →
          (¬ Clause.IsTautology (unliftClause φ h r)) ∧
          (byPotential φ h steps₀ r.toFinset x < m + 1) ∧
          (∀ z, byPotential φ h steps₀ r.toFinset z ≤
            byPotential φ h steps₀ dag[idx].clause.toFinset z) ∧
          (m + 1 ≤ byPotential φ h steps₀ dag[idx].clause.toFinset x) := by
        intro r hr
        have hnt_r : ¬ Clause.IsTautology (unliftClause φ h r) := by
          have hunl : (unliftClause φ h r).toFinset = steps₀[k].clause.toFinset := by
            rw [unliftClause_toFinset_congr hr, unliftClause_liftClause (hvars_all k hk) hL']
          rw [isTautology_iff_toFinset hunl]
          exact hnt_all k hk
        have hx_in : x ∈ Clause.vars steps₀[k].clause := Clause.mem_vars.2 ⟨b, hxb⟩
        have hpr := byPotential_liftClause hdist hk (hvars_all k hk) hL' hr
        have hpi := byPotential_liftClause hdist hk (hvars_all k hk) hL hcl
        refine ⟨hnt_r, ?_, ?_, ?_⟩
        · rw [hpr x, ite_eq_left hx_in]; simp [L']
        · intro z
          rw [hpr z, hpi z]
          by_cases hz : z ∈ Clause.vars steps₀[k].clause
          · rw [ite_eq_left hz, ite_eq_left hz]
            by_cases hzx : z = x
            · subst hzx; simp [L', hLx_eq]
            · simp [L', Function.update_of_ne hzx]
          · rw [ite_eq_right hz, ite_eq_right hz]
        · rw [hpi x, ite_eq_left hx_in, hLx_eq]
      cases hb : b
      · subst hb
        obtain ⟨idx2, hidx2, hcl2⟩ := inv.twoClause_pos x hx_mem m hm1 hm_lt
        let r := resolveClause dag[idx2].clause dag[idx].clause (levelVar φ h x (m + 1))
        have hres : IsResolvent dag[idx2].clause dag[idx].clause r (levelVar φ h x (m + 1)) := by
          apply isResolvent_resolveClause
          · simp [hcl2]
          · rw [hcl2]
            simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false, not_or]
            exact ⟨fun h => hne_w h.1.symm, fun h => Bool.noConfusion h.2⟩
          · exact hhas
          · exact hno_opp
        have hr_fin : r.toFinset = (liftClause φ h L' steps₀[k].clause).toFinset := by
          apply hres_set
          intro l
          rw [mem_resolveClause]
          simp only [hcl2, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (⟨rfl | rfl, hne⟩ | ⟨h2, hne⟩)
            · exact Or.inr rfl
            · exact absurd rfl hne
            · exact Or.inl ⟨h2, hne⟩
          · rintro (⟨h2, hne⟩ | rfl)
            · exact Or.inr ⟨h2, hne⟩
            · exact Or.inl ⟨Or.inl rfl, by intro heq; exact hne_w (congrArg Prod.fst heq)⟩
        have h2_taut : Clause.IsTautology (unliftClause φ h dag[idx2].clause) := by
          refine ⟨x, ?_, ?_⟩ <;>
            simp [hcl2, unliftClause, unliftVar_levelVar hx_mem hm1 hm_lt.le,
              unliftVar_levelVar hx_mem (by omega : 1 ≤ m + 1) hm1_le]
        obtain ⟨hnt_r, hphi_r, hmono_r, hlev_r⟩ := hcommon r hr_fin
        have hinv1 := inv.append_resolve hidx2 hidx hx_mem (by omega) hm1_le hres hnt_r hphi_r
          (fun hnt2 => absurd h2_taut hnt2) (fun _ => ⟨hmono_r, hlev_r⟩)
        exact ⟨_, by simp, hinv1, fun p hp => List.getElem_append_left hp, by simpa using hr_fin⟩
      · subst hb
        obtain ⟨idx2, hidx2, hcl2⟩ := inv.twoClause_neg x hx_mem m hm1 hm_lt
        let r := resolveClause dag[idx].clause dag[idx2].clause (levelVar φ h x (m + 1))
        have hres : IsResolvent dag[idx].clause dag[idx2].clause r (levelVar φ h x (m + 1)) := by
          apply isResolvent_resolveClause
          · exact hhas
          · exact hno_opp
          · simp [hcl2]
          · rw [hcl2]
            simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false, not_or]
            exact ⟨fun h => hne_w h.1.symm, fun h => Bool.noConfusion h.2⟩
        have hr_fin : r.toFinset = (liftClause φ h L' steps₀[k].clause).toFinset := by
          apply hres_set
          intro l
          rw [mem_resolveClause]
          simp only [hcl2, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (⟨h1, hne⟩ | ⟨rfl | rfl, hne⟩)
            · exact Or.inl ⟨h1, hne⟩
            · exact Or.inr rfl
            · exact absurd rfl hne
          · rintro (⟨h1, hne⟩ | rfl)
            · exact Or.inl ⟨h1, hne⟩
            · exact Or.inr ⟨Or.inl rfl, by intro heq; exact hne_w (congrArg Prod.fst heq)⟩
        have h2_taut : Clause.IsTautology (unliftClause φ h dag[idx2].clause) := by
          refine ⟨x, ?_, ?_⟩ <;>
            simp [hcl2, unliftClause, unliftVar_levelVar hx_mem hm1 hm_lt.le,
              unliftVar_levelVar hx_mem (by omega : 1 ≤ m + 1) hm1_le]
        obtain ⟨hnt_r, hphi_r, hmono_r, hlev_r⟩ := hcommon r hr_fin
        have hinv1 := inv.append_resolve hidx hidx2 hx_mem (by omega) hm1_le hres hnt_r hphi_r
          (fun _ => ⟨hmono_r, hlev_r⟩) (fun hnt2 => absurd h2_taut hnt2)
        exact ⟨_, by simp, hinv1, fun p hp => List.getElem_append_left hp, by simpa using hr_fin⟩
    obtain ⟨dag₁, hlen₁, inv₁, hpres₁, hcl₁⟩ := hstep
    have hL'x : L' x = t + d := by simp [L', m]
    obtain ⟨dag₂, idx', hlen_ge₂, hidx', inv₂, hlen₂, hpres₂, hcl₂⟩ :=
      ih dag₁ dag.length L' inv₁ (by omega) hL' hL'x hcl₁
    have hupd_eq : Function.update L' x t = Function.update L x t := by
      simp [L', Function.update_idem]
    refine ⟨dag₂, idx', by omega, hidx', inv₂, by omega, fun p hp => ?_,
      by rwa [hupd_eq] at hcl₂⟩
    rw [hpres₂ p (by omega), hpres₁ p hp]

/-- Lower all literals in a deduplicated clause `ls ⊆ steps₀[k].clause` from level map `L₁` down to
target level map `L₂` (`1 ≤ L₂ ≤ L₁`) in at most `ls.length * (h - 1)` steps. -/
private theorem lower_clause_list {φ : CNF ℕ} {h : ℕ} {steps₀ : List (ResStep ℕ)}
    (hdist : ∀ i j (hi : i < steps₀.length) (hj : j < steps₀.length),
      Clause.SetEq steps₀[i].clause steps₀[j].clause → i = j)
    (hvars_all : ∀ k (hk : k < steps₀.length), ∀ l ∈ steps₀[k].clause, l.1 ∈ φ.distinctVars)
    (hnt_all : ∀ k (hk : k < steps₀.length), ¬ Clause.IsTautology steps₀[k].clause)
    {k : ℕ} (hk : k < steps₀.length)
    (L₂ : ℕ → ℕ) :
    ∀ (ls : List (Literal ℕ)) (dag : List (ResStep ℕ)) (idx : ℕ) (L₁ : ℕ → ℕ),
      ls.Nodup →
      (∀ l ∈ ls, l ∈ steps₀[k].clause) →
      LayeredDAGInv φ h steps₀ dag →
      ∀ (hidx : idx < dag.length),
      (∀ l ∈ steps₀[k].clause, 1 ≤ L₁ l.1 ∧ L₁ l.1 ≤ h) →
      (∀ l ∈ ls, 1 ≤ L₂ l.1 ∧ L₂ l.1 ≤ L₁ l.1) →
      (dag[idx]'hidx).clause.toFinset =
        (liftClause φ h L₁ steps₀[k].clause).toFinset →
      ∃ (dag' : List (ResStep ℕ)) (idx' : ℕ) (L' : ℕ → ℕ)
          (hlen_ge : dag.length ≤ dag'.length) (hidx' : idx' < dag'.length),
        LayeredDAGInv φ h steps₀ dag' ∧
        dag'.length ≤ dag.length + ls.length * (h - 1) ∧
        (∀ p (hp : p < dag.length), dag'[p]'(hp.trans_le hlen_ge) = dag[p]) ∧
        (∀ l ∈ ls, L' l.1 = L₂ l.1) ∧
        (∀ z, z ∉ Clause.vars ls → L' z = L₁ z) ∧
        (dag'[idx']'hidx').clause.toFinset =
          (liftClause φ h L' steps₀[k].clause).toFinset := by
  intro ls
  induction ls with
  | nil =>
    intro dag idx L₁ _ _ inv hidx _ _ hcl
    exact ⟨dag, idx, L₁, le_rfl, hidx, inv, by simp, fun _ _ => rfl, by simp, fun _ _ => rfl, hcl⟩
  | cons l rest ih =>
    intro dag idx L₁ hnodup hsub inv hidx hL₁ hL₂ hcl
    rw [List.nodup_cons] at hnodup
    obtain ⟨x, b⟩ := l
    have hxb : (x, b) ∈ steps₀[k].clause := hsub (x, b) List.mem_cons_self
    have hL₂x : 1 ≤ L₂ x ∧ L₂ x ≤ L₁ x := hL₂ (x, b) List.mem_cons_self
    have hL₁x : 1 ≤ L₁ x ∧ L₁ x ≤ h := hL₁ (x, b) hxb
    have hdiff : L₁ x = L₂ x + (L₁ x - L₂ x) := by omega
    obtain ⟨dag₁, idx₁, hlen_ge₁, hidx₁, inv₁, hlen₁, hpres₁, hcl₁⟩ :=
      lower_one_lit hdist hvars_all hnt_all hk hxb hL₂x.1 (L₁ x - L₂ x) dag idx L₁
        inv hidx hL₁ hdiff hcl
    let Lmid := Function.update L₁ x (L₂ x)
    have hx_not_rest : x ∉ Clause.vars rest := by
      intro hmem
      obtain ⟨b', hb'⟩ := Clause.mem_vars.1 hmem
      have hmem_k := hsub (x, b') (List.mem_cons_of_mem _ hb')
      by_cases hbb : b' = b
      · subst hbb; exact hnodup.1 hb'
      · have hne : b' = !b := bool_eq_not_of_ne hbb
        subst hne
        cases b
        · exact hnt_all k hk ⟨x, hmem_k, hxb⟩
        · exact hnt_all k hk ⟨x, hxb, hmem_k⟩
    have hLmid_bnd : ∀ l' ∈ steps₀[k].clause, 1 ≤ Lmid l'.1 ∧ Lmid l'.1 ≤ h := by
      intro l' hl'
      by_cases hzx : l'.1 = x
      · simp [Lmid, hzx]; omega
      · simp only [Lmid, Function.update_of_ne hzx]; exact hL₁ l' hl'
    have hL₂_rest : ∀ l' ∈ rest, 1 ≤ L₂ l'.1 ∧ L₂ l'.1 ≤ Lmid l'.1 := by
      intro l' hl'
      have hne : l'.1 ≠ x := fun hzx => hx_not_rest (Clause.mem_vars.2 ⟨l'.2, hzx ▸ hl'⟩)
      simp only [Lmid, Function.update_of_ne hne]
      exact hL₂ l' (List.mem_cons_of_mem _ hl')
    obtain ⟨dag₂, idx₂, L', hlen_ge₂, hidx₂, inv₂, hlen₂, hpres₂, hL'_rest, hL'_out, hcl₂⟩ :=
      ih dag₁ idx₁ Lmid hnodup.2 (fun l' hl' => hsub l' (List.mem_cons_of_mem _ hl'))
        inv₁ hidx₁ hLmid_bnd hL₂_rest hcl₁
    have hd_le : L₁ x - L₂ x ≤ h - 1 := by omega
    refine ⟨dag₂, idx₂, L', hlen_ge₁.trans hlen_ge₂, hidx₂, inv₂, ?_, fun p hp => ?_, ?_, ?_, hcl₂⟩
    · simp only [List.length_cons, Nat.succ_mul]
      omega
    · rw [hpres₂ p (hp.trans_le hlen_ge₁), hpres₁ p hp]
    · intro l' hl'
      rcases List.mem_cons.1 hl' with rfl | hl''
      · rw [hL'_out x hx_not_rest]; simp [Lmid]
      · exact hL'_rest l' hl''
    · intro z hz
      have hzx : z ≠ x := fun h => hz (Clause.mem_vars.2 ⟨b, h ▸ List.mem_cons_self⟩)
      have hzrest : z ∉ Clause.vars rest := fun h => by
        obtain ⟨b', hb'⟩ := Clause.mem_vars.1 h
        exact hz (Clause.mem_vars.2 ⟨b', List.mem_cons_of_mem _ hb'⟩)
      rw [hL'_out z hzrest]
      simp [Lmid, Function.update_of_ne hzx]

/-- A non-tautological duplicate-free clause whose variables lie in `φ.distinctVars` has at most
`φ.numVars` literals. -/
private theorem length_dedup_le_numVars {φ : CNF ℕ} {c : Clause ℕ}
    (hvars : ∀ l ∈ c, l.1 ∈ φ.distinctVars) (hnt : ¬ Clause.IsTautology c) :
    c.dedup.length ≤ φ.numVars := by
  have hnodup_vars : (c.dedup.map Prod.fst).Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_dedup c)]
    intro ⟨v₁, b₁⟩ hl₁ ⟨v₂, b₂⟩ hl₂ hfst
    dsimp only at hfst
    subst hfst
    have h1 := List.mem_dedup.1 hl₁
    have h2 := List.mem_dedup.1 hl₂
    refine Prod.ext rfl ?_
    by_contra hne
    have hb2 : b₂ = !b₁ := bool_eq_not_of_ne (Ne.symm hne)
    subst hb2
    cases b₁
    · exact hnt ⟨v₁, h2, h1⟩
    · exact hnt ⟨v₁, h1, h2⟩
  calc c.dedup.length = (c.dedup.map Prod.fst).length := (List.length_map _).symm
    _ = (c.dedup.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hnodup_vars).symm
    _ ≤ φ.distinctVars.toFinset.card := Finset.card_le_card fun v hv => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
      exact List.mem_toFinset.2 (hvars l (List.mem_dedup.1 hl))
    _ = φ.distinctVars.length := List.toFinset_card_of_nodup (CNF.nodup_distinctVars φ)
    _ = φ.numVars := CNF.length_distinctVars φ

/-! ### Main Theorem 3.1 -/

/-- **General form of Theorem 3.1 (`thm:regular-effectively-general`)**: given any resolution
refutation of `φ` of size `s` and height at most `h`, there exists a regular resolution refutation
of `bussYolcuFormula φ h` of size at most `max 1 (6 * h * φ.numVars * s)` and height at most
`h * φ.numVars`. -/
theorem exists_regular_refutation_bussYolcuFormula {φ : CNF ℕ} {steps : List (ResStep ℕ)}
    (href : IsResRefutation φ steps) {h : ℕ} (hh : derivationHeight steps ≤ h) :
    ∃ steps' : List (ResStep ℕ),
      IsRegularResRefutation (bussYolcuFormula φ h) steps' ∧
      steps'.length ≤ max 1 (6 * h * φ.numVars * steps.length) ∧
      derivationHeight steps' ≤ h * φ.numVars := by
  classical
  obtain ⟨steps₀, href₀, hlen₀, hheight₀, -, hreach₀⟩ := href.prune
  have hdag₀ : IsResDAG φ steps₀ := href₀.1.1
  have hdist₀ : ∀ i j (hi : i < steps₀.length) (hj : j < steps₀.length),
      Clause.SetEq steps₀[i].clause steps₀[j].clause → i = j := href₀.1.2
  have hpos₀ : 0 < steps₀.length := href₀.2.1
  have hlast₀ : steps₀[steps₀.length - 1].clause = [] := href₀.2.2
  have hh₀ : derivationHeight steps₀ ≤ h := hheight₀.trans hh
  by_cases hdeg : h = 0 ∨ φ.numVars = 0
  · have hnil_mem : [] ∈ φ := by
      have hlast_lt : steps₀.length - 1 < steps₀.length := Nat.sub_lt hpos₀ Nat.one_pos
      obtain ⟨_, hval⟩ := hdag₀ (steps₀.length - 1) hlast_lt
      cases hj : steps₀[steps₀.length - 1].just with
      | init =>
        rw [hj] at hval
        obtain ⟨c, hc, hset⟩ := hval
        have hc_nil : c = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
          have := (hset l).1 hl
          rw [hlast₀] at this
          exact List.not_mem_nil this
        rwa [← hc_nil]
      | resolve i j y =>
        rw [hj] at hval
        obtain ⟨hi, hjk, hres⟩ := hval
        exfalso
        rcases hdeg with rfl | hn0
        · have hnh := (nodeHeight_le_derivationHeight hlast_lt).trans hh₀
          rw [nodeHeight_resolve hlast_lt hj hi hjk] at hnh
          omega
        · have hy_mem : y ∈ φ.distinctVars :=
            CNF.mem_distinctVars.2 (hdag₀.mem_vars_of_mem_clause i (hi.trans hlast_lt) hres.1)
          have hpos_n : 0 < φ.distinctVars.length := List.length_pos_of_mem hy_mem
          rw [CNF.length_distinctVars] at hpos_n
          omega
    let trivialSteps : List (ResStep ℕ) := [⟨[], .init⟩]
    refine ⟨trivialSteps, ⟨⟨⟨?_, ?_⟩, Nat.one_pos, rfl⟩, ?_⟩, by simp [trivialSteps], ?_⟩
    · intro k hk
      have hk0 : k = 0 := by simp [trivialSteps] at hk; omega
      subst hk0
      exact ⟨hk, ⟨[], List.mem_append_left _ hnil_mem, Clause.SetEq.refl []⟩⟩
    · intro i j hi hj _
      simp [trivialSteps] at hi hj; omega
    · intro u v ⟨p, hp⟩ x hu
      have hu_lt := p.left_lt
      have hu0 : u = 0 := by simp [trivialSteps] at hu_lt; omega
      subst hu0
      rw [stepPivot_eq_just_pivot hu_lt] at hu
      simp [trivialSteps] at hu
    · refine derivationHeight_le_iff.2 fun k hk => ?_
      have hk0 : k = 0 := by simp [trivialSteps] at hk; omega
      subst hk0
      rw [nodeHeight_init hk rfl]
      exact Nat.zero_le _
  push Not at hdeg
  obtain ⟨hh_ne, hn_ne⟩ := hdeg
  have hh1 : 1 ≤ h := Nat.pos_of_ne_zero hh_ne
  have hn1 : 1 ≤ φ.numVars := Nat.pos_of_ne_zero hn_ne
  have hnt_all : ∀ k (hk : k < steps₀.length), ¬ Clause.IsTautology steps₀[k].clause := by
    intro k hk
    obtain ⟨p⟩ := hreach₀ k hk
    exact hdag₀.not_isTautology_of_reach p (by rintro ⟨x, h1, -⟩; rw [hlast₀] at h1; cases h1)
  have hvars_all : ∀ k (hk : k < steps₀.length), ∀ l ∈ steps₀[k].clause, l.1 ∈ φ.distinctVars :=
    fun k hk _ hl => CNF.mem_distinctVars.2 (hdag₀.mem_vars_of_mem_clause k hk hl)
  let dag₀ : List (ResStep ℕ) := (addedTwoClauses φ h).map fun c => ⟨c, .init⟩
  have hinv₀ : LayeredDAGInv φ h steps₀ dag₀ := by
    refine LayeredDAGInv.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro k hk
      refine ⟨hk, ?_⟩
      simp only [dag₀, List.getElem_map]
      exact ⟨(addedTwoClauses φ h)[k]'(by simpa [dag₀] using hk),
        List.mem_append_right _ (List.getElem_mem _), Clause.SetEq.refl _⟩
    · intro x hx m hm1 hm2
      have hmem : [(levelVar φ h x m, false), (levelVar φ h x (m + 1), true)] ∈
          addedTwoClauses φ h := by
        rw [addedTwoClauses, List.mem_flatMap]
        refine ⟨x, hx, List.mem_flatMap.2 ⟨m - 1, List.mem_range.2 (by omega), ?_⟩⟩
        have h1 : m - 1 + 1 = m := by omega
        have h2 : m - 1 + 2 = m + 1 := by omega
        simp [h1, h2]
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hmem
      exact ⟨idx, by simpa [dag₀] using hidx, by simp [dag₀, hget]⟩
    · intro x hx m hm1 hm2
      have hmem : [(levelVar φ h x m, true), (levelVar φ h x (m + 1), false)] ∈
          addedTwoClauses φ h := by
        rw [addedTwoClauses, List.mem_flatMap]
        refine ⟨x, hx, List.mem_flatMap.2 ⟨m - 1, List.mem_range.2 (by omega), ?_⟩⟩
        have h1 : m - 1 + 1 = m := by omega
        have h2 : m - 1 + 2 = m + 1 := by omega
        simp [h1, h2]
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hmem
      exact ⟨idx, by simpa [dag₀] using hidx, by simp [dag₀, hget]⟩
    · intro p hp v hpiv
      rw [stepPivot_eq_just_pivot hp] at hpiv; simp [dag₀] at hpiv
    · intro p hp hpiv
      rw [stepPivot_eq_just_pivot hp] at hpiv; simp [dag₀] at hpiv
    · intro p hp v hpiv
      rw [stepPivot_eq_just_pivot hp] at hpiv; simp [dag₀] at hpiv
    · intro u p he v hpiv _
      rw [stepPivot_eq_just_pivot he.right_lt] at hpiv; simp [dag₀] at hpiv
  have hbuild : ∀ (m : ℕ) (hm_le : m ≤ steps₀.length),
      ∃ (dag : List (ResStep ℕ)) (rep : ℕ → ℕ),
        LayeredDAGInv φ h steps₀ dag ∧
        dag.length ≤ 2 * (h - 1) * φ.numVars + m * (2 * (h - 1) * φ.numVars + 1) ∧
        ∀ k (hk : k < m), ∃ hrep : rep k < dag.length,
          (dag[rep k]'hrep).clause.toFinset =
            (liftClause φ h (levelOf steps₀ h k)
              (steps₀[k]'(hk.trans_le hm_le)).clause).toFinset := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨dag₀, fun _ => 0, hinv₀, ?_, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
      simp [dag₀, length_addedTwoClauses]
    | succ m ih =>
      intro hm_le
      have hm_lt : m < steps₀.length := hm_le
      obtain ⟨dag, rep, inv, hlen_dag, hrep⟩ := ih (Nat.le_of_lt hm_lt)
      obtain ⟨_, hval⟩ := hdag₀ m hm_lt
      cases hj : steps₀[m].just with
      | init =>
        rw [hj] at hval
        let dag' := dag ++ [⟨steps₀[m].clause, .init⟩]
        have inv' := inv.append_init hval
        have hlift_self : liftClause φ h (levelOf steps₀ h m) steps₀[m].clause =
            steps₀[m].clause := by
          have h1 : ∀ l : Literal ℕ, (levelVar φ h l.1 (levelOf steps₀ h m l.1), l.2) = l := by
            intro l
            rw [levelOf_init hm_lt hj, levelVar_top]
          exact List.map_id'' h1 steps₀[m].clause
        refine ⟨dag', Function.update rep m dag.length, inv', ?_, fun k hk => ?_⟩
        · simp only [dag', List.length_append, List.length_cons, List.length_nil]
          have hassoc : (h - 1) * φ.numVars + (h - 1) * φ.numVars = 2 * (h - 1) * φ.numVars := by
            rw [← Nat.two_mul, Nat.mul_assoc]
          rw [Nat.succ_mul m]
          omega
        · by_cases hkm : k = m
          · subst hkm
            refine ⟨by simp [dag'], ?_⟩
            simp [dag', hlift_self]
          · have hkl : k < m := by omega
            obtain ⟨hrk, hclk⟩ := hrep k hkl
            refine ⟨by simp [Function.update_of_ne hkm, dag']; omega, ?_⟩
            simpa [Function.update_of_ne hkm, dag', List.getElem_append_left hrk] using hclk
      | resolve i j y =>
        rw [hj] at hval
        obtain ⟨hi_m, hj_m, hres_m⟩ := hval
        have hi_lt : i < steps₀.length := hi_m.trans hm_lt
        have hj_lt : j < steps₀.length := hj_m.trans hm_lt
        have hy_mem : y ∈ φ.distinctVars := hvars_all i hi_lt (y, true) hres_m.1
        obtain ⟨hrep_i, hcl_i⟩ := hrep i hi_m
        obtain ⟨hrep_j, hcl_j⟩ := hrep j hj_m
        have hirreg_i_y : irregCount steps₀ i y < h :=
          irregCount_lt_of_mem_clause hdag₀ hh1 hh₀ hi_lt hres_m.1
        have hirreg_j_y : irregCount steps₀ j y < h :=
          irregCount_lt_of_mem_clause hdag₀ hh1 hh₀ hj_lt hres_m.2.2.1
        have hirreg_m_y : irregCount steps₀ m y =
            1 + max (irregCount steps₀ i y) (irregCount steps₀ j y) := by
          rw [irregCount_resolve hm_lt hj hi_m hj_m, ite_eq_left rfl]
        have hirreg_m_ne : ∀ z, z ≠ y →
            irregCount steps₀ m z = max (irregCount steps₀ i z) (irregCount steps₀ j z) := by
          intro z hzy
          rw [irregCount_resolve hm_lt hj hi_m hj_m, ite_eq_right hzy.symm, Nat.zero_add]
        let plev := levelOf steps₀ h m y + 1
        have hplev1 : 1 ≤ plev := by omega
        have hplev_le_h : plev ≤ h := by
          simp only [plev, levelOf, hirreg_m_y]; omega
        have hplev_le_i : plev ≤ levelOf steps₀ h i y := by
          simp only [plev, levelOf, hirreg_m_y]; omega
        have hplev_le_j : plev ≤ levelOf steps₀ h j y := by
          simp only [plev, levelOf, hirreg_m_y]; omega
        let L_tgt : ℕ → ℕ := fun z => if z = y then plev else levelOf steps₀ h m z
        have hLi_bnd : ∀ l ∈ steps₀[i].clause,
            1 ≤ levelOf steps₀ h i l.1 ∧ levelOf steps₀ h i l.1 ≤ h := fun l hl =>
          ⟨one_le_levelOf_of_mem hdag₀ hh1 hh₀ hi_lt hl, levelOf_le_h _ _ _ _⟩
        have hLtgt_i : ∀ l ∈ steps₀[i].clause.dedup,
            1 ≤ L_tgt l.1 ∧ L_tgt l.1 ≤ levelOf steps₀ h i l.1 := by
          intro l hl
          have hl' := List.mem_dedup.1 hl
          by_cases hly : l.1 = y
          · simp only [L_tgt, hly, ↓reduceIte]; exact ⟨hplev1, hplev_le_i⟩
          · simp only [L_tgt, hly, ↓reduceIte]
            have hlm : l ∈ steps₀[m].clause := (hres_m.2.2.2.2 l).2 (Or.inl ⟨hl', by
              intro heq; exact hly (congrArg Prod.fst heq)⟩)
            refine ⟨one_le_levelOf_of_mem hdag₀ hh1 hh₀ hm_lt hlm, ?_⟩
            simp only [levelOf, hirreg_m_ne l.1 hly]; omega
        obtain ⟨dag₁, idxA, LA, hlen_ge₁, hidxA, inv₁, hlen₁, hpres₁, hLA_in, -, hclA⟩ :=
          lower_clause_list hdist₀ hvars_all hnt_all hi_lt L_tgt steps₀[i].clause.dedup
            dag (rep i) (levelOf steps₀ h i) (List.nodup_dedup _)
            (fun _ hl => List.mem_dedup.1 hl) inv hrep_i hLi_bnd hLtgt_i hcl_i
        have hLA_eq : ∀ l ∈ steps₀[i].clause, LA l.1 = L_tgt l.1 :=
          fun l hl => hLA_in l (List.mem_dedup.2 hl)
        have hclA_tgt : (dag₁[idxA]'hidxA).clause.toFinset =
            (liftClause φ h L_tgt steps₀[i].clause).toFinset := by
          rw [hclA]
          congr 1
          exact List.map_congr_left fun l hl => by rw [hLA_eq l hl]
        have hLj_bnd : ∀ l ∈ steps₀[j].clause,
            1 ≤ levelOf steps₀ h j l.1 ∧ levelOf steps₀ h j l.1 ≤ h := fun l hl =>
          ⟨one_le_levelOf_of_mem hdag₀ hh1 hh₀ hj_lt hl, levelOf_le_h _ _ _ _⟩
        have hLtgt_j : ∀ l ∈ steps₀[j].clause.dedup,
            1 ≤ L_tgt l.1 ∧ L_tgt l.1 ≤ levelOf steps₀ h j l.1 := by
          intro l hl
          have hl' := List.mem_dedup.1 hl
          by_cases hly : l.1 = y
          · simp only [L_tgt, hly, ↓reduceIte]; exact ⟨hplev1, hplev_le_j⟩
          · simp only [L_tgt, hly, ↓reduceIte]
            have hlm : l ∈ steps₀[m].clause := (hres_m.2.2.2.2 l).2 (Or.inr ⟨hl', by
              intro heq; exact hly (congrArg Prod.fst heq)⟩)
            refine ⟨one_le_levelOf_of_mem hdag₀ hh1 hh₀ hm_lt hlm, ?_⟩
            simp only [levelOf, hirreg_m_ne l.1 hly]; omega
        have hrep_j1 : rep j < dag₁.length := hrep_j.trans_le hlen_ge₁
        have hcl_j1 : (dag₁[rep j]'hrep_j1).clause.toFinset =
            (liftClause φ h (levelOf steps₀ h j) steps₀[j].clause).toFinset := by
          rw [hpres₁ (rep j) hrep_j]; exact hcl_j
        obtain ⟨dag₂, idxB, LB, hlen_ge₂, hidxB, inv₂, hlen₂, hpres₂, hLB_in, -, hclB⟩ :=
          lower_clause_list hdist₀ hvars_all hnt_all hj_lt L_tgt steps₀[j].clause.dedup
            dag₁ (rep j) (levelOf steps₀ h j) (List.nodup_dedup _)
            (fun _ hl => List.mem_dedup.1 hl) inv₁ hrep_j1 hLj_bnd hLtgt_j hcl_j1
        have hLB_eq : ∀ l ∈ steps₀[j].clause, LB l.1 = L_tgt l.1 :=
          fun l hl => hLB_in l (List.mem_dedup.2 hl)
        have hclB_tgt : (dag₂[idxB]'hidxB).clause.toFinset =
            (liftClause φ h L_tgt steps₀[j].clause).toFinset := by
          rw [hclB]
          congr 1
          exact List.map_congr_left fun l hl => by rw [hLB_eq l hl]
        have hidxA2 : idxA < dag₂.length := hidxA.trans_le hlen_ge₂
        have hclA_tgt2 : (dag₂[idxA]'hidxA2).clause.toFinset =
            (liftClause φ h L_tgt steps₀[i].clause).toFinset := by
          rw [hpres₂ idxA hidxA]; exact hclA_tgt
        have hLtgt_i_bnd : ∀ l ∈ steps₀[i].clause, 1 ≤ L_tgt l.1 ∧ L_tgt l.1 ≤ h := fun l hl =>
          ⟨(hLtgt_i l (List.mem_dedup.2 hl)).1,
            (hLtgt_i l (List.mem_dedup.2 hl)).2.trans (levelOf_le_h _ _ _ _)⟩
        have hLtgt_j_bnd : ∀ l ∈ steps₀[j].clause, 1 ≤ L_tgt l.1 ∧ L_tgt l.1 ≤ h := fun l hl =>
          ⟨(hLtgt_j l (List.mem_dedup.2 hl)).1,
            (hLtgt_j l (List.mem_dedup.2 hl)).2.trans (levelOf_le_h _ _ _ _)⟩
        have hLm_bnd : ∀ l ∈ steps₀[m].clause,
            1 ≤ levelOf steps₀ h m l.1 ∧ levelOf steps₀ h m l.1 ≤ h := fun l hl =>
          ⟨one_le_levelOf_of_mem hdag₀ hh1 hh₀ hm_lt hl, levelOf_le_h _ _ _ _⟩
        have hmemA : ∀ l, l ∈ (dag₂[idxA]'hidxA2).clause ↔
            ∃ l₀ ∈ steps₀[i].clause, l = (levelVar φ h l₀.1 (L_tgt l₀.1), l₀.2) := by
          intro l
          rw [← List.mem_toFinset, hclA_tgt2, List.mem_toFinset, liftClause, List.mem_map]
          exact exists_congr fun _ => and_congr_right fun _ => eq_comm
        have hmemB : ∀ l, l ∈ (dag₂[idxB]'hidxB).clause ↔
            ∃ l₀ ∈ steps₀[j].clause, l = (levelVar φ h l₀.1 (L_tgt l₀.1), l₀.2) := by
          intro l
          rw [← List.mem_toFinset, hclB_tgt, List.mem_toFinset, liftClause, List.mem_map]
          exact exists_congr fun _ => and_congr_right fun _ => eq_comm
        let r := resolveClause (dag₂[idxA]'hidxA2).clause (dag₂[idxB]'hidxB).clause
          (levelVar φ h y plev)
        have hres_r : IsResolvent (dag₂[idxA]'hidxA2).clause (dag₂[idxB]'hidxB).clause r
            (levelVar φ h y plev) := by
          apply isResolvent_resolveClause
          · exact (hmemA _).2 ⟨(y, true), hres_m.1, by simp [L_tgt]⟩
          · intro hmem
            obtain ⟨⟨v₀, b₀⟩, hl₀, heq⟩ := (hmemA _).1 hmem
            have h1 := (levelVar_inj hy_mem (hvars_all i hi_lt (v₀, b₀) hl₀) hplev1 hplev_le_h
              (hLtgt_i_bnd (v₀, b₀) hl₀).1 (hLtgt_i_bnd (v₀, b₀) hl₀).2 (congrArg Prod.fst heq)).1
            have hb : false = b₀ := congrArg Prod.snd heq
            subst h1; subst hb
            exact hres_m.2.1 hl₀
          · exact (hmemB _).2 ⟨(y, false), hres_m.2.2.1, by simp [L_tgt]⟩
          · intro hmem
            obtain ⟨⟨v₀, b₀⟩, hl₀, heq⟩ := (hmemB _).1 hmem
            have h1 := (levelVar_inj hy_mem (hvars_all j hj_lt (v₀, b₀) hl₀) hplev1 hplev_le_h
              (hLtgt_j_bnd (v₀, b₀) hl₀).1 (hLtgt_j_bnd (v₀, b₀) hl₀).2 (congrArg Prod.fst heq)).1
            have hb : true = b₀ := congrArg Prod.snd heq
            subst h1; subst hb
            exact hres_m.2.2.2.1 hl₀
        have hr_fin : r.toFinset =
            (liftClause φ h (levelOf steps₀ h m) steps₀[m].clause).toFinset := by
          ext l
          simp only [List.mem_toFinset, r, mem_resolveClause, hmemA, hmemB, liftClause,
            List.mem_map]
          constructor
          · rintro (⟨⟨⟨v₀, b₀⟩, hl₀, rfl⟩, hne⟩ | ⟨⟨⟨v₀, b₀⟩, hl₀, rfl⟩, hne⟩)
            · have hly : v₀ ≠ y := by
                intro heq; subst heq
                cases b₀
                · exact hres_m.2.1 hl₀
                · exact hne (by simp [L_tgt])
              refine ⟨(v₀, b₀),
                (hres_m.2.2.2.2 _).2 (Or.inl ⟨hl₀, fun h => hly (congrArg Prod.fst h)⟩),
                by simp [L_tgt, hly]⟩
            · have hly : v₀ ≠ y := by
                intro heq; subst heq
                cases b₀
                · exact hne (by simp [L_tgt])
                · exact hres_m.2.2.2.1 hl₀
              refine ⟨(v₀, b₀),
                (hres_m.2.2.2.2 _).2 (Or.inr ⟨hl₀, fun h => hly (congrArg Prod.fst h)⟩),
                by simp [L_tgt, hly]⟩
          · rintro ⟨l₀, hl₀, rfl⟩
            have hly : l₀.1 ≠ y := fun heq =>
              hres_m.not_mem_vars (Clause.mem_vars.2 ⟨l₀.2, heq ▸ hl₀⟩)
            rcases (hres_m.2.2.2.2 l₀).1 hl₀ with ⟨h1, -⟩ | ⟨h2, -⟩
            · refine Or.inl ⟨⟨l₀, h1, by simp [L_tgt, hly]⟩, fun heq => hly ?_⟩
              exact (levelVar_inj (hvars_all m hm_lt l₀ hl₀) hy_mem
                (hLm_bnd l₀ hl₀).1 (hLm_bnd l₀ hl₀).2 hplev1 hplev_le_h
                (congrArg Prod.fst heq)).1
            · refine Or.inr ⟨⟨l₀, h2, by simp [L_tgt, hly]⟩, fun heq => hly ?_⟩
              exact (levelVar_inj (hvars_all m hm_lt l₀ hl₀) hy_mem
                (hLm_bnd l₀ hl₀).1 (hLm_bnd l₀ hl₀).2 hplev1 hplev_le_h
                (congrArg Prod.fst heq)).1
        have hnt_r : ¬ Clause.IsTautology (unliftClause φ h r) := by
          have hunl : (unliftClause φ h r).toFinset = steps₀[m].clause.toFinset := by
            rw [unliftClause_toFinset_congr hr_fin,
              unliftClause_liftClause (hvars_all m hm_lt) hLm_bnd]
          rw [isTautology_iff_toFinset hunl]
          exact hnt_all m hm_lt
        have hpr := byPotential_liftClause hdist₀ hm_lt (hvars_all m hm_lt) hLm_bnd hr_fin
        have hpA := byPotential_liftClause hdist₀ hi_lt (hvars_all i hi_lt) hLtgt_i_bnd hclA_tgt2
        have hpB := byPotential_liftClause hdist₀ hj_lt (hvars_all j hj_lt) hLtgt_j_bnd hclB_tgt
        have hphi_r : byPotential φ h steps₀ r.toFinset y < plev := by
          rw [hpr y, ite_eq_right hres_m.not_mem_vars]; omega
        have hphi_A : (∀ z, byPotential φ h steps₀ r.toFinset z ≤
              byPotential φ h steps₀ (dag₂[idxA]'hidxA2).clause.toFinset z) ∧
            plev ≤ byPotential φ h steps₀ (dag₂[idxA]'hidxA2).clause.toFinset y := by
          constructor
          · intro z
            rw [hpr z, hpA z]
            by_cases hzy : z = y
            · subst hzy
              rw [ite_eq_right hres_m.not_mem_vars,
                ite_eq_left (Clause.mem_vars.2 ⟨true, hres_m.1⟩)]
              simp [L_tgt]; omega
            · by_cases hzi : z ∈ Clause.vars steps₀[i].clause
              · obtain ⟨bz, hbz⟩ := Clause.mem_vars.1 hzi
                have hzm : z ∈ Clause.vars steps₀[m].clause :=
                  Clause.mem_vars.2 ⟨bz, (hres_m.2.2.2.2 _).2 (Or.inl ⟨hbz, by simp [hzy]⟩)⟩
                rw [ite_eq_left hzm, ite_eq_left hzi]; simp [L_tgt, hzy]
              · rw [ite_eq_right hzi]
                split_ifs <;> simp only [levelOf, hirreg_m_ne z hzy] <;> omega
          · rw [hpA y, ite_eq_left (Clause.mem_vars.2 ⟨true, hres_m.1⟩)]; simp [L_tgt]
        have hphi_B : (∀ z, byPotential φ h steps₀ r.toFinset z ≤
              byPotential φ h steps₀ (dag₂[idxB]'hidxB).clause.toFinset z) ∧
            plev ≤ byPotential φ h steps₀ (dag₂[idxB]'hidxB).clause.toFinset y := by
          constructor
          · intro z
            rw [hpr z, hpB z]
            by_cases hzy : z = y
            · subst hzy
              rw [ite_eq_right hres_m.not_mem_vars,
                ite_eq_left (Clause.mem_vars.2 ⟨false, hres_m.2.2.1⟩)]
              simp [L_tgt]; omega
            · by_cases hzj : z ∈ Clause.vars steps₀[j].clause
              · obtain ⟨bz, hbz⟩ := Clause.mem_vars.1 hzj
                have hzm : z ∈ Clause.vars steps₀[m].clause :=
                  Clause.mem_vars.2 ⟨bz, (hres_m.2.2.2.2 _).2 (Or.inr ⟨hbz, by simp [hzy]⟩)⟩
                rw [ite_eq_left hzm, ite_eq_left hzj]; simp [L_tgt, hzy]
              · rw [ite_eq_right hzj]
                split_ifs <;> simp only [levelOf, hirreg_m_ne z hzy] <;> omega
          · rw [hpB y, ite_eq_left (Clause.mem_vars.2 ⟨false, hres_m.2.2.1⟩)]; simp [L_tgt]
        let dag' := dag₂ ++ [⟨r, .resolve idxA idxB (levelVar φ h y plev)⟩]
        have inv' := inv₂.append_resolve hidxA2 hidxB hy_mem hplev1 hplev_le_h hres_r hnt_r
          hphi_r (fun _ => hphi_A) (fun _ => hphi_B)
        have hdi_le : steps₀[i].clause.dedup.length ≤ φ.numVars :=
          length_dedup_le_numVars (hvars_all i hi_lt) (hnt_all i hi_lt)
        have hdj_le : steps₀[j].clause.dedup.length ≤ φ.numVars :=
          length_dedup_le_numVars (hvars_all j hj_lt) (hnt_all j hj_lt)
        have hm1_le : steps₀[i].clause.dedup.length * (h - 1) ≤ (h - 1) * φ.numVars := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hdi_le
        have hm2_le : steps₀[j].clause.dedup.length * (h - 1) ≤ (h - 1) * φ.numVars := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hdj_le
        refine ⟨dag', Function.update rep m dag₂.length, inv', ?_, fun k hk => ?_⟩
        · simp only [dag', List.length_append, List.length_cons, List.length_nil]
          have hassoc : (h - 1) * φ.numVars + (h - 1) * φ.numVars = 2 * (h - 1) * φ.numVars := by
            rw [← Nat.two_mul, Nat.mul_assoc]
          rw [Nat.succ_mul m]
          omega
        · by_cases hkm : k = m
          · subst hkm
            refine ⟨by simp [dag'], ?_⟩
            simpa [dag'] using hr_fin
          · have hkl : k < m := by omega
            obtain ⟨hrk, hclk⟩ := hrep k hkl
            refine ⟨by simp [Function.update_of_ne hkm, dag']; omega, ?_⟩
            have hget : dag'[rep k]'(by simp [dag']; omega) = dag[rep k]'hrk := by
              rw [List.getElem_append_left (hrk.trans_le (hlen_ge₁.trans hlen_ge₂)),
                hpres₂ (rep k) (hrk.trans_le hlen_ge₁), hpres₁ (rep k) hrk]
            simpa [Function.update_of_ne hkm, hget] using hclk
  obtain ⟨dag, rep, inv, hlen_dag, hrep⟩ := hbuild steps₀.length le_rfl
  have hlast_lt : steps₀.length - 1 < steps₀.length := Nat.sub_lt hpos₀ Nat.one_pos
  obtain ⟨hrep_last, hcl_last⟩ := hrep (steps₀.length - 1) hlast_lt
  have hdag_nil : (dag[rep (steps₀.length - 1)]'hrep_last).clause = [] := by
    rw [hlast₀, liftClause, List.map_nil, List.toFinset_nil, List.toFinset_eq_empty_iff] at hcl_last
    exact hcl_last
  obtain ⟨steps', href', hlen', hstep_map, hedge_map⟩ :=
    inv.isDAG.dedup_refutation hrep_last hdag_nil
  have hreg' : IsRegular steps' := by
    refine isRegular_of_potential (unliftVar φ h) (unliftLev φ h) (byPotential φ h steps₀) ?_ ?_
    · intro k hk v hpiv
      obtain ⟨orig, horig, hcl, hp_eq⟩ := hstep_map k hk
      rw [hcl]
      exact inv.phi_step orig horig v (hp_eq.symm.trans hpiv)
    · intro u v he piv hpiv hu_ne
      obtain ⟨a₀, b₀, he₀, hfin_a, hfin_b, hp_eq⟩ := hedge_map u v he
      have hnt_a : ¬ Clause.IsTautology (unliftClause φ h (dag[a₀]'he₀.left_lt).clause) := by
        obtain ⟨orig_u, horig_u, hcl_u, hpu_eq⟩ := hstep_map u he.left_lt
        have hnt_orig := inv.nonTaut_res orig_u horig_u (by rwa [← hpu_eq])
        have hfin_eq : (dag[a₀]'he₀.left_lt).clause.toFinset = dag[orig_u].clause.toFinset := by
          rw [← hfin_a, hcl_u]
        rw [isTautology_iff_toFinset (unliftClause_toFinset_congr hfin_eq)]
        exact hnt_orig
      have hpe := inv.phi_edge a₀ b₀ he₀ piv (hp_eq.symm.trans hpiv) hnt_a
      rw [hfin_a, hfin_b]
      exact hpe
  let pivSet : Finset ℕ :=
    (φ.distinctVars.flatMap fun x => (List.range h).map fun j => levelVar φ h x (j + 1)).toFinset
  have hpivSet_card : pivSet.card ≤ h * φ.numVars := by
    calc pivSet.card ≤ (φ.distinctVars.flatMap fun x =>
            (List.range h).map fun j => levelVar φ h x (j + 1)).length := List.toFinset_card_le _
      _ = h * φ.numVars := by
        rw [List.length_flatMap]
        simp [List.map_const', List.sum_replicate, CNF.length_distinctVars, Nat.mul_comm]
  have hheight' : derivationHeight steps' ≤ h * φ.numVars := by
    refine (href'.1.1.derivationHeight_le_card_of_regular hreg' (S := pivSet) ?_).trans
      hpivSet_card
    intro k hk v hpiv
    obtain ⟨orig, horig, -, hp_eq⟩ := hstep_map k hk
    obtain ⟨x, hx, m, hm1, hm2, rfl⟩ := inv.pivot_valid orig horig v (hp_eq.symm.trans hpiv)
    rw [List.mem_toFinset, List.mem_flatMap]
    refine ⟨x, hx, List.mem_map.2 ⟨m - 1, List.mem_range.2 (by omega), ?_⟩⟩
    have hm_eq : m - 1 + 1 = m := by omega
    rw [hm_eq]
  have hsize' : steps'.length ≤ max 1 (6 * h * φ.numVars * steps.length) := by
    have hmul1 : (h - 1) * φ.numVars ≤ h * φ.numVars := Nat.mul_le_mul_right _ (Nat.sub_le h 1)
    have hs1 : 1 ≤ steps.length := hpos₀.trans_le hlen₀
    have hhn1 : 1 ≤ h * φ.numVars := Nat.mul_pos hh1 hn1
    have hcalc : 2 * (h - 1) * φ.numVars +
        steps₀.length * (2 * (h - 1) * φ.numVars + 1) ≤ 6 * h * φ.numVars * steps.length := by
      have h1 : 2 * (h - 1) * φ.numVars ≤ 2 * (h * φ.numVars) * steps.length := by
        calc 2 * (h - 1) * φ.numVars = 2 * ((h - 1) * φ.numVars) := by ring
          _ ≤ 2 * (h * φ.numVars) := Nat.mul_le_mul_left 2 hmul1
          _ ≤ 2 * (h * φ.numVars) * steps.length := Nat.le_mul_of_pos_right _ hs1
      have h2 : steps₀.length * (2 * (h - 1) * φ.numVars + 1) ≤
          3 * (h * φ.numVars) * steps.length := by
        have hstep_b : 2 * (h - 1) * φ.numVars + 1 ≤ 3 * (h * φ.numVars) := by
          have : 2 * (h - 1) * φ.numVars = 2 * ((h - 1) * φ.numVars) := by ring
          omega
        calc steps₀.length * (2 * (h - 1) * φ.numVars + 1)
            ≤ steps.length * (3 * (h * φ.numVars)) := Nat.mul_le_mul hlen₀ hstep_b
          _ = 3 * (h * φ.numVars) * steps.length := by ring
      have h3 : 2 * (h * φ.numVars) * steps.length + 3 * (h * φ.numVars) * steps.length ≤
          6 * h * φ.numVars * steps.length := by
        have : 2 * (h * φ.numVars) * steps.length + 3 * (h * φ.numVars) * steps.length =
            5 * h * φ.numVars * steps.length := by ring
        have : 6 * h * φ.numVars * steps.length =
            5 * h * φ.numVars * steps.length + h * φ.numVars * steps.length := by ring
        omega
      omega
    exact ((hlen'.trans hlen_dag).trans hcalc).trans (le_max_right _ _)
  exact ⟨steps', ⟨href', hreg'⟩, hsize', hheight'⟩

/-- **Theorem 3.1 (`thm:regular-effectively-general`, Buss–Yolcu)** — exact size/height form:
for any CNF formula `φ` over `n = φ.numVars` variables with a resolution refutation of size `s` and
height `h ≥ 1`, `bussYolcuFormula φ h` has a regular resolution refutation of size at most
`6 * h * n * s` and height at most `h * n`. -/
theorem theorem_3_1 {φ : CNF ℕ} {steps : List (ResStep ℕ)}
    (href : IsResRefutation φ steps) (hh : 1 ≤ derivationHeight steps) :
    ∃ steps' : List (ResStep ℕ),
      IsRegularResRefutation (bussYolcuFormula φ (derivationHeight steps)) steps' ∧
      steps'.length ≤ 6 * derivationHeight steps * φ.numVars * steps.length ∧
      derivationHeight steps' ≤ derivationHeight steps * φ.numVars := by
  obtain ⟨steps', hreg', hsize', hheight'⟩ :=
    exists_regular_refutation_bussYolcuFormula href le_rfl
  have hn1 : 1 ≤ φ.numVars := by
    by_contra h0
    have hn0 : φ.numVars = 0 := by omega
    have hdh0 : derivationHeight steps ≤ 0 := by
      refine derivationHeight_le_iff.2 fun k hk => ?_
      obtain ⟨_, hval⟩ := href.1.1 k hk
      cases hj : steps[k].just with
      | init => rw [nodeHeight_init hk hj]
      | resolve i j y =>
        rw [hj] at hval
        obtain ⟨hi, _, hres⟩ := hval
        have hy : y ∈ φ.distinctVars :=
          CNF.mem_distinctVars.2 (href.1.1.mem_vars_of_mem_clause i (hi.trans hk) hres.1)
        have hpos : 0 < φ.distinctVars.length := List.length_pos_of_mem hy
        rw [CNF.length_distinctVars] at hpos
        omega
    omega
  have hs1 : 1 ≤ steps.length := href.2.1
  have hprod : 1 ≤ 6 * derivationHeight steps * φ.numVars * steps.length := by
    have h1 : 1 ≤ derivationHeight steps * φ.numVars := Nat.mul_pos hh hn1
    have h2 : 1 ≤ derivationHeight steps * φ.numVars * steps.length := Nat.mul_pos h1 hs1
    calc 1 ≤ 1 * (derivationHeight steps * φ.numVars * steps.length) := by omega
      _ ≤ 6 * (derivationHeight steps * φ.numVars * steps.length) :=
        Nat.mul_le_mul_right _ (by decide)
      _ = 6 * derivationHeight steps * φ.numVars * steps.length := by ring
  rw [max_eq_right hprod] at hsize'
  exact ⟨steps', hreg', hsize', hheight'⟩

end Papers.arxiv_2402_15871
