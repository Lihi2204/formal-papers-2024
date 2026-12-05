module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -P. Allouche, J. -Y. Yao, "Opacity
   complexity of automatic sequences. The general case", arXiv:2404.13601 (v1),
   https://arxiv.org/abs/2404.13601. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Automata.Substitution
public import PaperLib.Computability.AutomaticSequence.Basic
public import Papers.arxiv_2404_13601.Words

import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finite $k$-Automata, Paths, Homomorphisms, and Factors (`arXiv:2404.13601`)

Accessibility, induced state and output word maps, directed edge paths, homomorphisms, factors,
and isomorphisms of finite $k$-automata under standard Lean axioms for J. -P. Allouche and
J. -Y. Yao, *Opacity complexity of automatic sequences. The general case* (`arXiv:2404.13601v1`,
Sections 1–2).

## Main declarations

- `Papers.arxiv_2404_13601.IsAccessibleFrom`, `IsAccessible`, `IsStrictlyAccessible`:
  state reachability and strong connectivity on `TauCeti.DFAO`, bridged to `TauCeti.DFAO.reachable`.
- `Papers.arxiv_2404_13601.runFin`, `runInf`, `evalWord`, `computeWord`, `prefixOutputWord`:
  induced state and output word maps $\mathscr{A} : \widehat{\Sigma}_k \to \widehat{S}$ and
  $(\mathscr{A}, o) : \widehat{\Sigma}_k \to \widehat{Y}$.
- `Papers.arxiv_2404_13601.pathFin`, `pathInf`, `pathWord`: directed edge paths
  $\mathfrak{p}_\eta$ issued from the initial state.
- `Papers.arxiv_2404_13601.AutomatonHom`, `IsFactor`, `AutomatonIso`, `DFAOIso`: homomorphisms,
  factors, and isomorphisms of finite $k$-automata (with and without output).

## Source correspondence

- Section 1 (`\label{eq0}`, pp. 2–3, lines 136–198): `IsAccessibleFrom`, `IsAccessible`,
  `IsStrictlyAccessible`, `runFin`, `runInf`, `evalWord`, `computeWord`, `prefixOutputWord`,
  `pathFin`, `pathInf`, `pathWord`.
- Section 2 (pp. 4–5, lines 342–378): `AutomatonHom`, `IsFactor`, `AutomatonIso`, `DFAOIso`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2404_13601

/-! ### Accessibility and strict accessibility -/

section Accessibility

/-- State `s` is accessible from state `r` in `M` if `M.evalFrom r w = s` for some word `w`. -/
def IsAccessibleFrom {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) (r s : S) : Prop :=
  ∃ w : List (Fin k), M.evalFrom r w = s

/-- Unfolded definition of `IsAccessibleFrom`. -/
theorem isAccessibleFrom_def {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) (r s : S) :
    IsAccessibleFrom M r s = ∃ w : List (Fin k), M.evalFrom r w = s := by rfl

@[simp, grind =]
theorem isAccessibleFrom_iff {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) (r s : S) :
    IsAccessibleFrom M r s ↔ ∃ w : List (Fin k), M.evalFrom r w = s := by rfl

/-- Every state is accessible from itself via the empty word. -/
theorem IsAccessibleFrom.refl {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) (s : S) :
    IsAccessibleFrom M s s := ⟨[], M.evalFrom_nil s⟩

/-- Transitivity of state accessibility. -/
theorem IsAccessibleFrom.trans {k : ℕ} {S Δ : Type*} {M : TauCeti.DFAO (Fin k) S Δ}
    {r s q : S} (hrs : IsAccessibleFrom M r s) (hsq : IsAccessibleFrom M s q) :
    IsAccessibleFrom M r q := by
  obtain ⟨w₁, rfl⟩ := isAccessibleFrom_iff M r s |>.mp hrs
  obtain ⟨w₂, rfl⟩ := isAccessibleFrom_iff M _ q |>.mp hsq
  exact (isAccessibleFrom_iff M r _).mpr ⟨w₁ ++ w₂, M.evalFrom_append r w₁ w₂⟩

/-- An automaton `M` is accessible if every state is accessible from `M.start`. -/
def IsAccessible {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) : Prop :=
  ∀ s : S, IsAccessibleFrom M M.start s

/-- Unfolded definition of `IsAccessible`. -/
theorem isAccessible_def {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) :
    IsAccessible M = ∀ s : S, IsAccessibleFrom M M.start s := by rfl

@[simp, grind =]
theorem isAccessible_iff {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) :
    IsAccessible M ↔ ∀ s : S, ∃ w : List (Fin k), M.eval w = s := by
  simp [isAccessible_def, TauCeti.DFAO.eval_eq_evalFrom]

/-- `IsAccessible M` holds if and only if `M.reachable = Set.univ`. -/
theorem isAccessible_iff_reachable_eq_univ {k : ℕ} {S Δ : Type*}
    (M : TauCeti.DFAO (Fin k) S Δ) : IsAccessible M ↔ M.reachable = Set.univ := by
  rw [isAccessible_iff, Set.eq_univ_iff_forall]
  simp [TauCeti.DFAO.mem_reachable_iff]

/-- Restricting any automaton `M` to `M.reachable` yields an accessible automaton. -/
theorem isAccessible_restrictReachable {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) :
    IsAccessible M.restrictReachable := by
  rw [isAccessible_iff]
  rintro ⟨s, hs⟩
  obtain ⟨w, rfl⟩ := M.mem_reachable_iff.mp hs
  exact ⟨w, Subtype.ext (M.coe_eval_restrictReachable w)⟩

private theorem evalFrom_mk_eq {k : ℕ} {S Δ Δ' : Type*} (M : TauCeti.DFAO (Fin k) S Δ)
    (o : S → Δ') (s : S) (w : List (Fin k)) :
    (⟨M.step, M.start, o⟩ : TauCeti.DFAO (Fin k) S Δ').evalFrom s w = M.evalFrom s w := by
  induction w generalizing s with
  | nil => simp
  | cons a w ih => simp [ih]

private theorem eval_mk_eq {k : ℕ} {S Δ Δ' : Type*} (M : TauCeti.DFAO (Fin k) S Δ)
    (o : S → Δ') (w : List (Fin k)) :
    (⟨M.step, M.start, o⟩ : TauCeti.DFAO (Fin k) S Δ').eval w = M.eval w := by
  rw [TauCeti.DFAO.eval_eq_evalFrom, TauCeti.DFAO.eval_eq_evalFrom, evalFrom_mk_eq]

/-- Changing the output map preserves `IsAccessible`. -/
theorem isAccessible_mk_iff {k : ℕ} {S Δ Δ' : Type*} (M : TauCeti.DFAO (Fin k) S Δ)
    (o : S → Δ') : IsAccessible (⟨M.step, M.start, o⟩ : TauCeti.DFAO (Fin k) S Δ') ↔
      IsAccessible M := by
  simp [eval_mk_eq]

/-- An automaton `M` is strictly accessible (strongly connected) if every state is accessible from
every other state. -/
def IsStrictlyAccessible {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) : Prop :=
  ∀ r s : S, IsAccessibleFrom M r s

/-- Unfolded definition of `IsStrictlyAccessible`. -/
theorem isStrictlyAccessible_def {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) :
    IsStrictlyAccessible M = ∀ r s : S, IsAccessibleFrom M r s := by rfl

@[simp, grind =]
theorem isStrictlyAccessible_iff {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) :
    IsStrictlyAccessible M ↔ ∀ r s : S, ∃ w : List (Fin k), M.evalFrom r w = s := by
  simp [isStrictlyAccessible_def]

theorem IsStrictlyAccessible.isAccessible {k : ℕ} {S Δ : Type*}
    {M : TauCeti.DFAO (Fin k) S Δ} (h : IsStrictlyAccessible M) : IsAccessible M := by
  rw [isAccessible_def]
  rw [isStrictlyAccessible_def] at h
  exact fun s ↦ h M.start s

end Accessibility

/-! ### Runs, word maps, and directed edge paths -/

section RunsAndPaths

/-- The state sequence $(\mathscr{A}\eta)(m) = t(i_0, \eta[0, m])$ ($0 \le m < |\eta|$) induced by a
finite word `η : List (Fin k)`. -/
def runFin {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) (η : List (Fin k)) : List S :=
  (List.range η.length).map fun m ↦ M.eval (η.take (m + 1))

/-- Unfolded definition of `runFin`. -/
theorem runFin_def {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) (η : List (Fin k)) :
    runFin M η = (List.range η.length).map fun m ↦ M.eval (η.take (m + 1)) := by rfl

@[simp, grind =]
theorem length_runFin {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) (η : List (Fin k)) :
    (runFin M η).length = η.length := by
  simp [runFin_def]

@[simp, grind =]
theorem runFin_nil {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) :
    runFin M [] = [] := by
  simp [runFin_def]

@[simp, grind =]
theorem getElem?_runFin {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ)
    (η : List (Fin k)) (m : ℕ) :
    (runFin M η)[m]? = if m < η.length then some (M.eval (η.take (m + 1))) else none := by
  by_cases hm : m < η.length <;> simp [runFin_def, hm]

/-- The infinite state sequence $(\mathscr{A}\sigma)(m) = t(i_0, \sigma[0, m])$ ($m \in \mathbb{N}$)
induced by an infinite word $\sigma : \mathbb{N} \to \mathrm{Fin}\ k$. -/
def runInf {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) (σ : ℕ → Fin k) (m : ℕ) : S :=
  M.eval ((List.range (m + 1)).map σ)

/-- Unfolded definition of `runInf`. -/
theorem runInf_def {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) (σ : ℕ → Fin k) :
    runInf M σ = fun m ↦ M.eval ((List.range (m + 1)).map σ) := by rfl

theorem runInf_apply {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) (σ : ℕ → Fin k)
    (m : ℕ) : runInf M σ m = M.eval ((List.range (m + 1)).map σ) := by rfl

@[simp, grind =]
theorem runInf_zero {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) (σ : ℕ → Fin k) :
    runInf M σ 0 = M.step M.start (σ 0) := by
  simp [runInf_apply, List.range_succ]

@[simp, grind =]
theorem runInf_succ {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) (σ : ℕ → Fin k)
    (m : ℕ) : runInf M σ (m + 1) = M.step (runInf M σ m) (σ (m + 1)) := by
  rw [runInf_apply, List.range_succ, List.map_append, List.map_singleton, M.eval_append_singleton,
    ← runInf_apply]

@[simp, grind =]
theorem runInf_mk {k : ℕ} {S Δ Δ' : Type*} (M : TauCeti.DFAO (Fin k) S Δ) (o : S → Δ')
    (σ : ℕ → Fin k) :
    runInf (⟨M.step, M.start, o⟩ : TauCeti.DFAO (Fin k) S Δ') σ = runInf M σ := by
  funext m
  rw [runInf_apply, runInf_apply, eval_mk_eq]

/-- `runInf M σ` agrees with `M.eval (η.take (m + 1))` on every finite prefix `η` of `σ`. -/
theorem runInf_eq_eval_take {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ)
    (σ : ℕ → Fin k) {η : List (Fin k)} {m : ℕ} (hprefix : ∀ j ≤ m, some (σ j) = η[j]?) :
    m < η.length ∧ runInf M σ m = M.eval (η.take (m + 1)) := by
  have hm : m < η.length := by
    have hm0 := hprefix m le_rfl
    by_contra hnot
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hnot)] at hm0
    cases hm0
  refine ⟨hm, ?_⟩
  rw [runInf_apply]
  congr 1
  refine List.ext_getElem? fun j ↦ ?_
  rw [List.getElem?_take]
  split_ifs with hj
  · have hj_le : j ≤ m := Nat.lt_succ_iff.mp hj
    have hj_len : j < η.length := lt_of_le_of_lt hj_le hm
    rw [List.getElem?_map, List.getElem?_range hj]
    simp only [Option.map_some]
    rw [hprefix j hj_le, List.getElem?_eq_getElem hj_len]
  · rw [List.getElem?_map, List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hj)]
    rfl

/-- The induced map $\mathscr{A} : \widehat{\Sigma}_k \to \widehat{S}$ on `Word (Fin k)`. -/
def evalWord {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) : Word (Fin k) → Word S
  | Word.fin η => Word.fin (runFin M η)
  | Word.inf σ => Word.inf (runInf M σ)

/-- Unfolded definition of `evalWord`. -/
theorem evalWord_def {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) (w : Word (Fin k)) :
    evalWord M w = match w with
      | Word.fin η => Word.fin (runFin M η)
      | Word.inf σ => Word.inf (runInf M σ) := by
  cases w <;> rfl

@[simp, grind =]
theorem evalWord_fin {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) (η : List (Fin k)) :
    evalWord M (Word.fin η) = Word.fin (runFin M η) := by rfl

@[simp, grind =]
theorem evalWord_inf {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) (σ : ℕ → Fin k) :
    evalWord M (Word.inf σ) = Word.inf (runInf M σ) := by rfl

/-- The finite output word $(\mathscr{A}, o)(\eta) \in Y^{|\eta|}$ of length $|\eta|$. -/
def prefixOutputWord {k : ℕ} {S Y : Type*} (M : TauCeti.DFAO (Fin k) S Y)
    (η : List (Fin k)) : List Y :=
  (runFin M η).map M.output

/-- Unfolded definition of `prefixOutputWord`. -/
theorem prefixOutputWord_def {k : ℕ} {S Y : Type*} (M : TauCeti.DFAO (Fin k) S Y)
    (η : List (Fin k)) : prefixOutputWord M η = (runFin M η).map M.output := by rfl

@[simp, grind =]
theorem length_prefixOutputWord {k : ℕ} {S Y : Type*} (M : TauCeti.DFAO (Fin k) S Y)
    (η : List (Fin k)) : (prefixOutputWord M η).length = η.length := by
  simp [prefixOutputWord_def]

@[simp, grind =]
theorem prefixOutputWord_nil {k : ℕ} {S Y : Type*} (M : TauCeti.DFAO (Fin k) S Y) :
    prefixOutputWord M [] = [] := by
  simp [prefixOutputWord_def]

@[simp, grind =]
theorem getElem?_prefixOutputWord {k : ℕ} {S Y : Type*} (M : TauCeti.DFAO (Fin k) S Y)
    (η : List (Fin k)) (m : ℕ) :
    (prefixOutputWord M η)[m]? =
      if m < η.length then some (M.output (M.eval (η.take (m + 1)))) else none := by
  rw [prefixOutputWord_def, List.getElem?_map, getElem?_runFin]
  split_ifs <;> rfl

/-- The induced output word map $(\mathscr{A}, o) : \widehat{\Sigma}_k \to \widehat{Y}$ on
`Word (Fin k)`. -/
def computeWord {k : ℕ} {S Y : Type*} (M : TauCeti.DFAO (Fin k) S Y) : Word (Fin k) → Word Y
  | Word.fin η => Word.fin (prefixOutputWord M η)
  | Word.inf σ => Word.inf (M.output ∘ runInf M σ)

/-- Unfolded definition of `computeWord`. -/
theorem computeWord_def {k : ℕ} {S Y : Type*} (M : TauCeti.DFAO (Fin k) S Y) (w : Word (Fin k)) :
    computeWord M w = match w with
      | Word.fin η => Word.fin (prefixOutputWord M η)
      | Word.inf σ => Word.inf (M.output ∘ runInf M σ) := by
  cases w <;> rfl

@[simp, grind =]
theorem computeWord_fin {k : ℕ} {S Y : Type*} (M : TauCeti.DFAO (Fin k) S Y)
    (η : List (Fin k)) :
    computeWord M (Word.fin η) = Word.fin (prefixOutputWord M η) := by rfl

@[simp, grind =]
theorem computeWord_inf {k : ℕ} {S Y : Type*} (M : TauCeti.DFAO (Fin k) S Y)
    (σ : ℕ → Fin k) :
    computeWord M (Word.inf σ) = Word.inf (M.output ∘ runInf M σ) := by rfl

/-- The finite directed path $\mathfrak{p}_\eta$ of edges
$(s, \sigma, t(s, \sigma)) \in S \times \Sigma_k \times S$ determined by `η : List (Fin k)`
starting from `M.start`. -/
def pathFin {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) (η : List (Fin k)) :
    List (S × Fin k × S) :=
  List.ofFn fun j : Fin η.length ↦
    (M.eval (η.take j.1), η[j.1], M.eval (η.take (j.1 + 1)))

/-- Unfolded definition of `pathFin`. -/
theorem pathFin_def {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) (η : List (Fin k)) :
    pathFin M η = List.ofFn fun j : Fin η.length ↦
      (M.eval (η.take j.1), η[j.1], M.eval (η.take (j.1 + 1))) := by rfl

@[simp, grind =]
theorem length_pathFin {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) (η : List (Fin k)) :
    (pathFin M η).length = η.length := by
  simp [pathFin_def]

@[simp, grind =]
theorem pathFin_nil {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) :
    pathFin M [] = [] := by
  simp [pathFin_def]

@[simp, grind =]
theorem getElem?_pathFin {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ)
    (η : List (Fin k)) (j : ℕ) :
    (pathFin M η)[j]? =
      if h : j < η.length then
        some (M.eval (η.take j), η[j], M.eval (η.take (j + 1)))
      else none := by
  rw [pathFin_def, List.getElem?_ofFn]

/-- Each edge in `pathFin M η` has endpoint `M.step r a` where `r` is its starting state and `a` is
its label. -/
theorem step_eq_of_mem_pathFin {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ)
    {η : List (Fin k)} {r s : S} {a : Fin k} (he : (r, a, s) ∈ pathFin M η) :
    M.step r a = s := by
  rw [pathFin_def, List.mem_ofFn] at he
  obtain ⟨⟨j, hj⟩, heq⟩ := he
  rcases Prod.mk.inj heq with ⟨rfl, heq'⟩
  rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
  rw [List.take_succ_eq_append_getElem hj, M.eval_append_singleton]

/-- The infinite directed path $\mathfrak{p}_\sigma : \mathbb{N} \to S \times \Sigma_k \times S$
determined by an infinite word `σ : ℕ → Fin k`. -/
def pathInf {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) (σ : ℕ → Fin k) (j : ℕ) :
    S × Fin k × S :=
  (M.eval ((List.range j).map σ), σ j, runInf M σ j)

/-- Unfolded definition of `pathInf`. -/
theorem pathInf_def {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) (σ : ℕ → Fin k)
    (j : ℕ) : pathInf M σ j = (M.eval ((List.range j).map σ), σ j, runInf M σ j) := by rfl

/-- The finite or infinite path $\mathfrak{p}_\eta \in \widehat{S \times \Sigma_k \times S}$
determined by any word `w : Word (Fin k)`. -/
def pathWord {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) :
    Word (Fin k) → Word (S × Fin k × S)
  | Word.fin η => Word.fin (pathFin M η)
  | Word.inf σ => Word.inf (pathInf M σ)

/-- Unfolded definition of `pathWord`. -/
theorem pathWord_def {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) (w : Word (Fin k)) :
    pathWord M w = match w with
      | Word.fin η => Word.fin (pathFin M η)
      | Word.inf σ => Word.inf (pathInf M σ) := by
  cases w <;> rfl

@[simp, grind =]
theorem pathWord_fin {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) (η : List (Fin k)) :
    pathWord M (Word.fin η) = Word.fin (pathFin M η) := by rfl

@[simp, grind =]
theorem pathWord_inf {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) (σ : ℕ → Fin k) :
    pathWord M (Word.inf σ) = Word.inf (pathInf M σ) := by rfl

end RunsAndPaths

/-! ### Homomorphisms, factors, and isomorphisms -/

section Morphisms

/-- A $k$-automaton homomorphism $\lambda : \mathscr{A} \to \mathscr{A}'$ preserving the initial
state and transition function. -/
@[ext]
structure AutomatonHom {k : ℕ} {S S' Δ Δ' : Type*}
    (M : TauCeti.DFAO (Fin k) S Δ) (M' : TauCeti.DFAO (Fin k) S' Δ') where
  /-- The underlying map on states. -/
  toFun : S → S'
  /-- Preservation of the initial state. -/
  map_start' : toFun M.start = M'.start
  /-- Equivariance with respect to single-letter transitions. -/
  map_step' : ∀ (s : S) (a : Fin k), toFun (M.step s a) = M'.step (toFun s) a

namespace AutomatonHom

section

variable {k : ℕ} {S S' S'' Δ Δ' Δ'' : Type*}
  {M : TauCeti.DFAO (Fin k) S Δ} {M' : TauCeti.DFAO (Fin k) S' Δ'}
  {M'' : TauCeti.DFAO (Fin k) S'' Δ''}

/-- `FunLike` instance viewing an `AutomatonHom` as a map on state spaces. -/
instance instFunLike : FunLike (AutomatonHom M M') S S' where
  coe := AutomatonHom.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

@[simp, grind =]
theorem map_start (φ : AutomatonHom M M') : φ M.start = M'.start := φ.map_start'

@[simp, grind =]
theorem map_step (φ : AutomatonHom M M') (s : S) (a : Fin k) :
    φ (M.step s a) = M'.step (φ s) a := φ.map_step' s a

@[simp, grind =]
theorem map_evalFrom (φ : AutomatonHom M M') (s : S) (w : List (Fin k)) :
    φ (M.evalFrom s w) = M'.evalFrom (φ s) w := by
  induction w generalizing s with
  | nil => simp
  | cons a w ih => simp [ih]

@[simp, grind =]
theorem map_eval (φ : AutomatonHom M M') (w : List (Fin k)) :
    φ (M.eval w) = M'.eval w := by
  rw [TauCeti.DFAO.eval_eq_evalFrom, TauCeti.DFAO.eval_eq_evalFrom, map_evalFrom, map_start]

@[simp, grind =]
theorem runInf_comp (φ : AutomatonHom M M') (σ : ℕ → Fin k) (m : ℕ) :
    φ (runInf M σ m) = runInf M' σ m := by
  rw [runInf_apply, runInf_apply, map_eval]

/-- The identity homomorphism on `M`. -/
def id (M : TauCeti.DFAO (Fin k) S Δ) : AutomatonHom M M where
  toFun := _root_.id
  map_start' := rfl
  map_step' _ _ := rfl

@[simp, grind =]
theorem id_apply (M : TauCeti.DFAO (Fin k) S Δ) (s : S) : id M s = s := by rfl

/-- Composition of automaton homomorphisms. -/
def comp (ψ : AutomatonHom M' M'') (φ : AutomatonHom M M') : AutomatonHom M M'' where
  toFun := ψ ∘ φ
  map_start' := by simp
  map_step' s a := by simp

@[simp, grind =]
theorem comp_apply (ψ : AutomatonHom M' M'') (φ : AutomatonHom M M') (s : S) :
    comp ψ φ s = ψ (φ s) := by rfl

/-- If `M'` is accessible, every automaton homomorphism into `M'` is surjective. -/
theorem surjective_of_isAccessible (φ : AutomatonHom M M') (hM' : IsAccessible M') :
    Function.Surjective φ := by
  intro s'
  obtain ⟨w, hw⟩ := (isAccessible_iff M').mp hM' s'
  exact ⟨M.eval w, (φ.map_eval w).trans hw⟩

/-- Surjective automaton homomorphisms preserve accessibility. -/
theorem isAccessible_of_surjective (φ : AutomatonHom M M') (hsurj : Function.Surjective φ)
    (hM : IsAccessible M) : IsAccessible M' := by
  rw [isAccessible_iff]
  intro s'
  obtain ⟨s, rfl⟩ := hsurj s'
  obtain ⟨w, rfl⟩ := (isAccessible_iff M).mp hM s
  exact ⟨w, (φ.map_eval w).symm⟩

end

end AutomatonHom

/-- Automaton `M'` is a factor of `M` if there is a surjective automaton homomorphism from `M` onto
`M'`. -/
def IsFactor {k : ℕ} {S S' Δ Δ' : Type*}
    (M' : TauCeti.DFAO (Fin k) S' Δ') (M : TauCeti.DFAO (Fin k) S Δ) : Prop :=
  ∃ φ : AutomatonHom M M', Function.Surjective φ

/-- Unfolded definition of `IsFactor`. -/
theorem isFactor_def {k : ℕ} {S S' Δ Δ' : Type*}
    (M' : TauCeti.DFAO (Fin k) S' Δ') (M : TauCeti.DFAO (Fin k) S Δ) :
    IsFactor M' M = ∃ φ : AutomatonHom M M', Function.Surjective φ := by rfl

@[simp, grind =]
theorem isFactor_iff {k : ℕ} {S S' Δ Δ' : Type*}
    (M' : TauCeti.DFAO (Fin k) S' Δ') (M : TauCeti.DFAO (Fin k) S Δ) :
    IsFactor M' M ↔ ∃ φ : AutomatonHom M M', Function.Surjective φ := by rfl

/-- Every automaton is a factor of itself. -/
theorem IsFactor.refl {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) : IsFactor M M :=
  (isFactor_iff M M).mpr ⟨AutomatonHom.id M, Function.surjective_id⟩

/-- Transitivity of the automaton factor relation. -/
theorem IsFactor.trans {k : ℕ} {S₁ S₂ S₃ Δ₁ Δ₂ Δ₃ : Type*}
    {M₁ : TauCeti.DFAO (Fin k) S₁ Δ₁} {M₂ : TauCeti.DFAO (Fin k) S₂ Δ₂}
    {M₃ : TauCeti.DFAO (Fin k) S₃ Δ₃} (h₁₂ : IsFactor M₁ M₂) (h₂₃ : IsFactor M₂ M₃) :
    IsFactor M₁ M₃ := by
  obtain ⟨φ₁₂, hsurj₁₂⟩ := (isFactor_iff M₁ M₂).mp h₁₂
  obtain ⟨φ₂₃, hsurj₂₃⟩ := (isFactor_iff M₂ M₃).mp h₂₃
  exact (isFactor_iff M₁ M₃).mpr ⟨φ₁₂.comp φ₂₃, hsurj₁₂.comp hsurj₂₃⟩

/-- Any factor of an accessible automaton is accessible. -/
theorem IsFactor.isAccessible {k : ℕ} {S S' Δ Δ' : Type*}
    {M' : TauCeti.DFAO (Fin k) S' Δ'} {M : TauCeti.DFAO (Fin k) S Δ}
    (hfac : IsFactor M' M) (hM : IsAccessible M) : IsAccessible M' := by
  obtain ⟨φ, hsurj⟩ := (isFactor_iff M' M).mp hfac
  exact φ.isAccessible_of_surjective hsurj hM

/-- A factor of a finite automaton has at most as many states as the covering automaton. -/
theorem IsFactor.natCard_le {k : ℕ} {S S' Δ Δ' : Type*} [Finite S]
    {M' : TauCeti.DFAO (Fin k) S' Δ'} {M : TauCeti.DFAO (Fin k) S Δ}
    (hfac : IsFactor M' M) : Nat.card S' ≤ Nat.card S := by
  obtain ⟨φ, hsurj⟩ := (isFactor_iff M' M).mp hfac
  exact Nat.card_le_card_of_surjective φ hsurj

/-- A $k$-automaton isomorphism $\mathscr{A} \simeq \mathscr{A}'$ between the underlying automata
without output. -/
@[ext]
structure AutomatonIso {k : ℕ} {S S' Δ Δ' : Type*}
    (M : TauCeti.DFAO (Fin k) S Δ) (M' : TauCeti.DFAO (Fin k) S' Δ') where
  /-- The underlying state equivalence. -/
  toEquiv : S ≃ S'
  /-- Preservation of the initial state. -/
  map_start' : toEquiv M.start = M'.start
  /-- Equivariance with respect to single-letter transitions. -/
  map_step' : ∀ (s : S) (a : Fin k), toEquiv (M.step s a) = M'.step (toEquiv s) a

namespace AutomatonIso

section

variable {k : ℕ} {S S' S'' Δ Δ' Δ'' : Type*}
  {M : TauCeti.DFAO (Fin k) S Δ} {M' : TauCeti.DFAO (Fin k) S' Δ'}
  {M'' : TauCeti.DFAO (Fin k) S'' Δ''}

/-- `EquivLike` instance viewing an `AutomatonIso` as an equivalence on state spaces. -/
instance instEquivLike : EquivLike (AutomatonIso M M') S S' where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.toEquiv.left_inv
  right_inv e := e.toEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂
    congr
    exact Equiv.coe_fn_injective h

@[simp, grind =]
theorem map_start (e : AutomatonIso M M') : e M.start = M'.start := e.map_start'

@[simp, grind =]
theorem map_step (e : AutomatonIso M M') (s : S) (a : Fin k) :
    e (M.step s a) = M'.step (e s) a := e.map_step' s a

/-- View an `AutomatonIso` as an `AutomatonHom`. -/
def toAutomatonHom (e : AutomatonIso M M') : AutomatonHom M M' where
  toFun := e.toEquiv
  map_start' := e.map_start'
  map_step' := e.map_step'

@[simp, grind =]
theorem toAutomatonHom_apply (e : AutomatonIso M M') (s : S) : e.toAutomatonHom s = e s := by rfl

@[simp, grind =]
theorem map_eval (e : AutomatonIso M M') (w : List (Fin k)) :
    e (M.eval w) = M'.eval w :=
  e.toAutomatonHom.map_eval w

@[simp, grind =]
theorem runInf_comp (e : AutomatonIso M M') (σ : ℕ → Fin k) (m : ℕ) :
    e (runInf M σ m) = runInf M' σ m :=
  e.toAutomatonHom.runInf_comp σ m

/-- Construct an `AutomatonIso` from an injective surjective `AutomatonHom`. -/
noncomputable def ofBijective (φ : AutomatonHom M M') (hbij : Function.Bijective φ) :
    AutomatonIso M M' where
  toEquiv := Equiv.ofBijective φ hbij
  map_start' := φ.map_start
  map_step' := φ.map_step

/-- Reindexing states along `g : S ≃ S'` yields an isomorphic automaton. -/
def ofReindex (M : TauCeti.DFAO (Fin k) S Δ) (g : S ≃ S') :
    AutomatonIso M (TauCeti.DFAO.reindex g M) where
  toEquiv := g
  map_start' := (TauCeti.DFAO.reindex_apply_start M g).symm
  map_step' s a := by simp

/-- The inverse of a $k$-automaton isomorphism is a $k$-automaton isomorphism. -/
def symm (e : AutomatonIso M M') : AutomatonIso M' M where
  toEquiv := e.toEquiv.symm
  map_start' := by
    apply e.toEquiv.injective
    exact (e.toEquiv.apply_symm_apply M'.start).trans e.map_start'.symm
  map_step' s' a := by
    apply e.toEquiv.injective
    have h := e.map_step' (e.toEquiv.symm s') a
    rw [e.toEquiv.apply_symm_apply s'] at h
    exact (e.toEquiv.apply_symm_apply _).trans h.symm

@[simp, grind =]
theorem symm_apply_apply (e : AutomatonIso M M') (s : S) : e.symm (e s) = s :=
  e.toEquiv.symm_apply_apply s

@[simp, grind =]
theorem apply_symm_apply (e : AutomatonIso M M') (s' : S') : e (e.symm s') = s' :=
  e.toEquiv.apply_symm_apply s'

/-- The inverse isomorphism maps `M'.start` to `M.start`. -/
theorem symm_apply_start (e : AutomatonIso M M') : e.symm M'.start = M.start :=
  e.symm.map_start

/-- Equivariance of the inverse isomorphism with respect to transitions. -/
theorem symm_apply_step (e : AutomatonIso M M') (s' : S') (a : Fin k) :
    e.symm (M'.step s' a) = M.step (e.symm s') a :=
  e.symm.map_step s' a

/-- Reflexivity of `AutomatonIso`. -/
def refl (M : TauCeti.DFAO (Fin k) S Δ) : AutomatonIso M M where
  toEquiv := Equiv.refl S
  map_start' := rfl
  map_step' _ _ := rfl

@[simp, grind =]
theorem refl_apply (M : TauCeti.DFAO (Fin k) S Δ) (s : S) : refl M s = s := by rfl

/-- Transitivity of `AutomatonIso`. -/
def trans (e₁ : AutomatonIso M M') (e₂ : AutomatonIso M' M'') : AutomatonIso M M'' where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_start' := by
    change e₂ (e₁ M.start) = M''.start
    rw [e₁.map_start, e₂.map_start]
  map_step' s a := by
    change e₂ (e₁ (M.step s a)) = M''.step (e₂ (e₁ s)) a
    rw [e₁.map_step, e₂.map_step]

@[simp, grind =]
theorem trans_apply (e₁ : AutomatonIso M M') (e₂ : AutomatonIso M' M'') (s : S) :
    trans e₁ e₂ s = e₂ (e₁ s) := by rfl

/-- An isomorphic automaton `M'` is in particular a factor of `M`. -/
theorem isFactor (e : AutomatonIso M M') : IsFactor M' M :=
  (isFactor_iff M' M).mpr ⟨e.toAutomatonHom, e.toEquiv.surjective⟩

end

end AutomatonIso

/-- An isomorphism $(\mathscr{A}, o) \cong (\mathscr{A}', o')$ of finite $k$-automata with
output. -/
@[ext]
structure DFAOIso {k : ℕ} {S S' Y : Type*}
    (M : TauCeti.DFAO (Fin k) S Y) (M' : TauCeti.DFAO (Fin k) S' Y)
    extends AutomatonIso M M' where
  /-- Preservation of the output function. -/
  map_output' : ∀ s : S, M'.output (toEquiv s) = M.output s

namespace DFAOIso

section

variable {k : ℕ} {S S' S'' Y : Type*}
  {M : TauCeti.DFAO (Fin k) S Y} {M' : TauCeti.DFAO (Fin k) S' Y}
  {M'' : TauCeti.DFAO (Fin k) S'' Y}

@[simp, grind =]
theorem map_output (e : DFAOIso M M') (s : S) : M'.output (e.toEquiv s) = M.output s :=
  e.map_output' s

/-- Reflexivity of `DFAOIso`. -/
def refl (M : TauCeti.DFAO (Fin k) S Y) : DFAOIso M M where
  toAutomatonIso := AutomatonIso.refl M
  map_output' _ := rfl

/-- Symmetry of `DFAOIso`. -/
def symm (e : DFAOIso M M') : DFAOIso M' M where
  toAutomatonIso := e.toAutomatonIso.symm
  map_output' s' := by
    change M.output (e.toEquiv.symm s') = M'.output s'
    have h := e.map_output' (e.toEquiv.symm s')
    rw [e.toEquiv.apply_symm_apply s'] at h
    exact h.symm

/-- Transitivity of `DFAOIso`. -/
def trans (e₁ : DFAOIso M M') (e₂ : DFAOIso M' M'') : DFAOIso M M'' where
  toAutomatonIso := e₁.toAutomatonIso.trans e₂.toAutomatonIso
  map_output' s := by
    change M''.output (e₂.toEquiv (e₁.toEquiv s)) = M.output s
    rw [e₂.map_output', e₁.map_output']

end

end DFAOIso

end Morphisms

end Papers.arxiv_2404_13601
