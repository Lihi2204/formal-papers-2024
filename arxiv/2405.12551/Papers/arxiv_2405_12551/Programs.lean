module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Pantelis, "RA: A machine based rational
   agent, Part 1", arXiv:2405.12551, https://arxiv.org/abs/2405.12551. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Equiv.Defs
import CslibFrontier.Foundations.Data.List.EraseDups
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Data.List.Sublists

/-!
# PECR Programs, Soundness, Irreducible Extensions, and I/O Binding Templates

Formalizes the program-level definitions and claims from Sections 2, 3, and 4 of
G. Pantelis, *"RA: A machine based rational agent, Part 1"* (`arXiv:2405.12551`):

- Atomic programs (`AtomicProgram`), sequential program lists (`Program`, Section 2,
  `paper.md:49-54`), primary input lists (`primaryInputList`, `pil[p]`), and dataflow
  congruence (`execProgram_congr_on_primaryInputList`).
- Program extensions (`IsProgramExtension`, `ext[p]`), extended programs (`ExtendedProgram`,
  `r = conc[p c]`), irreducible program extensions (`IsIrreducibleExtension`, `iexp[p]`),
  and irreducible extended programs (`IsIEP`, Section 2, `paper.md:54-64`).
- Elimination of superfluous premise statements: every program extension admits an irreducible
  sublist (`exists_irreducible_sublist`, Section 2 & Section 4, `paper.md:62, 118`), together
  with a computable minimum-length sublist finder over finite domains (`findIrreducibleSublist`).
- Soundness checking by experimental valuations (`PassesSoundnessSample`, `soundness_refutation`,
  Section 4, `paper.md:106-124`) and statements of falsity (`IsSoundFalsity`, `type[p false]`),
  including the reduction of falsity soundness to program-extension soundness via an uncomputable
  bottom atomic program (`isSoundFalsity_iff_isProgramExtension_bottomAP`, `paper.md:111-116`).
- Binary I/O binding matrix templates (`IOBindingTemplate`) and structural equivalence of
  programs (`StructurallyEquiv`, Section 3, `paper.md:92-96`), including invariance under
  bijective variable renaming (`ioBindingTemplate_renameProgram`).
-/

public section

namespace Papers.arxiv_2405_12551

open scoped List

universe u v w

/-! ## Atomic programs and sequential execution -/

/-- An atomic program (AP) operating on valuations over variable type `V` and value domain `D`
(Section 2, `paper.md:49-54`). It declares explicit `inputs` and `outputs` variable lists and a
deterministic partial transition `eval` whose definedness and output values depend only on
`inputs`, leaving all variables outside `outputs` unchanged. -/
@[ext]
structure AtomicProgram (V : Type u) (D : Type v) where
  /-- Ordered list of input variables read by the atomic program. -/
  inputs : List V
  /-- Ordered list of output variables written by the atomic program. -/
  outputs : List V
  /-- Partial state transition: `some σ'` when computable on `σ`, `none` otherwise. -/
  eval : (V → D) → Option (V → D)
  /-- Computability depends only on the values assigned to `inputs`. -/
  isSome_eval_congr : ∀ {σ₁ σ₂ : V → D},
    (∀ x ∈ inputs, σ₁ x = σ₂ x) → (eval σ₁).isSome = (eval σ₂).isSome
  /-- Output values depend only on the values assigned to `inputs`. -/
  eval_output_congr : ∀ {σ₁ σ₂ σ₁' σ₂' : V → D},
    (∀ x ∈ inputs, σ₁ x = σ₂ x) → eval σ₁ = some σ₁' → eval σ₂ = some σ₂' →
    ∀ y ∈ outputs, σ₁' y = σ₂' y
  /-- Variables outside `outputs` are preserved whenever execution succeeds. -/
  eval_frame : ∀ {σ σ' : V → D}, eval σ = some σ' → ∀ x, x ∉ outputs → σ' x = σ x

/-- A PECR program `p = [p[1], ..., p[n]]` (`type[p prgm[n]]`) is an ordered list of atomic
programs (Section 2, `paper.md:49-54`). -/
abbrev Program (V : Type u) (D : Type v) := List (AtomicProgram V D)

section Execution

variable {V : Type u} {D : Type v}

/-- Sequential execution of a program `p` starting from valuation `σ`. Succeeds (`some σ'`) iff
every atomic program in `p` is computable in sequence. -/
def execProgram : Program V D → (V → D) → Option (V → D)
  | [], σ => some σ
  | a :: rest, σ => (a.eval σ).bind (execProgram rest)

@[simp]
theorem execProgram_nil (σ : V → D) : execProgram ([] : Program V D) σ = some σ := by
  rfl

@[simp]
theorem execProgram_cons (a : AtomicProgram V D) (rest : Program V D) (σ : V → D) :
    execProgram (a :: rest) σ = (a.eval σ).bind (execProgram rest) := by
  rfl

/-- Sequential execution distributes over program concatenation (`conc[p q]`). -/
theorem execProgram_append (p q : Program V D) (σ : V → D) :
    execProgram (p ++ q) σ = (execProgram p σ).bind (execProgram q) := by
  induction p generalizing σ with
  | nil => simp [execProgram]
  | cons a rest ih =>
    cases h : a.eval σ with
    | none => simp [execProgram, h]
    | some τ => simp [execProgram, h, ih]

/-- A program `p` is computable for valuation `σ` when sequential execution terminates with an
output state (`(execProgram p σ).isSome`). -/
def IsComputable (p : Program V D) (σ : V → D) : Prop :=
  (execProgram p σ).isSome

/-- Semantic characterization of `IsComputable` in terms of `execProgram`. -/
theorem isComputable_iff (p : Program V D) (σ : V → D) :
    IsComputable p σ ↔ (execProgram p σ).isSome :=
  Iff.rfl

instance instDecidableIsComputable (p : Program V D) (σ : V → D) :
    Decidable (IsComputable p σ) :=
  inferInstanceAs (Decidable ((execProgram p σ).isSome = true))

@[simp]
theorem isComputable_nil (σ : V → D) : IsComputable ([] : Program V D) σ := by
  simp [IsComputable]

/-- Computability of an extended program `r = conc[p c] = p ++ [c]`. -/
theorem isComputable_append_singleton (p : Program V D) (c : AtomicProgram V D) (σ : V → D) :
    IsComputable (p ++ [c]) σ ↔ ∃ σ', execProgram p σ = some σ' ∧ (c.eval σ').isSome := by
  unfold IsComputable
  rw [execProgram_append]
  cases h : execProgram p σ with
  | none => simp
  | some σ' =>
    simp only [Option.bind_some, execProgram_cons, execProgram_nil]
    cases hc : c.eval σ' <;> simp [hc]

/-- Computability of `p ++ [c]` implies computability of its premise `p`. -/
theorem isComputable_of_append_singleton {p : Program V D} {c : AtomicProgram V D} {σ : V → D}
    (h : IsComputable (p ++ [c]) σ) : IsComputable p σ := by
  obtain ⟨σ', hσ', _⟩ := (isComputable_append_singleton p c σ).1 h
  simp [IsComputable, hσ']

/-- List of all output variables written by atomic programs in `p`. -/
def programOutputs (p : Program V D) : List V :=
  p.flatMap (·.outputs)

@[simp]
theorem programOutputs_nil : programOutputs ([] : Program V D) = [] := by
  rfl

@[simp]
theorem programOutputs_cons (a : AtomicProgram V D) (rest : Program V D) :
    programOutputs (a :: rest) = a.outputs ++ programOutputs rest := by
  rfl

theorem programOutputs_append (p q : Program V D) :
    programOutputs (p ++ q) = programOutputs p ++ programOutputs q :=
  List.flatMap_append

/-- Auxiliary accumulator for computing the primary input list `pil[p]`, tracking variables
already written by earlier atomic programs. -/
def primaryInputListAux [DecidableEq V] : List V → Program V D → List V
  | _, [] => []
  | written, a :: rest =>
    a.inputs.filter (fun x ↦ decide (x ∉ written)) ++
      primaryInputListAux (written ++ a.outputs) rest

/-- The primary input list `pil[p]` of a program `p`: the deduplicated list (in first-use order)
of variables read by some atomic program in `p` before being written by any earlier atomic
program (Section 2, `paper.md:62`). -/
def primaryInputList [DecidableEq V] (p : Program V D) : List V :=
  (primaryInputListAux [] p).eraseDups

private theorem primaryInputListAux_append [DecidableEq V]
    (written : List V) (p q : Program V D) :
    primaryInputListAux written (p ++ q) =
      primaryInputListAux written p ++ primaryInputListAux (written ++ programOutputs p) q := by
  induction p generalizing written with
  | nil => simp [primaryInputListAux, programOutputs]
  | cons a rest ih =>
    simp only [List.cons_append, primaryInputListAux, programOutputs_cons, List.append_assoc]
    rw [ih (written ++ a.outputs), List.append_assoc]

/-- The primary input list `pil[p]` contains no duplicate variables. -/
theorem nodup_primaryInputList [DecidableEq V] (p : Program V D) :
    (primaryInputList p).Nodup :=
  List.nodup_eraseDups _

/-- The empty program has an empty primary input list. -/
@[simp]
theorem primaryInputList_nil [DecidableEq V] :
    primaryInputList ([] : Program V D) = [] := by
  simp [primaryInputList, primaryInputListAux]

/-- Membership in the primary input list of a single-step program `[a]` coincides with
membership in `a.inputs`. -/
theorem mem_primaryInputList_singleton_iff [DecidableEq V] (a : AtomicProgram V D) (x : V) :
    x ∈ primaryInputList [a] ↔ x ∈ a.inputs := by
  simp [primaryInputList, primaryInputListAux]

private theorem mem_primaryInputList_iff_aux [DecidableEq V] (p : Program V D) (x : V) :
    x ∈ primaryInputList p ↔ x ∈ primaryInputListAux [] p := by
  simp [primaryInputList]

/-- Structural I/O dependency condition for extending `p` by `c`: every input of `c` is already
supplied by `pil[p]` or produced as an output of `p` (Section 2, `paper.md:64`; Section 4,
`paper.md:104`). -/
def HasIODependency [DecidableEq V] (p : Program V D) (c : AtomicProgram V D) : Prop :=
  ∀ x ∈ c.inputs, x ∈ primaryInputList p ∨ x ∈ programOutputs p

/-- Characterization of `HasIODependency` via `primaryInputList` and `programOutputs`. -/
theorem hasIODependency_iff [DecidableEq V] (p : Program V D) (c : AtomicProgram V D) :
    HasIODependency p c ↔ ∀ x ∈ c.inputs, x ∈ primaryInputList p ∨ x ∈ programOutputs p :=
  Iff.rfl

instance instDecidableHasIODependency [DecidableEq V] (p : Program V D)
    (c : AtomicProgram V D) : Decidable (HasIODependency p c) :=
  inferInstanceAs (Decidable (∀ x ∈ c.inputs, x ∈ primaryInputList p ∨ x ∈ programOutputs p))

private theorem eraseDups_append_eq_left_iff [DecidableEq V] (l₁ l₂ : List V) :
    (l₁ ++ l₂).eraseDups = l₁.eraseDups ↔ ∀ x ∈ l₂, x ∈ l₁ := by
  constructor
  · intro h x hx
    have hmem : x ∈ (l₁ ++ l₂).eraseDups := by simp [hx]
    rw [h] at hmem
    exact (List.mem_eraseDups.1 hmem)
  · intro h
    have heq : ∀ l : List V, (∀ x ∈ l, x ∈ l₁.eraseDups) →
        l.foldl (fun kept a ↦ if kept.any (fun b ↦ decide (a = b)) then kept else kept ++ [a])
          l₁.eraseDups = l₁.eraseDups := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a t ih =>
        have ha : a ∈ l₁.eraseDups := hl a List.mem_cons_self
        have hany : (l₁.eraseDups).any (fun b ↦ decide (a = b)) = true :=
          List.any_eq_true.2 ⟨a, ha, by simp⟩
        simp only [List.foldl_cons, hany, ↓reduceIte]
        exact ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
    change (l₁ ++ l₂).eraseDupsBy (fun a b ↦ a == b) = l₁.eraseDupsBy (fun a b ↦ a == b)
    rw [List.eraseDupsBy_eq_foldl, List.eraseDupsBy_eq_foldl, List.foldl_append]
    have hfold : l₁.foldl (fun kept a ↦ if kept.any (fun b ↦ a == b) then kept else kept ++ [a])
        [] = l₁.eraseDups := (List.eraseDupsBy_eq_foldl l₁).symm
    rw [hfold]
    have hbeq : (fun (kept : List V) (a : V) ↦
        if kept.any (fun b ↦ a == b) then kept else kept ++ [a]) =
      (fun (kept : List V) (a : V) ↦
        if kept.any (fun b ↦ decide (a = b)) then kept else kept ++ [a]) := by
      funext kept a
      simp [beq_iff_eq]
    rw [hbeq]
    exact heq l₂ fun x hx ↦ List.mem_eraseDups.2 (h x hx)

/-- Extending `p` by `c` leaves the primary input list `pil[p]` unchanged iff `c` satisfies the
I/O dependency condition on `p`. -/
theorem primaryInputList_append_singleton_eq_iff [DecidableEq V]
    (p : Program V D) (c : AtomicProgram V D) :
    primaryInputList (p ++ [c]) = primaryInputList p ↔ HasIODependency p c := by
  unfold primaryInputList HasIODependency
  rw [primaryInputListAux_append]
  simp only [List.nil_append, primaryInputListAux, List.append_nil]
  rw [eraseDups_append_eq_left_iff]
  constructor
  · intro h x hx
    by_cases hout : x ∈ programOutputs p
    · exact Or.inr hout
    · left
      rw [mem_primaryInputList_iff_aux]
      exact h x (List.mem_filter.2 ⟨hx, by simp [hout]⟩)
  · intro h x hx
    obtain ⟨hx_in, hx_not_out⟩ := List.mem_filter.1 hx
    have hnot : x ∉ programOutputs p := by simpa using hx_not_out
    rcases h x hx_in with hpil | hout
    · exact (mem_primaryInputList_iff_aux p x).1 hpil
    · exact absurd hout hnot

private theorem execProgram_congr_aux [DecidableEq V] (p : Program V D) (written : List V)
    (S : Set V) (hw : ∀ x ∈ written, x ∈ S)
    (hpil : ∀ x ∈ primaryInputListAux written p, x ∈ S)
    {σ₁ σ₂ : V → D} (hσ : ∀ x ∈ S, σ₁ x = σ₂ x) :
    (execProgram p σ₁).isSome = (execProgram p σ₂).isSome ∧
    ∀ {σ₁' σ₂' : V → D}, execProgram p σ₁ = some σ₁' → execProgram p σ₂ = some σ₂' →
      ∀ x, (x ∈ S ∨ x ∈ programOutputs p) → σ₁' x = σ₂' x := by
  induction p generalizing written S σ₁ σ₂ with
  | nil =>
    refine ⟨rfl, fun h₁ h₂ x hx ↦ ?_⟩
    simp only [execProgram_nil, Option.some.injEq] at h₁ h₂
    subst h₁; subst h₂
    rcases hx with hS | hnil
    · exact hσ x hS
    · simp [programOutputs] at hnil
  | cons a rest ih =>
    have ha_in : ∀ x ∈ a.inputs, σ₁ x = σ₂ x := by
      intro x hx
      by_cases hxw : x ∈ written
      · exact hσ x (hw x hxw)
      · refine hσ x (hpil x ?_)
        simp only [primaryInputListAux, List.mem_append, List.mem_filter, decide_eq_true_eq]
        exact Or.inl ⟨hx, hxw⟩
    have hsome : (a.eval σ₁).isSome = (a.eval σ₂).isSome := a.isSome_eval_congr ha_in
    cases h1 : a.eval σ₁ with
    | none =>
      have h2 : a.eval σ₂ = none := by
        cases h2' : a.eval σ₂ with
        | none => rfl
        | some _ => simp [h1, h2'] at hsome
      simp [execProgram_cons, h1, h2]
    | some τ₁ =>
      cases h2 : a.eval σ₂ with
      | none => simp [h1, h2] at hsome
      | some τ₂ =>
        have hτ : ∀ x ∈ S ∪ {y | y ∈ a.outputs}, τ₁ x = τ₂ x := by
          intro x hx
          by_cases hxout : x ∈ a.outputs
          · exact a.eval_output_congr ha_in h1 h2 x hxout
          · rcases hx with hS | hout
            · rw [a.eval_frame h1 x hxout, a.eval_frame h2 x hxout]
              exact hσ x hS
            · exact absurd hout hxout
        have hw' : ∀ x ∈ written ++ a.outputs, x ∈ S ∪ {y | y ∈ a.outputs} := by
          intro x hx
          rcases List.mem_append.1 hx with hxw | hxa
          · exact Or.inl (hw x hxw)
          · exact Or.inr hxa
        have hpil' : ∀ x ∈ primaryInputListAux (written ++ a.outputs) rest,
            x ∈ S ∪ {y | y ∈ a.outputs} := by
          intro x hx
          exact Or.inl (hpil x (by simp [primaryInputListAux, hx]))
        obtain ⟨hrec_some, hrec_eq⟩ := ih (written ++ a.outputs) (S ∪ {y | y ∈ a.outputs})
          hw' hpil' hτ
        refine ⟨by simpa [execProgram_cons, h1, h2] using hrec_some, fun he₁ he₂ x hx ↦ ?_⟩
        simp only [execProgram_cons, h1, h2, Option.bind_some] at he₁ he₂
        apply hrec_eq he₁ he₂ x
        rcases hx with hS | hout
        · exact Or.inl (Or.inl hS)
        · rcases List.mem_append.1 hout with hxa | hxr
          · exact Or.inl (Or.inr hxa)
          · exact Or.inr hxr

/-- **Dataflow Congruence Theorem**: Computability of `p` and the output values of `p` on
`pil[p] ∪ outputs(p)` depend solely on the valuation assigned to its primary input list `pil[p]`
(Section 2, `paper.md:62`; Section 4, `paper.md:108`). -/
theorem execProgram_congr_on_primaryInputList [DecidableEq V] (p : Program V D)
    {σ₁ σ₂ : V → D} (h : ∀ x ∈ primaryInputList p, σ₁ x = σ₂ x) :
    (IsComputable p σ₁ ↔ IsComputable p σ₂) ∧
    ∀ {σ₁' σ₂' : V → D}, execProgram p σ₁ = some σ₁' → execProgram p σ₂ = some σ₂' →
      ∀ x, (x ∈ primaryInputList p ∨ x ∈ programOutputs p) → σ₁' x = σ₂' x := by
  have haux := execProgram_congr_aux p [] {x | x ∈ primaryInputList p}
    (by simp)
    (fun x hx ↦ (mem_primaryInputList_iff_aux p x).2 hx)
    (fun x hx ↦ h x hx)
  refine ⟨?_, fun h₁ h₂ x hx ↦ haux.2 h₁ h₂ x hx⟩
  simp [IsComputable, haux.1]

/-- When `c` satisfies the I/O dependency condition on `p`, computability of the extended program
`r = conc[p c]` depends only on the valuation assigned to `pil[p]`. -/
theorem isComputable_append_singleton_congr [DecidableEq V] {p : Program V D}
    {c : AtomicProgram V D} (hio : HasIODependency p c)
    {σ₁ σ₂ : V → D} (h : ∀ x ∈ primaryInputList p, σ₁ x = σ₂ x) :
    IsComputable (p ++ [c]) σ₁ ↔ IsComputable (p ++ [c]) σ₂ := by
  have hpil : primaryInputList (p ++ [c]) = primaryInputList p :=
    (primaryInputList_append_singleton_eq_iff p c).2 hio
  exact (execProgram_congr_on_primaryInputList (p ++ [c]) (by simpa [hpil] using h)).1

/-! ## Program extensions, irreducible extensions, and soundness -/

/-- Valuation soundness condition for a program extension `c` of `p` over domain `dom`: whenever
`p` is computable on a valid input assignment `σ ∈ dom`, `conc[p c]` is also computable on `σ`
(Section 2, `paper.md:62`; Section 4, `paper.md:108`). -/
def IsSoundPE (dom : Set (V → D)) (p : Program V D) (c : AtomicProgram V D) : Prop :=
  ∀ σ ∈ dom, IsComputable p σ → IsComputable (p ++ [c]) σ

/-- Characterization of `IsSoundPE`. -/
theorem isSoundPE_iff (dom : Set (V → D)) (p : Program V D) (c : AtomicProgram V D) :
    IsSoundPE dom p c ↔ ∀ σ ∈ dom, IsComputable p σ → IsComputable (p ++ [c]) σ :=
  Iff.rfl

/-- `c` is a program extension (PE, `type[c ext[p]]`) of `p` over domain `dom` when it satisfies
both the structural I/O dependency condition and the valuation soundness condition
(Section 2, `paper.md:62-64`; Section 4, `paper.md:104`). -/
def IsProgramExtension [DecidableEq V] (dom : Set (V → D))
    (p : Program V D) (c : AtomicProgram V D) : Prop :=
  HasIODependency p c ∧ IsSoundPE dom p c

/-- Characterization of `IsProgramExtension`. -/
theorem isProgramExtension_iff [DecidableEq V] (dom : Set (V → D))
    (p : Program V D) (c : AtomicProgram V D) :
    IsProgramExtension dom p c ↔ HasIODependency p c ∧ IsSoundPE dom p c :=
  Iff.rfl

/-- `q` is a strict sublist of `p` (`q <+ p` and `q ≠ p`). -/
def StrictSublist {α : Type*} (q p : List α) : Prop :=
  q <+ p ∧ q ≠ p

/-- Strict sublists are equivalently sublists of strictly smaller length. -/
theorem strictSublist_iff_sublist_length_lt {α : Type*} {q p : List α} :
    StrictSublist q p ↔ q <+ p ∧ q.length < p.length := by
  constructor
  · rintro ⟨hsub, hne⟩
    refine ⟨hsub, Nat.lt_of_le_of_ne hsub.length_le fun hlen ↦ hne (hsub.eq_of_length hlen)⟩
  · rintro ⟨hsub, hlt⟩
    exact ⟨hsub, fun heq ↦ by subst heq; exact Nat.lt_irrefl _ hlt⟩

/-- `c` is an irreducible program extension (IPE, `type[c iexp[p]]`) of `p` when `c` is a PE of
`p` and no strict sublist `q` of `p` has `c` as a PE (Section 2, `paper.md:62`). -/
def IsIrreducibleExtension [DecidableEq V] (dom : Set (V → D))
    (p : Program V D) (c : AtomicProgram V D) : Prop :=
  IsProgramExtension dom p c ∧ ¬ ∃ q, StrictSublist q p ∧ IsProgramExtension dom q c

/-- Characterization of `IsIrreducibleExtension`. -/
theorem isIrreducibleExtension_iff [DecidableEq V] (dom : Set (V → D))
    (p : Program V D) (c : AtomicProgram V D) :
    IsIrreducibleExtension dom p c ↔
      IsProgramExtension dom p c ∧ ¬ ∃ q, StrictSublist q p ∧ IsProgramExtension dom q c :=
  Iff.rfl

/-- An extended program `r = conc[p c]` pairing a premise program list `p` with a conclusion
atomic program `c` (Section 2, `paper.md:54-60`). -/
@[ext]
structure ExtendedProgram (V : Type u) (D : Type v) where
  /-- The premise program list `p`. -/
  premise : Program V D
  /-- The conclusion atomic program `c`. -/
  conclusion : AtomicProgram V D

/-- The concatenated program `r = conc[p c]` of an extended program. -/
def ExtendedProgram.toProgram (e : ExtendedProgram V D) : Program V D :=
  e.premise ++ [e.conclusion]

/-- The length of `e.toProgram` equals `e.premise.length + 1`. -/
@[simp]
theorem ExtendedProgram.length_toProgram (e : ExtendedProgram V D) :
    e.toProgram.length = e.premise.length + 1 := by
  simp [ExtendedProgram.toProgram]

/-- An extended program `e = conc[p c]` is an irreducible extended program (IEP) over `dom` when
its conclusion is an IPE of its premise (Section 2, `paper.md:54-62`). -/
def ExtendedProgram.IsIEP [DecidableEq V] (dom : Set (V → D))
    (e : ExtendedProgram V D) : Prop :=
  IsIrreducibleExtension dom e.premise e.conclusion

/-- Characterization of `ExtendedProgram.IsIEP`. -/
theorem ExtendedProgram.isIEP_iff [DecidableEq V] (dom : Set (V → D))
    (e : ExtendedProgram V D) :
    e.IsIEP dom ↔ IsIrreducibleExtension dom e.premise e.conclusion :=
  Iff.rfl

/-- Every program extension `c` of `p` contains a sublist `q <+ p` for which `c` is an
irreducible program extension (Section 2, `paper.md:62`; Section 4, `paper.md:118`). -/
theorem exists_irreducible_sublist [DecidableEq V] {dom : Set (V → D)}
    {p : Program V D} {c : AtomicProgram V D} (h : IsProgramExtension dom p c) :
    ∃ q, q <+ p ∧ IsIrreducibleExtension dom q c := by
  classical
  induction hn : p.length using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases hirr : IsIrreducibleExtension dom p c
    · exact ⟨p, List.Sublist.refl p, hirr⟩
    · have hex : ∃ q, StrictSublist q p ∧ IsProgramExtension dom q c := by
        by_contra hnone
        exact hirr ⟨h, hnone⟩
      obtain ⟨q, hq_strict, hq_pe⟩ := hex
      have hq_lt : q.length < n := hn ▸ (strictSublist_iff_sublist_length_lt.1 hq_strict).2
      obtain ⟨r, hrq, hr_irr⟩ := ih q.length hq_lt hq_pe rfl
      exact ⟨r, hrq.trans hq_strict.1, hr_irr⟩

/-- A reducible program extension admits a strictly shorter irreducible sublist (superfluous
premise elimination, Section 4, `paper.md:118`). -/
theorem exists_strict_irreducible_sublist_of_not_irreducible [DecidableEq V] {dom : Set (V → D)}
    {p : Program V D} {c : AtomicProgram V D}
    (h : IsProgramExtension dom p c) (hnot : ¬ IsIrreducibleExtension dom p c) :
    ∃ q, StrictSublist q p ∧ IsIrreducibleExtension dom q c := by
  obtain ⟨q, hqp, hq_irr⟩ := exists_irreducible_sublist h
  refine ⟨q, ⟨hqp, fun heq ↦ hnot (heq ▸ hq_irr)⟩, hq_irr⟩

/-! ## Experimental soundness checking and statements of falsity (Section 4) -/

/-- Experimental soundness check of an extended program `r = conc[p c]` against a finite sample
`sample` of value assignments (Section 4, `paper.md:106-122`). -/
def PassesSoundnessSample (sample : Finset (V → D))
    (p : Program V D) (c : AtomicProgram V D) : Prop :=
  ∀ σ ∈ sample, IsComputable p σ → IsComputable (p ++ [c]) σ

/-- Characterization of `PassesSoundnessSample`. -/
theorem passesSoundnessSample_iff (sample : Finset (V → D))
    (p : Program V D) (c : AtomicProgram V D) :
    PassesSoundnessSample sample p c ↔
      ∀ σ ∈ sample, IsComputable p σ → IsComputable (p ++ [c]) σ :=
  Iff.rfl

instance instDecidablePassesSoundnessSample (sample : Finset (V → D))
    (p : Program V D) (c : AtomicProgram V D) :
    Decidable (PassesSoundnessSample sample p c) :=
  inferInstanceAs (Decidable (∀ σ ∈ sample, IsComputable p σ → IsComputable (p ++ [c]) σ))

/-- **Refutation Soundness**: A single counterexample in a valid sample `sample ⊆ dom` refutes
PE soundness (`r = conc[p c]` is not an EP, Section 4, `paper.md:108, 122`). -/
theorem not_isSoundPE_of_fails_sample {dom : Set (V → D)} {sample : Finset (V → D)}
    (hsub : (sample : Set (V → D)) ⊆ dom) {p : Program V D} {c : AtomicProgram V D}
    (hfail : ¬ PassesSoundnessSample sample p c) :
    ¬ IsSoundPE dom p c := by
  intro hsound
  apply hfail
  intro σ hσ hcomp
  exact hsound σ (hsub hσ) hcomp

/-- Passing a larger sample implies passing every subsample (monotonicity of counterexample
search, Section 4, `paper.md:122`). -/
theorem passesSoundnessSample_anti {s₁ s₂ : Finset (V → D)} (hsub : s₁ ⊆ s₂)
    {p : Program V D} {c : AtomicProgram V D}
    (h : PassesSoundnessSample s₂ p c) : PassesSoundnessSample s₁ p c :=
  fun σ hσ ↦ h σ (hsub hσ)

/-- On a finite domain of valid value assignments, exhaustive soundness checking is equivalent to
valuation soundness `IsSoundPE`. -/
theorem passesSoundnessSample_iff_isSoundPE (domFin : Finset (V → D))
    (p : Program V D) (c : AtomicProgram V D) :
    PassesSoundnessSample domFin p c ↔ IsSoundPE (domFin : Set (V → D)) p c :=
  Iff.rfl

/-- Computable minimum-length sublist finder over a finite domain `domFin`: extracts an
irreducible premise sublist from any program extension by selecting a shortest valid sublist
(Section 4, `paper.md:118`). -/
def findIrreducibleSublist [DecidableEq V] (domFin : Finset (V → D))
    (p : Program V D) (c : AtomicProgram V D) : Program V D :=
  let valid := p.sublists.filter fun q ↦
    decide (HasIODependency q c ∧ PassesSoundnessSample domFin q c)
  valid.foldl (fun best q ↦ if q.length < best.length then q else best) p

private theorem foldl_shortest_spec {α : Type*} (P : List α → Prop)
    (l : List (List α)) (init : List α)
    (hinit : P init) (hl : ∀ x ∈ l, P x) :
    let res := l.foldl (fun best q ↦ if q.length < best.length then q else best) init
    P res ∧ res.length ≤ init.length ∧ ∀ x ∈ l, res.length ≤ x.length := by
  induction l generalizing init with
  | nil => exact ⟨hinit, le_rfl, by simp⟩
  | cons a t ih =>
    simp only [List.foldl_cons]
    have ha : P a := hl a List.mem_cons_self
    have ht : ∀ x ∈ t, P x := fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
    split_ifs with hlt
    · obtain ⟨hP, hle_a, hle_t⟩ := ih a ha ht
      refine ⟨hP, le_trans hle_a (Nat.le_of_lt hlt), fun x hx ↦ ?_⟩
      rcases List.mem_cons.1 hx with rfl | hxt
      · exact hle_a
      · exact hle_t x hxt
    · obtain ⟨hP, hle_init, hle_t⟩ := ih init hinit ht
      refine ⟨hP, hle_init, fun x hx ↦ ?_⟩
      rcases List.mem_cons.1 hx with rfl | hxt
      · exact le_trans hle_init (Nat.le_of_not_lt hlt)
      · exact hle_t x hxt

/-- `findIrreducibleSublist` always returns an irreducible sublist of `p` whenever `c` is a
program extension of `p` over the finite domain `domFin`. -/
theorem findIrreducibleSublist_spec [DecidableEq V] (domFin : Finset (V → D))
    {p : Program V D} {c : AtomicProgram V D}
    (h : IsProgramExtension (domFin : Set (V → D)) p c) :
    let q := findIrreducibleSublist domFin p c
    q <+ p ∧ IsIrreducibleExtension (domFin : Set (V → D)) q c := by
  unfold findIrreducibleSublist
  set valid := p.sublists.filter fun q ↦
    decide (HasIODependency q c ∧ PassesSoundnessSample domFin q c)
  have hP_init : p <+ p ∧ IsProgramExtension (domFin : Set (V → D)) p c :=
    ⟨List.Sublist.refl p, h⟩
  have hP_valid : ∀ x ∈ valid, x <+ p ∧ IsProgramExtension (domFin : Set (V → D)) x c := by
    intro x hx
    obtain ⟨hmem, hdec⟩ := List.mem_filter.1 hx
    have hdec' := of_decide_eq_true hdec
    exact ⟨List.mem_sublists.1 hmem, hdec'.1, hdec'.2⟩
  obtain ⟨⟨hsub, hpe⟩, _, hmin⟩ := foldl_shortest_spec
    (fun q ↦ q <+ p ∧ IsProgramExtension (domFin : Set (V → D)) q c) valid p hP_init hP_valid
  refine ⟨hsub, hpe, ?_⟩
  rintro ⟨r, hr_strict, hr_pe⟩
  have hr_sub_p : r <+ p := hr_strict.1.trans hsub
  have hr_mem : r ∈ valid :=
    List.mem_filter.2 ⟨List.mem_sublists.2 hr_sub_p, decide_eq_true ⟨hr_pe.1, hr_pe.2⟩⟩
  have hle := hmin r hr_mem
  have hlt := (strictSublist_iff_sublist_length_lt.1 hr_strict).2
  exact Nat.not_lt_of_ge hle hlt

/-- Soundness of a statement of falsity `type[p false]` over `dom`: no valid assignment in `dom`
makes `p` computable (Section 4, `paper.md:111-114`). -/
def IsSoundFalsity (dom : Set (V → D)) (p : Program V D) : Prop :=
  ∀ σ ∈ dom, ¬ IsComputable p σ

/-- Characterization of `IsSoundFalsity`. -/
theorem isSoundFalsity_iff (dom : Set (V → D)) (p : Program V D) :
    IsSoundFalsity dom p ↔ ∀ σ ∈ dom, ¬ IsComputable p σ :=
  Iff.rfl

/-- A statement of falsity fails the soundness check iff there exists a valid assignment making
`p` computable (Section 4, `paper.md:113`). -/
theorem not_isSoundFalsity_iff (dom : Set (V → D)) (p : Program V D) :
    ¬ IsSoundFalsity dom p ↔ ∃ σ ∈ dom, IsComputable p σ := by
  unfold IsSoundFalsity
  push Not
  rfl

/-- The canonical nowhere-computable (bottom) atomic program with empty I/O lists. -/
def bottomAP : AtomicProgram V D where
  inputs := []
  outputs := []
  eval := fun _ ↦ none
  isSome_eval_congr := fun _ ↦ rfl
  eval_output_congr := fun _ h _ ↦ by cases h
  eval_frame := fun h ↦ by cases h

@[simp]
theorem hasIODependency_bottomAP [DecidableEq V] (p : Program V D) :
    HasIODependency p (bottomAP : AtomicProgram V D) :=
  fun _ hx ↦ by cases hx

/-- **Falsity-as-PE Soundness Reduction**: Soundness of a statement of falsity `type[p false]` is
equivalent to PE valuation soundness of extending `p` by the uncomputable program `bottomAP`
(Section 4, `paper.md:116`). -/
theorem isSoundFalsity_iff_isSoundPE_bottomAP (dom : Set (V → D)) (p : Program V D) :
    IsSoundFalsity dom p ↔ IsSoundPE dom p bottomAP := by
  constructor
  · intro hf σ hσ hcomp
    exact absurd hcomp (hf σ hσ)
  · intro hpe σ hσ hcomp
    have hbot := hpe σ hσ hcomp
    obtain ⟨σ', _, hsome⟩ := (isComputable_append_singleton p bottomAP σ).1 hbot
    simp [bottomAP] at hsome

/-- Soundness of a statement of falsity `type[p false]` is equivalent to `bottomAP` being a full
program extension of `p` (Section 4, `paper.md:116`). -/
theorem isSoundFalsity_iff_isProgramExtension_bottomAP [DecidableEq V]
    (dom : Set (V → D)) (p : Program V D) :
    IsSoundFalsity dom p ↔ IsProgramExtension dom p bottomAP := by
  simp [IsProgramExtension, isSoundFalsity_iff_isSoundPE_bottomAP]

/-! ## Binary I/O binding matrix templates and structural equivalence (Section 3) -/

/-- Canonical list of distinct variables occurring in `p`, ordered by first appearance across the
inputs and outputs of its atomic programs. -/
def programVars [DecidableEq V] (p : Program V D) : List V :=
  (p.flatMap fun a ↦ a.inputs ++ a.outputs).eraseDups

/-- Binary I/O binding matrix template of a program (Section 3, `paper.md:92-96`): records the
number of atomic programs, the number of distinct variables, and the binary input and output
incidence matrices in canonical first-appearance variable order. -/
structure IOBindingTemplate where
  /-- Number of atomic programs in the program list. -/
  numAtomic : ℕ
  /-- Number of distinct variables appearing in the program. -/
  numVars : ℕ
  /-- Binary input binding matrix: `(i, j)` is `true` iff variable `j` is an input of AP `i`. -/
  inputMat : Matrix (Fin numAtomic) (Fin numVars) Bool
  /-- Binary output binding matrix: `(i, j)` is `true` iff variable `j` is an output of AP `i`. -/
  outputMat : Matrix (Fin numAtomic) (Fin numVars) Bool

/-- Extensional characterization of equality of binary I/O binding matrix templates. -/
theorem IOBindingTemplate.ext_iff {t₁ t₂ : IOBindingTemplate} :
    t₁ = t₂ ↔ ∃ (hn : t₁.numAtomic = t₂.numAtomic) (hm : t₁.numVars = t₂.numVars),
      (∀ i j, t₁.inputMat i j = t₂.inputMat (i.cast hn) (j.cast hm)) ∧
      (∀ i j, t₁.outputMat i j = t₂.outputMat (i.cast hn) (j.cast hm)) := by
  cases t₁ with | mk n₁ m₁ in₁ out₁ =>
  cases t₂ with | mk n₂ m₂ in₂ out₂ =>
  dsimp only
  constructor
  · rintro h
    cases h
    exact ⟨rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · rintro ⟨rfl, rfl, hin, hout⟩
    have hi : in₁ = in₂ := by
      ext i j
      exact hin i j
    have ho : out₁ = out₂ := by
      ext i j
      exact hout i j
    subst hi; subst ho
    rfl

instance instDecidableEqIOBindingTemplate : DecidableEq IOBindingTemplate := fun t₁ t₂ ↦ by
  cases t₁ with | mk n₁ m₁ in₁ out₁ =>
  cases t₂ with | mk n₂ m₂ in₂ out₂ =>
  by_cases hn : n₁ = n₂
  · subst hn
    by_cases hm : m₁ = m₂
    · subst hm
      by_cases hi : in₁ = in₂
      · subst hi
        by_cases ho : out₁ = out₂
        · subst ho
          exact isTrue rfl
        · exact isFalse fun h ↦ ho (by cases h; rfl)
      · exact isFalse fun h ↦ hi (by cases h; rfl)
    · exact isFalse fun h ↦ hm (by cases h; rfl)
  · exact isFalse fun h ↦ hn (by cases h; rfl)

/-- Binary I/O binding matrix template extracted from a program `p` (Section 3, `paper.md:92`). -/
def ioBindingTemplate [DecidableEq V] (p : Program V D) : IOBindingTemplate where
  numAtomic := p.length
  numVars := (programVars p).length
  inputMat i j := decide ((programVars p)[j] ∈ p[i].inputs)
  outputMat i j := decide ((programVars p)[j] ∈ p[i].outputs)

/-- The `numAtomic` field of `ioBindingTemplate p` equals `p.length`. -/
@[simp]
theorem ioBindingTemplate_numAtomic [DecidableEq V] (p : Program V D) :
    (ioBindingTemplate p).numAtomic = p.length := by
  rfl

/-- Two programs (possibly over different variable alphabets) are structurally equivalent when
their binary I/O binding matrix templates are identical (Section 3, `paper.md:92`). -/
def StructurallyEquiv {W : Type w} [DecidableEq V] [DecidableEq W]
    (p : Program V D) (q : Program W D) : Prop :=
  ioBindingTemplate p = ioBindingTemplate q

/-- Characterization of `StructurallyEquiv`. -/
theorem structurallyEquiv_iff {W : Type w} [DecidableEq V] [DecidableEq W]
    (p : Program V D) (q : Program W D) :
    StructurallyEquiv p q ↔ ioBindingTemplate p = ioBindingTemplate q :=
  Iff.rfl

instance instDecidableStructurallyEquiv {W : Type w} [DecidableEq V] [DecidableEq W]
    (p : Program V D) (q : Program W D) : Decidable (StructurallyEquiv p q) :=
  inferInstanceAs (Decidable (ioBindingTemplate p = ioBindingTemplate q))

/-- Structural equivalence on programs over a fixed variable type `V` is an equivalence
relation. -/
theorem structurallyEquiv_equivalence [DecidableEq V] :
    Equivalence (fun p q : Program V D ↦ StructurallyEquiv p q) where
  refl _ := rfl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- Rename the variables of an atomic program along a bijection `e : V ≃ W`. -/
def AtomicProgram.rename {W : Type w} (e : V ≃ W) (a : AtomicProgram V D) :
    AtomicProgram W D where
  inputs := a.inputs.map e
  outputs := a.outputs.map e
  eval σ := (a.eval (σ ∘ e)).map (· ∘ e.symm)
  isSome_eval_congr := by
    intro σ₁ σ₂ h
    have h' : ∀ x ∈ a.inputs, (σ₁ ∘ e) x = (σ₂ ∘ e) x := fun x hx ↦
      h (e x) (List.mem_map_of_mem hx)
    simpa [Option.isSome_map] using a.isSome_eval_congr h'
  eval_output_congr := by
    intro σ₁ σ₂ σ₁' σ₂' h h1 h2 y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have h' : ∀ z ∈ a.inputs, (σ₁ ∘ e) z = (σ₂ ∘ e) z := fun z hz ↦
      h (e z) (List.mem_map_of_mem hz)
    cases he1 : a.eval (σ₁ ∘ e) with
    | none => simp [he1] at h1
    | some τ₁ =>
      cases he2 : a.eval (σ₂ ∘ e) with
      | none => simp [he2] at h2
      | some τ₂ =>
        simp only [he1, Option.map_some, Option.some.injEq] at h1
        simp only [he2, Option.map_some, Option.some.injEq] at h2
        subst h1; subst h2
        simpa [Function.comp] using a.eval_output_congr h' he1 he2 x hx
  eval_frame := by
    intro σ σ' h y hy
    cases he : a.eval (σ ∘ e) with
    | none => simp [he] at h
    | some τ =>
      simp only [he, Option.map_some, Option.some.injEq] at h
      subst h
      have hnot : e.symm y ∉ a.outputs := by
        intro hmem
        exact hy (by simpa using List.mem_map_of_mem (f := e) hmem)
      simpa [Function.comp] using a.eval_frame he (e.symm y) hnot

/-- Rename all variables of a program along a bijection `e : V ≃ W`. -/
def renameProgram {W : Type w} (e : V ≃ W) (p : Program V D) : Program W D :=
  p.map (AtomicProgram.rename e)

private theorem eraseDups_map_injective {W : Type w} [DecidableEq V] [DecidableEq W]
    {f : V → W} (hf : Function.Injective f) (l : List V) :
    (l.map f).eraseDups = l.eraseDups.map f := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => rfl
    | cons a t =>
      simp only [List.map_cons, List.eraseDups_cons]
      have hfilt : ((t.map f).filter fun b ↦ !(b == f a)) =
          (t.filter fun b ↦ !(b == a)).map f := by
        rw [List.filter_map]
        congr 2
        funext x
        simp [hf.eq_iff]
      rw [hfilt]
      have hlen : (t.filter fun b ↦ !(b == a)).length < n := by
        rw [← hn]
        exact Nat.lt_succ_of_le (List.length_filter_le _ _)
      rw [ih _ hlen _ rfl]

/-- Renaming variables bijectively preserves the canonical variable ordering `programVars`. -/
theorem programVars_renameProgram {W : Type w} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (p : Program V D) :
    programVars (renameProgram e p) = (programVars p).map e := by
  unfold programVars renameProgram
  have hflat : ((p.map (AtomicProgram.rename e)).flatMap fun a ↦ a.inputs ++ a.outputs) =
      (p.flatMap fun a ↦ a.inputs ++ a.outputs).map e := by
    induction p with
    | nil => rfl
    | cons a rest ih =>
      simp [AtomicProgram.rename, ih, List.map_append]
  rw [hflat, eraseDups_map_injective e.injective]

/-- **Alpha-Invariance of Binary I/O Binding Templates**: Bijectively renaming variables yields
the exact same binary I/O binding matrix template, hence a structurally equivalent program
(Section 3, `paper.md:92`). -/
theorem ioBindingTemplate_renameProgram {W : Type w} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (p : Program V D) :
    ioBindingTemplate (renameProgram e p) = ioBindingTemplate p := by
  rw [IOBindingTemplate.ext_iff]
  dsimp only [ioBindingTemplate]
  have hn : (renameProgram e p).length = p.length := List.length_map _
  have hm : (programVars (renameProgram e p)).length = (programVars p).length := by
    rw [programVars_renameProgram, List.length_map]
  refine ⟨hn, hm, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · have hj : j.val < (programVars p).length := hm ▸ j.isLt
    have hi : i.val < p.length := hn ▸ i.isLt
    have hv : (programVars (renameProgram e p))[j.val] = e ((programVars p)[j.val]'hj) := by
      simp [programVars_renameProgram]
    have hp : (renameProgram e p)[i.val] = (p[i.val]'hi).rename e := by
      simp [renameProgram]
    simp only [Fin.getElem_fin, Fin.val_cast, hv, hp, AtomicProgram.rename,
      List.mem_map, e.injective.eq_iff, exists_eq_right]
  · have hj : j.val < (programVars p).length := hm ▸ j.isLt
    have hi : i.val < p.length := hn ▸ i.isLt
    have hv : (programVars (renameProgram e p))[j.val] = e ((programVars p)[j.val]'hj) := by
      simp [programVars_renameProgram]
    have hp : (renameProgram e p)[i.val] = (p[i.val]'hi).rename e := by
      simp [renameProgram]
    simp only [Fin.getElem_fin, Fin.val_cast, hv, hp, AtomicProgram.rename,
      List.mem_map, e.injective.eq_iff, exists_eq_right]

/-- Any variable-renamed program is structurally equivalent to the original program. -/
theorem structurallyEquiv_renameProgram {W : Type w} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (p : Program V D) :
    StructurallyEquiv (renameProgram e p) p :=
  ioBindingTemplate_renameProgram e p

end Execution

end Papers.arxiv_2405_12551
