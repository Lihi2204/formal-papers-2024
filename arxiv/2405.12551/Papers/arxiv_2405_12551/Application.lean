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
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2405_12551.DependencyTrace
public import Papers.arxiv_2405_12551.Partitions
public import Papers.arxiv_2405_12551.Programs
import CslibFrontier.Algorithms.Lean.DFS.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin

/-!
# End-to-End RA Application Integration, Sharpness, and Non-Vacuity Witnesses

Integrates the program-level semantics (`Programs.lean`), dependency-tracing algorithm
(`DependencyTrace.lean`), and partition transition dynamics (`Partitions.lean`) into an
end-to-end `Application` structure (`S[pname mach]`, Section 2, `paper.md:33-35`) and proves:

- End-to-end PE soundness propagation for independent RA applications
  (`Application.sound_theorems_of_independent`) and soundness restoration after discarding an
  experimentally refuted conjecture (`Application.sound_theorems_after_discardInvalid`,
  Section 4, `paper.md:108, 124`).
- Concrete non-degenerate arithmetic PECR programs over `Fin 3 → ℕ` witnessing:
  - Genuine irreducible extended programs (`IsIEP`) vs. reducible program extensions
    (`witness_iep_and_reducible_ep`, Section 2, `paper.md:62`; Section 4, `paper.md:118`).
  - Sound statements of falsity and their PE reduction (`witness_sound_falsity`, Section 4,
    `paper.md:111-116`).
  - Binary I/O binding matrix structural equivalence under non-trivial variable permutation
    (`witness_structural_equiv`, Section 3, `paper.md:92`).
  - Necessity of proof independence: a concrete 2-cycle of unsound programs satisfying vacuously
    sound axioms and locally sound proof steps (`circularity_breaks_soundness`, Section 5,
    `paper.md:136`).
  - Section 5 minimality tradeoff (`paper.md:134`): minimal individual program length of axioms
    does not guarantee minimal axiom-list cardinality
    (`minimal_axiom_program_length_not_implies_minimal_ax_card`).
  - End-to-end joint non-vacuity of a 5-IEP application undergoing experimental refutation and
    Action 2 invalidation (`witness_end_to_end_application_discard`).
-/

public section

namespace Papers.arxiv_2405_12551

open Cslib.Algorithms.Lean.DFS
open scoped List

universe u v w

/-! ## End-to-end RA application tying concrete programs to proof partitions -/

/-- An RA application `S[pname mach]` (Section 2, `paper.md:33-35`) pairing a domain of valid
valuations `dom`, an indexed pool of extended programs `program`, and a current proof partition
`partition` over `s = [ax, th, ud]` with theorem connection lists `tcl`. -/
structure Application (ι : Type u) (V : Type v) (D : Type w)
    [DecidableEq ι] [DecidableEq V] where
  /-- Domain of valid value assignments of primary inputs (Section 4, `paper.md:102, 120`). -/
  dom : Set (V → D)
  /-- Extended program `r = conc[p c]` associated with each IEP label `k : ι`. -/
  program : ι → ExtendedProgram V D
  /-- Current proof partition `s = [ax, th, ud]` and theorem connection lists `tcl`. -/
  partition : ProofPartition ι

section ApplicationTheory

variable {ι : Type u} {V : Type v} {D : Type w} [DecidableEq ι] [DecidableEq V]

/-- Predicate asserting that IEP `k` in `app` is a program extension over `app.dom`. -/
def Application.IsExtension (app : Application ι V D) (k : ι) : Prop :=
  IsProgramExtension app.dom (app.program k).premise (app.program k).conclusion

/-- Discard an invalid conjecture `bad` from an RA application via Action 2 (`paper.md:124`). -/
def Application.discardInvalid [Fintype ι] (app : Application ι V D) (bad : ι) :
    Application ι V D where
  dom := app.dom
  program := app.program
  partition := app.partition.discardInvalid bad

/-- **End-to-End Application Soundness Theorem**: In an independent RA application over a finite
IEP label type, if every axiom is a genuine `IsProgramExtension` over `app.dom` and every
theorem proof step preserves `IsProgramExtension`, then every theorem in `app.partition.th` is a
genuine `IsProgramExtension`. -/
theorem Application.sound_theorems_of_independent [Fintype ι] (app : Application ι V D)
    (hind : app.partition.IsIndependentPartition)
    (hax : ∀ a ∈ app.partition.ax, app.IsExtension a)
    (hstep : ∀ t ∈ app.partition.th,
      (∀ j ∈ app.partition.tcl t, app.IsExtension j) → app.IsExtension t) :
    ∀ t ∈ app.partition.th, app.IsExtension t :=
  app.partition.sound_of_independent hind app.IsExtension hax hstep

/-- **End-to-End Refutation & Recovery Theorem** (Section 4, `paper.md:108, 124`): if conjecture
`bad` fails an experimental soundness check on a valid sample `sample ⊆ app.dom`, then `bad` is
not a valid PE; discarding `bad` and all theorems transitively depending on `bad` preserves
global independence and ensures every surviving theorem is a valid PE (assuming all other axioms
are valid PEs and proof steps are locally sound). -/
theorem Application.sound_theorems_after_discardInvalid [Fintype ι] (app : Application ι V D)
    (hind : app.partition.IsIndependentPartition)
    {bad : ι} {sample : Finset (V → D)} (hsub : (sample : Set (V → D)) ⊆ app.dom)
    (hfail : ¬ PassesSoundnessSample sample (app.program bad).premise (app.program bad).conclusion)
    (hax : ∀ a ∈ app.partition.ax, a ≠ bad → app.IsExtension a)
    (hstep : ∀ t ∈ app.partition.th,
      (∀ j ∈ app.partition.tcl t, app.IsExtension j) → app.IsExtension t) :
    let app' := app.discardInvalid bad
    ¬ app.IsExtension bad ∧
    bad ∉ app'.partition.known ∧
    app'.partition.IsIndependentPartition ∧
    ∀ t ∈ app'.partition.th, app'.IsExtension t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hval
    have hpe := (isProgramExtension_iff _ _ _).1 hval
    exact not_isSoundPE_of_fails_sample hsub hfail hpe.2
  · simp [Application.discardInvalid]
  · exact app.partition.isIndependentPartition_discardInvalid bad hind
  · exact app.partition.sound_discardInvalid bad hind app.IsExtension hax hstep

end ApplicationTheory

/-! ## Concrete non-degenerate arithmetic PECR programs over `Fin 3 → ℕ` -/

private def guardSingle (v : Fin 3) (P : ℕ → Prop) [DecidablePred P] :
    AtomicProgram (Fin 3) ℕ where
  inputs := [v]
  outputs := []
  eval σ := if P (σ v) then some σ else none
  isSome_eval_congr := by
    intro σ₁ σ₂ h
    have hv : σ₁ v = σ₂ v := h v List.mem_cons_self
    rw [hv]
    split_ifs <;> rfl
  eval_output_congr := by
    intro _ _ _ _ _ _ _ y hy
    cases hy
  eval_frame := by
    intro σ σ' h x _
    split_ifs at h with hp
    simp only [Option.some.injEq] at h
    subst h
    rfl

private def writeFromSingle (src dst : Fin 3) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ) :
    AtomicProgram (Fin 3) ℕ where
  inputs := [src]
  outputs := [dst]
  eval σ := if P (σ src) then some (Function.update σ dst (f (σ src))) else none
  isSome_eval_congr := by
    intro σ₁ σ₂ h
    have hv : σ₁ src = σ₂ src := h src List.mem_cons_self
    rw [hv]
    split_ifs <;> rfl
  eval_output_congr := by
    intro σ₁ σ₂ σ₁' σ₂' h h1 h2 y hy
    have hv : σ₁ src = σ₂ src := h src List.mem_cons_self
    have hy' : y = dst := by simpa using hy
    subst hy'
    split_ifs at h1 h2 with hp1 hp2
    simp only [Option.some.injEq] at h1 h2
    subst h1; subst h2
    simp [hv]
  eval_frame := by
    intro σ σ' h x hx
    have hne : x ≠ dst := by simpa using hx
    split_ifs at h with hp
    simp only [Option.some.injEq] at h
    subst h
    exact Function.update_of_ne hne _ _

/-- Atomic program reading variable `0` and succeeding iff `0 < σ 0`. -/
def apPosX : AtomicProgram (Fin 3) ℕ :=
  guardSingle 0 (fun n ↦ 0 < n)

/-- Atomic program reading variable `0` and succeeding iff `σ 0 = 0`. -/
def apZeroX : AtomicProgram (Fin 3) ℕ :=
  guardSingle 0 (fun n ↦ n = 0)

/-- Atomic program reading variable `0`, succeeding iff `0 < σ 0`, and writing `y := 2 * σ 0` to
variable `1`. -/
def apSetYDouble : AtomicProgram (Fin 3) ℕ :=
  writeFromSingle 0 1 (fun n ↦ 0 < n) (fun n ↦ 2 * n)

/-- Atomic program reading variable `1` and succeeding iff `0 < σ 1`. -/
def apPosY : AtomicProgram (Fin 3) ℕ :=
  guardSingle 1 (fun n ↦ 0 < n)

/-- Atomic program reading variable `1` and succeeding iff `σ 1` is even. -/
def apEvenY : AtomicProgram (Fin 3) ℕ :=
  guardSingle 1 (fun n ↦ n % 2 = 0)

/-- Atomic program reading variable `1`, succeeding iff `0 < σ 1`, and writing `z := σ 1 + 1` to
variable `2`. -/
def apSetZAddOne : AtomicProgram (Fin 3) ℕ :=
  writeFromSingle 1 2 (fun n ↦ 0 < n) (fun n ↦ n + 1)

/-- Atomic program reading variable `2` and succeeding iff `1 < σ 2`. -/
def apGtOneZ : AtomicProgram (Fin 3) ℕ :=
  guardSingle 2 (fun n ↦ 1 < n)

/-- Always-computable atomic program reading variable `2` without writing any variable. -/
def apDummyZ : AtomicProgram (Fin 3) ℕ :=
  guardSingle 2 (fun _ ↦ True)

private theorem isProgramExtension_double_posY :
    IsProgramExtension Set.univ [apSetYDouble] apPosY := by
  rw [isProgramExtension_iff, hasIODependency_iff, isSoundPE_iff]
  refine ⟨?_, ?_⟩
  · intro x hx
    have hx1 : x = 1 := by simpa [apPosY, guardSingle] using hx
    subst hx1
    exact Or.inr (by simp [apSetYDouble, writeFromSingle])
  · intro σ _ hcomp
    rw [isComputable_iff] at hcomp
    rw [isComputable_append_singleton]
    simp only [execProgram_cons, execProgram_nil, apSetYDouble, writeFromSingle] at hcomp ⊢
    split_ifs at hcomp with hpos
    · refine ⟨Function.update σ 1 (2 * σ 0), by simp [hpos], ?_⟩
      simp only [apPosY, guardSingle, Function.update_self]
      have h2 : 0 < 2 * σ 0 := by omega
      simp [h2]
    · simp at hcomp

private theorem isProgramExtension_double_evenY :
    IsProgramExtension Set.univ [apSetYDouble] apEvenY := by
  rw [isProgramExtension_iff, hasIODependency_iff, isSoundPE_iff]
  refine ⟨?_, ?_⟩
  · intro x hx
    have hx1 : x = 1 := by simpa [apEvenY, guardSingle] using hx
    subst hx1
    exact Or.inr (by simp [apSetYDouble, writeFromSingle])
  · intro σ _ hcomp
    rw [isComputable_iff] at hcomp
    rw [isComputable_append_singleton]
    simp only [execProgram_cons, execProgram_nil, apSetYDouble, writeFromSingle] at hcomp ⊢
    split_ifs at hcomp with hpos
    · refine ⟨Function.update σ 1 (2 * σ 0), by simp [hpos], ?_⟩
      simp only [apEvenY, guardSingle, Function.update_self]
      have hev : (2 * σ 0) % 2 = 0 := by omega
      simp [hev]
    · simp at hcomp

private theorem isProgramExtension_double_addOne_gtOneZ :
    IsProgramExtension Set.univ [apSetYDouble, apSetZAddOne] apGtOneZ := by
  rw [isProgramExtension_iff, hasIODependency_iff, isSoundPE_iff]
  refine ⟨?_, ?_⟩
  · intro x hx
    have hx2 : x = 2 := by simpa [apGtOneZ, guardSingle] using hx
    subst hx2
    exact Or.inr (by simp [apSetYDouble, apSetZAddOne, writeFromSingle])
  · intro σ _ hcomp
    rw [isComputable_iff] at hcomp
    rw [isComputable_append_singleton]
    simp only [execProgram_cons, execProgram_nil, apSetYDouble, apSetZAddOne,
      writeFromSingle] at hcomp ⊢
    split_ifs at hcomp with hpos
    · simp only [Option.bind_some, Function.update_self] at hcomp ⊢
      have h2 : 0 < 2 * σ 0 := by omega
      simp only [h2, ↓reduceIte] at hcomp ⊢
      refine ⟨Function.update (Function.update σ 1 (2 * σ 0)) 2 (2 * σ 0 + 1), by simp [hpos, h2],
        ?_⟩
      simp only [apGtOneZ, guardSingle, Function.update_self]
      have hgt : 1 < 2 * σ 0 + 1 := by omega
      simp [hgt]
    · simp at hcomp

private theorem not_isProgramExtension_posX_zeroX :
    ¬ IsProgramExtension Set.univ [apPosX] apZeroX := by
  intro hpe
  have hsound := ((isProgramExtension_iff _ _ _).1 hpe).2
  have hcomp : IsComputable [apPosX] (fun _ ↦ 1) := by
    rw [isComputable_iff]
    simp [apPosX, guardSingle]
  have hext := (isSoundPE_iff _ _ _).1 hsound (fun _ ↦ 1) (Set.mem_univ _) hcomp
  rw [isComputable_iff] at hext
  simp [apPosX, apZeroX, guardSingle] at hext

private theorem not_isProgramExtension_posY_zeroX :
    ¬ IsProgramExtension Set.univ [apPosY] apZeroX := by
  intro hpe
  have hio := ((isProgramExtension_iff _ _ _).1 hpe).1
  have h0 := (hasIODependency_iff _ _).1 hio 0 (by simp [apZeroX, guardSingle])
  rcases h0 with hpil | hout
  · rw [mem_primaryInputList_singleton_iff] at hpil
    simp [apPosY, guardSingle] at hpil
  · simp [apPosY, guardSingle] at hout

/-! ## Non-vacuity and sharpness witnesses -/

/-- **Witness 1 (IEP vs. Reducible EP, Section 2 `paper.md:62` & Section 4 `paper.md:118`)**:
`⟨[apSetYDouble], apPosY⟩` is a genuine irreducible extended program (`IsIEP Set.univ`), while
adding the superfluous statement `apDummyZ` produces a valid program extension that is NOT
irreducible (`¬ IsIEP Set.univ`). -/
theorem witness_iep_and_reducible_ep :
    (ExtendedProgram.mk [apSetYDouble] apPosY).IsIEP Set.univ ∧
    IsProgramExtension Set.univ [apSetYDouble, apDummyZ] apPosY ∧
    ¬ (ExtendedProgram.mk [apSetYDouble, apDummyZ] apPosY).IsIEP Set.univ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ExtendedProgram.isIEP_iff, isIrreducibleExtension_iff]
    refine ⟨isProgramExtension_double_posY, ?_⟩
    rintro ⟨q, hstrict, hqpe⟩
    have hlt := (strictSublist_iff_sublist_length_lt.1 hstrict).2
    have hqnil : q = [] := List.eq_nil_of_length_eq_zero (by simpa using hlt)
    subst hqnil
    have hio := ((isProgramExtension_iff _ _ _).1 hqpe).1
    have h1 := (hasIODependency_iff _ _).1 hio 1 (by simp [apPosY, guardSingle])
    simp at h1
  · rw [isProgramExtension_iff, hasIODependency_iff, isSoundPE_iff]
    refine ⟨?_, ?_⟩
    · intro x hx
      have hx1 : x = 1 := by simpa [apPosY, guardSingle] using hx
      subst hx1
      exact Or.inr (by simp [apSetYDouble, apDummyZ, writeFromSingle, guardSingle])
    · intro σ _ hcomp
      rw [isComputable_iff] at hcomp
      rw [isComputable_append_singleton]
      simp only [execProgram_cons, execProgram_nil, apSetYDouble, apDummyZ,
        writeFromSingle, guardSingle] at hcomp ⊢
      split_ifs at hcomp with hpos
      · refine ⟨Function.update σ 1 (2 * σ 0), by simp [hpos], ?_⟩
        simp only [apPosY, guardSingle, Function.update_self]
        have h2 : 0 < 2 * σ 0 := by omega
        simp [h2]
      · simp at hcomp
  · intro hirr
    rw [ExtendedProgram.isIEP_iff, isIrreducibleExtension_iff] at hirr
    apply hirr.2
    refine ⟨[apSetYDouble], strictSublist_iff_sublist_length_lt.2 ⟨?_, by simp⟩,
      isProgramExtension_double_posY⟩
    exact List.Sublist.cons_cons _ (List.Sublist.cons _ List.Sublist.slnil)

/-- **Witness 2 (Soundness of Statements of Falsity, Section 4 `paper.md:111-116`)**:
`[apPosX, apZeroX]` is a genuine sound statement of falsity (equivalently, `bottomAP` is a PE of
`[apPosX, apZeroX]`), whereas `[apPosX]` fails falsity soundness on `σ = fun _ ↦ 1`. -/
theorem witness_sound_falsity :
    IsSoundFalsity Set.univ [apPosX, apZeroX] ∧
    IsProgramExtension Set.univ [apPosX, apZeroX] bottomAP ∧
    ¬ IsSoundFalsity Set.univ [apPosX] := by
  have hf : IsSoundFalsity Set.univ [apPosX, apZeroX] := by
    rw [isSoundFalsity_iff]
    intro σ _ hcomp
    rw [isComputable_iff] at hcomp
    simp only [execProgram_cons, execProgram_nil, apPosX, apZeroX, guardSingle] at hcomp
    split_ifs at hcomp with h1
    · simp only [Option.bind_some] at hcomp
      split_ifs at hcomp with h2
      · omega
      · simp at hcomp
    · simp at hcomp
  refine ⟨hf, (isSoundFalsity_iff_isProgramExtension_bottomAP Set.univ _).1 hf, ?_⟩
  rw [not_isSoundFalsity_iff]
  refine ⟨fun _ ↦ 1, Set.mem_univ _, ?_⟩
  rw [isComputable_iff]
  simp [apPosX, guardSingle]

/-- **Witness 3 (Binary I/O Binding Matrix Structural Equivalence, Section 3 `paper.md:92`)**:
Renaming `[apSetYDouble, apPosY]` by the non-trivial permutation `Equiv.swap 0 2` yields a
structurally equivalent program with identical `IOBindingTemplate`, whereas `[apPosX]` has a
distinct template. -/
theorem witness_structural_equiv :
    StructurallyEquiv (renameProgram (Equiv.swap (0 : Fin 3) 2) [apSetYDouble, apPosY])
      [apSetYDouble, apPosY] ∧
    ¬ StructurallyEquiv [apSetYDouble, apPosY] [apPosX] := by
  refine ⟨structurallyEquiv_renameProgram (Equiv.swap (0 : Fin 3) 2) [apSetYDouble, apPosY], ?_⟩
  intro heq
  rw [structurallyEquiv_iff] at heq
  have hlen := (IOBindingTemplate.ext_iff.1 heq).1
  simp at hlen

/-- **Witness 4 (Sharpness of Proof Independence, Section 5 `paper.md:136`)**:
Without proof independence, a 2-cycle of unsound extended programs (`tcl 0 = [1]`, `tcl 1 = [0]`)
satisfies `ax = ∅` (vacuously all axioms are sound) and local proof-step soundness for every
theorem, yet both theorems fail to be valid PEs. -/
theorem circularity_breaks_soundness :
    ∃ (app : Application (Fin 2) (Fin 3) ℕ),
      app.partition.ax = ∅ ∧
      app.partition.th = Finset.univ ∧
      (∀ a ∈ app.partition.ax, app.IsExtension a) ∧
      (∀ t ∈ app.partition.th,
        (∀ j ∈ app.partition.tcl t, app.IsExtension j) → app.IsExtension t) ∧
      ¬ app.partition.IsIndependentPartition ∧
      ¬ app.IsExtension 0 ∧ ¬ app.IsExtension 1 := by
  let prog : Fin 2 → ExtendedProgram (Fin 3) ℕ
    | ⟨0, _⟩ => ⟨[apPosX], apZeroX⟩
    | ⟨1, _⟩ => ⟨[apPosY], apZeroX⟩
  let tcl : Fin 2 → List (Fin 2) := fun i ↦ if i = 0 then [1] else [0]
  let part : ProofPartition (Fin 2) :=
    { known := Finset.univ
      ax := ∅
      th := Finset.univ
      ud := ∅
      disjoint_ax_th := Finset.disjoint_empty_left _
      disjoint_ax_ud := Finset.disjoint_empty_left _
      disjoint_th_ud := Finset.disjoint_empty_right _
      union_eq_known := by simp
      tcl := tcl
      tcl_subset_known := fun _ _ _ ↦ Finset.mem_univ _
      tcl_eq_nil_of_not_th := fun k hk ↦ absurd (Finset.mem_univ k) hk
      tcl_nodup := fun k ↦ by
        dsimp only [tcl]
        split_ifs <;> exact List.nodup_singleton _
      mem_ax_iff_used := fun k _ hk ↦ absurd (Finset.mem_univ k) hk }
  let app : Application (Fin 2) (Fin 3) ℕ := ⟨Set.univ, prog, part⟩
  have hnot0 : ¬ app.IsExtension 0 := not_isProgramExtension_posX_zeroX
  have hnot1 : ¬ app.IsExtension 1 := not_isProgramExtension_posY_zeroX
  refine ⟨app, rfl, rfl, fun a ha ↦ absurd ha (Finset.notMem_empty a), ?_, ?_, hnot0, hnot1⟩
  · intro t _ hdeps
    by_cases ht0 : t = 0
    · subst ht0
      exact absurd (hdeps 1 (by simp [app, part, tcl])) hnot1
    · have ht1 : t = 1 := by omega
      subst ht1
      exact absurd (hdeps 0 (by simp [app, part, tcl])) hnot0
  · intro hind
    have hacyc : Relation.Acyclic (Edge tcl) :=
      (app.partition.isIndependentPartition_iff_acyclic).1 hind
    have h01 : Edge tcl 0 1 := by simp [Edge, tcl]
    have h10 : Edge tcl 1 0 := by simp [Edge, tcl]
    exact hacyc.irrefl 0 (Relation.TransGen.head h01 (.single h10))

/-- **Theorem (Section 5 Minimality Tradeoff, `paper.md:134`)**:
"However, the minimal program length of elements of `ax` does not guarantee that the length of
the list `ax` is minimal." There exists a finite pool of 3 genuine sound PECR extended programs
admitting two complete, independent proof partitions `sShort` and `sSmall` such that every axiom
of `sShort` achieves the global minimum program length (`2`) across the entire pool, yet
`sSmall` uses strictly fewer axioms (`sSmall.ax.card = 1 < 2 = sShort.ax.card`). -/
theorem minimal_axiom_program_length_not_implies_minimal_ax_card :
    ∃ (pool : Fin 3 → ExtendedProgram (Fin 3) ℕ)
      (sShort sSmall : ProofPartition (Fin 3)),
      (∀ i, IsProgramExtension Set.univ (pool i).premise (pool i).conclusion) ∧
      sShort.known = Finset.univ ∧ sSmall.known = Finset.univ ∧
      sShort.IsComplete ∧ sSmall.IsComplete ∧
      sShort.IsIndependentPartition ∧ sSmall.IsIndependentPartition ∧
      (∀ a ∈ sShort.ax, ∀ i, (pool a).toProgram.length ≤ (pool i).toProgram.length) ∧
      sSmall.ax.card < sShort.ax.card := by
  let pool : Fin 3 → ExtendedProgram (Fin 3) ℕ
    | ⟨0, _⟩ => ⟨[apSetYDouble], apPosY⟩
    | ⟨1, _⟩ => ⟨[apSetYDouble], apEvenY⟩
    | ⟨2, _⟩ => ⟨[apSetYDouble, apSetZAddOne], apGtOneZ⟩
  let sShort : ProofPartition (Fin 3) :=
    { known := Finset.univ
      ax := {0, 1}
      th := {2}
      ud := ∅
      disjoint_ax_th := by decide
      disjoint_ax_ud := Finset.disjoint_empty_right _
      disjoint_th_ud := Finset.disjoint_empty_right _
      union_eq_known := by decide
      tcl := fun i ↦ if i = 2 then [0, 1] else []
      tcl_subset_known := fun _ _ _ ↦ Finset.mem_univ _
      tcl_eq_nil_of_not_th := fun k hk ↦ by
        have hne : k ≠ 2 := by simpa using hk
        simp [hne]
      tcl_nodup := fun k ↦ by
        split_ifs
        · decide
        · exact List.nodup_nil
      mem_ax_iff_used := fun k _ hk ↦ by
        match k with
        | ⟨0, _⟩ =>
          refine ⟨fun _ ↦ ⟨2, by simp, by simp⟩, fun _ ↦ by simp⟩
        | ⟨1, _⟩ =>
          refine ⟨fun _ ↦ ⟨2, by simp, by simp⟩, fun _ ↦ by simp⟩
        | ⟨2, _⟩ => exact absurd (by simp) hk }
  let sSmall : ProofPartition (Fin 3) :=
    { known := Finset.univ
      ax := {2}
      th := {0, 1}
      ud := ∅
      disjoint_ax_th := by decide
      disjoint_ax_ud := Finset.disjoint_empty_right _
      disjoint_th_ud := Finset.disjoint_empty_right _
      union_eq_known := by decide
      tcl := fun i ↦ if i = 2 then [] else [2]
      tcl_subset_known := fun _ _ _ ↦ Finset.mem_univ _
      tcl_eq_nil_of_not_th := fun k hk ↦ by
        match k with
        | ⟨0, _⟩ => exact absurd (by simp) hk
        | ⟨1, _⟩ => exact absurd (by simp) hk
        | ⟨2, _⟩ => simp
      tcl_nodup := fun k ↦ by
        split_ifs
        · exact List.nodup_nil
        · exact List.nodup_singleton _
      mem_ax_iff_used := fun k _ hk ↦ by
        match k with
        | ⟨0, _⟩ => exact absurd (by simp) hk
        | ⟨1, _⟩ => exact absurd (by simp) hk
        | ⟨2, _⟩ =>
          refine ⟨fun _ ↦ ⟨0, by simp, by simp⟩, fun _ ↦ by simp⟩ }
  refine ⟨pool, sShort, sSmall, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    match i with
    | ⟨0, _⟩ => exact isProgramExtension_double_posY
    | ⟨1, _⟩ => exact isProgramExtension_double_evenY
    | ⟨2, _⟩ => exact isProgramExtension_double_addOne_gtOneZ
  · exact (IEPPartition.isComplete_iff _).2 rfl
  · exact (IEPPartition.isComplete_iff _).2 rfl
  · rw [sShort.isIndependentPartition_iff_acyclic]
    refine acyclic_of_rank (fun i : Fin 3 ↦ if i = 2 then 1 else 0) fun u v huv ↦ ?_
    change v ∈ (if u = 2 then ([0, 1] : List (Fin 3)) else []) at huv
    split_ifs at huv with hu
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at huv
      rcases huv with rfl | rfl <;> simp [hu]
    · cases huv
  · rw [sSmall.isIndependentPartition_iff_acyclic]
    refine acyclic_of_rank (fun i : Fin 3 ↦ if i = 2 then 0 else 1) fun u v huv ↦ ?_
    change v ∈ (if u = 2 then ([] : List (Fin 3)) else [2]) at huv
    split_ifs at huv with hu
    · cases huv
    · simp only [List.mem_singleton] at huv
      subst huv
      simp [hu]
  · intro a ha i
    have hlen_a : (pool a).toProgram.length = 2 := by
      rcases Finset.mem_insert.1 ha with rfl | ha1
      · simp [pool]
      · rw [Finset.mem_singleton.1 ha1]
        simp [pool]
    rw [hlen_a]
    match i with
    | ⟨0, _⟩ => simp [pool]
    | ⟨1, _⟩ => simp [pool]
    | ⟨2, _⟩ => simp [pool]
  · decide

/-- **Witness 5 (End-to-End 5-IEP Application Session & Action 2 Soundness Recovery)**:
Joint non-vacuity witness instantiating `Application (Fin 5) (Fin 3) ℕ` with:
- sound axioms/theorems (`0, 1, 2`) and an unsound conjecture `3` used to prove `4`;
- experimental refutation of `3` on `{fun _ ↦ 1}`;
- Action 2 `discardInvalid 3` removing `3`, invalidating `4`, keeping `0` and `2`, preserving
  global independence, and guaranteeing every surviving theorem is a genuine `IsProgramExtension`.
-/
theorem witness_end_to_end_application_discard :
    ∃ (app : Application (Fin 5) (Fin 3) ℕ) (sample : Finset (Fin 3 → ℕ)),
      app.partition.IsIndependentPartition ∧
      (sample : Set (Fin 3 → ℕ)) ⊆ app.dom ∧
      ¬ PassesSoundnessSample sample (app.program 3).premise (app.program 3).conclusion ∧
      ¬ app.IsExtension 3 ∧
      (3 : Fin 5) ∉ (app.discardInvalid 3).partition.known ∧
      (4 : Fin 5) ∉ (app.discardInvalid 3).partition.th ∧
      (2 : Fin 5) ∈ (app.discardInvalid 3).partition.th ∧
      (app.discardInvalid 3).partition.IsIndependentPartition ∧
      ∀ t ∈ (app.discardInvalid 3).partition.th, (app.discardInvalid 3).IsExtension t := by
  let prog : Fin 5 → ExtendedProgram (Fin 3) ℕ
    | ⟨0, _⟩ => ⟨[apSetYDouble], apPosY⟩
    | ⟨1, _⟩ => ⟨[apSetYDouble], apEvenY⟩
    | ⟨2, _⟩ => ⟨[apSetYDouble, apSetZAddOne], apGtOneZ⟩
    | ⟨3, _⟩ => ⟨[apPosX], apZeroX⟩
    | ⟨4, _⟩ => ⟨[apPosY], apZeroX⟩
  let tcl : Fin 5 → List (Fin 5) := fun i ↦
    if i = 2 then [0] else if i = 4 then [3] else []
  let part : ProofPartition (Fin 5) :=
    { known := Finset.univ
      ax := {0, 3}
      th := {2, 4}
      ud := {1}
      disjoint_ax_th := by decide
      disjoint_ax_ud := by decide
      disjoint_th_ud := by decide
      union_eq_known := by decide
      tcl := tcl
      tcl_subset_known := fun _ _ _ ↦ Finset.mem_univ _
      tcl_eq_nil_of_not_th := fun k hk ↦ by
        have h2 : k ≠ 2 := fun h ↦ hk (h ▸ by simp)
        have h4 : k ≠ 4 := fun h ↦ hk (h ▸ by simp)
        simp [tcl, h2, h4]
      tcl_nodup := fun k ↦ by
        dsimp only [tcl]
        split_ifs
        · exact List.nodup_singleton _
        · exact List.nodup_singleton _
        · exact List.nodup_nil
      mem_ax_iff_used := fun k _ hk ↦ by
        match k with
        | ⟨0, _⟩ =>
          refine ⟨fun _ ↦ ⟨2, by simp, by simp [tcl]⟩, fun _ ↦ by simp⟩
        | ⟨1, _⟩ =>
          refine ⟨fun h ↦ by simp at h, ?_⟩
          rintro ⟨t, ht, h1t⟩
          rcases Finset.mem_insert.1 ht with rfl | ht4
          · simp [tcl] at h1t
          · rw [Finset.mem_singleton.1 ht4] at h1t
            simp [tcl] at h1t
        | ⟨2, _⟩ => exact absurd (by simp) hk
        | ⟨3, _⟩ =>
          refine ⟨fun _ ↦ ⟨4, by simp, by simp [tcl]⟩, fun _ ↦ by simp⟩
        | ⟨4, _⟩ => exact absurd (by simp) hk }
  let app : Application (Fin 5) (Fin 3) ℕ := ⟨Set.univ, prog, part⟩
  let sample : Finset (Fin 3 → ℕ) := {fun _ ↦ 1}
  have hind : app.partition.IsIndependentPartition := by
    rw [app.partition.isIndependentPartition_iff_acyclic]
    refine acyclic_of_rank (fun i : Fin 5 ↦ if i = 2 ∨ i = 4 then 1 else 0) fun u v huv ↦ ?_
    change v ∈ tcl u at huv
    dsimp only [tcl] at huv
    split_ifs at huv with hu2 hu4
    · subst hu2
      have hv : v = 0 := List.mem_singleton.1 huv
      subst hv
      decide
    · subst hu4
      have hv : v = 3 := List.mem_singleton.1 huv
      subst hv
      decide
    · exact absurd huv List.not_mem_nil
  have hfail :
      ¬ PassesSoundnessSample sample (app.program 3).premise (app.program 3).conclusion := by
    intro hpass
    have hcomp : IsComputable [apPosX] (fun _ ↦ 1) := by
      rw [isComputable_iff]
      simp [apPosX, guardSingle]
    have hext := (passesSoundnessSample_iff _ _ _).1 hpass (fun _ ↦ 1)
      (Finset.mem_singleton_self _) hcomp
    rw [isComputable_iff] at hext
    simp [app, prog, apPosX, apZeroX, guardSingle] at hext
  have hax : ∀ a ∈ app.partition.ax, a ≠ 3 → app.IsExtension a := by
    intro a ha hne
    rcases Finset.mem_insert.1 ha with rfl | ha3
    · exact isProgramExtension_double_posY
    · exact absurd (Finset.mem_singleton.1 ha3) hne
  have hstep : ∀ t ∈ app.partition.th,
      (∀ j ∈ app.partition.tcl t, app.IsExtension j) → app.IsExtension t := by
    intro t ht hdeps
    rcases Finset.mem_insert.1 ht with rfl | ht4
    · exact isProgramExtension_double_addOne_gtOneZ
    · rw [Finset.mem_singleton.1 ht4] at hdeps
      have h3mem : (3 : Fin 5) ∈ app.partition.tcl 4 := by simp [app, part, tcl]
      exact absurd (hdeps 3 h3mem) not_isProgramExtension_posX_zeroX
  obtain ⟨hnot3, h3notknown, hind', hsound'⟩ :=
    app.sound_theorems_after_discardInvalid hind (Set.subset_univ _) hfail hax hstep
  have h4notth : (4 : Fin 5) ∉ (app.discardInvalid 3).partition.th := by
    change (4 : Fin 5) ∉ (app.partition.discardInvalid 3).th
    rw [ProofPartition.mem_th_discardInvalid_iff]
    rintro ⟨_, _, hnot34⟩
    apply hnot34
    rw [mem_traceDeps_iff]
    refine Relation.TransGen.single ?_
    change (3 : Fin 5) ∈ tcl 4
    simp [tcl]
  have h2th : (2 : Fin 5) ∈ (app.discardInvalid 3).partition.th := by
    change (2 : Fin 5) ∈ (app.partition.discardInvalid 3).th
    rw [ProofPartition.mem_th_discardInvalid_iff]
    refine ⟨by decide, by simp [app, part], ?_⟩
    rw [mem_traceDeps_iff]
    intro h23
    obtain ⟨y, h2y, hy3⟩ := Relation.TransGen.head'_iff.1 h23
    have hy0 : y = 0 := by
      change y ∈ tcl 2 at h2y
      simpa [tcl] using h2y
    subst hy0
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 hy3 with h03 | h03t
    · exact absurd h03 (by decide)
    · obtain ⟨z, h0z, _⟩ := Relation.TransGen.head'_iff.1 h03t
      change z ∈ tcl 0 at h0z
      simp [tcl] at h0z
  exact ⟨app, sample, hind, Set.subset_univ _, hfail, hnot3, h3notknown, h4notth, h2th,
    hind', hsound'⟩

end Papers.arxiv_2405_12551
