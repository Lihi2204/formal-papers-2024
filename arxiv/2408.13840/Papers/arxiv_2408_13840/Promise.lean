module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky, Marcin Kozik, Florent
   Madelaine, Barnaby Martin, Michal Wrona, "Model-checking positive equality free logic on a
   fixed structure (direttissima)", arXiv:2408.13840, https://arxiv.org/abs/2408.13840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13840.Defs
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.Prenex
import Papers.arxiv_2408_13840.Duality
import Papers.arxiv_2408_13840.Hardness
import Papers.arxiv_2408_13840.PSpaceFinite
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT

/-!
# Promise Model-Checking (`PMC`) and Concrete Templates (`main.tex:851-895`)

Formalization of the Promise Problems appendix (`main.tex:851-895`) of `arXiv:2408.13840`:

## Main definitions

* `Papers.arxiv_2408_13840.PMC`: the promise model-checking problem $\mathrm{PMC}(\mathcal{A},
  \mathcal{B})$ with yes-instances $\mathrm{MC}(\mathcal{A})$ and no-instances
  $\mathrm{MC}(\mathcal{B})^c$ whenever $\mathrm{MC}(\mathcal{A}) \subseteq
  \mathrm{MC}(\mathcal{B})$.
* `Papers.arxiv_2408_13840.PromiseCoNPHard`, `Papers.arxiv_2408_13840.PromisePSPACEHard`,
  `Papers.arxiv_2408_13840.PromisePSPACEComplete`: promise-problem hardness and completeness
  for $\mathrm{co\text{-}NP}$ and $\mathrm{PSPACE}$.
* `Papers.arxiv_2408_13840.threeUnaryLang`, `threeUnaryVocab`, `structA1`, `structB1`,
  `structA2`, `structB2`: the two concrete 3-unary promise templates from `main.tex:870-894`.

## Main results

* `Papers.arxiv_2408_13840.promiseNPHard_PMC_of_breaksAnd`,
  `Papers.arxiv_2408_13840.promiseCoNPHard_PMC_of_breaksOr`,
  `Papers.arxiv_2408_13840.promisePSPACEHard_PMC_of_breaksAnd_breaksOr`:
  **Lemma `lem:marcin-after-bodirsky-et-al-promise`** (`main.tex:860-868`).
* `Papers.arxiv_2408_13840.pspaceComplete_PMC_template1`: **Promise Corollary**
  (`main.tex:880-882`), proving $\mathrm{PMC}(\mathcal{A}_1, \mathcal{B}_1)$ is
  $\mathrm{PSPACE}$-complete.
* `Papers.arxiv_2408_13840.template2_triple_breaking` and
  `Papers.arxiv_2408_13840.template2_pair_breaksAnd_B2_not_A2`: remarks on the open template
  $(\mathcal{A}_2, \mathcal{B}_2)$ (`main.tex:885-894`).
-/

public section

namespace Papers.arxiv_2408_13840

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### Promise model-checking and promise hardness/completeness -/

section PromiseDefs

/-- The promise model-checking problem $\mathrm{PMC}(\mathcal{A}, \mathcal{B})$
(`main.tex:857`): accept sentences true in $\mathcal{A}$ and reject sentences false in
$\mathcal{B}$, given the promise $\mathrm{MC}(\mathcal{A}) \subseteq \mathrm{MC}(\mathcal{B})$. -/
@[expose] def PMC (L : Language.{0, 0}) (A B : Type*) [L.Structure A] [L.Structure B]
    (hsub : MC L A ⊆ MC L B) : PromiseProblem (PEFSentence L) where
  yes := MC L A
  no := (MC L B)ᶜ
  disjoint := Set.disjoint_compl_right_iff_subset.mpr hsub

/-- A promise problem is `coNP`-hard when every problem in `coNP` (with any encoding) reduces to
it via a polynomial-time promise reduction from `PromiseProblem.ofSet`. -/
@[expose] def PromiseCoNPHard {β : Type} (encB : β ↪ List Bool) (Y : PromiseProblem β) : Prop :=
  HardUnder (fun enc A Y => PromiseProblem.PolyTimeReducible enc encB (PromiseProblem.ofSet A) Y)
    @coNP Y

/-- A promise problem is `PSPACE`-hard when every problem in `PSPACE` (with any encoding) reduces
to it via a polynomial-time promise reduction from `PromiseProblem.ofSet`. -/
@[expose] def PromisePSPACEHard {β : Type} (encB : β ↪ List Bool) (Y : PromiseProblem β) : Prop :=
  HardUnder (fun enc A Y => PromiseProblem.PolyTimeReducible enc encB (PromiseProblem.ofSet A) Y)
    @PSPACE Y

/-- A promise problem is `PSPACE`-complete when it belongs to `promiseClass (PSPACE encB)` and is
`PSPACE`-hard. -/
@[expose] def PromisePSPACEComplete {β : Type} (encB : β ↪ List Bool)
    (Y : PromiseProblem β) : Prop :=
  Y ∈ promiseClass (PSPACE encB) ∧ PromisePSPACEHard encB Y

theorem promiseCoNPHard_iff_npHard_compl {β : Type} {encB : β ↪ List Bool}
    {Y : PromiseProblem β} :
    PromiseCoNPHard encB Y ↔ PromiseProblem.NPHard encB Yᶜ := by
  constructor
  · intro h α encA A hA
    have hAc : Aᶜ ∈ coNP encA := by rw [mem_coNP, compl_compl]; exact hA
    obtain ⟨f, hf, hyes, hno⟩ := h encA Aᶜ hAc
    refine ⟨f, hf, fun a ha => ?_, fun a ha => ?_⟩
    · have : a ∈ (PromiseProblem.ofSet Aᶜ).no := by simpa [PromiseProblem.no_ofSet] using ha
      exact hno this
    · have : a ∈ (PromiseProblem.ofSet Aᶜ).yes := ha
      exact hyes this
  · intro h α encA A hA
    have hAc : Aᶜ ∈ NP encA := mem_coNP.mp hA
    obtain ⟨f, hf, hyes, hno⟩ := h encA Aᶜ hAc
    refine ⟨f, hf, fun a ha => ?_, fun a ha => ?_⟩
    · have : a ∈ (PromiseProblem.ofSet Aᶜ).no := by simpa [PromiseProblem.no_ofSet] using ha
      exact hno this
    · have : a ∈ (PromiseProblem.ofSet Aᶜ).yes := ha
      exact hyes this

theorem promisePSPACEHard_of_polyTimeReducible_TQBFCNF {β : Type} {encB : β ↪ List Bool}
    {Y : PromiseProblem β}
    (h : PromiseProblem.PolyTimeReducible encPrenexCNF encB (PromiseProblem.ofSet TQBFCNF) Y) :
    PromisePSPACEHard encB Y := fun {_α} encA A hA =>
  (PromiseProblem.polyTimeReducible_ofSet_iff.mpr (TQBFCNF_pspaceHard encA A hA)).trans h

end PromiseDefs

/-! ### Lemma `lem:marcin-after-bodirsky-et-al-promise` (`main.tex:860-868`) -/

section PromiseHardness

variable {L : Language.{0, 0}} (v : Vocabulary L) {A B : Type*}
  [Nonempty B] [SA : L.Structure A] [SB : L.Structure B]

/-- **Lemma `lem:marcin-after-bodirsky-et-al-promise`** (bullet 1, `main.tex:863`):
if a single sentence breaks `∧` on both `A` and `B`, then `PMC(A, B)` is `NP`-hard. -/
theorem promiseNPHard_PMC_of_breaksAnd (hsub : MC L A ⊆ MC L B)
    (hAnd : ∃ (qs : List (QKind × ℕ)) (φ₁ φ₂ : PEFFormula L),
      FormulaBreaksAnd L A qs φ₁ φ₂ ∧ FormulaBreaksAnd L B qs φ₁ φ₂) :
    PromiseProblem.NPHard (encPEFSentence v) (PMC L A B hsub) := by
  obtain ⟨qs, φ₁, φ₂, hEA, hEB⟩ := hAnd
  refine PromiseProblem.npHard_of_polyTimeReducible_SAT
    ⟨reduceSATOfGadget qs φ₁ φ₂ hEA.1,
     computableInPolyTime_reduceSATOfGadget v qs φ₁ φ₂ hEA.1,
     fun M hM => reduceSATOfGadget_models_of_mem_SAT hEA hM,
     fun M hM => reduceSATOfGadget_notMem_of_notMem_SAT hEB hM⟩

/-- **Lemma `lem:marcin-after-bodirsky-et-al-promise`** (bullet 2, `main.tex:864`):
if a single sentence breaks `∨` on both `A` and `B`, then `PMC(A, B)` is `coNP`-hard. -/
theorem promiseCoNPHard_PMC_of_breaksOr [Nonempty A] [L.IsRelational] (hsub : MC L A ⊆ MC L B)
    (hOr : ∃ (qs : List (QKind × ℕ)) (ψ₁ ψ₂ : PEFFormula L),
      FormulaBreaksOr L A qs ψ₁ ψ₂ ∧ FormulaBreaksOr L B qs ψ₁ ψ₂) :
    PromiseCoNPHard (encPEFSentence v) (PMC L A B hsub) := by
  rw [promiseCoNPHard_iff_npHard_compl]
  obtain ⟨qs, ψ₁, ψ₂, hUA, hUB⟩ := hOr
  let qsD := qs.map fun q => (q.1.dual, q.2)
  have hEA : @FormulaBreaksAnd L A (@dualStructure L _ A SA) qsD ψ₁.dual ψ₂.dual :=
    (formulaBreaksAnd_dual_iff (B := A) qs ψ₁ ψ₂).mpr hUA
  have hEB : @FormulaBreaksAnd L B (@dualStructure L _ B SB) qsD ψ₁.dual ψ₂.dual :=
    (formulaBreaksAnd_dual_iff (B := B) qs ψ₁ ψ₂).mpr hUB
  let f : CNF ℕ → PEFSentence L :=
    PEFSentence.dual ∘ reduceSATOfGadget qsD ψ₁.dual ψ₂.dual hEB.1
  have hf : ComputableInPolyTime f encCNF (encPEFSentence v) :=
    (computableInPolyTime_dual v).comp
      (computableInPolyTime_reduceSATOfGadget v qsD ψ₁.dual ψ₂.dual hEB.1)
  refine PromiseProblem.npHard_of_polyTimeReducible_SAT ⟨f, hf, fun M hM => ?_, fun M hM => ?_⟩
  · -- `M ∈ SAT` → `reduceSATOfGadget M ∈ MC (dual B)` → `(reduceSATOfGadget M).dual ∉ MC B`
    have hB : reduceSATOfGadget qsD ψ₁.dual ψ₂.dual hEB.1 M ∈
        @MC L B (@dualStructure L _ B SB) :=
      @reduceSATOfGadget_models_of_mem_SAT L B (@dualStructure L _ B SB) _ _ _ hEB M hM
    change f M ∉ MC L B
    intro hmem
    have hnot := (mem_MC_dual_iff (B := B) (f M)).mp hmem
    dsimp only [f, Function.comp_def] at hnot
    rw [PEFSentence.dual_dual] at hnot
    exact hnot hB
  · -- `M ∉ SAT` → `reduceSATOfGadget M ∉ MC (dual A)` → `(reduceSATOfGadget M).dual ∈ MC A`
    have hA : reduceSATOfGadget qsD ψ₁.dual ψ₂.dual hEB.1 M ∉
        @MC L A (@dualStructure L _ A SA) :=
      @reduceSATOfGadget_notMem_of_notMem_SAT L A _ (@dualStructure L _ A SA) _ _ _ hEA M hM
    change f M ∈ MC L A
    have hiff := mem_MC_dual_iff (B := A) (f M)
    dsimp only [f, Function.comp_def] at hiff
    rw [PEFSentence.dual_dual] at hiff
    exact hiff.mpr hA

/-- **Lemma `lem:marcin-after-bodirsky-et-al-promise`** (bullet 3, `main.tex:865`):
if a single sentence breaks `∧` on both `A` and `B`, and a single sentence breaks `∨` on both `A`
and `B`, then `PMC(A, B)` is `PSPACE`-hard. -/
theorem promisePSPACEHard_PMC_of_breaksAnd_breaksOr (hsub : MC L A ⊆ MC L B)
    (hAnd : ∃ (qs : List (QKind × ℕ)) (φ₁ φ₂ : PEFFormula L),
      FormulaBreaksAnd L A qs φ₁ φ₂ ∧ FormulaBreaksAnd L B qs φ₁ φ₂)
    (hOr : ∃ (qs : List (QKind × ℕ)) (ψ₁ ψ₂ : PEFFormula L),
      FormulaBreaksOr L A qs ψ₁ ψ₂ ∧ FormulaBreaksOr L B qs ψ₁ ψ₂) :
    PromisePSPACEHard (encPEFSentence v) (PMC L A B hsub) := by
  obtain ⟨qsE, φ₁, φ₂, hEA, hEB⟩ := hAnd
  obtain ⟨qsU, ψ₁, ψ₂, hUA, hUB⟩ := hOr
  refine promisePSPACEHard_of_polyTimeReducible_TQBFCNF
    ⟨reduceTQBFOfGadgets qsE qsU φ₁ φ₂ ψ₁ ψ₂ hEA.1 hUA.1,
     computableInPolyTime_reduceTQBFOfGadgets v qsE qsU φ₁ φ₂ ψ₁ ψ₂ hEA.1 hUA.1,
     fun x hx => reduceTQBFOfGadgets_models_of_mem_TQBFCNF hEA hUA hx,
     fun x hx => reduceTQBFOfGadgets_notMem_of_notMem_TQBFCNF hEB hUB hx⟩

end PromiseHardness

/-! ### Surjective hyper-homomorphism preservation and concrete templates (`main.tex:870-894`) -/

section ConcreteTemplates

/-- A surjective hyper-homomorphism `H : A → B → Prop` preserves satisfaction of every positive
equality-free formula, hence implies `MC L A ⊆ MC L B`. -/
theorem subset_MC_of_surjHyperHom {L : Language.{0, 0}} {A B : Type*}
    [L.Structure A] [L.Structure B] (H : A → B → Prop)
    (hLeft : ∀ a : A, ∃ b : B, H a b) (hRight : ∀ b : B, ∃ a : A, H a b)
    (hPres : ∀ {n} (r : L.Relations n) (a : Fin n → A) (b : Fin n → B),
      Structure.RelMap r a → (∀ i, H (a i) (b i)) → Structure.RelMap r b) :
    MC L A ⊆ MC L B := by
  have hreal : ∀ (φ : PEFFormula L) (ρA : ℕ → A) (ρB : ℕ → B),
      (∀ x, H (ρA x) (ρB x)) → φ.Realize A ρA → φ.Realize B ρB := by
    intro φ
    induction φ with
    | rel r args =>
      intro ρA ρB hH hA
      exact hPres r (fun i => ρA (args i)) (fun i => ρB (args i)) hA fun i => hH (args i)
    | and φ₁ φ₂ ih₁ ih₂ =>
      intro ρA ρB hH ⟨h1, h2⟩
      exact ⟨ih₁ ρA ρB hH h1, ih₂ ρA ρB hH h2⟩
    | or φ₁ φ₂ ih₁ ih₂ =>
      intro ρA ρB hH h12
      rcases h12 with h1 | h2
      · exact Or.inl (ih₁ ρA ρB hH h1)
      · exact Or.inr (ih₂ ρA ρB hH h2)
    | all x φ ih =>
      intro ρA ρB hH hA b
      obtain ⟨a, hab⟩ := hRight b
      refine ih (Function.update ρA x a) (Function.update ρB x b) (fun z => ?_) (hA a)
      by_cases hzx : z = x
      · subst hzx; simpa using hab
      · rw [Function.update_of_ne hzx, Function.update_of_ne hzx]; exact hH z
    | ex x φ ih =>
      intro ρA ρB hH ⟨a, ha⟩
      obtain ⟨b, hab⟩ := hLeft a
      refine ⟨b, ih (Function.update ρA x a) (Function.update ρB x b) (fun z => ?_) ha⟩
      by_cases hzx : z = x
      · subst hzx; simpa using hab
      · rw [Function.update_of_ne hzx, Function.update_of_ne hzx]; exact hH z
  intro s hs ρB
  choose g hg using hRight
  exact hreal s.formula (fun x => g (ρB x)) ρB (fun x => hg (ρB x)) (hs _)

/-- Relational signature with three unary predicates `U₁, U₂, U₃` (`main.tex:870, 885`). -/
@[expose] def threeUnaryLang : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 1 => Fin 3
    | _ => Empty

/-- `threeUnaryLang` is purely relational. -/
instance instIsRelationalThreeUnaryLang : threeUnaryLang.IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- Finite vocabulary for `threeUnaryLang` (`U₁, U₂, U₃`). -/
@[expose] def threeUnaryVocab : Vocabulary threeUnaryLang where
  count := 3
  symbol :=
    { toFun := fun i => ⟨1, i⟩
      invFun := by
        rintro ⟨n, r⟩
        match n, r with
        | 1, i => exact i
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨n, r⟩
        match n, r with
        | 1, i => rfl }

/-- Helper unary atom `U_i(x)` in `threeUnaryLang`. -/
@[expose] def unaryAtom (i : Fin 3) (x : ℕ) : PEFFormula threeUnaryLang :=
  .rel (k := 1) (r := (i : threeUnaryLang.Relations 1)) ![x]

private theorem freeVars_unaryAtom (i : Fin 3) (x : ℕ) :
    (unaryAtom i x).freeVars = {x} := by
  refine (PEFFormula.freeVars_rel (L := threeUnaryLang) (n := 1)
    (r := (i : threeUnaryLang.Relations 1)) ![x]).trans ?_
  ext z; simp

/-! #### Template 1: `(A₁, B₁)` (`main.tex:870-882`) -/

/-- Structure `A₁` on `Fin 4` (`{1,2,3,4}` indexed `0..3`, `main.tex:873-876`):
`U₁ = {0}`, `U₂ = {1, 2}`, `U₃ = {2, 3}`. -/
@[instance_reducible, expose] def structA1 : threeUnaryLang.Structure (Fin 4) where
  RelMap {n} r x :=
    match n, r with
    | 1, i =>
        match i.1 with
        | 0 => x 0 = 0
        | 1 => x 0 = 1 ∨ x 0 = 2
        | _ => x 0 = 2 ∨ x 0 = 3

/-- Structure `B₁` on `Fin 6` (`{1,2,3,4,5,6}` indexed `0..5`, `main.tex:873-876`):
`U₁ = {0, 1, 2}`, `U₂ = {2, 3, 4}`, `U₃ = {3, 4, 5}`. -/
@[instance_reducible, expose] def structB1 : threeUnaryLang.Structure (Fin 6) where
  RelMap {n} r x :=
    match n, r with
    | 1, i =>
        match i.1 with
        | 0 => x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2
        | 1 => x 0 = 2 ∨ x 0 = 3 ∨ x 0 = 4
        | _ => x 0 = 3 ∨ x 0 = 4 ∨ x 0 = 5

/-- Every positive equality-free sentence true on `A₁` is true on `B₁` (`main.tex:870-879`). -/
theorem mc_structA1_subset_structB1 :
    @MC threeUnaryLang (Fin 4) structA1 ⊆ @MC threeUnaryLang (Fin 6) structB1 := by
  let _ : threeUnaryLang.Structure (Fin 4) := structA1
  let _ : threeUnaryLang.Structure (Fin 6) := structB1
  let H : Fin 4 → Fin 6 → Prop := fun a b =>
    (a = 0 ∧ (b = 0 ∨ b = 1)) ∨
    (a = 1 ∧ b = 2) ∨
    (a = 2 ∧ (b = 3 ∨ b = 4)) ∨
    (a = 3 ∧ b = 5)
  refine subset_MC_of_surjHyperHom H ?_ ?_ ?_
  · intro a
    fin_cases a
    · exact ⟨0, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · exact ⟨2, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨3, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩
    · exact ⟨5, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  · intro b
    fin_cases b
    · exact ⟨0, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · exact ⟨0, Or.inl ⟨rfl, Or.inr rfl⟩⟩
    · exact ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩
    · exact ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))⟩
    · exact ⟨3, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  · intro n r a b hA hH
    match n, r with
    | 1, (i : Fin 3) =>
      have h0 := hH 0
      fin_cases i
      · change a 0 = 0 at hA
        change b 0 = 0 ∨ b 0 = 1 ∨ b 0 = 2
        rcases h0 with ⟨_, hb | hb⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
        · exact Or.inl hb
        · exact Or.inr (Or.inl hb)
        · exact absurd (hA.symm.trans ha) (by decide)
        · exact absurd (hA.symm.trans ha) (by decide)
        · exact absurd (hA.symm.trans ha) (by decide)
      · change a 0 = 1 ∨ a 0 = 2 at hA
        change b 0 = 2 ∨ b 0 = 3 ∨ b 0 = 4
        rcases h0 with ⟨ha, _⟩ | ⟨_, hb⟩ | ⟨_, hb | hb⟩ | ⟨ha, _⟩
        · rcases hA with h | h <;> exact absurd (h.symm.trans ha) (by decide)
        · exact Or.inl hb
        · exact Or.inr (Or.inl hb)
        · exact Or.inr (Or.inr hb)
        · rcases hA with h | h <;> exact absurd (h.symm.trans ha) (by decide)
      · change a 0 = 2 ∨ a 0 = 3 at hA
        change b 0 = 3 ∨ b 0 = 4 ∨ b 0 = 5
        rcases h0 with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨_, hb | hb⟩ | ⟨_, hb⟩
        · rcases hA with h | h <;> exact absurd (h.symm.trans ha) (by decide)
        · rcases hA with h | h <;> exact absurd (h.symm.trans ha) (by decide)
        · exact Or.inl hb
        · exact Or.inr (Or.inl hb)
        · exact Or.inr (Or.inr hb)

/-- The sentence `∃ x, U₁(x) ∧ U₃(x)` breaks `∧` simultaneously on `A₁` and `B₁`
(`main.tex:879`). -/
theorem breaksAnd_template1 :
    @FormulaBreaksAnd threeUnaryLang (Fin 4) structA1
      [(.ex, 0)] (unaryAtom 0 0) (unaryAtom 2 0) ∧
    @FormulaBreaksAnd threeUnaryLang (Fin 6) structB1
      [(.ex, 0)] (unaryAtom 0 0) (unaryAtom 2 0) := by
  have hcl : (applyPrefix [(.ex, 0)] ((unaryAtom 0 0).and (unaryAtom 2 0))).Closed := by
    rw [PEFFormula.closed_iff]
    ext z
    simp [freeVars_unaryAtom]
  constructor
  · let _ : threeUnaryLang.Structure (Fin 4) := structA1
    refine ⟨hcl, ?_, fun _ => ⟨0, rfl⟩, fun _ => ⟨2, Or.inl rfl⟩⟩
    intro h
    obtain ⟨x, h1, h3⟩ := h (fun _ => 0)
    change x = 0 at h1
    change x = 2 ∨ x = 3 at h3
    subst h1; rcases h3 with h3 | h3 <;> exact absurd h3 (by decide)
  · let _ : threeUnaryLang.Structure (Fin 6) := structB1
    refine ⟨hcl, ?_, fun _ => ⟨0, Or.inl rfl⟩, fun _ => ⟨3, Or.inl rfl⟩⟩
    intro h
    obtain ⟨x, h1, h3⟩ := h (fun _ => 0)
    change x = 0 ∨ x = 1 ∨ x = 2 at h1
    change x = 3 ∨ x = 4 ∨ x = 5 at h3
    rcases h1 with rfl | rfl | rfl <;> rcases h3 with h3 | h3 | h3 <;> exact absurd h3 (by decide)

/-- The sentence `∀ x, (U₁(x) ∨ U₂(x)) ∨ U₃(x)` breaks `∨` simultaneously on `A₁` and `B₁`
(`main.tex:879`). -/
theorem breaksOr_template1 :
    @FormulaBreaksOr threeUnaryLang (Fin 4) structA1
      [(.all, 0)] ((unaryAtom 0 0).or (unaryAtom 1 0)) (unaryAtom 2 0) ∧
    @FormulaBreaksOr threeUnaryLang (Fin 6) structB1
      [(.all, 0)] ((unaryAtom 0 0).or (unaryAtom 1 0)) (unaryAtom 2 0) := by
  have hcl : (applyPrefix [(.all, 0)]
      (((unaryAtom 0 0).or (unaryAtom 1 0)).or (unaryAtom 2 0))).Closed := by
    rw [PEFFormula.closed_iff]
    ext z
    simp [freeVars_unaryAtom]
  constructor
  · let _ : threeUnaryLang.Structure (Fin 4) := structA1
    refine ⟨hcl, fun _ x => ?_, ?_, ?_⟩
    · fin_cases x
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · intro h
      have h3 := h (fun _ => 0) 3
      change (3 : Fin 4) = 0 ∨ ((3 : Fin 4) = 1 ∨ (3 : Fin 4) = 2) at h3
      rcases h3 with h3 | h3 | h3 <;> exact absurd h3 (by decide)
    · intro h
      have h0 := h (fun _ => 0) 0
      change (0 : Fin 4) = 2 ∨ (0 : Fin 4) = 3 at h0
      rcases h0 with h0 | h0 <;> exact absurd h0 (by decide)
  · let _ : threeUnaryLang.Structure (Fin 6) := structB1
    refine ⟨hcl, fun _ x => ?_, ?_, ?_⟩
    · fin_cases x
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · intro h
      have h5 := h (fun _ => 0) 5
      change ((5 : Fin 6) = 0 ∨ (5 : Fin 6) = 1 ∨ (5 : Fin 6) = 2) ∨
        ((5 : Fin 6) = 2 ∨ (5 : Fin 6) = 3 ∨ (5 : Fin 6) = 4) at h5
      rcases h5 with (h5 | h5 | h5) | (h5 | h5 | h5) <;> exact absurd h5 (by decide)
    · intro h
      have h0 := h (fun _ => 0) 0
      change (0 : Fin 6) = 3 ∨ (0 : Fin 6) = 4 ∨ (0 : Fin 6) = 5 at h0
      rcases h0 with h0 | h0 | h0 <;> exact absurd h0 (by decide)

/-- **Promise Corollary** (`main.tex:880-882`): $\mathrm{PMC}(\mathcal{A}_1, \mathcal{B}_1)$ is
$\mathrm{PSPACE}$-complete. -/
theorem pspaceComplete_PMC_template1 :
    PromisePSPACEComplete (encPEFSentence threeUnaryVocab)
      (@PMC threeUnaryLang (Fin 4) (Fin 6) structA1 structB1 mc_structA1_subset_structB1) := by
  let _ : threeUnaryLang.Structure (Fin 4) := structA1
  let _ : threeUnaryLang.Structure (Fin 6) := structB1
  constructor
  · rw [mem_promiseClass]
    refine ⟨@MC threeUnaryLang (Fin 4) structA1,
      @mem_PSPACE_MC_of_finite threeUnaryLang threeUnaryVocab (Fin 4) _ _ structA1,
      Set.Subset.rfl, Set.disjoint_compl_right_iff_subset.mpr mc_structA1_subset_structB1⟩
  · exact @promisePSPACEHard_PMC_of_breaksAnd_breaksOr threeUnaryLang threeUnaryVocab
      (Fin 4) (Fin 6) _ structA1 structB1 mc_structA1_subset_structB1
      ⟨[(.ex, 0)], unaryAtom 0 0, unaryAtom 2 0, breaksAnd_template1⟩
      ⟨[(.all, 0)], (unaryAtom 0 0).or (unaryAtom 1 0), unaryAtom 2 0, breaksOr_template1⟩

/-! #### Template 2: open problem `(A₂, B₂)` (`main.tex:885-894`) -/

/-- Structure `A₂` on `Fin 3` (`{1,2,3}` indexed `0..2`, `main.tex:888-891`):
`U_i^{A₂} = {i}`. -/
@[instance_reducible, expose] def structA2 : threeUnaryLang.Structure (Fin 3) where
  RelMap {n} r x :=
    match n, r with
    | 1, i => x 0 = i

/-- Structure `B₂` on `Fin 3` (`{1,2,3}` indexed `0..2`, `main.tex:888-891`):
`U_i^{B₂} = {i}ᶜ`. -/
@[instance_reducible, expose] def structB2 : threeUnaryLang.Structure (Fin 3) where
  RelMap {n} r x :=
    match n, r with
    | 1, i => x 0 ≠ i

/-- Every positive equality-free sentence true on `A₂` is true on `B₂` (via the surjective
hyper-homomorphism `a ≠ b`). -/
theorem mc_structA2_subset_structB2 :
    @MC threeUnaryLang (Fin 3) structA2 ⊆ @MC threeUnaryLang (Fin 3) structB2 := by
  refine @subset_MC_of_surjHyperHom threeUnaryLang (Fin 3) (Fin 3) structA2 structB2
    (fun a b : Fin 3 => a ≠ b) ?_ ?_ ?_
  · intro a; fin_cases a
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩
  · intro b; fin_cases b
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩
  · intro n r a b hA hH
    match n, r with
    | 1, i =>
      change a 0 = i at hA
      change b 0 ≠ i
      intro hb
      exact hH 0 (hA.trans hb.symm)

/-- On `(A₂, B₂)`, each unary relation `U_i^{A₂}` and `U_i^{B₂}` are set-theoretic complements
(`main.tex:894`). -/
theorem structA2_structB2_compl (i : Fin 3) (x : Fin 1 → Fin 3) :
    structB2.RelMap (n := 1) i x ↔ ¬ structA2.RelMap (n := 1) i x := Iff.rfl

/-- Triple breaking on `(A₂, B₂)` (`main.tex:894`): the triple conjunction `∃ x, U₁ ∧ U₂ ∧ U₃` is
false on both while each individual `∃ x, U_i` holds on both; dually the triple disjunction
`∀ x, U₁ ∨ U₂ ∨ U₃` holds on both while each individual `∀ x, U_i` fails on both. -/
theorem template2_triple_breaking :
    (¬ @PEFFormula.Models threeUnaryLang (Fin 3) structA2
        (applyPrefix [(.ex, 0)] (((unaryAtom 0 0).and (unaryAtom 1 0)).and (unaryAtom 2 0)))) ∧
    (¬ @PEFFormula.Models threeUnaryLang (Fin 3) structB2
        (applyPrefix [(.ex, 0)] (((unaryAtom 0 0).and (unaryAtom 1 0)).and (unaryAtom 2 0)))) ∧
    (∀ i : Fin 3,
      @PEFFormula.Models threeUnaryLang (Fin 3) structA2 (applyPrefix [(.ex, 0)] (unaryAtom i 0)) ∧
      @PEFFormula.Models threeUnaryLang (Fin 3) structB2
        (applyPrefix [(.ex, 0)] (unaryAtom i 0))) ∧
    (@PEFFormula.Models threeUnaryLang (Fin 3) structA2
        (applyPrefix [(.all, 0)] (((unaryAtom 0 0).or (unaryAtom 1 0)).or (unaryAtom 2 0)))) ∧
    (@PEFFormula.Models threeUnaryLang (Fin 3) structB2
        (applyPrefix [(.all, 0)] (((unaryAtom 0 0).or (unaryAtom 1 0)).or (unaryAtom 2 0)))) ∧
    (∀ i : Fin 3,
      ¬ @PEFFormula.Models threeUnaryLang (Fin 3) structA2
          (applyPrefix [(.all, 0)] (unaryAtom i 0)) ∧
      ¬ @PEFFormula.Models threeUnaryLang (Fin 3) structB2
          (applyPrefix [(.all, 0)] (unaryAtom i 0))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨x, ⟨h0, h1⟩, _⟩ := h (fun _ => 0)
    change x = 0 at h0; change x = 1 at h1
    exact absurd (h0.symm.trans h1) (by decide)
  · intro h
    obtain ⟨x, ⟨h0, h1⟩, h2⟩ := h (fun _ => 0)
    change x ≠ 0 at h0; change x ≠ 1 at h1; change x ≠ 2 at h2
    fin_cases x <;> contradiction
  · intro i
    constructor
    · intro _; exact ⟨i, rfl⟩
    · intro _; fin_cases i
      · exact ⟨1, by change (1 : Fin 3) ≠ 0; decide⟩
      · exact ⟨2, by change (2 : Fin 3) ≠ 1; decide⟩
      · exact ⟨0, by change (0 : Fin 3) ≠ 2; decide⟩
  · intro _ x; fin_cases x
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr rfl
  · intro _ x; fin_cases x
    · exact Or.inl (Or.inr (by change (0 : Fin 3) ≠ 1; decide))
    · exact Or.inl (Or.inl (by change (1 : Fin 3) ≠ 0; decide))
    · exact Or.inl (Or.inl (by change (2 : Fin 3) ≠ 0; decide))
  · intro i
    constructor
    · intro h
      have hi : (if i = 0 then (1 : Fin 3) else 0) = i := h (fun _ => 0) _
      fin_cases i <;> exact absurd hi (by decide)
    · intro h
      have hi : i ≠ i := h (fun _ => 0) i
      exact hi rfl

/-- On `(A₂, B₂)`, grouping `∃ x, (U₁(x) ∧ U₂(x)) ∧ U₃(x)` into a pair breaks `∧` on `B₂` but
not on `A₂` (`main.tex:894`). -/
theorem template2_pair_breaksAnd_B2_not_A2 :
    @FormulaBreaksAnd threeUnaryLang (Fin 3) structB2
      [(.ex, 0)] ((unaryAtom 0 0).and (unaryAtom 1 0)) (unaryAtom 2 0) ∧
    ¬ @FormulaBreaksAnd threeUnaryLang (Fin 3) structA2
      [(.ex, 0)] ((unaryAtom 0 0).and (unaryAtom 1 0)) (unaryAtom 2 0) := by
  have hcl : (applyPrefix [(.ex, 0)]
      (((unaryAtom 0 0).and (unaryAtom 1 0)).and (unaryAtom 2 0))).Closed := by
    rw [PEFFormula.closed_iff]
    ext z
    simp [freeVars_unaryAtom]
  constructor
  · refine ⟨hcl, template2_triple_breaking.2.1,
      fun _ => ⟨2, by change (2 : Fin 3) ≠ 0; decide, by change (2 : Fin 3) ≠ 1; decide⟩,
      fun _ => ⟨0, by change (0 : Fin 3) ≠ 2; decide⟩⟩
  · intro h
    obtain ⟨x, h0, h1⟩ := h.2.2.1 (fun _ => 0)
    change x = 0 at h0; change x = 1 at h1
    exact absurd (h0.symm.trans h1) (by decide)

end ConcreteTemplates

end Papers.arxiv_2408_13840
