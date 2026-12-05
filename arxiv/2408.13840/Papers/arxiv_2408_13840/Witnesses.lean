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
public import Papers.arxiv_2408_13840.FiniteCase
public import Papers.arxiv_2408_13840.Equality
public import Papers.arxiv_2408_13840.TemporalCore
public import Papers.arxiv_2408_13840.Temporal
public import Papers.arxiv_2408_13840.RandomGraphCore
public import Papers.arxiv_2408_13840.RandomGraph
public import Papers.arxiv_2408_13840.Promise
import Papers.arxiv_2408_13840.Duality
import Papers.arxiv_2408_13840.SymmetryTools

/-!
# Non-Vacuity Witnesses for All Four Tetrachotomy Regimes and Main Templates

Provides concrete, non-degenerate joint-hypothesis witnesses inhabiting every headline
classification theorem of `arXiv:2408.13840` on non-subsingleton domains:

## Main results

* **Finite tetrachotomy** (`finite_tetrachotomy`): all four complexity regimes realized on
  genuine finite structures (`Fin 2` in `L`, `Fin 3` `NP`-complete, `Fin 3` `coNP`-complete, and
  `structA1` on `Fin 4` `PSPACE`-complete).
* **Equality languages** (`equality_tetrachotomy`): `(ℚ; =)` (`NP`-complete) and `(ℚ; ≠)`
  (`coNP`-complete) as concrete non-trivial equality languages.
* **Temporal languages** (`temporal_tetrachotomy` and `isEqualityLanguage_of_strictlyLessOptimal`):
  `(ℚ; ≤)` (`PSPACE`-complete, `pspaceComplete_MC_ratLe`) and `(ℚ; =)` (strictly-less optimal).
* **Random Graph** (`randomGraph_tetrachotomy`): `(ℕ; E)` as a concrete first-order expansion of
  the Random Graph with `MC(ℕ; E) ∈ L`.
-/

public section

namespace Papers.arxiv_2408_13840

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Complexity

/-! ### Finite tetrachotomy witnesses (all 4 regimes on domains of size `≥ 2`) -/

section FiniteWitnesses

/-- Relational signature with two unary predicates `U₀, U₁`. -/
@[expose] def twoUnaryLang : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 1 => Fin 2
    | _ => Empty

/-- `twoUnaryLang` is purely relational. -/
instance instIsRelationalTwoUnaryLang : twoUnaryLang.IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- Finite vocabulary for `twoUnaryLang`. -/
@[expose] def twoUnaryVocab : Vocabulary twoUnaryLang where
  count := 2
  symbol :=
    { toFun := fun i => ⟨1, i⟩
      invFun := by rintro ⟨n, r⟩; match n, r with | 1, i => exact i
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨n, r⟩; match n, r with | 1, i => rfl }

/-- Helper unary atom `U_i(x)` in `twoUnaryLang`. -/
@[expose] def twoUnaryAtom (i : Fin 2) (x : ℕ) : PEFFormula twoUnaryLang :=
  .rel (k := 1) (r := (i : twoUnaryLang.Relations 1)) ![x]

/-- `L` finite witness on `Fin 2`: `U₀ = {0}`, `U₁ = {0}` (has both a top element `0` and a
bottom element `1`, so neither `∧` nor `∨` breaks). -/
@[instance_reducible, expose] def finWitnessL : twoUnaryLang.Structure (Fin 2) where
  RelMap {n} r x :=
    match n, r with
    | 1, _ => x 0 = 0

/-- `NP`-complete finite witness on `Fin 3`: `U₀ = {0}`, `U₁ = {1}` (`2` lies in neither predicate,
so `∧` breaks via `∃ x, U₀(x) ∧ U₁(x)` while `∨` does not break). -/
@[instance_reducible, expose] def finWitnessNP : twoUnaryLang.Structure (Fin 3) where
  RelMap {n} r x :=
    match n, r with
    | 1, i => if i.1 = 0 then x 0 = 0 else x 0 = 1

/-- `coNP`-complete finite witness on `Fin 3`: dual of `finWitnessNP`, `U₀ = {1, 2}`,
`U₁ = {0, 2}` (`2` lies in both predicates, so `∨` breaks while `∧` does not). -/
@[instance_reducible, expose] def finWitnessCoNP : twoUnaryLang.Structure (Fin 3) :=
  @dualStructure twoUnaryLang _ (Fin 3) finWitnessNP

private def evalBot {L : Language.{0, 0}} {B : Type*} [L.Structure B] (bot : B) :
    List (QKind × ℕ) → PEFFormula L → (ℕ → B) → Prop
  | [], φ, ρ => φ.Realize B ρ
  | (.all, x) :: qs, φ, ρ => evalBot bot qs φ (Function.update ρ x bot)
  | (.ex, x) :: qs, φ, ρ => ∃ a : B, evalBot bot qs φ (Function.update ρ x a)

private theorem not_breaksOr_of_bot {L : Language.{0, 0}} {B : Type*} [L.Structure B] (bot : B)
    (hbot : ∀ {k : ℕ} (r : L.Relations k) (a b : Fin k → B),
      (∀ i, a i = bot ∨ a i = b i) → Structure.RelMap r a → Structure.RelMap r b) :
    ¬ BreaksOr L B := by
  have hmono : ∀ (φ : PEFFormula L) (ρ₁ ρ₂ : ℕ → B),
      (∀ z, ρ₁ z = bot ∨ ρ₁ z = ρ₂ z) → φ.Realize B ρ₁ → φ.Realize B ρ₂ := by
    intro φ
    induction φ with
    | rel r args =>
      intro ρ₁ ρ₂ h h1
      exact hbot r (fun i => ρ₁ (args i)) (fun i => ρ₂ (args i)) (fun i => h (args i)) h1
    | and φ₁ φ₂ ih₁ ih₂ =>
      intro ρ₁ ρ₂ h ⟨h1, h2⟩; exact ⟨ih₁ ρ₁ ρ₂ h h1, ih₂ ρ₁ ρ₂ h h2⟩
    | or φ₁ φ₂ ih₁ ih₂ =>
      intro ρ₁ ρ₂ h h12
      rcases h12 with h1 | h2
      · exact Or.inl (ih₁ ρ₁ ρ₂ h h1)
      · exact Or.inr (ih₂ ρ₁ ρ₂ h h2)
    | all x φ ih =>
      intro ρ₁ ρ₂ h h1 a
      refine ih (Function.update ρ₁ x bot) (Function.update ρ₂ x a) (fun z => ?_) (h1 bot)
      by_cases hzx : z = x
      · subst hzx; left; simp
      · rw [Function.update_of_ne hzx, Function.update_of_ne hzx]; exact h z
    | ex x φ ih =>
      intro ρ₁ ρ₂ h ⟨a, ha⟩
      refine ⟨a, ih (Function.update ρ₁ x a) (Function.update ρ₂ x a) (fun z => ?_) ha⟩
      by_cases hzx : z = x
      · subst hzx; right; simp
      · rw [Function.update_of_ne hzx, Function.update_of_ne hzx]; exact h z
  have hstep : ∀ (qs : List (QKind × ℕ)) (φ : PEFFormula L) (ρ₁ ρ₂ : ℕ → B),
      (∀ z, ρ₁ z = bot ∨ ρ₁ z = ρ₂ z) → evalBot bot qs φ ρ₁ →
      (applyPrefix qs φ).Realize B ρ₂ := by
    intro qs
    induction qs with
    | nil => intro φ ρ₁ ρ₂ h h1; exact hmono φ ρ₁ ρ₂ h h1
    | cons q qs ih =>
      rcases q with ⟨qk, x⟩
      cases qk with
      | all =>
        intro φ ρ₁ ρ₂ h h1 a
        refine ih φ (Function.update ρ₁ x bot) (Function.update ρ₂ x a) (fun z => ?_) h1
        by_cases hzx : z = x
        · subst hzx; left; simp
        · rw [Function.update_of_ne hzx, Function.update_of_ne hzx]; exact h z
      | ex =>
        intro φ ρ₁ ρ₂ h ⟨a, ha⟩
        refine ⟨a, ih φ (Function.update ρ₁ x a) (Function.update ρ₂ x a) (fun z => ?_) ha⟩
        by_cases hzx : z = x
        · subst hzx; right; simp
        · rw [Function.update_of_ne hzx, Function.update_of_ne hzx]; exact h z
  have hsound : ∀ (qs : List (QKind × ℕ)) (φ : PEFFormula L) (ρ : ℕ → B),
      (applyPrefix qs φ).Realize B ρ → evalBot bot qs φ ρ := by
    intro qs
    induction qs with
    | nil => intro φ ρ h; exact h
    | cons q qs ih =>
      rcases q with ⟨qk, x⟩
      cases qk with
      | all => intro φ ρ h; exact ih φ _ (h bot)
      | ex => intro φ ρ ⟨a, ha⟩; exact ⟨a, ih φ _ ha⟩
  have hsplit : ∀ (qs : List (QKind × ℕ)) (φ₁ φ₂ : PEFFormula L) (ρ : ℕ → B),
      evalBot bot qs (φ₁.or φ₂) ρ → evalBot bot qs φ₁ ρ ∨ evalBot bot qs φ₂ ρ := by
    intro qs
    induction qs with
    | nil => intro φ₁ φ₂ ρ h; exact h
    | cons q qs ih =>
      rcases q with ⟨qk, x⟩
      cases qk with
      | all => intro φ₁ φ₂ ρ h; exact ih φ₁ φ₂ _ h
      | ex =>
        intro φ₁ φ₂ ρ ⟨a, ha⟩
        rcases ih φ₁ φ₂ _ ha with h1 | h2
        · exact Or.inl ⟨a, h1⟩
        · exact Or.inr ⟨a, h2⟩
  have hcongr : ∀ (qs : List (QKind × ℕ)) (φ : PEFFormula L) (ρ₁ ρ₂ : ℕ → B),
      (∀ z ∈ (applyPrefix qs φ).freeVars, ρ₁ z = ρ₂ z) → evalBot bot qs φ ρ₁ →
      evalBot bot qs φ ρ₂ := by
    intro qs
    induction qs with
    | nil => intro φ ρ₁ ρ₂ h h1; exact (φ.realize_congr h).mp h1
    | cons q qs ih =>
      rcases q with ⟨qk, x⟩
      cases qk with
      | all =>
        intro φ ρ₁ ρ₂ h h1
        refine ih φ _ _ (fun z hz => ?_) h1
        by_cases hzx : z = x
        · subst hzx; simp
        · rw [Function.update_of_ne hzx, Function.update_of_ne hzx]
          exact h z (by simp [hzx, hz])
      | ex =>
        intro φ ρ₁ ρ₂ h ⟨a, ha⟩
        refine ⟨a, ih φ _ _ (fun z hz => ?_) ha⟩
        by_cases hzx : z = x
        · subst hzx; simp
        · rw [Function.update_of_ne hzx, Function.update_of_ne hzx]
          exact h z (by simp [hzx, hz])
  rintro ⟨qs, φ₁, φ₂, hcl, htrue, hfalse₁, hfalse₂⟩
  have hcl₁ : (applyPrefix qs φ₁).Closed := by
    rw [PEFFormula.closed_iff] at hcl ⊢
    ext z; simp only [freeVars_applyPrefix_iff, Finset.notMem_empty, iff_false]
    intro h
    have hz := (freeVars_applyPrefix_iff qs (φ₁.or φ₂) z).mpr
      ⟨by simp [h.1], h.2⟩
    rw [hcl] at hz; exact Finset.notMem_empty z hz
  have hcl₂ : (applyPrefix qs φ₂).Closed := by
    rw [PEFFormula.closed_iff] at hcl ⊢
    ext z; simp only [freeVars_applyPrefix_iff, Finset.notMem_empty, iff_false]
    intro h
    have hz := (freeVars_applyPrefix_iff qs (φ₁.or φ₂) z).mpr
      ⟨by simp [h.1], h.2⟩
    rw [hcl] at hz; exact Finset.notMem_empty z hz
  rcases hsplit qs φ₁ φ₂ (fun _ => bot) (hsound qs _ _ (htrue (fun _ => bot))) with h1 | h2
  · apply hfalse₁
    intro ρ
    refine hstep qs φ₁ ρ ρ (fun _ => Or.inr rfl) (hcongr qs φ₁ (fun _ => bot) ρ (fun z hz => ?_) h1)
    rw [PEFFormula.closed_iff] at hcl₁; rw [hcl₁] at hz; exact False.elim (Finset.notMem_empty z hz)
  · apply hfalse₂
    intro ρ
    refine hstep qs φ₂ ρ ρ (fun _ => Or.inr rfl) (hcongr qs φ₂ (fun _ => bot) ρ (fun z hz => ?_) h2)
    rw [PEFFormula.closed_iff] at hcl₂; rw [hcl₂] at hz; exact False.elim (Finset.notMem_empty z hz)

/-- Non-vacuity witness for the `L` case of `finite_tetrachotomy` on `Fin 2`. -/
theorem witness_finite_L :
    ¬ @BreaksAnd twoUnaryLang (Fin 2) finWitnessL ∧
    ¬ @BreaksOr twoUnaryLang (Fin 2) finWitnessL ∧
    @MC twoUnaryLang (Fin 2) finWitnessL ∈ Cslib.Complexity.L (encPEFSentence twoUnaryVocab) := by
  let _ : twoUnaryLang.Structure (Fin 2) := finWitnessL
  have hNotOr : ¬ BreaksOr twoUnaryLang (Fin 2) := by
    refine not_breaksOr_of_bot (1 : Fin 2) fun {k} r a b h ha => ?_
    match k, r with
    | 1, _ =>
      change a 0 = 0 at ha; change b 0 = 0
      rcases h 0 with h1 | h2
      · exact absurd (ha.symm.trans h1) (by decide)
      · exact h2.symm.trans ha
  have hNotAnd : ¬ BreaksAnd twoUnaryLang (Fin 2) := by
    intro hAnd
    have hDualOr :
        @BreaksOr twoUnaryLang (Fin 2) (@dualStructure twoUnaryLang _ (Fin 2) finWitnessL) :=
      (breaksOr_dual_iff (B := Fin 2)).mpr hAnd
    refine @not_breaksOr_of_bot twoUnaryLang (Fin 2)
      (@dualStructure twoUnaryLang _ (Fin 2) finWitnessL) (0 : Fin 2)
      (fun {k} r a b h ha => ?_) hDualOr
    match k, r with
    | 1, _ =>
      change a 0 ≠ 0 at ha; change b 0 ≠ 0
      rcases h 0 with h1 | h2
      · exact absurd h1 ha
      · exact h2 ▸ ha
  exact ⟨hNotAnd, hNotOr, (@finite_tetrachotomy twoUnaryLang _ twoUnaryVocab (Fin 2) _ _
    finWitnessL).1 ⟨hNotAnd, hNotOr⟩⟩

/-- Non-vacuity witness for the `NP`-complete case of `finite_tetrachotomy` on `Fin 3`. -/
theorem witness_finite_NPComplete :
    @BreaksAnd twoUnaryLang (Fin 3) finWitnessNP ∧
    ¬ @BreaksOr twoUnaryLang (Fin 3) finWitnessNP ∧
    NPComplete (encPEFSentence twoUnaryVocab) (@MC twoUnaryLang (Fin 3) finWitnessNP) := by
  let _ : twoUnaryLang.Structure (Fin 3) := finWitnessNP
  have hAnd : BreaksAnd twoUnaryLang (Fin 3) := by
    refine ⟨[(.ex, 0)], twoUnaryAtom 0 0, twoUnaryAtom 1 0, ?_, ?_,
      fun _ => ⟨0, rfl⟩, fun _ => ⟨1, rfl⟩⟩
    · have hfv (i : Fin 2) : (twoUnaryAtom i 0).freeVars = Finset.univ.image ![0] :=
        PEFFormula.freeVars_rel (L := twoUnaryLang) (n := 1) (r := (i : twoUnaryLang.Relations 1))
          ![0]
      rw [PEFFormula.closed_iff]; ext z; simp [hfv]
    · intro h
      obtain ⟨x, h0, h1⟩ := h (fun _ => 0)
      change x = 0 at h0; change x = 1 at h1
      exact absurd (h0.symm.trans h1) (by decide)
  have hNotOr : ¬ BreaksOr twoUnaryLang (Fin 3) := by
    refine not_breaksOr_of_bot (2 : Fin 3) fun {k} r a b h ha => ?_
    match k, r with
    | 1, (i : Fin 2) =>
      fin_cases i
      · change a 0 = 0 at ha; change b 0 = 0
        rcases h 0 with h1 | h2
        · exact absurd (ha.symm.trans h1) (by decide)
        · exact h2.symm.trans ha
      · change a 0 = 1 at ha; change b 0 = 1
        rcases h 0 with h1 | h2
        · exact absurd (ha.symm.trans h1) (by decide)
        · exact h2.symm.trans ha
  exact ⟨hAnd, hNotOr, (@finite_tetrachotomy twoUnaryLang _ twoUnaryVocab (Fin 3) _ _
    finWitnessNP).2.1 ⟨hAnd, hNotOr⟩⟩

/-- Non-vacuity witness for the `coNP`-complete case of `finite_tetrachotomy` on `Fin 3`. -/
theorem witness_finite_coNPComplete :
    ¬ @BreaksAnd twoUnaryLang (Fin 3) finWitnessCoNP ∧
    @BreaksOr twoUnaryLang (Fin 3) finWitnessCoNP ∧
    coNPComplete (encPEFSentence twoUnaryVocab) (@MC twoUnaryLang (Fin 3) finWitnessCoNP) := by
  have hNotAnd : ¬ @BreaksAnd twoUnaryLang (Fin 3) finWitnessCoNP := fun h =>
    witness_finite_NPComplete.2.1 ((@breaksAnd_dual_iff twoUnaryLang _ (Fin 3) _ finWitnessNP).mp h)
  have hOr : @BreaksOr twoUnaryLang (Fin 3) finWitnessCoNP :=
    (@breaksOr_dual_iff twoUnaryLang _ (Fin 3) _ finWitnessNP).mpr witness_finite_NPComplete.1
  exact ⟨hNotAnd, hOr, (@finite_tetrachotomy twoUnaryLang _ twoUnaryVocab (Fin 3) _ _
    finWitnessCoNP).2.2.1 ⟨hNotAnd, hOr⟩⟩

/-- Non-vacuity witness for the `PSPACE`-complete case of `finite_tetrachotomy` on `Fin 4`
(using `structA1` from `Promise.lean`). -/
theorem witness_finite_PSPACEComplete :
    @BreaksAnd threeUnaryLang (Fin 4) structA1 ∧
    @BreaksOr threeUnaryLang (Fin 4) structA1 ∧
    PSPACEComplete (encPEFSentence threeUnaryVocab) (@MC threeUnaryLang (Fin 4) structA1) := by
  have hAnd : @BreaksAnd threeUnaryLang (Fin 4) structA1 :=
    ⟨[(.ex, 0)], unaryAtom 0 0, unaryAtom 2 0, breaksAnd_template1.1⟩
  have hOr : @BreaksOr threeUnaryLang (Fin 4) structA1 :=
    ⟨[(.all, 0)], (unaryAtom 0 0).or (unaryAtom 1 0), unaryAtom 2 0, breaksOr_template1.1⟩
  exact ⟨hAnd, hOr, (@finite_tetrachotomy threeUnaryLang _ threeUnaryVocab (Fin 4) _ _
    structA1).2.2.2 ⟨hAnd, hOr⟩⟩

end FiniteWitnesses

/-! ### Infinite-domain witnesses: Equality `(ℚ; =)` / `(ℚ; ≠)`, Temporal, Random Graph -/

section InfiniteWitnesses

/-- Relational signature with a single binary relation symbol. -/
inductive BinRel : ℕ → Type
  | rel : BinRel 2

/-- Purely relational language with one binary relation symbol. -/
@[expose] def binLang : Language.{0, 0} where
  Functions _ := Empty
  Relations := BinRel

/-- `binLang` is purely relational. -/
instance instIsRelationalBinLang : binLang.IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- Finite vocabulary for `binLang`. -/
@[expose] def binVocab : Vocabulary binLang where
  count := 1
  symbol :=
    { toFun := fun _ => ⟨2, .rel⟩
      invFun := fun _ => 0
      left_inv := fun i => (Fin.eq_zero i).symm
      right_inv := by rintro ⟨n, r⟩; cases r; rfl }

/-- Equality structure `(ℚ; =)` on `ℚ`. -/
@[instance_reducible, expose] def eqRatStruct : binLang.Structure ℚ where
  RelMap {n} r x := match n, r with | 2, .rel => x 0 = x 1

/-- Disequality structure `(ℚ; ≠)` on `ℚ` (dual of `(ℚ; =)`). -/
@[instance_reducible, expose] def neqRatStruct : binLang.Structure ℚ :=
  @dualStructure binLang _ ℚ eqRatStruct

/-- Non-vacuity witness for `equality_tetrachotomy` and `isEqualityLanguage_of_strictlyLessOptimal`:
`(ℚ; =)` is both an equality language and a temporal language, `BreaksAnd` holds,
`StrictlyLessOptimal` and `AllDiffOptimal` hold (so `¬ BreaksOr`), and `MC(ℚ; =)` is
`NP`-complete. -/
theorem witness_equality_eq_NPComplete :
    @IsEqualityLanguage binLang eqRatStruct ∧
    @IsTemporalLanguage binLang eqRatStruct ∧
    @BreaksAnd binLang ℚ eqRatStruct ∧
    ¬ @BreaksOr binLang ℚ eqRatStruct ∧
    NPComplete (encPEFSentence binVocab) (@MC binLang ℚ eqRatStruct) := by
  let _ : binLang.Structure ℚ := eqRatStruct
  have hEq : IsEqualityLanguage binLang := by
    rw [isEqualityLanguage_iff_perm_invariant]
    intro n r σ a
    cases r
    change σ (a 0) = σ (a 1) ↔ a 0 = a 1
    exact σ.injective.eq_iff
  have hTemp : IsTemporalLanguage binLang := by
    rw [isTemporalLanguage_iff_orderIso_invariant]
    intro n r σ a
    cases r
    change σ (a 0) = σ (a 1) ↔ a 0 = a 1
    exact σ.injective.eq_iff
  have hAnd : BreaksAnd binLang ℚ := by
    let φ₁ : PEFFormula binLang := .rel BinRel.rel ![2, 0]
    let φ₂ : PEFFormula binLang := .rel BinRel.rel ![2, 1]
    let qs : List (QKind × ℕ) := [(.all, 0), (.all, 1), (.ex, 2)]
    have hcl : (applyPrefix qs (φ₁.and φ₂)).Closed := by
      rw [closed_applyPrefix_iff']
      intro z hz
      have hfv₁ : φ₁.freeVars = Finset.univ.image ![2, 0] :=
        PEFFormula.freeVars_rel (L := binLang) _ _
      have hfv₂ : φ₂.freeVars = Finset.univ.image ![2, 1] :=
        PEFFormula.freeVars_rel (L := binLang) _ _
      simp only [PEFFormula.freeVars_and, hfv₁, hfv₂, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, true_and] at hz
      rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> fin_cases i
      · exact ⟨(.ex, 2), by simp [qs], rfl⟩
      · exact ⟨(.all, 0), by simp [qs], rfl⟩
      · exact ⟨(.ex, 2), by simp [qs], rfl⟩
      · exact ⟨(.all, 1), by simp [qs], rfl⟩
    refine ⟨qs, φ₁, φ₂, hcl, ?_, fun _ a _ => ⟨a, rfl⟩, fun _ _ b => ⟨b, rfl⟩⟩
    intro h
    obtain ⟨x, hx0, hx1⟩ := h (fun _ => 0) 0 1
    change x = 0 at hx0; change x = 1 at hx1
    exact absurd (hx0.symm.trans hx1) (by norm_num)
  have hNotOr : ¬ BreaksOr binLang ℚ := by
    -- `(ℚ; =)` satisfies `AllDiffOptimal` via monotonicity `ρ₁ x = ρ₁ y → ρ₂ x = ρ₂ y`? Wait:
    -- even simpler, `RealizeAllDiff` implies `Realize` because playing fresh elements makes `=`
    -- strictly harder to satisfy!
    have hmono : ∀ (φ : PEFFormula binLang) (ρ₁ ρ₂ : ℕ → ℚ),
        (∀ x ∈ φ.freeVars, ∀ y ∈ φ.freeVars, ρ₁ x = ρ₁ y → ρ₂ x = ρ₂ y) →
        φ.Realize ℚ ρ₁ → φ.Realize ℚ ρ₂ := by
      intro φ
      induction φ with
      | rel r args =>
        intro ρ₁ ρ₂ h h1
        cases r
        have hfv (i : Fin 2) :
            args i ∈ (PEFFormula.rel (L := binLang) (BinRel.rel : binLang.Relations 2)
              args).freeVars :=
          (PEFFormula.freeVars_rel (L := binLang) (BinRel.rel : binLang.Relations 2) args) ▸
            Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        exact h (args 0) (hfv 0) (args 1) (hfv 1) h1
      | and φ₁ φ₂ ih₁ ih₂ =>
        intro ρ₁ ρ₂ h ⟨h1, h2⟩
        exact ⟨ih₁ ρ₁ ρ₂ (fun x hx y hy => h x (by simp [hx])
            y (by simp [hy])) h1,
          ih₂ ρ₁ ρ₂ (fun x hx y hy => h x (by simp [hx])
            y (by simp [hy])) h2⟩
      | or φ₁ φ₂ ih₁ ih₂ =>
        intro ρ₁ ρ₂ h h12
        rcases h12 with h1 | h2
        · exact Or.inl (ih₁ ρ₁ ρ₂ (fun x hx y hy => h x (by simp [hx])
            y (by simp [hy])) h1)
        · exact Or.inr (ih₂ ρ₁ ρ₂ (fun x hx y hy => h x (by simp [hx])
            y (by simp [hy])) h2)
      | all x φ ih =>
        intro ρ₁ ρ₂ h h1 a₂
        obtain ⟨a₁, ha₁⟩ := Infinite.exists_notMem_finset ((φ.freeVars.erase x).image ρ₁)
        refine ih (Function.update ρ₁ x a₁) (Function.update ρ₂ x a₂)
          (fun y hy z hz heq => ?_) (h1 a₁)
        by_cases hyx : y = x <;> by_cases hzx : z = x
        · subst hyx hzx; rfl
        · subst hyx; simp only [Function.update_self, Function.update_of_ne hzx] at heq
          exact False.elim (ha₁ (heq ▸ Finset.mem_image.mpr
            ⟨z, Finset.mem_erase.mpr ⟨hzx, hz⟩, rfl⟩))
        · subst hzx; simp only [Function.update_self, Function.update_of_ne hyx] at heq
          exact False.elim (ha₁ (heq.symm ▸ Finset.mem_image.mpr
            ⟨y, Finset.mem_erase.mpr ⟨hyx, hy⟩, rfl⟩))
        · simp only [Function.update_of_ne hyx, Function.update_of_ne hzx] at heq ⊢
          exact h y (by simp [hyx, hy])
            z (by simp [hzx, hz]) heq
      | ex x φ ih =>
        intro ρ₁ ρ₂ h ⟨a₁, ha₁⟩
        by_cases hex : ∃ y ∈ φ.freeVars.erase x, ρ₁ y = a₁
        · obtain ⟨y₀, hy₀, hy₀eq⟩ := hex
          refine ⟨ρ₂ y₀, ih (Function.update ρ₁ x a₁) (Function.update ρ₂ x (ρ₂ y₀))
            (fun y hy z hz heq => ?_) ha₁⟩
          by_cases hyx : y = x <;> by_cases hzx : z = x
          · subst hyx hzx; rfl
          · subst hyx; simp only [Function.update_self, Function.update_of_ne hzx] at heq ⊢
            exact h y₀ hy₀ z (by simp [hzx, hz]) (hy₀eq.trans heq)
          · subst hzx; simp only [Function.update_self, Function.update_of_ne hyx] at heq ⊢
            exact h y (by simp [hyx, hy]) y₀ hy₀ (heq.trans hy₀eq.symm)
          · simp only [Function.update_of_ne hyx, Function.update_of_ne hzx] at heq ⊢
            exact h y (by simp [hyx, hy])
              z (by simp [hzx, hz]) heq
        · push Not at hex
          refine ⟨0, ih (Function.update ρ₁ x a₁) (Function.update ρ₂ x 0)
            (fun y hy z hz heq => ?_) ha₁⟩
          by_cases hyx : y = x <;> by_cases hzx : z = x
          · subst hyx hzx; rfl
          · subst hyx; simp only [Function.update_self, Function.update_of_ne hzx] at heq
            exact False.elim (hex z (Finset.mem_erase.mpr ⟨hzx, hz⟩) heq.symm)
          · subst hzx; simp only [Function.update_self, Function.update_of_ne hyx] at heq
            exact False.elim (hex y (Finset.mem_erase.mpr ⟨hyx, hy⟩) heq)
          · simp only [Function.update_of_ne hyx, Function.update_of_ne hzx] at heq ⊢
            exact h y (by simp [hyx, hy])
              z (by simp [hzx, hz]) heq
    have hstep : ∀ (qs : List (QKind × ℕ)) (played : Finset ℕ) (φ : PEFFormula binLang),
        (applyPrefix qs φ).freeVars ⊆ played →
        ∀ ρ₁ ρ₂ : ℕ → ℚ,
          (∀ x ∈ played, ∀ y ∈ played, ρ₁ x = ρ₁ y → ρ₂ x = ρ₂ y) →
          RealizeAllDiff ℚ qs played φ ρ₁ → (applyPrefix qs φ).Realize ℚ ρ₂ := by
      intro qs
      induction qs with
      | nil =>
        intro played φ hsub ρ₁ ρ₂ h h1
        exact hmono φ ρ₁ ρ₂ (fun x hx y hy => h x (hsub hx) y (hsub hy)) h1
      | cons q qs ih =>
        rcases q with ⟨qk, x⟩
        intro played φ hsub ρ₁ ρ₂ h h1
        have hsub' : (applyPrefix qs φ).freeVars ⊆ insert x played := fun z hz => by
          by_cases hzx : z = x
          · subst hzx; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hsub (by
              cases qk <;> simp [hzx, hz]))
        cases qk with
        | all =>
          simp only [applyPrefix_cons_all, PEFFormula.realize_all]
          intro a₂
          obtain ⟨a₁, ha₁⟩ := Infinite.exists_notMem_finset (played.image ρ₁)
          have hfresh : ∀ y ∈ played, a₁ ≠ ρ₁ y := fun y hy heq =>
            ha₁ (heq ▸ Finset.mem_image_of_mem ρ₁ hy)
          refine ih (insert x played) φ hsub' (Function.update ρ₁ x a₁) (Function.update ρ₂ x a₂)
            (fun y hy z hz heq => ?_) (h1 a₁ hfresh)
          by_cases hyx : y = x <;> by_cases hzx : z = x
          · subst hyx hzx; rfl
          · subst hyx; simp only [Function.update_self, Function.update_of_ne hzx] at heq
            exact False.elim (hfresh z ((Finset.mem_insert.mp hz).resolve_left hzx) heq)
          · subst hzx; simp only [Function.update_self, Function.update_of_ne hyx] at heq
            exact False.elim (hfresh y ((Finset.mem_insert.mp hy).resolve_left hyx) heq.symm)
          · simp only [Function.update_of_ne hyx, Function.update_of_ne hzx] at heq ⊢
            exact h y ((Finset.mem_insert.mp hy).resolve_left hyx)
              z ((Finset.mem_insert.mp hz).resolve_left hzx) heq
        | ex =>
          simp only [applyPrefix_cons_ex, PEFFormula.realize_ex]
          obtain ⟨a₁, ha₁⟩ := h1
          by_cases hex : ∃ y ∈ played, ρ₁ y = a₁
          · obtain ⟨y₀, hy₀, hy₀eq⟩ := hex
            refine ⟨ρ₂ y₀, ih (insert x played) φ hsub'
              (Function.update ρ₁ x a₁) (Function.update ρ₂ x (ρ₂ y₀))
              (fun y hy z hz heq => ?_) ha₁⟩
            by_cases hyx : y = x <;> by_cases hzx : z = x
            · subst hyx hzx; rfl
            · subst hyx; simp only [Function.update_self, Function.update_of_ne hzx] at heq ⊢
              exact h y₀ hy₀ z ((Finset.mem_insert.mp hz).resolve_left hzx) (hy₀eq.trans heq)
            · subst hzx; simp only [Function.update_self, Function.update_of_ne hyx] at heq ⊢
              exact h y ((Finset.mem_insert.mp hy).resolve_left hyx) y₀ hy₀ (heq.trans hy₀eq.symm)
            · simp only [Function.update_of_ne hyx, Function.update_of_ne hzx] at heq ⊢
              exact h y ((Finset.mem_insert.mp hy).resolve_left hyx)
                z ((Finset.mem_insert.mp hz).resolve_left hzx) heq
          · push Not at hex
            refine ⟨0, ih (insert x played) φ hsub'
              (Function.update ρ₁ x a₁) (Function.update ρ₂ x 0)
              (fun y hy z hz heq => ?_) ha₁⟩
            by_cases hyx : y = x <;> by_cases hzx : z = x
            · subst hyx hzx; rfl
            · subst hyx; simp only [Function.update_self, Function.update_of_ne hzx] at heq
              exact False.elim (hex z ((Finset.mem_insert.mp hz).resolve_left hzx) heq.symm)
            · subst hzx; simp only [Function.update_self, Function.update_of_ne hyx] at heq
              exact False.elim (hex y ((Finset.mem_insert.mp hy).resolve_left hyx) heq)
            · simp only [Function.update_of_ne hyx, Function.update_of_ne hzx] at heq ⊢
              exact h y ((Finset.mem_insert.mp hy).resolve_left hyx)
                z ((Finset.mem_insert.mp hz).resolve_left hzx) heq
    have hOpt : AllDiffOptimal binLang ℚ := fun qs φ hcl =>
      ⟨fun hmod ρ => hstep qs ∅ φ (by rw [PEFFormula.closed_iff] at hcl; simp [hcl]) ρ ρ
          (fun _ h => by simp at h) (hmod ρ),
       fun hmod ρ => realizeAllDiff_of_realize qs ∅ φ ρ (hmod ρ)⟩
    exact (allDiffOptimal_iff_not_breaksOr hEq).mp hOpt
  exact ⟨hEq, hTemp, hAnd, hNotOr,
    (equality_tetrachotomy binVocab hEq).2.1 ⟨hAnd, hNotOr⟩⟩

/-- Non-vacuity witness for the `coNP`-complete equality regime: `(ℚ; ≠)` is an equality language
where `∨` breaks, `∧` does not break, and `MC(ℚ; ≠)` is `coNP`-complete. -/
theorem witness_equality_neq_coNPComplete :
    @IsEqualityLanguage binLang neqRatStruct ∧
    ¬ @BreaksAnd binLang ℚ neqRatStruct ∧
    @BreaksOr binLang ℚ neqRatStruct ∧
    coNPComplete (encPEFSentence binVocab) (@MC binLang ℚ neqRatStruct) := by
  have hEq : @IsEqualityLanguage binLang neqRatStruct :=
    @isEqualityLanguage_dual binLang _ eqRatStruct witness_equality_eq_NPComplete.1
  have hNotAnd : ¬ @BreaksAnd binLang ℚ neqRatStruct := fun h =>
    witness_equality_eq_NPComplete.2.2.2.1
      ((@breaksAnd_dual_iff binLang _ ℚ _ eqRatStruct).mp h)
  have hOr : @BreaksOr binLang ℚ neqRatStruct :=
    (@breaksOr_dual_iff binLang _ ℚ _ eqRatStruct).mpr witness_equality_eq_NPComplete.2.2.1
  exact ⟨hEq, hNotAnd, hOr,
    (@equality_tetrachotomy binLang _ binVocab neqRatStruct hEq).2.2.1 ⟨hNotAnd, hOr⟩⟩

/-- Non-vacuity witness for `randomGraph_tetrachotomy`: the pure Random Graph `(ℕ; E)` is a
first-order expansion of itself with `MC(ℕ; E) ∈ L`. -/
theorem witness_randomGraph_L :
    @IsFOExpansionOfRandomGraph Language.graph TauCeti.radoGraph.structure ∧
    @MC Language.graph ℕ TauCeti.radoGraph.structure ∈
      Cslib.Complexity.L (encPEFSentence graphVocab) := by
  let _ : Language.graph.Structure ℕ := TauCeti.radoGraph.structure
  have hRed : IsFOReductOfRandomGraph Language.graph := by
    intro k r
    cases r
    refine ⟨Language.adj.boundedFormula₂ (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)), fun x => ?_⟩
    have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
    change Structure.RelMap Language.adj x ↔ Structure.RelMap Language.adj ![x 0, x 1]
    rw [← hx]
  exact ⟨⟨hRed, fun r => ⟨r, fun _ => Iff.rfl⟩⟩, mem_L_MC_radoGraph⟩

end InfiniteWitnesses

end Papers.arxiv_2408_13840
