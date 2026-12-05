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

public import Papers.arxiv_2404_13601.Opacity

import Mathlib.SetTheory.Cardinal.Finite

/-!
# Minimal Automata, Intrinsic Automaton, and Sequence Opacity (`arXiv:2404.13601`)

State indistinguishability, minimality, and output equivalence of finite $k$-automata with output,
the minimal quotient factor and its uniqueness up to isomorphism, the canonical intrinsic finite
$k$-automaton $\mathscr{A}_u \in \mathrm{AUT}_k(u)$ of a $k$-automatic sequence $u$, and the
reduction of sequence opacity $\Omega_{\mathbf{d}}(u)$ and opacity complexity
$\varpi_{\mathbf{d}}(u)$ to $\Omega_{\mathbf{d}}(\mathscr{A}_u)$ under standard Lean axioms for
J. -P. Allouche and J. -Y. Yao, *Opacity complexity of automatic sequences. The general case*
(`arXiv:2404.13601v1`, Section 2).

## Main declarations

- `Papers.arxiv_2404_13601.Indistinguishable`, `Distinguishable`, `IsMinimal`, `DFAOEquiv`,
  `AutomatonIso.toDFAOIso`, `nonempty_dfaoIso_iff`: state indistinguishability, minimality, output
  equivalence $(\mathscr{A}, o) \approx (\mathscr{A}', o')$, and output-automaton isomorphism.
- `Papers.arxiv_2404_13601.indistinguishableSetoid`, `MinimalState`, `minimalQuotientDFAO`,
  `minimalQuotientHom`, `dfaoIsoOfMinimalEquiv`, `exists_minimal_factor_unique`: existence and
  uniqueness up to isomorphism of the minimal quotient factor.
- `Papers.arxiv_2404_13601.intrinsicSetoid`, `IntrinsicState`, `intrinsicDFAO`,
  `intrinsicAutomaton`, `isInternalAutomaton_intrinsicAutomaton`, `isFactor_intrinsicAutomaton`,
  `natCard_intrinsicState_le`: the canonical intrinsic $k$-automaton $\mathscr{A}_u$.
- `Papers.arxiv_2404_13601.sequenceOpacity_eq_intrinsic`, `opacityComplexity_eq_intrinsic`,
  `sequenceOpacity_eq_of_isInternal_isMinimal`, `opacityComplexity_eq_of_isInternal_isMinimal`:
  reduction of $\Omega_{\mathbf{d}}(u)$ and $\varpi_{\mathbf{d}}(u)$ to $\mathscr{A}_u$.

## Source correspondence

- Section 2 (p. 5, lines 405–424): `Indistinguishable`, `Distinguishable`, `IsMinimal`,
  `isMinimal_iff_distinguishable`, `DFAOEquiv`, `DFAOIso.dfaoEquiv`, `AutomatonIso.toDFAOIso`,
  `nonempty_dfaoIso_iff`, `homToMinimalOfEquiv`, `isFactor_of_isMinimal_of_dfaoEquiv`.
- Section 2, Proposition 1 (`\label{pr1}`, p. 5, lines 429–433): `indistinguishableSetoid`,
  `MinimalState`, `minimalQuotientDFAO`, `minimalQuotientHom`, `isFactor_minimalQuotientDFAO`,
  `isAccessible_minimalQuotientDFAO`, `isMinimal_minimalQuotientDFAO`,
  `dfaoEquiv_minimalQuotientDFAO`, `dfaoIsoOfMinimalEquiv`,
  `nonempty_dfaoIso_minimalQuotientDFAO`, `exists_minimal_factor_unique`.
- Section 2 (p. 5, lines 436–440): `intrinsicSetoid`, `IntrinsicState`, `intrinsicDFAO`,
  `intrinsicAutomaton`, `isAccessible_intrinsicDFAO`, `isAccessible_intrinsicAutomaton`,
  `isMinimal_intrinsicDFAO`, `generates_intrinsicDFAO`, `homToIntrinsic`,
  `isFactor_intrinsicDFAO`, `finite_intrinsicState_of_isAutomatic`, `isInternal_intrinsicDFAO`,
  `isInternalAutomaton_intrinsicAutomaton`, `isFactor_intrinsicAutomaton`,
  `natCard_intrinsicState_le`, `dfaoIso_intrinsicDFAO_of_isInternal_of_isMinimal`,
  `automatonIso_intrinsicAutomaton_of_isInternal_of_isMinimal`.
- Section 2, Theorem 1 (`\label{pr2}`, p. 5, lines 442–447): `sequenceOpacity_eq_intrinsic`,
  `opacityComplexity_eq_intrinsic`, `sequenceOpacity_eq_of_isInternal_isMinimal`,
  `opacityComplexity_eq_of_isInternal_isMinimal`, `isTransparentSeq_iff_intrinsic`,
  `isOpaqueSeq_iff_intrinsic`.

## Formalization Notes

- In Section 2 (p. 5, lines 412–414) of `arXiv:2404.13601v1`, output equivalence
  $(\mathscr{A}, o) \approx (\mathscr{A}', o')$ is written $(\mathscr{A}, o)(\eta) =
  (\mathscr{A}', o')(\eta)$ for all $\eta \in \Sigma_k^*$; because $(\mathscr{A}, o)(\eta)(m) =
  o(t(i_0, \eta[0, m]))$ ($0 \le m < |\eta|$) evaluates outputs only on non-empty prefixes and
  omits $o(i_0)$ at $\eta = \varepsilon$, `DFAOEquiv` compares `M.compute w = M'.compute w` across
  all $w \in \Sigma_k^*$ including $\varepsilon$, ensuring agreement of initial-state outputs and
  isomorphism of equivalent minimal accessible automata (`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2404_13601

/-! ### Indistinguishability, minimality, and equivalence of automata with output -/

section Indistinguishability

variable {k : ℕ} {S S' S'' Z : Type*}

/-- Two states `r` and `s` of an automaton with output `M` are indistinguishable if
`M.output (M.evalFrom r w) = M.output (M.evalFrom s w)` for all finite words `w`. -/
def Indistinguishable (M : TauCeti.DFAO (Fin k) S Z) (r s : S) : Prop :=
  ∀ w : List (Fin k), M.output (M.evalFrom r w) = M.output (M.evalFrom s w)

theorem indistinguishable_def (M : TauCeti.DFAO (Fin k) S Z) (r s : S) :
    Indistinguishable M r s =
      ∀ w : List (Fin k), M.output (M.evalFrom r w) = M.output (M.evalFrom s w) := by rfl

@[simp, grind =]
theorem indistinguishable_iff (M : TauCeti.DFAO (Fin k) S Z) (r s : S) :
    Indistinguishable M r s ↔
      ∀ w : List (Fin k), M.output (M.evalFrom r w) = M.output (M.evalFrom s w) := by rfl

/-- Reflexivity of state indistinguishability. -/
theorem Indistinguishable.refl (M : TauCeti.DFAO (Fin k) S Z) (s : S) :
    Indistinguishable M s s := by exact fun _ ↦ rfl

/-- Symmetry of state indistinguishability. -/
theorem Indistinguishable.symm {M : TauCeti.DFAO (Fin k) S Z} {r s : S}
    (h : Indistinguishable M r s) : Indistinguishable M s r := by exact fun w ↦ (h w).symm

/-- Transitivity of state indistinguishability. -/
theorem Indistinguishable.trans {M : TauCeti.DFAO (Fin k) S Z} {r s q : S}
    (hrs : Indistinguishable M r s) (hsq : Indistinguishable M s q) :
    Indistinguishable M r q := by exact fun w ↦ (hrs w).trans (hsq w)

/-- Indistinguishable states have equal immediate outputs. -/
theorem Indistinguishable.output_eq {M : TauCeti.DFAO (Fin k) S Z} {r s : S}
    (h : Indistinguishable M r s) : M.output r = M.output s := by simpa using h []

/-- Single-letter transitions preserve state indistinguishability. -/
theorem Indistinguishable.step {M : TauCeti.DFAO (Fin k) S Z} {r s : S}
    (h : Indistinguishable M r s) (a : Fin k) :
    Indistinguishable M (M.step r a) (M.step s a) := by
  intro w; simpa [TauCeti.DFAO.evalFrom_cons] using h (a :: w)

/-- Multi-letter transitions preserve state indistinguishability. -/
theorem Indistinguishable.evalFrom {M : TauCeti.DFAO (Fin k) S Z} {r s : S}
    (h : Indistinguishable M r s) (u : List (Fin k)) :
    Indistinguishable M (M.evalFrom r u) (M.evalFrom s u) := by
  intro w; simpa [TauCeti.DFAO.evalFrom_append] using h (u ++ w)

/-- Two states `r` and `s` of `M` are distinguishable if they are not indistinguishable. -/
def Distinguishable (M : TauCeti.DFAO (Fin k) S Z) (r s : S) : Prop := ¬ Indistinguishable M r s

theorem distinguishable_def (M : TauCeti.DFAO (Fin k) S Z) (r s : S) :
    Distinguishable M r s = ¬ Indistinguishable M r s := by rfl

@[simp, grind =]
theorem distinguishable_iff (M : TauCeti.DFAO (Fin k) S Z) (r s : S) :
    Distinguishable M r s ↔
      ∃ w : List (Fin k), M.output (M.evalFrom r w) ≠ M.output (M.evalFrom s w) := by
  simp [distinguishable_def]

/-- An automaton with output `M` is minimal if any two indistinguishable states are equal. -/
def IsMinimal (M : TauCeti.DFAO (Fin k) S Z) : Prop := ∀ r s : S, Indistinguishable M r s → r = s

theorem isMinimal_def (M : TauCeti.DFAO (Fin k) S Z) :
    IsMinimal M = ∀ r s : S, Indistinguishable M r s → r = s := by rfl

@[simp, grind =]
theorem isMinimal_iff (M : TauCeti.DFAO (Fin k) S Z) :
    IsMinimal M ↔ ∀ r s : S, Indistinguishable M r s → r = s := by rfl

/-- `M` is minimal if and only if every pair of distinct states of `M` is distinguishable. -/
theorem isMinimal_iff_distinguishable (M : TauCeti.DFAO (Fin k) S Z) :
    IsMinimal M ↔ ∀ r s : S, r ≠ s → Distinguishable M r s := by
  rw [isMinimal_def]
  refine ⟨fun hmin r s hne hind ↦ hne (hmin r s hind), fun hdist r s hind ↦ ?_⟩
  by_contra hne; exact hdist r s hne hind

/-- Any automaton with output whose output function is injective is minimal. -/
theorem isMinimal_of_injective_output {M : TauCeti.DFAO (Fin k) S Z}
    (hinj : Function.Injective M.output) : IsMinimal M := by
  exact fun _ _ hind ↦ hinj hind.output_eq

/-- Two automata with output `M` and `M'` are equivalent if `M.compute w = M'.compute w` for
every finite input word `w : List (Fin k)` (including the empty word `[]`). -/
def DFAOEquiv (M : TauCeti.DFAO (Fin k) S Z) (M' : TauCeti.DFAO (Fin k) S' Z) : Prop :=
  ∀ w : List (Fin k), M.compute w = M'.compute w

theorem dfaoEquiv_def (M : TauCeti.DFAO (Fin k) S Z) (M' : TauCeti.DFAO (Fin k) S' Z) :
    DFAOEquiv M M' = ∀ w : List (Fin k), M.compute w = M'.compute w := by rfl

@[simp, grind =]
theorem dfaoEquiv_iff (M : TauCeti.DFAO (Fin k) S Z) (M' : TauCeti.DFAO (Fin k) S' Z) :
    DFAOEquiv M M' ↔ ∀ w : List (Fin k), M.compute w = M'.compute w := by rfl

/-- Reflexivity of automaton output equivalence. -/
theorem DFAOEquiv.refl (M : TauCeti.DFAO (Fin k) S Z) : DFAOEquiv M M := by exact fun _ ↦ rfl

/-- Symmetry of automaton output equivalence. -/
theorem DFAOEquiv.symm {M : TauCeti.DFAO (Fin k) S Z} {M' : TauCeti.DFAO (Fin k) S' Z}
    (h : DFAOEquiv M M') : DFAOEquiv M' M := by exact fun w ↦ (h w).symm

/-- Transitivity of automaton output equivalence. -/
theorem DFAOEquiv.trans {M : TauCeti.DFAO (Fin k) S Z} {M' : TauCeti.DFAO (Fin k) S' Z}
    {M'' : TauCeti.DFAO (Fin k) S'' Z}
    (h₁₂ : DFAOEquiv M M') (h₂₃ : DFAOEquiv M' M'') : DFAOEquiv M M'' := by
  exact fun w ↦ (h₁₂ w).trans (h₂₃ w)

/-- Output-equivalent automata induce identical finite and infinite output words on
`Word (Fin k)`. -/
theorem DFAOEquiv.computeWord_eq {M : TauCeti.DFAO (Fin k) S Z}
    {M' : TauCeti.DFAO (Fin k) S' Z} (h : DFAOEquiv M M') (w : Word (Fin k)) :
    computeWord M w = computeWord M' w := by
  refine Word.ext_get? fun m ↦ ?_
  cases w with
  | fin η =>
    rw [computeWord_fin, computeWord_fin, Word.get?_fin, Word.get?_fin,
      getElem?_prefixOutputWord, getElem?_prefixOutputWord]
    split_ifs with hm
    · exact congrArg some (by simpa [TauCeti.DFAO.compute_def] using h (η.take (m + 1)))
    · rfl
  | inf σ =>
    rw [computeWord_inf, computeWord_inf, Word.get?_inf, Word.get?_inf]
    exact congrArg some (by
      simpa [Function.comp_apply, runInf_apply, TauCeti.DFAO.compute_def] using
        h ((List.range (m + 1)).map σ))

/-- Isomorphic automata with output are output-equivalent. -/
theorem DFAOIso.dfaoEquiv {M : TauCeti.DFAO (Fin k) S Z} {M' : TauCeti.DFAO (Fin k) S' Z}
    (e : DFAOIso M M') : DFAOEquiv M M' := by
  intro w; rw [TauCeti.DFAO.compute_def, TauCeti.DFAO.compute_def, ← e.map_output (M.eval w)]
  exact congrArg M'.output (e.toAutomatonIso.map_eval w)

private theorem DFAOIso.evalFrom_toEquiv {M : TauCeti.DFAO (Fin k) S Z}
    {M' : TauCeti.DFAO (Fin k) S' Z} (f : DFAOIso M M') (r : S) (w : List (Fin k)) :
    f.toEquiv (M.evalFrom r w) = M'.evalFrom (f.toEquiv r) w := by
  induction w generalizing r with
  | nil => simp
  | cons a w ih =>
    rw [TauCeti.DFAO.evalFrom_cons, TauCeti.DFAO.evalFrom_cons, ← f.map_step' r a, ih]

private theorem DFAOIso.isMinimal_of_iso {M : TauCeti.DFAO (Fin k) S Z}
    {M' : TauCeti.DFAO (Fin k) S' Z} (f : DFAOIso M M') (hmin : IsMinimal M') : IsMinimal M := by
  intro r s hind; refine f.toEquiv.injective (hmin _ _ fun w ↦ ?_)
  rw [← f.evalFrom_toEquiv r w, ← f.evalFrom_toEquiv s w, f.map_output, f.map_output]
  exact hind w

/-- Isomorphisms of automata with output preserve and reflect minimality. -/
theorem DFAOIso.isMinimal_iff {M : TauCeti.DFAO (Fin k) S Z} {M' : TauCeti.DFAO (Fin k) S' Z}
    (e : DFAOIso M M') : IsMinimal M ↔ IsMinimal M' := by
  exact ⟨e.symm.isMinimal_of_iso, e.isMinimal_of_iso⟩

/-- Promote an underlying $k$-automaton isomorphism from an accessible automaton `M` to an
isomorphism of automata with output when `M` and `M'` are output-equivalent. -/
def AutomatonIso.toDFAOIso {M : TauCeti.DFAO (Fin k) S Z} {M' : TauCeti.DFAO (Fin k) S' Z}
    (e : AutomatonIso M M') (hM : IsAccessible M) (heq : DFAOEquiv M M') : DFAOIso M M' where
  toAutomatonIso := e
  map_output' s := by
    obtain ⟨w, rfl⟩ := (isAccessible_iff M).mp hM s
    have hw : e.toEquiv (M.eval w) = M'.eval w := e.map_eval w
    rw [hw, ← TauCeti.DFAO.compute_def, ← heq w, TauCeti.DFAO.compute_def]

/-- For an accessible automaton `M`, `M` and `M'` are isomorphic as automata with output if and
only if they are output-equivalent and have isomorphic underlying $k$-automata. -/
theorem nonempty_dfaoIso_iff {M : TauCeti.DFAO (Fin k) S Z} {M' : TauCeti.DFAO (Fin k) S' Z}
    (hM : IsAccessible M) :
    Nonempty (DFAOIso M M') ↔ DFAOEquiv M M' ∧ Nonempty (AutomatonIso M M') := by
  exact ⟨fun ⟨e⟩ ↦ ⟨e.dfaoEquiv, ⟨e.toAutomatonIso⟩⟩, fun ⟨heq, ⟨e⟩⟩ ↦ ⟨e.toDFAOIso hM heq⟩⟩

end Indistinguishability

/-- Output-equivalent automata generate the exact same sequences. -/
theorem DFAOEquiv.generates_iff {k : ℕ} [NeZero k] {S S' Z : Type*}
    {M : TauCeti.DFAO (Fin k) S Z} {M' : TauCeti.DFAO (Fin k) S' Z}
    (h : DFAOEquiv M M') (u : ℕ → Z) : Generates M u ↔ Generates M' u := by
  simp only [generates_iff_forall, h _]

/-! ### Minimal quotient factor and uniqueness up to isomorphism -/

section MinimalQuotient

variable {k : ℕ} {S S' Z : Type*}

/-- The indistinguishability setoid on the state space of an automaton with output `M`. -/
def indistinguishableSetoid (M : TauCeti.DFAO (Fin k) S Z) : Setoid S where
  r := Indistinguishable M
  iseqv := ⟨Indistinguishable.refl M, Indistinguishable.symm, Indistinguishable.trans⟩

/-- The quotient state space of `M` modulo state indistinguishability. -/
def MinimalState (M : TauCeti.DFAO (Fin k) S Z) : Type _ := Quotient (indistinguishableSetoid M)

/-- The minimal quotient state space of a finite-state automaton is finite. -/
instance instFiniteMinimalState (M : TauCeti.DFAO (Fin k) S Z) [Finite S] :
    Finite (MinimalState M) := Quotient.finite (indistinguishableSetoid M)

/-- The minimal quotient automaton with output obtained from `M` by identifying indistinguishable
states. -/
def minimalQuotientDFAO (M : TauCeti.DFAO (Fin k) S Z) :
    TauCeti.DFAO (Fin k) (MinimalState M) Z where
  step q a := Quotient.liftOn q
    (fun s ↦ Quotient.mk (indistinguishableSetoid M) (M.step s a))
    fun _ _ hrs ↦ Quotient.sound (hrs.step a)
  start := Quotient.mk (indistinguishableSetoid M) M.start
  output q := Quotient.liftOn q M.output fun _ _ hrs ↦ hrs.output_eq

/-- The canonical quotient $k$-automaton homomorphism from `M` onto `minimalQuotientDFAO M`. -/
def minimalQuotientHom (M : TauCeti.DFAO (Fin k) S Z) :
    AutomatonHom M (minimalQuotientDFAO M) where
  toFun := Quotient.mk (indistinguishableSetoid M)
  map_start' := rfl
  map_step' _ _ := rfl

@[simp, grind =]
theorem output_minimalQuotientHom (M : TauCeti.DFAO (Fin k) S Z) (s : S) :
    (minimalQuotientDFAO M).output (minimalQuotientHom M s) = M.output s := by rfl

@[simp, grind =]
theorem minimalQuotientHom_eq_iff (M : TauCeti.DFAO (Fin k) S Z) (r s : S) :
    minimalQuotientHom M r = minimalQuotientHom M s ↔ Indistinguishable M r s := by
  exact Quotient.eq

/-- The quotient homomorphism `minimalQuotientHom M` is surjective. -/
theorem surjective_minimalQuotientHom (M : TauCeti.DFAO (Fin k) S Z) :
    Function.Surjective (minimalQuotientHom M) := by exact Quotient.mk_surjective

/-- `minimalQuotientDFAO M` is a factor of `M`. -/
theorem isFactor_minimalQuotientDFAO (M : TauCeti.DFAO (Fin k) S Z) :
    IsFactor (minimalQuotientDFAO M) M := by
  exact (isFactor_iff _ _).mpr ⟨minimalQuotientHom M, surjective_minimalQuotientHom M⟩

/-- If `M` is accessible, then `minimalQuotientDFAO M` is accessible. -/
theorem isAccessible_minimalQuotientDFAO {M : TauCeti.DFAO (Fin k) S Z} (hM : IsAccessible M) :
    IsAccessible (minimalQuotientDFAO M) := by
  exact (isFactor_minimalQuotientDFAO M).isAccessible hM

/-- `minimalQuotientDFAO M` is output-equivalent to `M`. -/
theorem dfaoEquiv_minimalQuotientDFAO (M : TauCeti.DFAO (Fin k) S Z) :
    DFAOEquiv M (minimalQuotientDFAO M) := by
  intro w
  rw [TauCeti.DFAO.compute_def, TauCeti.DFAO.compute_def, ← (minimalQuotientHom M).map_eval w,
    output_minimalQuotientHom]

/-- `minimalQuotientDFAO M` is a minimal automaton with output. -/
theorem isMinimal_minimalQuotientDFAO (M : TauCeti.DFAO (Fin k) S Z) :
    IsMinimal (minimalQuotientDFAO M) := by
  intro q₁ q₂ h
  obtain ⟨r, rfl⟩ := surjective_minimalQuotientHom M q₁
  obtain ⟨s, rfl⟩ := surjective_minimalQuotientHom M q₂
  rw [minimalQuotientHom_eq_iff]; intro w; have hw := h w
  rw [← (minimalQuotientHom M).map_evalFrom r w, ← (minimalQuotientHom M).map_evalFrom s w,
    output_minimalQuotientHom, output_minimalQuotientHom] at hw
  exact hw

private theorem eval_eq_of_isMinimal_of_dfaoEquiv {M : TauCeti.DFAO (Fin k) S Z}
    {M' : TauCeti.DFAO (Fin k) S' Z} (hmin' : IsMinimal M') (heq : DFAOEquiv M M')
    {w₁ w₂ : List (Fin k)} (hw : M.eval w₁ = M.eval w₂) : M'.eval w₁ = M'.eval w₂ := by
  apply hmin'; intro z
  rw [← M'.eval_append w₁ z, ← M'.eval_append w₂ z, ← TauCeti.DFAO.compute_def,
    ← TauCeti.DFAO.compute_def, ← heq (w₁ ++ z), ← heq (w₂ ++ z),
    TauCeti.DFAO.compute_def, TauCeti.DFAO.compute_def,
    M.eval_append w₁ z, M.eval_append w₂ z, hw]

/-- Any accessible $k$-automaton with output `M` admits a canonical $k$-automaton homomorphism to
any minimal output-equivalent $k$-automaton `M'`, sending `M.eval w` to `M'.eval w`. -/
noncomputable def homToMinimalOfEquiv {M : TauCeti.DFAO (Fin k) S Z}
    {M' : TauCeti.DFAO (Fin k) S' Z} (hacc : IsAccessible M) (hmin' : IsMinimal M')
    (heq : DFAOEquiv M M') : AutomatonHom M M' where
  toFun s := M'.eval ((isAccessible_iff M).mp hacc s).choose
  map_start' := (eval_eq_of_isMinimal_of_dfaoEquiv hmin' heq
    (((isAccessible_iff M).mp hacc M.start).choose_spec.trans M.eval_nil.symm)).trans M'.eval_nil
  map_step' s a := by
    set w := ((isAccessible_iff M).mp hacc s).choose
    have hsa : M.eval ((isAccessible_iff M).mp hacc (M.step s a)).choose = M.eval (w ++ [a]) := by
      rw [((isAccessible_iff M).mp hacc (M.step s a)).choose_spec, M.eval_append_singleton,
        ((isAccessible_iff M).mp hacc s).choose_spec]
    exact (eval_eq_of_isMinimal_of_dfaoEquiv hmin' heq hsa).trans (M'.eval_append_singleton w a)

/-- Every accessible minimal $k$-automaton `M'` is a factor of any accessible equivalent `M`. -/
theorem isFactor_of_isMinimal_of_dfaoEquiv {M : TauCeti.DFAO (Fin k) S Z}
    {M' : TauCeti.DFAO (Fin k) S' Z} (hacc : IsAccessible M) (hacc' : IsAccessible M')
    (hmin' : IsMinimal M') (heq : DFAOEquiv M M') : IsFactor M' M := by
  exact (isFactor_iff M' M).mpr ⟨homToMinimalOfEquiv hacc hmin' heq,
    (homToMinimalOfEquiv hacc hmin' heq).surjective_of_isAccessible hacc'⟩

/-- Output-equivalent minimal accessible $k$-automata with output are canonically isomorphic. -/
noncomputable def dfaoIsoOfMinimalEquiv {M : TauCeti.DFAO (Fin k) S Z}
    {M' : TauCeti.DFAO (Fin k) S' Z} (hacc : IsAccessible M) (hacc' : IsAccessible M')
    (hmin : IsMinimal M) (hmin' : IsMinimal M') (heq : DFAOEquiv M M') : DFAOIso M M' :=
  let φ := homToMinimalOfEquiv hacc hmin' heq
  let ψ := homToMinimalOfEquiv hacc' hmin heq.symm
  AutomatonIso.toDFAOIso
    { toEquiv := ⟨φ, ψ,
        fun s ↦ by obtain ⟨w, rfl⟩ := (isAccessible_iff M).mp hacc s; rw [φ.map_eval, ψ.map_eval],
        fun s' ↦ by
          obtain ⟨w, rfl⟩ := (isAccessible_iff M').mp hacc' s'; rw [ψ.map_eval, φ.map_eval]⟩
      map_start' := φ.map_start, map_step' := φ.map_step } hacc heq

/-- Any minimal factor `M'` of an accessible automaton `M` that is output-equivalent to `M` is
isomorphic as an automaton with output to `minimalQuotientDFAO M`. -/
theorem nonempty_dfaoIso_minimalQuotientDFAO {M : TauCeti.DFAO (Fin k) S Z}
    {M' : TauCeti.DFAO (Fin k) S' Z} (hM : IsAccessible M) (hmin' : IsMinimal M')
    (hfac' : IsFactor M' M) (heq' : DFAOEquiv M M') :
    Nonempty (DFAOIso M' (minimalQuotientDFAO M)) := by
  exact ⟨dfaoIsoOfMinimalEquiv (hfac'.isAccessible hM) (isAccessible_minimalQuotientDFAO hM)
    hmin' (isMinimal_minimalQuotientDFAO M) (heq'.symm.trans (dfaoEquiv_minimalQuotientDFAO M))⟩

/-- Every accessible $k$-automaton with output `M` admits an accessible minimal factor
`minimalQuotientDFAO M` that is output-equivalent to `M`, and every minimal factor of `M` that is
output-equivalent to `M` is isomorphic to `minimalQuotientDFAO M`. -/
theorem exists_minimal_factor_unique {M : TauCeti.DFAO (Fin k) S Z} (hM : IsAccessible M) :
    (IsMinimal (minimalQuotientDFAO M) ∧ IsAccessible (minimalQuotientDFAO M) ∧
      IsFactor (minimalQuotientDFAO M) M ∧ DFAOEquiv M (minimalQuotientDFAO M)) ∧
    ∀ {S'' : Type*} (M' : TauCeti.DFAO (Fin k) S'' Z),
      IsMinimal M' → IsFactor M' M → DFAOEquiv M M' →
        Nonempty (DFAOIso M' (minimalQuotientDFAO M)) := by
  refine ⟨⟨isMinimal_minimalQuotientDFAO M, isAccessible_minimalQuotientDFAO hM,
    isFactor_minimalQuotientDFAO M, dfaoEquiv_minimalQuotientDFAO M⟩,
    fun _ hmin' hfac' heq' ↦ nonempty_dfaoIso_minimalQuotientDFAO hM hmin' hfac' heq'⟩

end MinimalQuotient

/-! ### Canonical intrinsic automaton $\mathscr{A}_u$ of a $k$-automatic sequence -/

section IntrinsicAutomaton

/-- The Nerode equivalence relation on `List (Fin k)` attached to `u : ℕ → Z`, identifying two
base-$k$ words when every common suffix yields equal values of `u ∘ fromDigitsMSB k`. -/
def intrinsicSetoid (k : ℕ) {Z : Type*} (u : ℕ → Z) : Setoid (List (Fin k)) where
  r w₁ w₂ := ∀ z : List (Fin k), u (fromDigitsMSB k (w₁ ++ z)) = u (fromDigitsMSB k (w₂ ++ z))
  iseqv := ⟨fun _ _ ↦ rfl, fun h z ↦ (h z).symm, fun h₁₂ h₂₃ z ↦ (h₁₂ z).trans (h₂₃ z)⟩

/-- The state space of the intrinsic $k$-automaton of `u`, given as the quotient of `List (Fin k)`
by `intrinsicSetoid k u`. -/
def IntrinsicState (k : ℕ) {Z : Type*} (u : ℕ → Z) : Type _ := Quotient (intrinsicSetoid k u)

private def intrinsicMk (k : ℕ) {Z : Type*} (u : ℕ → Z) (w : List (Fin k)) :
    IntrinsicState k u := Quotient.mk (intrinsicSetoid k u) w

/-- The canonical intrinsic $k$-automaton with output generating a sequence `u : ℕ → Z`. -/
def intrinsicDFAO (k : ℕ) {Z : Type*} (u : ℕ → Z) :
    TauCeti.DFAO (Fin k) (IntrinsicState k u) Z where
  step q a := Quotient.liftOn q (fun w ↦ intrinsicMk k u (w ++ [a]))
    fun _ _ h ↦ Quotient.sound fun z ↦ by simpa [List.append_assoc] using h (a :: z)
  start := intrinsicMk k u []
  output q := Quotient.liftOn q (fun w ↦ u (fromDigitsMSB k w))
    fun _ _ h ↦ by simpa using h []

/-- The underlying intrinsic $k$-automaton $\mathscr{A}_u$ without output for `u : ℕ → Z`. -/
def intrinsicAutomaton (k : ℕ) {Z : Type*} (u : ℕ → Z) :
    TauCeti.DFAO (Fin k) (IntrinsicState k u) Unit := (intrinsicDFAO k u).mapOutput fun _ ↦ ()

theorem intrinsicAutomaton_def (k : ℕ) {Z : Type*} (u : ℕ → Z) :
    intrinsicAutomaton k u = (intrinsicDFAO k u).mapOutput fun _ ↦ () := by rfl

private theorem evalFrom_intrinsicDFAO_mk (k : ℕ) {Z : Type*} (u : ℕ → Z) (v w : List (Fin k)) :
    (intrinsicDFAO k u).evalFrom (intrinsicMk k u v) w = intrinsicMk k u (v ++ w) := by
  induction w generalizing v with
  | nil => rw [TauCeti.DFAO.evalFrom_nil, List.append_nil]
  | cons a w ih =>
    rw [TauCeti.DFAO.evalFrom_cons]
    change (intrinsicDFAO k u).evalFrom (intrinsicMk k u (v ++ [a])) w = _
    rw [ih, List.append_assoc, List.singleton_append]

private theorem eval_intrinsicDFAO_eq (k : ℕ) {Z : Type*} (u : ℕ → Z) (w : List (Fin k)) :
    (intrinsicDFAO k u).eval w = intrinsicMk k u w := by
  rw [TauCeti.DFAO.eval_eq_evalFrom]; exact evalFrom_intrinsicDFAO_mk k u [] w

/-- `intrinsicDFAO k u` is accessible. -/
theorem isAccessible_intrinsicDFAO (k : ℕ) {Z : Type*} (u : ℕ → Z) :
    IsAccessible (intrinsicDFAO k u) := by
  rw [isAccessible_iff]
  intro q; obtain ⟨w, rfl⟩ := Quotient.mk_surjective q; exact ⟨w, eval_intrinsicDFAO_eq k u w⟩

/-- `intrinsicAutomaton k u` is accessible. -/
theorem isAccessible_intrinsicAutomaton (k : ℕ) {Z : Type*} (u : ℕ → Z) :
    IsAccessible (intrinsicAutomaton k u) := by
  rw [isAccessible_iff]; intro q
  obtain ⟨w, hw⟩ := (isAccessible_iff (intrinsicDFAO k u)).mp (isAccessible_intrinsicDFAO k u) q
  exact ⟨w, by simpa [intrinsicAutomaton_def] using hw⟩

/-- `intrinsicDFAO k u` is minimal. -/
theorem isMinimal_intrinsicDFAO (k : ℕ) {Z : Type*} (u : ℕ → Z) :
    IsMinimal (intrinsicDFAO k u) := by
  intro q₁ q₂ h
  obtain ⟨w₁, rfl⟩ := Quotient.mk_surjective q₁; obtain ⟨w₂, rfl⟩ := Quotient.mk_surjective q₂
  apply Quotient.sound; intro z
  have hz : (intrinsicDFAO k u).output ((intrinsicDFAO k u).evalFrom (intrinsicMk k u w₁) z) =
      (intrinsicDFAO k u).output ((intrinsicDFAO k u).evalFrom (intrinsicMk k u w₂) z) := h z
  rw [evalFrom_intrinsicDFAO_mk, evalFrom_intrinsicDFAO_mk] at hz; exact hz

@[simp, grind =]
theorem step_start_zero_intrinsicDFAO (k : ℕ) [NeZero k] {Z : Type*} (u : ℕ → Z) :
    (intrinsicDFAO k u).step (intrinsicDFAO k u).start 0 = (intrinsicDFAO k u).start := by
  apply Quotient.sound; intro z; simp

@[simp, grind =]
theorem step_start_zero_intrinsicAutomaton (k : ℕ) [NeZero k] {Z : Type*} (u : ℕ → Z) :
    (intrinsicAutomaton k u).step (intrinsicAutomaton k u).start 0 =
      (intrinsicAutomaton k u).start := by simp [intrinsicAutomaton_def]

/-- On every word `w : List (Fin k)`, `intrinsicDFAO k u` computes `u (fromDigitsMSB k w)`. -/
@[simp, grind =]
theorem compute_intrinsicDFAO (k : ℕ) {Z : Type*} (u : ℕ → Z) (w : List (Fin k)) :
    (intrinsicDFAO k u).compute w = u (fromDigitsMSB k w) := by
  rw [TauCeti.DFAO.compute_def, eval_intrinsicDFAO_eq]; rfl

section BaseAtLeastTwo

variable {k : ℕ} [NeZero k] {S Z : Type*}

/-- For $k \ge 2$, `intrinsicDFAO k u` generates `u`. -/
theorem generates_intrinsicDFAO (hk : 2 ≤ k) (u : ℕ → Z) : Generates (intrinsicDFAO k u) u := by
  rw [generates_iff_forall]; intro n; rw [compute_intrinsicDFAO, fromDigitsMSB_digits_reverse hk]

/-- Any $k$-automaton with output generating `u` and fixing its initial state on `0` is
output-equivalent to `intrinsicDFAO k u`. -/
theorem dfaoEquiv_intrinsicDFAO_of_generates (hk : 2 ≤ k) {M : TauCeti.DFAO (Fin k) S Z}
    {u : ℕ → Z} (hgen : Generates M u) (h0 : M.step M.start 0 = M.start) :
    DFAOEquiv M (intrinsicDFAO k u) := by
  intro w; rw [compute_eq_of_generates_of_step_start_zero hk hgen h0, compute_intrinsicDFAO]

/-- Canonical $k$-automaton homomorphism from any accessible $k$-automaton generating `u` with
$t(i_0, 0) = i_0$ onto `intrinsicDFAO k u`. -/
noncomputable def homToIntrinsic (hk : 2 ≤ k) {M : TauCeti.DFAO (Fin k) S Z} {u : ℕ → Z}
    (hacc : IsAccessible M) (hgen : Generates M u) (h0 : M.step M.start 0 = M.start) :
    AutomatonHom M (intrinsicDFAO k u) :=
  homToMinimalOfEquiv hacc (isMinimal_intrinsicDFAO k u)
    (dfaoEquiv_intrinsicDFAO_of_generates hk hgen h0)

/-- `homToIntrinsic` is surjective. -/
theorem surjective_homToIntrinsic (hk : 2 ≤ k) {M : TauCeti.DFAO (Fin k) S Z} {u : ℕ → Z}
    (hacc : IsAccessible M) (hgen : Generates M u) (h0 : M.step M.start 0 = M.start) :
    Function.Surjective (homToIntrinsic hk hacc hgen h0) := by
  exact (homToIntrinsic hk hacc hgen h0).surjective_of_isAccessible
    (isAccessible_intrinsicDFAO k u)

/-- `intrinsicDFAO k u` is a factor of every accessible $k$-automaton with output generating `u`
and satisfying $t(i_0, 0) = i_0$. -/
theorem isFactor_intrinsicDFAO (hk : 2 ≤ k) {M : TauCeti.DFAO (Fin k) S Z} {u : ℕ → Z}
    (hacc : IsAccessible M) (hgen : Generates M u) (h0 : M.step M.start 0 = M.start) :
    IsFactor (intrinsicDFAO k u) M := by
  exact (isFactor_iff _ _).mpr
    ⟨homToIntrinsic hk hacc hgen h0, surjective_homToIntrinsic hk hacc hgen h0⟩

/-- For $k \ge 2$ and any $k$-automatic sequence `u`, `IntrinsicState k u` is finite. -/
theorem finite_intrinsicState_of_isAutomatic (hk : 2 ≤ k) {u : ℕ → Z}
    (hu : TauCeti.IsAutomatic k u) : Finite (IntrinsicState k u) := by
  obtain ⟨S', M, hM⟩ := exists_isInternal_of_isAutomatic hk hu
  rcases (isInternal_iff M u).mp hM with ⟨_, hacc, h0, hgen⟩
  exact Finite.of_surjective _ (surjective_homToIntrinsic hk hacc hgen h0)

/-- For $k \ge 2$ and any $k$-automatic sequence `u`, `intrinsicDFAO k u` is an internal finite
$k$-automaton with output generating `u`. -/
theorem isInternal_intrinsicDFAO (hk : 2 ≤ k) {u : ℕ → Z} (hu : TauCeti.IsAutomatic k u) :
    IsInternal (intrinsicDFAO k u) u := by
  rw [isInternal_iff]
  exact ⟨finite_intrinsicState_of_isAutomatic hk hu, isAccessible_intrinsicDFAO k u,
    step_start_zero_intrinsicDFAO k u, generates_intrinsicDFAO hk u⟩

/-- For $k \ge 2$ and any $k$-automatic sequence `u`, `intrinsicAutomaton k u` belongs to
$\mathrm{AUT}_k(u)$. -/
theorem isInternalAutomaton_intrinsicAutomaton (hk : 2 ≤ k) {u : ℕ → Z}
    (hu : TauCeti.IsAutomatic k u) : IsInternalAutomaton (intrinsicAutomaton k u) u := by
  exact (isInternal_intrinsicDFAO hk hu).isInternalAutomaton

/-- `intrinsicAutomaton k u` is a common factor of every automaton `A` in $\mathrm{AUT}_k(u)$. -/
theorem isFactor_intrinsicAutomaton (hk : 2 ≤ k) {A : TauCeti.DFAO (Fin k) S Unit} {u : ℕ → Z}
    (hA : IsInternalAutomaton A u) : IsFactor (intrinsicAutomaton k u) A := by
  rcases (isInternalAutomaton_iff A u).mp hA with ⟨_, hacc, h0, o, hgen⟩
  let M : TauCeti.DFAO (Fin k) S Z := ⟨A.step, A.start, o⟩
  have haccM : IsAccessible M := (isAccessible_mk_iff A o).mpr hacc
  let φ := homToIntrinsic hk haccM hgen h0
  refine (isFactor_iff _ _).mpr ⟨⟨φ, ?_, ?_⟩, surjective_homToIntrinsic hk haccM hgen h0⟩
  · rw [intrinsicAutomaton_def, TauCeti.DFAO.mapOutput_start]; exact φ.map_start
  · intro s a; rw [intrinsicAutomaton_def, TauCeti.DFAO.mapOutput_step]; exact φ.map_step s a

/-- `intrinsicAutomaton k u` has the smallest number of states among all automata in
$\mathrm{AUT}_k(u)$. -/
theorem natCard_intrinsicState_le (hk : 2 ≤ k) {A : TauCeti.DFAO (Fin k) S Unit} {u : ℕ → Z}
    (hA : IsInternalAutomaton A u) : Nat.card (IntrinsicState k u) ≤ Nat.card S := by
  have hfin : Finite S := ((isInternalAutomaton_iff A u).mp hA).1
  exact (isFactor_intrinsicAutomaton hk hA).natCard_le

/-- Every internal minimal finite $k$-automaton with output generating `u` is isomorphic as an
automaton with output to `intrinsicDFAO k u`. -/
theorem dfaoIso_intrinsicDFAO_of_isInternal_of_isMinimal (hk : 2 ≤ k)
    {M : TauCeti.DFAO (Fin k) S Z} {u : ℕ → Z} (hInt : IsInternal M u) (hMin : IsMinimal M) :
    Nonempty (DFAOIso M (intrinsicDFAO k u)) := by
  rcases (isInternal_iff M u).mp hInt with ⟨_, hacc, h0, hgen⟩
  exact ⟨dfaoIsoOfMinimalEquiv hacc (isAccessible_intrinsicDFAO k u) hMin
    (isMinimal_intrinsicDFAO k u) (dfaoEquiv_intrinsicDFAO_of_generates hk hgen h0)⟩

/-- Every internal minimal finite $k$-automaton with output generating `u` has underlying
$k$-automaton isomorphic to `intrinsicAutomaton k u`. -/
theorem automatonIso_intrinsicAutomaton_of_isInternal_of_isMinimal (hk : 2 ≤ k)
    {M : TauCeti.DFAO (Fin k) S Z} {u : ℕ → Z} (hInt : IsInternal M u) (hMin : IsMinimal M) :
    Nonempty (AutomatonIso M (intrinsicAutomaton k u)) := by
  obtain ⟨e⟩ := dfaoIso_intrinsicDFAO_of_isInternal_of_isMinimal hk hInt hMin
  refine ⟨⟨e.toEquiv, ?_, ?_⟩⟩
  · rw [intrinsicAutomaton_def, TauCeti.DFAO.mapOutput_start]; exact e.toAutomatonIso.map_start
  · intro s a
    rw [intrinsicAutomaton_def, TauCeti.DFAO.mapOutput_step]; exact e.toAutomatonIso.map_step s a

end BaseAtLeastTwo

end IntrinsicAutomaton

/-! ### Reduction of sequence opacity and opacity complexity to $\mathscr{A}_u$ -/

section SequenceOpacityIntrinsic

@[simp, grind =]
theorem opacity_intrinsicAutomaton (k : ℕ) {Y Z : Type*} (d : (ℕ → Y) → (ℕ → Fin k) → ℝ)
    (u : ℕ → Z) : opacity d (intrinsicAutomaton k u) = opacity d (intrinsicDFAO k u) := by
  rw [intrinsicAutomaton_def, opacity_mapOutput]

section Reduction

variable {k : ℕ} [NeZero k] {S Y Z : Type*} [Nonempty Y] {d : (ℕ → Y) → (ℕ → Fin k) → ℝ}

/-- For $k \ge 2$ and any $k$-automatic sequence `u`, the sequence opacity
$\Omega_{\mathbf{d}}(u)$ equals $\Omega_{\mathbf{d}}(\mathscr{A}_u)$. -/
theorem sequenceOpacity_eq_intrinsic (hk : 2 ≤ k) (hd₀ : ∀ v σ, 0 ≤ d v σ)
    (hd_bdd : ∃ C : ℝ, ∀ σ : ℕ → Fin k, ∃ y : Y, d (fun _ ↦ y) σ ≤ C)
    {u : ℕ → Z} (hu : TauCeti.IsAutomatic k u) :
    sequenceOpacity d u = opacity d (intrinsicAutomaton k u) := by
  rw [sequenceOpacity_def]
  refine IsGreatest.csSup_eq ⟨⟨IntrinsicState k u, intrinsicAutomaton k u,
    isInternalAutomaton_intrinsicAutomaton hk hu, rfl⟩, ?_⟩
  rintro _ ⟨S', A, hA, rfl⟩
  exact opacity_le_of_isFactor hd₀ hd_bdd (isFactor_intrinsicAutomaton hk hA)

/-- For $k \ge 2$ and any $k$-automatic sequence `u`, the opacity complexity
$\varpi_{\mathbf{d}}(u)$ equals $\Omega_{\mathbf{d}}(\mathscr{A}_u) / M_k$. -/
theorem opacityComplexity_eq_intrinsic (hk : 2 ≤ k) (hd₀ : ∀ v σ, 0 ≤ d v σ)
    (hd_bdd : ∃ C : ℝ, ∀ σ : ℕ → Fin k, ∃ y : Y, d (fun _ ↦ y) σ ≤ C)
    {u : ℕ → Z} (hu : TauCeti.IsAutomatic k u) :
    opacityComplexity d u = opacity d (intrinsicAutomaton k u) / maxOpacity k d := by
  rw [opacityComplexity_def, sequenceOpacity_eq_intrinsic hk hd₀ hd_bdd hu]

/-- For an internal minimal finite $k$-automaton `M` of `u`,
$\Omega_{\mathbf{d}}(u) = \Omega_{\mathbf{d}}(M)$. -/
theorem sequenceOpacity_eq_of_isInternal_isMinimal (hk : 2 ≤ k) (hd₀ : ∀ v σ, 0 ≤ d v σ)
    (hd_bdd : ∃ C : ℝ, ∀ σ : ℕ → Fin k, ∃ y : Y, d (fun _ ↦ y) σ ≤ C)
    {M : TauCeti.DFAO (Fin k) S Z} {u : ℕ → Z} (hInt : IsInternal M u) (hMin : IsMinimal M) :
    sequenceOpacity d u = opacity d M := by
  obtain ⟨e⟩ := automatonIso_intrinsicAutomaton_of_isInternal_of_isMinimal hk hInt hMin
  rw [sequenceOpacity_eq_intrinsic hk hd₀ hd_bdd hInt.isAutomatic,
    ← opacity_eq_of_automatonIso d e]

/-- For an internal minimal finite $k$-automaton `M` of `u`,
$\varpi_{\mathbf{d}}(u) = \Omega_{\mathbf{d}}(M) / M_k$. -/
theorem opacityComplexity_eq_of_isInternal_isMinimal (hk : 2 ≤ k) (hd₀ : ∀ v σ, 0 ≤ d v σ)
    (hd_bdd : ∃ C : ℝ, ∀ σ : ℕ → Fin k, ∃ y : Y, d (fun _ ↦ y) σ ≤ C)
    {M : TauCeti.DFAO (Fin k) S Z} {u : ℕ → Z} (hInt : IsInternal M u) (hMin : IsMinimal M) :
    opacityComplexity d u = opacity d M / maxOpacity k d := by
  rw [opacityComplexity_def, sequenceOpacity_eq_of_isInternal_isMinimal hk hd₀ hd_bdd hInt hMin]

/-- `u` is transparent attached to `d` if and only if $\mathscr{A}_u$ is transparent. -/
theorem isTransparentSeq_iff_intrinsic (hk : 2 ≤ k) (hd₀ : ∀ v σ, 0 ≤ d v σ)
    (hd_bdd : ∃ C : ℝ, ∀ σ : ℕ → Fin k, ∃ y : Y, d (fun _ ↦ y) σ ≤ C)
    {u : ℕ → Z} (hu : TauCeti.IsAutomatic k u) :
    IsTransparentSeq d u ↔ IsTransparentAutomaton d (intrinsicAutomaton k u) := by
  rw [isTransparentSeq_iff, isTransparentAutomaton_iff,
    sequenceOpacity_eq_intrinsic hk hd₀ hd_bdd hu]

/-- `u` is opaque attached to `d` if and only if $\mathscr{A}_u$ is opaque. -/
theorem isOpaqueSeq_iff_intrinsic (hk : 2 ≤ k) (hd₀ : ∀ v σ, 0 ≤ d v σ)
    (hd_bdd : ∃ C : ℝ, ∀ σ : ℕ → Fin k, ∃ y : Y, d (fun _ ↦ y) σ ≤ C)
    {u : ℕ → Z} (hu : TauCeti.IsAutomatic k u) :
    IsOpaqueSeq d u ↔ IsOpaqueAutomaton d (intrinsicAutomaton k u) := by
  rw [isOpaqueSeq_iff, isOpaqueAutomaton_iff, sequenceOpacity_eq_intrinsic hk hd₀ hd_bdd hu]

end Reduction

/-- The one-state $k$-automaton with output `oneStateDFAO k y₀` is minimal. -/
theorem isMinimal_oneStateDFAO (k : ℕ) {Z : Type*} (y₀ : Z) : IsMinimal (oneStateDFAO k y₀) := by
  intro ⟨⟩ ⟨⟩ h; cases h []; rfl

/-- `oneStateDFAO k y₀` is an internal finite $k$-automaton generating `fun _ ↦ y₀`. -/
theorem isInternal_oneStateDFAO (k : ℕ) [NeZero k] {Z : Type*} (y₀ : Z) :
    IsInternal (oneStateDFAO k y₀) (fun _ ↦ y₀) := by
  rw [isInternal_iff]; refine ⟨inferInstance, ?_, by simp, generates_oneStateDFAO k y₀⟩
  rw [isAccessible_iff]; intro ⟨⟩; exact ⟨[], rfl⟩

/-- The two-state identity $2$-automaton $\mathscr{A}_{id}$ with output is minimal. -/
theorem isMinimal_identityAutomaton : IsMinimal identityAutomaton := by
  refine isMinimal_of_injective_output fun b₁ b₂ h ↦ ?_; cases b₁ <;> cases b₂ <;> simp at h ⊢

/-- The two-state identity $2$-automaton $\mathscr{A}_{id}$ without output is minimal and internal
for the alternating parity sequence `fun n ↦ decide (n % 2 = 1)`. -/
theorem isInternal_and_isMinimal_identityAutomatonNoOutput :
    IsInternal identityAutomatonNoOutput (fun n ↦ decide (n % 2 = 1)) ∧
      IsMinimal identityAutomatonNoOutput := by
  refine ⟨?_, isMinimal_of_injective_output fun b₁ b₂ h ↦ by simpa using h⟩
  rw [isInternal_iff]; refine ⟨inferInstance, ?_, by simp, generates_identityAutomatonNoOutput⟩
  rw [isAccessible_iff]; intro b
  cases b with | false => exact ⟨[], by simp⟩ | true => exact ⟨[1], by simp⟩

/-- A two-state $k$-automaton with constant output is not minimal. -/
theorem not_isMinimal_const_bool (k : ℕ) {Z : Type*} (y₀ : Z) :
    ¬ IsMinimal (⟨fun b _ ↦ b, false, fun _ ↦ y₀⟩ : TauCeti.DFAO (Fin k) Bool Z) := by
  intro hmin; exact Bool.false_ne_true (hmin false true fun _ ↦ rfl)

end SequenceOpacityIntrinsic

end Papers.arxiv_2404_13601
