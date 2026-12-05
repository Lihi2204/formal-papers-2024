module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sotirios Henning, "A Monadic Calculus with
   Episodic Flows", arXiv:2412.07939, https://arxiv.org/abs/2412.07939. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2412_07939.EpisodicFlows

import Mathlib.Data.Rat.Cast.Defs

/-!
# Encoding, Arithmetic, and Formal Logic in Process Lattices

Formalization of Subsections 2.1 (Encoding), 2.2 (Arithmetic), and 2.3 (Formal Logic) of
Sotirios Henning, *A Monadic Calculus with Episodic Flows*
(`arXiv:2412.07939`, `main.tex:295-419`).

## Main definitions

- `LiftColift`: lift/colift section-retraction pairs $\Delta_X, \Delta_X^*$ (`main.tex:298-300`).
- `intColiftLattice`, `intLiftLattice`, `intLiftColift`, `ratColiftLattice`, `ratLiftLattice`:
  integer and rational lifts and colifts (`main.tex:316-370`).
- `orLattice`, `andLattice`, `impLattice`, `impAltLattice`, `iffLattice` and the resulting
  propositional operations `epOr`, `epAnd`, `epNot`, `epImp`, `epImpAlt`, `epIff`
  (`main.tex:374-397`).
- `eqAction` and `eqpl`: recursive process-lattice equality test (`eq:EqualPL`, `main.tex:401-418`).

## Main results

- `reduction_inspect_intLiftLattice` and `intColiftLattice_intLiftLattice`: every lifted integer
  succeeds under inspection and satisfies $\Delta_{\mathbb{Z}}^*(\Delta_{\mathbb{Z}}(n)) = n$.
- `negNumeralLiteral_counterexample` and `intColiftLattice_negNumeral`: counterexample to the
  uninverted literal negation column at `main.tex:355-357` and proof of the repaired negation.
- `ratColiftLattice_ratLiftLattice` and `ratColift_surjective`: surjectivity of
  $\Delta_{\mathbb{Q}}^*$.
- `epOr_toBool`, `epAnd_toBool`, `epNot_toBool`, `epImp_toBool`, `epImpAlt_eq_epImp`,
  `epIff_toBool`: truth-table verification for all five process-lattice connectives.
- `eqpl_eq_omegaStar_iff` and `eqpl_eq_omega_iff`: soundness and completeness of `eqpl`.
-/

public section

namespace Papers.arxiv_2412_07939

/-! ### Subsection 2.1: Encoding (`main.tex:295-312`) -/

/-- A lift/colift pair $(\Delta_X, \Delta_X^*)$ between a carrier `X` and `Action` satisfying
$\Delta_X^*(\Delta_X(x)) = x$ (Definition 2.9, `main.tex:298-300`). -/
structure LiftColift (X : Type*) where
  /-- Lift map $\Delta_X : X \to \mathrm{ob}(\Phi)$. -/
  lift : X → Action
  /-- Colift map $\Delta_X^* : \mathrm{ob}(\Phi) \to X$. -/
  colift : Action → X
  /-- Left-inverse property $\Delta_X^*(\Delta_X(x)) = x$. -/
  colift_lift : ∀ x : X, colift (lift x) = x

/-- Every lift is injective (`main.tex:299`). -/
theorem LiftColift.lift_injective {X : Type*} (L : LiftColift X) :
    Function.Injective L.lift :=
  Function.LeftInverse.injective L.colift_lift

/-- Every colift is surjective (`main.tex:299`). -/
theorem LiftColift.colift_surjective {X : Type*} (L : LiftColift X) :
    Function.Surjective L.colift :=
  Function.RightInverse.surjective L.colift_lift

/-- Lift of a successful episode $\rho = (\omega^*, \alpha)$ to its $1 \times 2$ process lattice
$\bar{\rho} = (\omega^*\;\alpha)$ (Definition 2.10, `main.tex:302-306`). -/
def episodeBar (α : Action) : ProcessLattice :=
  pairLattice α

/-- Extraction $\hat{\bar{\rho}} = \alpha$ from a lifted episode lattice
(Definition 2.11, `main.tex:308-312`). -/
def episodeHat (Λ : ProcessLattice) : Option Action :=
  unwrapPairLattice Λ

/-- Round-trip identity $\widehat{\bar{\rho}} = \alpha$ (`main.tex:308-312`). -/
theorem episodeHat_episodeBar (α : Action) : episodeHat (episodeBar α) = some α :=
  unwrapPairLattice_pairLattice α

/-! ### Subsection 2.2: Arithmetic (`main.tex:314-371`) -/

/-- Integer colift $\Delta_{\mathbb{Z}}^*(\Lambda)$ on process lattices
(`main.tex:318-323`): $S(\Lambda)$ if $F(\Lambda) = 0$, else $-F(\Lambda)$. -/
def intColiftLattice (Λ : ProcessLattice) : ℤ :=
  if Λ.failureCount = 0 then (Λ.successCount : ℤ) else -(Λ.failureCount : ℤ)

/-- Integer colift $\Delta_{\mathbb{Z}}^* : \mathrm{ob}(\Phi) \to \mathbb{Z}$ on actions. -/
def intColift : Action → ℤ
  | .episodic _ => 0
  | .flow m n entries => intColiftLattice ⟨m, n, entries⟩

/-- Integer lift $\Delta_{\mathbb{Z}}(n)$ (numeral $\mathbf{n}$, Definition 2.12,
`main.tex:325-338`): `0` maps to the empty lattice, $n > 0$ to a $1 \times n$ row of `ω*`,
and $n = -k < 0$ to a $(k + 1) \times 1$ column of $k$ copies of `ω` followed by one `ω*`. -/
def intLiftLattice (n : ℤ) : ProcessLattice :=
  if n = 0 then
    ProcessLattice.empty
  else if 0 < n then
    ProcessLattice.row n.toNat (fun _ => .episodic .omegaStar)
  else
    ProcessLattice.col (n.natAbs + 1)
      (fun i => if i.val < n.natAbs then .episodic .omega else .episodic .omegaStar)

/-- Action-level integer lift $\Delta_{\mathbb{Z}} : \mathbb{Z} \to \mathrm{ob}(\Phi)$. -/
def intLift (n : ℤ) : Action :=
  (intLiftLattice n).toAction

/-- Every lifted integer succeeds upon inspection: $\delta\langle \Delta_{\mathbb{Z}}(n) \rangle =
\omega^*$ (`main.tex:325`). -/
theorem reduction_inspect_intLiftLattice (n : ℤ) :
    reduction (intLiftLattice n).inspect = .omegaStar := by
  unfold intLiftLattice
  split_ifs with h0 hpos
  · rw [ProcessLattice.inspect_of_isEmpty ProcessLattice.empty_isEmpty]
    exact reduction_succeed _
  · rw [reduction_inspect_row_eq_omegaStar_iff]
    intro _
    simp
  · let k := n.natAbs
    let Λ := ProcessLattice.col (k + 1)
      (fun i => if i.val < k then .episodic .omega else .episodic .omegaStar)
    have hpre : ∀ i : Fin (k + 1), i.val < k → Λ.entryDecisions i ⟨0, Nat.one_pos⟩ = .omega := by
      intro i hi
      rw [ProcessLattice.entryDecisions_apply]
      change reduction (if i.val < k then Action.episodic .omega else .episodic .omegaStar).inspect
        = .omega
      simp [hi]
    have hat : Λ.entryDecisions ⟨k, Nat.lt_succ_self k⟩ ⟨0, Nat.one_pos⟩ = .omegaStar := by
      rw [ProcessLattice.entryDecisions_apply]
      change reduction (if k < k then Action.episodic .omega else .episodic .omegaStar).inspect
        = .omegaStar
      simp
    have hwalk := inspectWalk_col_first_omegaStar Λ.entryDecisions (Nat.lt_succ_self k) hpre hat
    have hfail : Λ.failureCount = k := by
      rw [ProcessLattice.failureCount_eq_fst, hwalk]
    have hsucc : Λ.successCount = 1 := by
      rw [ProcessLattice.successCount_eq_snd, hwalk]
    change reduction Λ.inspect = .omegaStar
    rw [ProcessLattice.inspect_of_nonempty (Nat.succ_ne_zero k) Nat.one_ne_zero]
    have hcond : Λ.successCount = Λ.cols ∧ Λ.failureCount < Λ.rows :=
      ⟨hsucc, by change Λ.failureCount < k + 1; omega⟩
    split_ifs
    exact reduction_succeed _

/-- Exact round-trip $\Delta_{\mathbb{Z}}^*(\Delta_{\mathbb{Z}}(n)) = n$ (`main.tex:318-335`). -/
theorem intColiftLattice_intLiftLattice (n : ℤ) :
    intColiftLattice (intLiftLattice n) = n := by
  unfold intLiftLattice
  split_ifs with h0 hpos
  · subst h0
    unfold intColiftLattice
    have hwalk : inspectWalk ProcessLattice.empty.entryDecisions 0 0 = (0, 0) :=
      inspectWalk_of_ge_rows _ (le_refl 0)
    have hfail : ProcessLattice.empty.failureCount = 0 := by
      rw [ProcessLattice.failureCount_eq_fst, hwalk]
    have hsucc : ProcessLattice.empty.successCount = 0 := by
      rw [ProcessLattice.successCount_eq_snd, hwalk]
    simp [hfail, hsucc]
  · unfold intColiftLattice
    let Λ := ProcessLattice.row n.toNat (fun _ => .episodic .omegaStar)
    have hdec : ∀ j : Fin n.toNat, 0 ≤ j.val →
        Λ.entryDecisions ⟨0, Nat.one_pos⟩ j = .omegaStar := by
      intro j _
      rw [ProcessLattice.entryDecisions_apply]
      simp [Λ]
    have hwalk := inspectWalk_row_all_omegaStar Λ.entryDecisions 0 (Nat.zero_le n.toNat) hdec
    have hfail : Λ.failureCount = 0 := by
      rw [ProcessLattice.failureCount_eq_fst, hwalk]
    have hsucc : Λ.successCount = n.toNat := by
      rw [ProcessLattice.successCount_eq_snd, hwalk]
    change (if Λ.failureCount = 0 then (Λ.successCount : ℤ) else -(Λ.failureCount : ℤ)) = n
    simp [hfail, hsucc, Int.toNat_of_nonneg (le_of_lt hpos)]
  · unfold intColiftLattice
    let k := n.natAbs
    let Λ := ProcessLattice.col (k + 1)
      (fun i => if i.val < k then .episodic .omega else .episodic .omegaStar)
    have hneg : n < 0 := lt_of_le_of_ne (not_lt.mp hpos) h0
    have hkpos : 0 < k := Int.natAbs_pos.mpr h0
    have hpre : ∀ i : Fin (k + 1), i.val < k → Λ.entryDecisions i ⟨0, Nat.one_pos⟩ = .omega := by
      intro i hi
      rw [ProcessLattice.entryDecisions_apply]
      change reduction (if i.val < k then Action.episodic .omega else .episodic .omegaStar).inspect
        = .omega
      simp [hi]
    have hat : Λ.entryDecisions ⟨k, Nat.lt_succ_self k⟩ ⟨0, Nat.one_pos⟩ = .omegaStar := by
      rw [ProcessLattice.entryDecisions_apply]
      change reduction (if k < k then Action.episodic .omega else .episodic .omegaStar).inspect
        = .omegaStar
      simp
    have hwalk := inspectWalk_col_first_omegaStar Λ.entryDecisions (Nat.lt_succ_self k) hpre hat
    have hfail : Λ.failureCount = k := by
      rw [ProcessLattice.failureCount_eq_fst, hwalk]
    have hne0 : Λ.failureCount ≠ 0 := by omega
    change (if Λ.failureCount = 0 then (Λ.successCount : ℤ) else -(Λ.failureCount : ℤ)) = n
    split_ifs with hf0
    · exact absurd hf0 hne0
    · rw [hfail]
      dsimp only [k]
      omega

/-- Bundled integer lift/colift pair $(\Delta_{\mathbb{Z}}, \Delta_{\mathbb{Z}}^*)$. -/
def intLiftColift : LiftColift ℤ where
  lift := intLift
  colift := intColift
  colift_lift n := by
    change intColiftLattice (intLiftLattice n) = n
    exact intColiftLattice_intLiftLattice n

/-- Every lifted integer action succeeds upon inspection. -/
theorem reduction_inspect_intLift (n : ℤ) :
    reduction (intLift n).inspect = .omegaStar := by
  unfold intLift
  rw [ProcessLattice.inspect_toAction]
  exact reduction_inspect_intLiftLattice n

/-- Action-level round-trip $\Delta_{\mathbb{Z}}^*(\Delta_{\mathbb{Z}}(n)) = n$. -/
theorem intColift_intLift (n : ℤ) : intColift (intLift n) = n :=
  intLiftColift.colift_lift n

/-- Numeral addition $\mathbf{a} + \mathbf{b}$ for $a, b \in \mathbb{N}$
(`main.tex:345-348`). -/
def addNumeral (a b : ℕ) : ProcessLattice :=
  ProcessLattice.row (a + b) (fun _ => .episodic .omegaStar)

/-- Numeral addition matches integer addition under $\Delta_{\mathbb{Z}}^*$. -/
theorem intColiftLattice_addNumeral (a b : ℕ) :
    intColiftLattice (addNumeral a b) = (a : ℤ) + b := by
  unfold intColiftLattice addNumeral
  let Λ := ProcessLattice.row (a + b) (fun _ => .episodic .omegaStar)
  have hdec : ∀ j : Fin (a + b), 0 ≤ j.val →
      Λ.entryDecisions ⟨0, Nat.one_pos⟩ j = .omegaStar := by
    intro j _
    rw [ProcessLattice.entryDecisions_apply]
    simp [Λ]
  have hwalk := inspectWalk_row_all_omegaStar Λ.entryDecisions 0 (Nat.zero_le (a + b)) hdec
  have hfail : Λ.failureCount = 0 := by
    rw [ProcessLattice.failureCount_eq_fst, hwalk]
  have hsucc : Λ.successCount = a + b := by
    rw [ProcessLattice.successCount_eq_snd, hwalk]
  simp [Λ, hfail, hsucc]

/-- Numeral subtraction $\mathbf{a} - \mathbf{b}$ for $a \ge b$ (`main.tex:349-351`). -/
def subNumeralGe (a b : ℕ) : ProcessLattice :=
  ProcessLattice.row (a - b) (fun _ => .episodic .omegaStar)

/-- Numeral subtraction for $a \ge b$ matches integer subtraction under $\Delta_{\mathbb{Z}}^*$. -/
theorem intColiftLattice_subNumeralGe {a b : ℕ} (h : b ≤ a) :
    intColiftLattice (subNumeralGe a b) = (a : ℤ) - b := by
  have hadd := intColiftLattice_addNumeral (a - b) 0
  have hsame : subNumeralGe a b = addNumeral (a - b) 0 := by
    unfold subNumeralGe addNumeral
    simp
  rw [hsame, hadd]
  omega

/-- Numeral subtraction $\mathbf{a} - \mathbf{b}$ for $a < b$ via episodic inverse:
$(\omega^*\;\cdots\;\omega^*\;\omega)^*$ with $b - a$ copies of $\omega^*$
(`main.tex:352-354`). -/
def subNumeralLt (a b : ℕ) : ProcessLattice :=
  (ProcessLattice.row (b - a + 1)
    (fun j => if j.val < b - a then .episodic .omegaStar else .episodic .omega)).epInverse

/-- For $a < b$, `subNumeralLt a b` equals the lifted negative integer
$\Delta_{\mathbb{Z}}(a - b)$. -/
theorem subNumeralLt_eq_intLiftLattice {a b : ℕ} (h : a < b) :
    subNumeralLt a b = intLiftLattice ((a : ℤ) - b) := by
  have hne : ((a : ℤ) - b) ≠ 0 := by omega
  have hnotpos : ¬(0 < (a : ℤ) - b) := by omega
  have habs : ((a : ℤ) - b).natAbs = b - a := by omega
  unfold subNumeralLt intLiftLattice
  simp only [hne, ↓reduceIte, hnotpos]
  refine ProcessLattice.ext (by simp [habs]) rfl ?_
  intro i j
  change (if i.val < b - a then Action.episodic .omegaStar else .episodic .omega).epInverse =
    if i.val < ((a : ℤ) - b).natAbs then .episodic .omega else .episodic .omegaStar
  rw [habs]
  split_ifs <;> simp

/-- For $a < b$, `subNumeralLt a b` has integer colift $a - b$. -/
theorem intColiftLattice_subNumeralLt {a b : ℕ} (h : a < b) :
    intColiftLattice (subNumeralLt a b) = (a : ℤ) - b := by
  rw [subNumeralLt_eq_intLiftLattice h, intColiftLattice_intLiftLattice]

/-- Literal negation column from `main.tex:355-357`: stacking `a` uninverted entries
$\mathbf{a}_i = \omega^*$ above a final $\omega^*$. -/
def negNumeralLiteral (a : ℕ) : ProcessLattice :=
  ProcessLattice.col (a + 1) (fun _ => .episodic .omegaStar)

/-- Compiling counterexample to the literal negation formula at `main.tex:355-357`:
for every $a \in \mathbb{N}$ (in particular $a = 2$), the uninverted column of `ω*`'s yields
$\Delta_{\mathbb{Z}}^* = 1 \neq -2$. -/
theorem negNumeralLiteral_counterexample (a : ℕ) :
    intColiftLattice (negNumeralLiteral a) = 1 := by
  unfold intColiftLattice negNumeralLiteral
  let Λ := ProcessLattice.col (a + 1) (fun _ => .episodic .omegaStar)
  have h00 : Λ.entryDecisions ⟨0, Nat.succ_pos a⟩ ⟨0, Nat.one_pos⟩ = .omegaStar := by
    rw [ProcessLattice.entryDecisions_apply]
    simp [Λ]
  have hwalk : inspectWalk Λ.entryDecisions 0 0 = (0, 1) := by
    rw [inspectWalk_step_omegaStar _ (Nat.succ_pos a) Nat.one_pos h00,
      inspectWalk_of_ge_cols _ (le_refl 1)]
  have hfail : Λ.failureCount = 0 := by
    rw [ProcessLattice.failureCount_eq_fst, hwalk]
  have hsucc : Λ.successCount = 1 := by
    rw [ProcessLattice.successCount_eq_snd, hwalk]
  simp [Λ, hfail, hsucc]

/-- Repaired negation $-\mathbf{a}$ for $a \in \mathbb{N}$: empty for $a = 0$, and the column of
inverted entries $\mathbf{a}_i^* = \omega$ above $\omega^*$ for $a > 0$. -/
def negNumeral (a : ℕ) : ProcessLattice :=
  if a = 0 then
    ProcessLattice.empty
  else
    ProcessLattice.col (a + 1)
      (fun i => if i.val < a then (Action.episodic .omegaStar).epInverse else .episodic .omegaStar)

/-- The repaired negation equals $\Delta_{\mathbb{Z}}(-a)$ for all $a \in \mathbb{N}$. -/
theorem negNumeral_eq_intLiftLattice (a : ℕ) :
    negNumeral a = intLiftLattice (-(a : ℤ)) := by
  by_cases ha : a = 0
  · subst ha
    simp [negNumeral, intLiftLattice]
  · have hne : -(a : ℤ) ≠ 0 := by omega
    have hnotpos : ¬(0 < -(a : ℤ)) := by omega
    have habs : (-(a : ℤ)).natAbs = a := by simp
    unfold negNumeral intLiftLattice
    simp only [ha, ↓reduceIte, hne, hnotpos]
    refine ProcessLattice.ext (by simp [habs]) rfl ?_
    intro i j
    change (if i.val < a then (Action.episodic .omegaStar).epInverse else .episodic .omegaStar) =
      if i.val < (-(a : ℤ)).natAbs then .episodic .omega else .episodic .omegaStar
    rw [habs]
    split_ifs <;> simp

/-- Repaired numeral negation satisfies $\Delta_{\mathbb{Z}}^*(-\mathbf{a}) = -a$. -/
theorem intColiftLattice_negNumeral (a : ℕ) :
    intColiftLattice (negNumeral a) = -(a : ℤ) := by
  rw [negNumeral_eq_intLiftLattice, intColiftLattice_intLiftLattice]

/-- Rational colift $\Delta_{\mathbb{Q}}^*(\Lambda)$ on process lattices (`main.tex:362-368`):
returns $0$ when $S(\Lambda) = F(\Lambda) = 0$, and
$(S(\Lambda) - 1) / \Delta_{\mathbb{Z}}^*(\alpha)$ for $\alpha = \widehat{\langle \Lambda \rangle}$
otherwise. -/
def ratColiftLattice (Λ : ProcessLattice) : ℚ :=
  if Λ.successCount = 0 ∧ Λ.failureCount = 0 then
    0
  else
    match Λ.inspect with
    | .fail => 0
    | .succeed α => ((Λ.successCount - 1 : ℕ) : ℚ) / (intColift α : ℚ)

/-- Action-level rational colift $\Delta_{\mathbb{Q}}^* : \mathrm{ob}(\Phi) \to \mathbb{Q}$. -/
def ratColift : Action → ℚ
  | .episodic _ => 0
  | .flow m n entries => ratColiftLattice ⟨m, n, entries⟩

/-- Rational lift $\Delta_{\mathbb{Q}}(q)$ (`main.tex:370`): `0` maps to the empty lattice,
and $q \neq 0$ maps to the $1 \times (|q.\mathrm{num}| + 1)$ row of $|q.\mathrm{num}|$ copies of
`ω*` followed by $\Delta_{\mathbb{Z}}(\pm q.\mathrm{den})$. -/
def ratLiftLattice (q : ℚ) : ProcessLattice :=
  if q = 0 then
    ProcessLattice.empty
  else
    let n := q.num.natAbs
    let d : ℤ := if 0 ≤ q then (q.den : ℤ) else -(q.den : ℤ)
    ProcessLattice.row (n + 1)
      (fun j => if j.val < n then .episodic .omegaStar else intLift d)

/-- Action-level rational lift $\Delta_{\mathbb{Q}} : \mathbb{Q} \to \mathrm{ob}(\Phi)$. -/
def ratLift (q : ℚ) : Action :=
  (ratLiftLattice q).toAction

/-- Exact round-trip $\Delta_{\mathbb{Q}}^*(\Delta_{\mathbb{Q}}(q)) = q$ for all $q \in \mathbb{Q}$
(`main.tex:362-370`). -/
theorem ratColiftLattice_ratLiftLattice (q : ℚ) :
    ratColiftLattice (ratLiftLattice q) = q := by
  by_cases hq : q = 0
  · subst hq
    unfold ratColiftLattice ratLiftLattice
    have hwalk : inspectWalk ProcessLattice.empty.entryDecisions 0 0 = (0, 0) :=
      inspectWalk_of_ge_rows _ (le_refl 0)
    have hfail : ProcessLattice.empty.failureCount = 0 := by
      rw [ProcessLattice.failureCount_eq_fst, hwalk]
    have hsucc : ProcessLattice.empty.successCount = 0 := by
      rw [ProcessLattice.successCount_eq_snd, hwalk]
    simp [hfail, hsucc]
  · unfold ratColiftLattice ratLiftLattice
    simp only [hq, ↓reduceIte]
    let n := q.num.natAbs
    let d : ℤ := if 0 ≤ q then (q.den : ℤ) else -(q.den : ℤ)
    let Λ := ProcessLattice.row (n + 1)
      (fun j => if j.val < n then .episodic .omegaStar else intLift d)
    have hdec : ∀ j : Fin (n + 1), 0 ≤ j.val →
        Λ.entryDecisions ⟨0, Nat.one_pos⟩ j = .omegaStar := by
      intro j _
      rw [ProcessLattice.entryDecisions_apply]
      change reduction (if j.val < n then Action.episodic .omegaStar else intLift d).inspect =
        .omegaStar
      split_ifs
      · simp
      · unfold intLift
        rw [ProcessLattice.inspect_toAction]
        exact reduction_inspect_intLiftLattice d
    have hwalk := inspectWalk_row_all_omegaStar Λ.entryDecisions 0 (Nat.zero_le (n + 1)) hdec
    have hfail : Λ.failureCount = 0 := by
      rw [ProcessLattice.failureCount_eq_fst, hwalk]
    have hsucc : Λ.successCount = n + 1 := by
      rw [ProcessLattice.successCount_eq_snd, hwalk]
    have hcond : ¬(Λ.successCount = 0 ∧ Λ.failureCount = 0) := by omega
    have hinsp : Λ.inspect = .succeed (intLift d) := by
      rw [ProcessLattice.inspect_of_nonempty Nat.one_ne_zero (Nat.succ_ne_zero n)]
      have hterm : Λ.successCount = Λ.cols ∧ Λ.failureCount < Λ.rows :=
        ⟨hsucc, by change Λ.failureCount < 1; omega⟩
      split_ifs
      congr 1
      change (if (n + 1 - 1) < n then Action.episodic .omegaStar else intLift d) = intLift d
      simp
    have hcol : intColift (intLift d) = d := intLiftColift.colift_lift d
    change (if Λ.successCount = 0 ∧ Λ.failureCount = 0 then (0 : ℚ) else
      match Λ.inspect with
      | .fail => 0
      | .succeed α => ((Λ.successCount - 1 : ℕ) : ℚ) / (intColift α : ℚ)) = q
    split_ifs
    rw [hinsp, hsucc, Nat.add_sub_cancel]
    dsimp only
    rw [hcol]
    by_cases hnonneg : 0 ≤ q
    · have hnum_nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr hnonneg
      have hd : (d : ℚ) = (q.den : ℚ) := by simp [d, hnonneg]
      have hn : (n : ℚ) = (q.num : ℚ) := by
        have hnat : (n : ℤ) = q.num := Int.natAbs_of_nonneg hnum_nonneg
        exact_mod_cast hnat
      rw [hd, hn, Rat.num_div_den]
    · have hqneg : q < 0 := lt_of_not_ge hnonneg
      have hnum_neg : q.num < 0 := Rat.num_neg.mpr hqneg
      have hd : (d : ℚ) = -(q.den : ℚ) := by simp [d, hnonneg]
      have hn : (n : ℚ) = -(q.num : ℚ) := by
        have hnat : (n : ℤ) = -q.num := by omega
        exact_mod_cast hnat
      rw [hd, hn, neg_div_neg_eq, Rat.num_div_den]

/-- Bundled rational lift/colift pair $(\Delta_{\mathbb{Q}}, \Delta_{\mathbb{Q}}^*)$. -/
def ratLiftColift : LiftColift ℚ where
  lift := ratLift
  colift := ratColift
  colift_lift q := by
    change ratColiftLattice (ratLiftLattice q) = q
    exact ratColiftLattice_ratLiftLattice q

/-- Action-level round-trip $\Delta_{\mathbb{Q}}^*(\Delta_{\mathbb{Q}}(q)) = q$. -/
theorem ratColift_ratLift (q : ℚ) : ratColift (ratLift q) = q :=
  ratLiftColift.colift_lift q

/-- The rational colift $\Delta_{\mathbb{Q}}^* : \mathrm{ob}(\Phi) \to \mathbb{Q}$ is surjective
(`main.tex:370`). -/
theorem ratColift_surjective : Function.Surjective ratColift :=
  ratLiftColift.colift_surjective

/-! ### Subsection 2.3: Formal Logic (`main.tex:372-419`) -/

/-- Helper to construct a $2 \times 2$ process lattice of episodics. -/
private abbrev mk2x2 (e00 e01 e10 e11 : Episodic) : ProcessLattice :=
  ProcessLattice.mk 2 2 (fun i j =>
    match i.val, j.val with
    | 0, 0 => .episodic e00
    | 0, 1 => .episodic e01
    | 1, 0 => .episodic e10
    | _, _ => .episodic e11)

private theorem inspectWalk_2x2 (d : Fin 2 → Fin 2 → Episodic) :
    inspectWalk d 0 0 =
      match d ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ with
      | .omegaStar =>
        match d ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩ with
        | .omegaStar => (0, 2)
        | .omega =>
          match d ⟨1, Nat.one_lt_two⟩ ⟨1, Nat.one_lt_two⟩ with
          | .omegaStar => (1, 2)
          | .omega => (2, 1)
      | .omega =>
        match d ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ with
        | .omega => (2, 0)
        | .omegaStar =>
          match d ⟨1, Nat.one_lt_two⟩ ⟨1, Nat.one_lt_two⟩ with
          | .omegaStar => (1, 2)
          | .omega => (2, 1) := by
  cases h00 : d ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ with
  | omega =>
    rw [inspectWalk_step_omega d Nat.zero_lt_two Nat.zero_lt_two h00]
    cases h10 : d ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ with
    | omega =>
      rw [inspectWalk_step_omega d Nat.one_lt_two Nat.zero_lt_two h10,
        inspectWalk_of_ge_rows d (le_refl 2)]
    | omegaStar =>
      rw [inspectWalk_step_omegaStar d Nat.one_lt_two Nat.zero_lt_two h10]
      cases h11 : d ⟨1, Nat.one_lt_two⟩ ⟨1, Nat.one_lt_two⟩ with
      | omega =>
        rw [inspectWalk_step_omega d Nat.one_lt_two Nat.one_lt_two h11,
          inspectWalk_of_ge_rows d (le_refl 2)]
      | omegaStar =>
        rw [inspectWalk_step_omegaStar d Nat.one_lt_two Nat.one_lt_two h11,
          inspectWalk_of_ge_cols d (le_refl 2)]
  | omegaStar =>
    rw [inspectWalk_step_omegaStar d Nat.zero_lt_two Nat.zero_lt_two h00]
    cases h01 : d ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩ with
    | omegaStar =>
      rw [inspectWalk_step_omegaStar d Nat.zero_lt_two Nat.one_lt_two h01,
        inspectWalk_of_ge_cols d (le_refl 2)]
    | omega =>
      rw [inspectWalk_step_omega d Nat.zero_lt_two Nat.one_lt_two h01]
      cases h11 : d ⟨1, Nat.one_lt_two⟩ ⟨1, Nat.one_lt_two⟩ with
      | omega =>
        rw [inspectWalk_step_omega d Nat.one_lt_two Nat.one_lt_two h11,
          inspectWalk_of_ge_rows d (le_refl 2)]
      | omegaStar =>
        rw [inspectWalk_step_omegaStar d Nat.one_lt_two Nat.one_lt_two h11,
          inspectWalk_of_ge_cols d (le_refl 2)]

private theorem reduction_inspect_mk2x2 (e00 e01 e10 e11 : Episodic) :
    reduction (mk2x2 e00 e01 e10 e11).inspect =
      match e00 with
      | .omegaStar =>
        match e01 with
        | .omegaStar => .omegaStar
        | .omega => e11
      | .omega =>
        match e10 with
        | .omega => .omega
        | .omegaStar => e11 := by
  have h00 : (mk2x2 e00 e01 e10 e11).entryDecisions ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ =
      e00 := by
    rw [ProcessLattice.entryDecisions_apply]
    cases e00 <;> simp
  have h01 : (mk2x2 e00 e01 e10 e11).entryDecisions ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩ =
      e01 := by
    rw [ProcessLattice.entryDecisions_apply]
    cases e01 <;> simp
  have h10 : (mk2x2 e00 e01 e10 e11).entryDecisions ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ =
      e10 := by
    rw [ProcessLattice.entryDecisions_apply]
    cases e10 <;> simp
  have h11 : (mk2x2 e00 e01 e10 e11).entryDecisions ⟨1, Nat.one_lt_two⟩ ⟨1, Nat.one_lt_two⟩ =
      e11 := by
    rw [ProcessLattice.entryDecisions_apply]
    cases e11 <;> simp
  have hwalk := inspectWalk_2x2 (mk2x2 e00 e01 e10 e11).entryDecisions
  rw [h00, h01, h10, h11] at hwalk
  rw [ProcessLattice.inspect_of_nonempty (Nat.succ_ne_zero 1) (Nat.succ_ne_zero 1)]
  rw [ProcessLattice.failureCount_eq_fst, ProcessLattice.successCount_eq_snd, hwalk]
  cases e00 <;> cases e01 <;> cases e10 <;> cases e11 <;> simp

/-- Disjunction process lattice $\begin{pmatrix} a & b \\ b & \omega^* \end{pmatrix}$
(`main.tex:377-380`). -/
def orLattice (a b : Episodic) : ProcessLattice :=
  mk2x2 a b b .omegaStar

/-- Disjunction $a \vee b := \delta\langle \mathrm{orLattice}(a, b) \rangle$
(`main.tex:377-380`). -/
def epOr (a b : Episodic) : Episodic :=
  reduction (orLattice a b).inspect

/-- Conjunction process lattice $\begin{pmatrix} a & b \end{pmatrix}$ (`main.tex:381-383`). -/
def andLattice (a b : Episodic) : ProcessLattice :=
  ProcessLattice.row 2 (fun j => if j.val = 0 then .episodic a else .episodic b)

/-- Conjunction $a \wedge b := \delta\langle \mathrm{andLattice}(a, b) \rangle$
(`main.tex:381-383`). -/
def epAnd (a b : Episodic) : Episodic :=
  reduction (andLattice a b).inspect

/-- Negation $\neg a := a^*$ (`main.tex:384`). -/
def epNot (a : Episodic) : Episodic :=
  a.inv

/-- Implication process lattice $\begin{pmatrix} a^* & b \\ b & \omega^* \end{pmatrix}$
(`main.tex:385-388`). -/
def impLattice (a b : Episodic) : ProcessLattice :=
  mk2x2 a.inv b b .omegaStar

/-- Implication $a \to b := \delta\langle \mathrm{impLattice}(a, b) \rangle$
(`main.tex:385-388`). -/
def epImp (a b : Episodic) : Episodic :=
  reduction (impLattice a b).inspect

/-- Alternate implication process lattice $\begin{pmatrix} a & b \\ \omega^* & a^* \end{pmatrix}$
(`main.tex:389-392`). -/
def impAltLattice (a b : Episodic) : ProcessLattice :=
  mk2x2 a b .omegaStar a.inv

/-- Alternate implication $a \to b := \delta\langle \mathrm{impAltLattice}(a, b) \rangle$
(`main.tex:389-392`). -/
def epImpAlt (a b : Episodic) : Episodic :=
  reduction (impAltLattice a b).inspect

/-- Biconditional process lattice $\begin{pmatrix} a & b \\ b^* & a^* \end{pmatrix}$
(`main.tex:393-396`). -/
def iffLattice (a b : Episodic) : ProcessLattice :=
  mk2x2 a b b.inv a.inv

/-- Biconditional $a \leftrightarrow b := \delta\langle \mathrm{iffLattice}(a, b) \rangle$
(`main.tex:393-396`). -/
def epIff (a b : Episodic) : Episodic :=
  reduction (iffLattice a b).inspect

/-- Disjunction truth table (`main.tex:377-380`). -/
theorem epOr_toBool (a b : Episodic) :
    (epOr a b).toBool = (a.toBool || b.toBool) := by
  unfold epOr orLattice
  rw [reduction_inspect_mk2x2]
  cases a <;> cases b <;> simp

/-- Conjunction truth table (`main.tex:381-383`). -/
theorem epAnd_toBool (a b : Episodic) :
    (epAnd a b).toBool = (a.toBool && b.toBool) := by
  unfold epAnd andLattice
  have hiff := reduction_inspect_row_eq_omegaStar_iff 2
    (fun j => if j.val = 0 then .episodic a else .episodic b)
  cases a <;> cases b
  · have hne : reduction (ProcessLattice.row 2
        (fun j => if j.val = 0 then .episodic .omega else .episodic .omega)).inspect ≠
        .omegaStar := by
      intro h
      have h0 := hiff.mp h ⟨0, Nat.zero_lt_two⟩
      simp at h0
    cases h : reduction (ProcessLattice.row 2
        (fun j => if j.val = 0 then .episodic .omega else .episodic .omega)).inspect
    · simp
    · exact absurd h hne
  · have hne : reduction (ProcessLattice.row 2
        (fun j => if j.val = 0 then .episodic .omega else .episodic .omegaStar)).inspect ≠
        .omegaStar := by
      intro h
      have h0 := hiff.mp h ⟨0, Nat.zero_lt_two⟩
      simp at h0
    cases h : reduction (ProcessLattice.row 2
        (fun j => if j.val = 0 then .episodic .omega else .episodic .omegaStar)).inspect
    · simp
    · exact absurd h hne
  · have hne : reduction (ProcessLattice.row 2
        (fun j => if j.val = 0 then .episodic .omegaStar else .episodic .omega)).inspect ≠
        .omegaStar := by
      intro h
      have h1 := hiff.mp h ⟨1, Nat.one_lt_two⟩
      simp at h1
    cases h : reduction (ProcessLattice.row 2
        (fun j => if j.val = 0 then .episodic .omegaStar else .episodic .omega)).inspect
    · simp
    · exact absurd h hne
  · have hok : reduction (ProcessLattice.row 2
        (fun j => if j.val = 0 then .episodic .omegaStar else .episodic .omegaStar)).inspect =
        .omegaStar := by
      apply hiff.mpr
      intro j
      split_ifs <;> simp
    rw [hok]
    simp

/-- Negation truth table (`main.tex:384`). -/
theorem epNot_toBool (a : Episodic) : (epNot a).toBool = !a.toBool := by
  unfold epNot
  cases a <;> simp

/-- Implication truth table (`main.tex:385-388`). -/
theorem epImp_toBool (a b : Episodic) :
    (epImp a b).toBool = (!a.toBool || b.toBool) := by
  unfold epImp impLattice
  rw [reduction_inspect_mk2x2]
  cases a <;> cases b <;> simp

/-- Equivalence of the two implication process lattices (`main.tex:385-392`). -/
theorem epImpAlt_eq_epImp (a b : Episodic) : epImpAlt a b = epImp a b := by
  unfold epImpAlt impAltLattice epImp impLattice
  rw [reduction_inspect_mk2x2, reduction_inspect_mk2x2]
  cases a <;> cases b <;> simp

/-- Biconditional truth table (`main.tex:393-396`). -/
theorem epIff_toBool (a b : Episodic) :
    (epIff a b).toBool = (a.toBool == b.toBool) := by
  unfold epIff iffLattice
  rw [reduction_inspect_mk2x2]
  cases a <;> cases b <;> simp

/-- Biconditional equals `ω*` if and only if its episodic arguments are equal. -/
theorem epIff_eq_omegaStar_iff (a b : Episodic) :
    epIff a b = .omegaStar ↔ a = b := by
  unfold epIff iffLattice
  rw [reduction_inspect_mk2x2]
  cases a <;> cases b <;> simp

/-- Witness for the linear-index typo $i m + j$ vs. $i n + j$ at `main.tex:412`:
for a $2 \times 3$ process lattice ($m = 2, n = 3$), the distinct positions $(0, 2)$ and $(1, 0)$
collide under $i m + j = 2$, whereas row-major indexing $i n + j$ is injective. -/
theorem eqpl_index_collision_counterexample :
    ∃ (m n : ℕ) (i₁ i₂ : Fin m) (j₁ j₂ : Fin n),
      (i₁, j₁) ≠ (i₂, j₂) ∧ i₁.val * m + j₁.val = i₂.val * m + j₂.val :=
  ⟨2, 3, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, by decide, by decide⟩

/-- Recursive equality test `eqAction` on actions via the flattened $1 \times mn$ process lattice
of Definition 2.13 (`eq:EqualPL`, `main.tex:401-418`), using row-major indexing `i * n + j`. -/
def eqAction : Action → Action → Episodic
  | .episodic a, .episodic b => epIff a b
  | .episodic _, .flow _ _ _ => .omega
  | .flow _ _ _, .episodic _ => .omega
  | .flow m₁ n₁ E₁, .flow m₂ n₂ E₂ =>
    if hm : m₁ = m₂ then
      if hn : n₁ = n₂ then
        let M : ProcessLattice := ProcessLattice.row (m₁ * n₁) (fun k =>
          if hn0 : n₁ = 0 then
            .episodic .omegaStar
          else
            let hnpos : 0 < n₁ := Nat.pos_of_ne_zero hn0
            let i : Fin m₁ := ⟨k.val / n₁, (Nat.div_lt_iff_lt_mul hnpos).mpr k.isLt⟩
            let j : Fin n₁ := ⟨k.val % n₁, Nat.mod_lt k.val hnpos⟩
            .episodic (eqAction (E₁ i j) (E₂ (i.cast hm) (j.cast hn))))
        reduction M.inspect
      else .omega
    else .omega
termination_by structural a => a

/-- Recursive process-lattice equality test $\mathrm{eqpl}(\Lambda, \Lambda')$
(Definition 2.13, `eq:EqualPL`, `main.tex:401-418`). -/
def eqpl (Λ₁ Λ₂ : ProcessLattice) : Episodic :=
  eqAction Λ₁.toAction Λ₂.toAction

/-- Soundness and completeness of `eqAction`: `eqAction a b = ω* ↔ a = b`. -/
theorem eqAction_eq_omegaStar_iff (a b : Action) :
    eqAction a b = .omegaStar ↔ a = b := by
  induction a generalizing b with
  | episodic e₁ =>
    cases b with
    | episodic e₂ =>
      change epIff e₁ e₂ = .omegaStar ↔ Action.episodic e₁ = Action.episodic e₂
      rw [epIff_eq_omegaStar_iff]
      exact ⟨fun h => congrArg Action.episodic h, fun h => Action.episodic.inj h⟩
    | flow m₂ n₂ E₂ =>
      change Episodic.omega = .omegaStar ↔ Action.episodic e₁ = Action.flow m₂ n₂ E₂
      simp
  | flow m₁ n₁ E₁ ih =>
    cases b with
    | episodic e₂ =>
      change Episodic.omega = .omegaStar ↔ Action.flow m₁ n₁ E₁ = Action.episodic e₂
      simp
    | flow m₂ n₂ E₂ =>
      rw [eqAction.eq_def]
      dsimp only
      by_cases hm : m₁ = m₂
      · subst hm
        by_cases hn : n₁ = n₂
        · subst hn
          simp only [↓reduceDIte, Fin.cast_refl]
          rw [reduction_inspect_row_eq_omegaStar_iff]
          constructor
          · intro hall
            congr 1
            funext i j
            have hnpos : 0 < n₁ := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
            have hn0 : n₁ ≠ 0 := Nat.ne_of_gt hnpos
            have hklt : i.val * n₁ + j.val < m₁ * n₁ := by
              calc
                i.val * n₁ + j.val < i.val * n₁ + n₁ := Nat.add_lt_add_left j.isLt _
                _ = (i.val + 1) * n₁ := by rw [Nat.succ_mul]
                _ ≤ m₁ * n₁ := Nat.mul_le_mul_right n₁ (Nat.succ_le_of_lt i.isLt)
            have hk := hall ⟨i.val * n₁ + j.val, hklt⟩
            simp only [hn0, ↓reduceDIte] at hk
            have hdiv : (i.val * n₁ + j.val) / n₁ = i.val := by
              rw [Nat.mul_comm, Nat.mul_add_div hnpos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
            have hmod : (i.val * n₁ + j.val) % n₁ = j.val := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
            have hi_eq : (⟨(i.val * n₁ + j.val) / n₁,
                (Nat.div_lt_iff_lt_mul hnpos).mpr hklt⟩ : Fin m₁) = i := Fin.ext hdiv
            have hj_eq : (⟨(i.val * n₁ + j.val) % n₁,
                Nat.mod_lt (i.val * n₁ + j.val) hnpos⟩ : Fin n₁) = j := Fin.ext hmod
            rw [hi_eq, hj_eq] at hk
            simp only [id_eq] at hk
            have heq : eqAction (E₁ i j) (E₂ i j) = .omegaStar := by
              cases hres : eqAction (E₁ i j) (E₂ i j)
              · rw [hres] at hk; simp at hk
              · rfl
            exact (ih i j (E₂ i j)).mp heq
          · intro hEq k
            injection hEq with _ _ hE
            subst hE
            split_ifs with hn0
            · simp
            · simp only [id_eq]
              rw [(ih _ _ _).mpr rfl]
              simp
        · simp only [↓reduceDIte, hn, reduceCtorEq, false_iff]
          intro hEq
          injection hEq with _ hcols _
          exact hn hcols
      · simp only [hm, ↓reduceDIte, reduceCtorEq, false_iff]
        intro hEq
        injection hEq with hrows _ _
        exact hm hrows

/-- Soundness and completeness of `eqpl`: $\mathrm{eqpl}(\Lambda, \Lambda') = \omega^* \iff
\Lambda = \Lambda'$ (`main.tex:418`). -/
theorem eqpl_eq_omegaStar_iff (Λ₁ Λ₂ : ProcessLattice) :
    eqpl Λ₁ Λ₂ = .omegaStar ↔ Λ₁ = Λ₂ := by
  unfold eqpl
  rw [eqAction_eq_omegaStar_iff]
  exact ⟨fun h => ProcessLattice.toAction_injective h, fun h => congrArg ProcessLattice.toAction h⟩

/-- Characterization of inequality via `eqpl`: $\mathrm{eqpl}(\Lambda, \Lambda') = \omega \iff
\Lambda \neq \Lambda'$ (`main.tex:418`). -/
theorem eqpl_eq_omega_iff (Λ₁ Λ₂ : ProcessLattice) :
    eqpl Λ₁ Λ₂ = .omega ↔ Λ₁ ≠ Λ₂ := by
  rw [ne_eq, ← eqpl_eq_omegaStar_iff]
  cases eqpl Λ₁ Λ₂ <;> simp

/-- Computable decidable equality on `Action`, induced by `eqAction`. -/
instance instDecidableEqAction : DecidableEq Action := fun a b =>
  if h : eqAction a b = .omegaStar then
    isTrue ((eqAction_eq_omegaStar_iff a b).mp h)
  else
    isFalse (fun hab => h ((eqAction_eq_omegaStar_iff a b).mpr hab))

/-- Computable decidable equality on `ProcessLattice`, induced by `eqpl`. -/
instance instDecidableEqProcessLattice : DecidableEq ProcessLattice := fun Λ₁ Λ₂ =>
  if h : eqpl Λ₁ Λ₂ = .omegaStar then
    isTrue ((eqpl_eq_omegaStar_iff Λ₁ Λ₂).mp h)
  else
    isFalse (fun hEq => h ((eqpl_eq_omegaStar_iff Λ₁ Λ₂).mpr hEq))

end Papers.arxiv_2412_07939

end
