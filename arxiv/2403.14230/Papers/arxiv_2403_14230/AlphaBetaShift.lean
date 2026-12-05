module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mai Oguchi, Mao Shinoda, "Hausdorff
   dimension of the parameters for $(\alpha,\beta)$-transformations with the specification
   property", arXiv:2403.14230 (v1), https://arxiv.org/abs/2403.14230. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.Entropy
public import PaperLib.Dynamics.SymbolicDynamics.Sofic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Order.PiLex

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# $(\alpha,\beta)$-Transformations, Symbolic Specification, and Lexicographic Subshifts

This module formalizes the symbolic-dynamical preliminaries and coding theory of
$(\alpha,\beta)$-transformations under standard Lean axioms, establishing the subshift
specification property, the partition coding map $i_{\alpha,\beta}$, the endpoint expansions
$\underline{u}^{\alpha,\beta}$ and $\underline{v}^{\alpha,\beta} = \lim_{x \uparrow 1}
i_{\alpha,\beta}(x)$, the lexicographic interval characterization of $\Sigma_{\alpha,\beta}$, and
the affine interval structure of cylinder preimages.

## Main declarations

* `Papers.arxiv_2403_14230.subshiftWordCylinder`, `Papers.arxiv_2403_14230.subshiftLanguage`,
  `Papers.arxiv_2403_14230.periodicWordSeq`, `Papers.arxiv_2403_14230.glueWords`,
  `Papers.arxiv_2403_14230.HasSubshiftSpecificationWith`, and
  `Papers.arxiv_2403_14230.HasSubshiftSpecification`: cylinder sets, nonempty-word languages,
  periodic extensions, multi-word gluing, Bowen specification, single-step prepending criterion,
  and full-shift / constant-subshift separation benchmarks.
* `Papers.arxiv_2403_14230.alphaBetaTransform`, `Papers.arxiv_2403_14230.alphaBetaAlphabetSize`,
  `Papers.arxiv_2403_14230.alphaBetaInterval`, and `Papers.arxiv_2403_14230.alphaBetaCoding`:
  $T_{\alpha,\beta}(x) = \beta x + \alpha - \lfloor \beta x + \alpha \rfloor$, the fundamental
  interval partition of $[0, 1)$, and the coding map $i_{\alpha,\beta}$ with series recovery,
  strict lexicographic monotonicity, and right-continuity.
* `Papers.arxiv_2403_14230.alphaBetaShift`, `Papers.arxiv_2403_14230.lowerExpansion`,
  `Papers.arxiv_2403_14230.upperAlphaBetaTransform`, `Papers.arxiv_2403_14230.upperExpansion`,
  `Papers.arxiv_2403_14230.carrier_alphaBetaShift_eq_lex_interval`, and
  `Papers.arxiv_2403_14230.codingCylinder_eq_Ico_and_image`: $\Sigma_{\alpha,\beta}$, endpoint
  expansions, left-limit formula $\underline{v}^{\alpha,\beta} = \lim_{x \uparrow 1}
  i_{\alpha,\beta}(x)$, orbit recognition criteria, lexicographic interval characterization, and
  affine interval structure of cylinders.

## Source correspondence

* `240321alpha_beta_Hausdorff.tex` (`arXiv:2403.14230v1`):
  - Section 1, Eq. (1) `\label{alpha_beta}`: `alphaBetaTransform`,
    `alphaBetaTransform_eq_sub_floor`.
  - Section 2.1 (`\label{Preliminaries}`, lines 188–237), including Definition 2.1:
    `subshiftWordCylinder`, `subshiftLanguage`, `natCard_subshiftLanguage_length_eq_wordComplexity`,
    `tendsto_log_natCard_subshiftLanguage_div_coverEntropy`, `periodicWordSeq`, `glueWords`,
    `HasSubshiftSpecificationWith`, `HasSubshiftSpecification`.
  - Section 2.2 (lines 240–304), including Eq. (2) `\label{interval}`:
    `alphaBetaAlphabetSize`, `alphaBetaInterval`, `alphaBetaCoding`, `hasSum_alphaBetaCoding`,
    `alphaBetaShift`, `carrier_alphaBetaShift_eq_closure_Ioo`, `lowerExpansion`, `upperExpansion`,
    `tendsto_alphaBetaCoding_nhdsWithin_one`, `carrier_alphaBetaShift_eq_lex_interval`,
    `lowerExpansion_shift_mem_lex_interval`, `upperExpansion_shift_mem_lex_interval`.

## Formalization Notes

Minor typographical slips in Section 1–2.2 (`x \in (0, 1]` for `[0, 1)` on lines 144 and 266,
omitted subscript $n$ in $\#\mathcal{L}_n(X)$ on line 201, omitted `, 1` in $I_{k-1}$ on line 244,
and $\beta^n$ for $\beta^{n+1}$ in line 261) are normalized to the intended mathematical formulas.
-/

@[expose] public section

open Filter Function Set SymbolicDynamics.FullShift Topology
open scoped BigOperators

namespace Papers.arxiv_2403_14230

/-! ### Part A: Symbolic dynamics and the specification property -/

section SubshiftLanguage
variable {A : Type*} [TopologicalSpace A]

/-- The cylinder set $[w] = \{x \in X : x_0 \cdots x_{|w|-1} = w\}$ inside a subshift `X`. -/
def subshiftWordCylinder (X : Subshift A ℕ) (w : List A) : Set X :=
  {x : X | (x : ℕ → A) ∈ PiNat.wordCylinder w}
theorem subshiftWordCylinder_def (X : Subshift A ℕ) (w : List A) :
    subshiftWordCylinder X w = {x : X | (x : ℕ → A) ∈ PiNat.wordCylinder w} := rfl
@[simp, grind =] theorem mem_subshiftWordCylinder_iff {X : Subshift A ℕ} {w : List A} {x : X} :
    x ∈ subshiftWordCylinder X w ↔ (x : ℕ → A) ∈ PiNat.wordCylinder w := Iff.rfl
@[simp] theorem subshiftWordCylinder_nil (X : Subshift A ℕ) :
    subshiftWordCylinder X [] = Set.univ := by ext x; simp

/-- `subshiftWordCylinder X w` is nonempty iff some configuration in `X` starts with `w`. -/
theorem nonempty_subshiftWordCylinder_iff {X : Subshift A ℕ} {w : List A} :
    (subshiftWordCylinder X w).Nonempty ↔ ∃ x ∈ (X : Set (ℕ → A)), x ∈ PiNat.wordCylinder w :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, x.2, hx⟩, fun ⟨x, hxX, hxw⟩ ↦ ⟨⟨x, hxX⟩, hxw⟩⟩

/-- The language $\mathcal{L}(X) = \{w \in \bigcup_{n \ge 1} A^n : [w] \ne \emptyset\}$ of nonempty
admissible words of a one-sided subshift `X`. -/
def subshiftLanguage (X : Subshift A ℕ) : Set (List A) :=
  {w : List A | w ≠ [] ∧ (subshiftWordCylinder X w).Nonempty}
theorem subshiftLanguage_def (X : Subshift A ℕ) :
    subshiftLanguage X = {w : List A | w ≠ [] ∧ (subshiftWordCylinder X w).Nonempty} := rfl
@[simp, grind =] theorem mem_subshiftLanguage_iff {X : Subshift A ℕ} {w : List A} :
    w ∈ subshiftLanguage X ↔ w ≠ [] ∧ (subshiftWordCylinder X w).Nonempty := Iff.rfl
/-- The empty word does not belong to `subshiftLanguage X`. -/
theorem nil_notMem_subshiftLanguage (X : Subshift A ℕ) : [] ∉ subshiftLanguage X :=
  fun h ↦ h.1 rfl

/-- Membership in `subshiftLanguage X` holds iff `w` is nonempty and in `prefixLanguage X`. -/
theorem mem_subshiftLanguage_iff_prefixLanguage {X : Subshift A ℕ} {w : List A} :
    w ∈ subshiftLanguage X ↔ w ≠ [] ∧ w ∈ prefixLanguage (X : Set (ℕ → A)) := by
  rw [mem_subshiftLanguage_iff, nonempty_subshiftWordCylinder_iff, mem_prefixLanguage_iff]
  exact and_congr_right' (exists_congr fun _ ↦ and_congr_right' mem_wordCylinder_iff_prefixWord)

/-- Every word in `subshiftLanguage X` has positive length. -/
theorem length_pos_of_mem_subshiftLanguage {X : Subshift A ℕ} {w : List A}
    (hw : w ∈ subshiftLanguage X) : 0 < w.length := List.length_pos_iff.mpr hw.1

/-- For `1 ≤ n`, the count of length-`n` words in `subshiftLanguage X` equals `X.wordComplexity
n`. -/
theorem natCard_subshiftLanguage_length_eq_wordComplexity (X : Subshift A ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {w : List A // w ∈ subshiftLanguage X ∧ w.length = n} = X.wordComplexity n := by
  rw [Subshift.wordComplexity_eq, wordComplexity_def]
  refine Nat.card_congr
    { toFun := fun w ↦ ⟨fun i : Fin n ↦ w.1[i.1]'(by omega), ?_⟩
      invFun := fun b ↦ ⟨List.ofFn b.1, ?_⟩
      left_inv := fun w ↦ Subtype.ext (List.ext_getElem (by simp [w.2.2]) fun i _ _ ↦ by simp)
      right_inv := fun b ↦ Subtype.ext (funext fun i ↦ by simp) }
  · obtain ⟨x, hx⟩ := w.2.1.2
    exact ⟨x.1, x.2, funext fun i ↦ PiNat.mem_wordCylinder_iff.mp hx i.1 (by omega)⟩
  · rcases b.2 with ⟨x, hxX, hbx⟩
    refine ⟨⟨?_, ⟨x, hxX⟩, PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ ?_⟩, List.length_ofFn⟩
    · intro h; have := congrArg List.length h; simp at this; omega
    · simp only [List.length_ofFn] at hi; simpa using congrFun hbx ⟨i, hi⟩
end SubshiftLanguage

section SubshiftEntropyBridge
/-- Normalized logarithmic growth of length-`n` words in `subshiftLanguage X` converges to the
Bowen--Dinaburg topological cover entropy of `X`. -/
theorem tendsto_log_natCard_subshiftLanguage_div_coverEntropy {A : Type*}
    [UniformSpace A] [DiscreteUniformity A] [Finite A] {X : Subshift A ℕ}
    (hX : (X : Set (ℕ → A)).Nonempty) :
    Tendsto (fun n : ℕ ↦
      ((Real.log (Nat.card {w : List A // w ∈ subshiftLanguage X ∧ w.length = n}) / n : ℝ) :
        EReal))
      atTop (𝓝 (Dynamics.coverEntropy (shift (1 : ℕ)) (X : Set (ℕ → A)))) := by
  refine (tendsto_log_wordComplexity_div_coverEntropy hX (X.mapsTo 1)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [← Subshift.wordComplexity_eq, natCard_subshiftLanguage_length_eq_wordComplexity X hn]
end SubshiftEntropyBridge

section PeriodicAndGlue
/-- The periodic sequence $w^\infty \in A^{\mathbb{N}}$ repeating a nonempty word `w`. -/
def periodicWordSeq {A : Type*} (w : List A) (hw : w ≠ []) : ℕ → A :=
  fun n ↦ w[n % w.length]'(Nat.mod_lt n (List.length_pos_iff.mpr hw))
theorem periodicWordSeq_def {A : Type*} (w : List A) (hw : w ≠ []) :
    periodicWordSeq w hw =
      fun n ↦ w[n % w.length]'(Nat.mod_lt n (List.length_pos_iff.mpr hw)) := rfl
@[simp, grind =] theorem periodicWordSeq_apply {A : Type*} (w : List A) (hw : w ≠ []) (n : ℕ) :
    periodicWordSeq w hw n = w[n % w.length]'(Nat.mod_lt n (List.length_pos_iff.mpr hw)) := rfl

/-- Below `w.length`, `periodicWordSeq w hw` agrees with `w`. -/
theorem periodicWordSeq_apply_of_lt {A : Type*} (w : List A) (hw : w ≠ []) {n : ℕ}
    (hn : n < w.length) : periodicWordSeq w hw n = w[n] := by simp [Nat.mod_eq_of_lt hn]

/-- The periodic sequence `periodicWordSeq w hw` lies in `PiNat.wordCylinder w`. -/
theorem periodicWordSeq_mem_wordCylinder {A : Type*} (w : List A) (hw : w ≠ []) :
    periodicWordSeq w hw ∈ PiNat.wordCylinder w :=
  PiNat.mem_wordCylinder_iff.mpr fun _ hn ↦ periodicWordSeq_apply_of_lt w hw hn
@[simp] theorem shift_length_periodicWordSeq {A : Type*} (w : List A) (hw : w ≠ []) :
    shift w.length (periodicWordSeq w hw) = periodicWordSeq w hw := by
  ext n; simp [Nat.add_mod_left]

/-- `periodicWordSeq w hw` is periodic of period `w.length` under `shift 1`. -/
theorem isPeriodicPt_periodicWordSeq {A : Type*} (w : List A) (hw : w ≠ []) :
    Function.IsPeriodicPt (shift (1 : ℕ)) w.length (periodicWordSeq w hw) := by
  change (shift (1 : ℕ))^[w.length] (periodicWordSeq w hw) = _
  rw [iterate_shift_one, shift_length_periodicWordSeq]

/-- If a nonempty subshift `X` is closed under prepending a nonempty word `w`, then
`periodicWordSeq w hw ∈ X`. -/
theorem periodicWordSeq_mem_of_mapsTo_prependWord {A : Type*} [TopologicalSpace A]
    {X : Subshift A ℕ} (hX : (X : Set (ℕ → A)).Nonempty) {w : List A} (hw : w ≠ [])
    (hprep : ∀ y ∈ X, PiNat.prependWord w y ∈ X) : periodicWordSeq w hw ∈ X := by
  rcases hX with ⟨y₀, hy₀⟩
  have hmem : ∀ k : ℕ, (PiNat.prependWord w)^[k] y₀ ∈ X := fun k ↦ by
    induction k with
    | zero => exact hy₀
    | succ k ih => rw [Function.iterate_succ_apply']; exact hprep _ ih
  have hwpos : 0 < w.length := List.length_pos_iff.mpr hw
  have hagree : ∀ (k n : ℕ), n < k * w.length →
      (PiNat.prependWord w)^[k] y₀ n = periodicWordSeq w hw n := fun k ↦ by
    induction k with
    | zero => intro _ hn; simp at hn
    | succ k ih =>
      intro n hn; rw [Function.iterate_succ_apply']
      rcases lt_or_ge n w.length with hlt | hge
      · rw [PiNat.prependWord_apply_of_lt hlt, periodicWordSeq_apply_of_lt w hw hlt]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge
        have hm : m < k * w.length := by
          have : w.length + m < k * w.length + w.length := by simpa [Nat.succ_mul] using hn
          omega
        have hper : periodicWordSeq w hw (w.length + m) = periodicWordSeq w hw m := by
          simp [Nat.add_mod_left]
        rw [PiNat.prependWord_apply_length_add, ih m hm, hper]
  have hlim : Tendsto (fun k ↦ (PiNat.prependWord w)^[k] y₀) atTop
      (𝓝 (periodicWordSeq w hw)) := by
    refine tendsto_pi_nhds.mpr fun n ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (n + 1)] with k hk
    exact (hagree k n (lt_of_lt_of_le (Nat.lt_succ_self n)
      (hk.trans (by simpa using Nat.mul_le_mul_left k hwpos)))).symm
  exact X.isClosed.mem_of_tendsto hlim (Eventually.of_forall hmem)

/-- Interleaved concatenation $w^0 v^0 w^1 v^1 \cdots v^{m-2} w^{m-1}$ of `m` words `w` with
`m - 1` transition words `v` (returning `[]` when `m = 0`). -/
def glueWords {A : Type*} : ∀ {m : ℕ}, (Fin m → List A) → (Fin (m - 1) → List A) → List A
  | 0, _, _ => []
  | 1, w, _ => w 0
  | n + 2, w, v =>
    w 0 ++ v ⟨0, Nat.succ_pos n⟩ ++
      glueWords (fun i : Fin (n + 1) ↦ w i.succ) (fun j : Fin n ↦ v j.succ)
@[simp, grind =] theorem glueWords_zero {A : Type*} (w : Fin 0 → List A) (v : Fin 0 → List A) :
    glueWords w v = [] := rfl
@[simp, grind =] theorem glueWords_one {A : Type*} (w : Fin 1 → List A) (v : Fin 0 → List A) :
    glueWords w v = w 0 := rfl
@[simp, grind =] theorem glueWords_succ_succ {A : Type*} {n : ℕ} (w : Fin (n + 2) → List A)
    (v : Fin (n + 1) → List A) :
    glueWords w v = w 0 ++ v 0 ++ glueWords (fun i ↦ w i.succ) (fun j ↦ v j.succ) := by
  change w 0 ++ v ⟨0, Nat.succ_pos n⟩ ++ _ = _; rfl

/-- Exact length formula for `glueWords`. -/
@[simp] theorem length_glueWords {A : Type*} {m : ℕ} (w : Fin m → List A)
    (v : Fin (m - 1) → List A) :
    (glueWords w v).length = (∑ i : Fin m, (w i).length) + ∑ j : Fin (m - 1), (v j).length := by
  match m with
  | 0 => simp
  | 1 => simp
  | n + 2 =>
    let v' : Fin (n + 1) → List A := v
    change (glueWords w v').length =
      (∑ i : Fin (n + 2), (w i).length) + ∑ j : Fin (n + 1), (v' j).length
    rw [glueWords_succ_succ, List.length_append, List.length_append,
      length_glueWords (fun i ↦ w i.succ) (fun j ↦ v' j.succ),
      Fin.sum_univ_succ (f := fun i : Fin (n + 2) ↦ (w i).length),
      Fin.sum_univ_succ (f := fun j : Fin (n + 1) ↦ (v' j).length)]
    have hsum : (∑ j : Fin ((n + 1) - 1), (v' j.succ).length) =
        ∑ j : Fin n, (v' j.succ).length := rfl
    rw [hsum]; omega
end PeriodicAndGlue

section Specification
variable {A : Type*} [TopologicalSpace A]

/-- A one-sided subshift `X` has the **specification property with gap size `t`** (`t ≥ 1`) if any
finite sequence of words in `subshiftLanguage X` can be glued via transition words of length `t`
into a word in `subshiftLanguage X` whose cylinder contains a periodic point of period `|x| + t`. -/
def HasSubshiftSpecificationWith (X : Subshift A ℕ) (t : ℕ) : Prop :=
  1 ≤ t ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (w : Fin m → List A), (∀ i : Fin m, w i ∈ subshiftLanguage X) →
    ∃ v : Fin (m - 1) → List A, (∀ j : Fin (m - 1), v j ∈ subshiftLanguage X ∧ (v j).length = t) ∧
      glueWords w v ∈ subshiftLanguage X ∧
      ∃ z ∈ subshiftWordCylinder X (glueWords w v),
        Function.IsPeriodicPt (X.restrictShift 1) ((glueWords w v).length + t) z
theorem hasSubshiftSpecificationWith_def (X : Subshift A ℕ) (t : ℕ) :
    HasSubshiftSpecificationWith X t =
      (1 ≤ t ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (w : Fin m → List A), (∀ i : Fin m, w i ∈ subshiftLanguage X) →
        ∃ v : Fin (m - 1) → List A,
          (∀ j : Fin (m - 1), v j ∈ subshiftLanguage X ∧ (v j).length = t) ∧
          glueWords w v ∈ subshiftLanguage X ∧
          ∃ z ∈ subshiftWordCylinder X (glueWords w v),
            Function.IsPeriodicPt (X.restrictShift 1) ((glueWords w v).length + t) z) := rfl
@[simp, grind =] theorem hasSubshiftSpecificationWith_iff {X : Subshift A ℕ} {t : ℕ} :
    HasSubshiftSpecificationWith X t ↔
      1 ≤ t ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (w : Fin m → List A), (∀ i : Fin m, w i ∈ subshiftLanguage X) →
        ∃ v : Fin (m - 1) → List A,
          (∀ j : Fin (m - 1), v j ∈ subshiftLanguage X ∧ (v j).length = t) ∧
          glueWords w v ∈ subshiftLanguage X ∧
          ∃ z ∈ subshiftWordCylinder X (glueWords w v),
            Function.IsPeriodicPt (X.restrictShift 1) ((glueWords w v).length + t) z := Iff.rfl

/-- A one-sided subshift `X` has the **specification property** if `HasSubshiftSpecificationWith X
t` holds for some gap size `t : ℕ`. -/
def HasSubshiftSpecification (X : Subshift A ℕ) : Prop := ∃ t : ℕ, HasSubshiftSpecificationWith X t
theorem hasSubshiftSpecification_def (X : Subshift A ℕ) :
    HasSubshiftSpecification X = ∃ t : ℕ, HasSubshiftSpecificationWith X t := rfl
@[simp, grind =] theorem hasSubshiftSpecification_iff {X : Subshift A ℕ} :
    HasSubshiftSpecification X ↔ ∃ t : ℕ, HasSubshiftSpecificationWith X t := Iff.rfl

private lemma glue_chain_of_forall_prependWord {X : Subshift A ℕ} {t : ℕ} (ht : 1 ≤ t)
    (hglue : ∀ u ∈ subshiftLanguage X, ∃ v : List A,
      v.length = t ∧ ∀ y ∈ X, PiNat.prependWord (u ++ v) y ∈ X) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ (w : Fin m → List A), (∀ i : Fin m, w i ∈ subshiftLanguage X) →
      ∃ v : Fin (m - 1) → List A,
        (∀ j : Fin (m - 1), v j ∈ subshiftLanguage X ∧ (v j).length = t) ∧
        glueWords w v ∈ subshiftLanguage X
  | 0, hm, _, _ => absurd hm (by omega)
  | 1, _, w, hw => ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, by simpa using hw 0⟩
  | n + 2, _, w, hw => by
    obtain ⟨v', hv', hgw'⟩ := glue_chain_of_forall_prependWord ht hglue (Nat.succ_pos n)
      (fun i : Fin (n + 1) ↦ w i.succ) (fun i ↦ hw i.succ)
    obtain ⟨v₀, hv₀_len, hv₀_prep⟩ := hglue (w 0) (hw 0)
    have hv₀_lang : v₀ ∈ subshiftLanguage X := by
      obtain ⟨y₀, hy₀, _⟩ := nonempty_subshiftWordCylinder_iff.mp (hw 0).2
      refine ⟨by intro h; simp [h] at hv₀_len; omega, nonempty_subshiftWordCylinder_iff.mpr
        ⟨shift (w 0).length (PiNat.prependWord (w 0 ++ v₀) y₀),
          X.mapsTo _ (hv₀_prep y₀ hy₀), PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ ?_⟩⟩
      rw [shift_apply, PiNat.prependWord_append, PiNat.prependWord_apply_length_add,
        PiNat.prependWord_apply_of_lt hi]
    obtain ⟨y', hy'X, hy'cyl⟩ := nonempty_subshiftWordCylinder_iff.mp hgw'.2
    let v : Fin (n + 1) → List A := Fin.cons v₀ v'
    refine ⟨v, fun j ↦ Fin.cases ⟨hv₀_lang, hv₀_len⟩ hv' j, ?_⟩
    rw [show glueWords w v = (w 0 ++ v₀) ++ glueWords (fun i ↦ w i.succ) v' by
      rw [glueWords_succ_succ]; simp [v, List.append_assoc]]
    refine ⟨by intro hnil; simp [hv₀_lang.1] at hnil, nonempty_subshiftWordCylinder_iff.mpr
      ⟨PiNat.prependWord (w 0 ++ v₀) y', hv₀_prep y' hy'X, PiNat.mem_wordCylinder_iff.mpr
        fun i hi ↦ ?_⟩⟩
    rw [List.length_append] at hi
    rcases lt_or_ge i (w 0 ++ v₀).length with hlt | hge
    · rw [PiNat.prependWord_apply_of_lt hlt, List.getElem_append_left hlt]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [PiNat.prependWord_apply_length_add,
        PiNat.mem_wordCylinder_iff.mp hy'cyl k (by omega), List.getElem_append_right hge]; simp

/-- Single-step prepending criterion: if `1 ≤ t` and every `u ∈ subshiftLanguage X` admits a word
`v` of length `t` such that prepending `u ++ v` maps `X` into `X`, then `X` satisfies
`HasSubshiftSpecificationWith X t`. -/
theorem hasSubshiftSpecificationWith_of_forall_prependWord {X : Subshift A ℕ} {t : ℕ} (ht : 1 ≤ t)
    (hglue : ∀ u ∈ subshiftLanguage X, ∃ v : List A,
      v.length = t ∧ ∀ y ∈ X, PiNat.prependWord (u ++ v) y ∈ X) :
    HasSubshiftSpecificationWith X t := by
  refine ⟨ht, fun m hm w hw ↦ ?_⟩
  obtain ⟨v, hv, hgw⟩ := glue_chain_of_forall_prependWord ht hglue hm w hw
  obtain ⟨v_end, hv_end_len, hv_end_prep⟩ := hglue (glueWords w v) hgw
  obtain ⟨y₀, hy₀, _⟩ := nonempty_subshiftWordCylinder_iff.mp hgw.2
  have hne : glueWords w v ++ v_end ≠ [] := by intro h; simp [hgw.1] at h
  let z₀ := periodicWordSeq (glueWords w v ++ v_end) hne
  have hz₀X : z₀ ∈ X := periodicWordSeq_mem_of_mapsTo_prependWord ⟨y₀, hy₀⟩ hne hv_end_prep
  refine ⟨v, hv, hgw, ⟨z₀, hz₀X⟩,
    (List.prefix_append (glueWords w v) v_end).wordCylinder_subset
      (periodicWordSeq_mem_wordCylinder _ hne), ?_⟩
  change (X.restrictShift 1)^[(glueWords w v).length + t] ⟨z₀, hz₀X⟩ = ⟨z₀, hz₀X⟩
  rw [Subshift.iterate_restrictShift_one]; apply Subtype.ext
  rw [Subshift.coe_restrictShift, show (glueWords w v).length + t =
    (glueWords w v ++ v_end).length by rw [List.length_append, hv_end_len]]
  exact shift_length_periodicWordSeq _ hne
end Specification

section SpecificationBenchmarks
/-- Positive benchmark: the full shift `⊤` on `Fin k` (`1 ≤ k`) has specification with gap `1`. -/
theorem hasSubshiftSpecificationWith_top {k : ℕ} (hk : 1 ≤ k) :
    HasSubshiftSpecificationWith (⊤ : Subshift (Fin k) ℕ) 1 :=
  hasSubshiftSpecificationWith_of_forall_prependWord le_rfl fun _ _ ↦
    ⟨[⟨0, hk⟩], rfl, fun _ _ ↦ trivial⟩

/-- The two-point subshift on `Bool` consisting of the constant sequences `0^\infty` and
`1^\infty`. -/
def twoConstantSubshift : Subshift Bool ℕ where
  carrier := {fun _ ↦ false, fun _ ↦ true}
  isClosed := isClosed_singleton.union isClosed_singleton
  mapsTo _ _ hx := hx.elim (fun h ↦ by subst h; exact Or.inl rfl)
    (fun h ↦ by subst h; exact Or.inr rfl)
@[simp] theorem mem_twoConstantSubshift_iff {x : ℕ → Bool} :
    x ∈ twoConstantSubshift ↔ x = (fun _ ↦ false) ∨ x = (fun _ ↦ true) := Iff.rfl

/-- Negative benchmark: `twoConstantSubshift` does not satisfy `HasSubshiftSpecification`. -/
theorem not_hasSubshiftSpecification_twoConstantSubshift :
    ¬ HasSubshiftSpecification twoConstantSubshift := by
  rintro ⟨t, _, hspec⟩
  let w : Fin 2 → List Bool := ![[false], [true]]
  have hw : ∀ i : Fin 2, w i ∈ subshiftLanguage twoConstantSubshift := fun i ↦ by
    fin_cases i
    · exact ⟨List.cons_ne_nil _ _, nonempty_subshiftWordCylinder_iff.mpr
        ⟨fun _ ↦ false, mem_twoConstantSubshift_iff.mpr (Or.inl rfl),
          PiNat.mem_wordCylinder_iff.mpr fun j hj ↦ by
            have hj0 : j = 0 := by simpa [w] using hj
            subst hj0; rfl⟩⟩
    · exact ⟨List.cons_ne_nil _ _, nonempty_subshiftWordCylinder_iff.mpr
        ⟨fun _ ↦ true, mem_twoConstantSubshift_iff.mpr (Or.inr rfl),
          PiNat.mem_wordCylinder_iff.mpr fun j hj ↦ by
            have hj0 : j = 0 := by simpa [w] using hj
            subst hj0; rfl⟩⟩
  obtain ⟨v, _, hgw, _⟩ := hspec 2 (by decide) w hw
  obtain ⟨x, hx, hxcyl⟩ := nonempty_subshiftWordCylinder_iff.mp hgw.2
  have hgw_eq : glueWords w v = [false] ++ v 0 ++ [true] := by simp [glueWords_succ_succ, w]
  rw [hgw_eq, PiNat.mem_wordCylinder_iff] at hxcyl
  have hx0 : x 0 = false := hxcyl 0 (by simp)
  have hxlast : x ([false] ++ v 0).length = true := by
    have hlast := hxcyl ([false] ++ v 0).length (by simp)
    rw [List.getElem_append_right le_rfl] at hlast; simpa using hlast
  rcases mem_twoConstantSubshift_iff.mp hx with rfl | rfl
  · exact Bool.false_ne_true hxlast
  · exact Bool.false_ne_true hx0.symm
end SpecificationBenchmarks

/-! ### Part B: $(\alpha,\beta)$-transformations, fundamental intervals, and coding map -/

section TransformAndIntervals
variable {α β : ℝ}

/-- The $(\alpha,\beta)$-transformation $T_{\alpha,\beta}(x) = \mathrm{fract}(\beta x + \alpha)$. -/
noncomputable def alphaBetaTransform (α β x : ℝ) : ℝ := Int.fract (β * x + α)
theorem alphaBetaTransform_def (α β x : ℝ) :
    alphaBetaTransform α β x = Int.fract (β * x + α) := rfl
@[simp, grind =] theorem alphaBetaTransform_apply (α β x : ℝ) :
    alphaBetaTransform α β x = Int.fract (β * x + α) := rfl

/-- Explicit floor representation $T_{\alpha,\beta}(x) = \beta x + \alpha - \lfloor \beta x +
\alpha \rfloor$. -/
theorem alphaBetaTransform_eq_sub_floor (α β x : ℝ) :
    alphaBetaTransform α β x = β * x + α - ⌊β * x + α⌋ := rfl

/-- `alphaBetaTransform α β x` always lies in $[0, 1)$. -/
theorem alphaBetaTransform_mem_Ico (α β x : ℝ) :
    alphaBetaTransform α β x ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- `alphaBetaTransform α β` maps $[0, 1)$ into $[0, 1)$. -/
theorem mapsTo_alphaBetaTransform_Ico (α β : ℝ) :
    Set.MapsTo (alphaBetaTransform α β) (Set.Ico (0 : ℝ) 1) (Set.Ico (0 : ℝ) 1) :=
  fun x _ ↦ alphaBetaTransform_mem_Ico α β x

/-- Every iterate `(alphaBetaTransform α β)^[n]` preserves $[0, 1)$. -/
theorem iterate_alphaBetaTransform_mem_Ico (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (n : ℕ) : (alphaBetaTransform α β)^[n] x ∈ Set.Ico (0 : ℝ) 1 :=
  (mapsTo_alphaBetaTransform_Ico α β).iterate n hx

/-- Alphabet cardinality $k = \lceil \alpha + \beta \rceil$ (clamped below by `1` outside
$\alpha + \beta > 0$ so `Fin (alphaBetaAlphabetSize α β)` is always inhabited). -/
noncomputable def alphaBetaAlphabetSize (α β : ℝ) : ℕ := max 1 (Nat.ceil (α + β))
theorem alphaBetaAlphabetSize_def (α β : ℝ) :
    alphaBetaAlphabetSize α β = max 1 (Nat.ceil (α + β)) := rfl

/-- `alphaBetaAlphabetSize α β` is strictly positive for all real parameters. -/
theorem alphaBetaAlphabetSize_pos (α β : ℝ) : 0 < alphaBetaAlphabetSize α β := by
  unfold alphaBetaAlphabetSize; omega

/-- `alphaBetaAlphabetSize α β` is always nonzero. -/
instance instNeZeroAlphaBetaAlphabetSize (α β : ℝ) : NeZero (alphaBetaAlphabetSize α β) :=
  ⟨(alphaBetaAlphabetSize_pos α β).ne'⟩

/-- Whenever $\alpha + \beta > 0$, `alphaBetaAlphabetSize α β = Nat.ceil (α + β)`. -/
theorem alphaBetaAlphabetSize_eq_ceil_of_pos (h : 0 < α + β) :
    alphaBetaAlphabetSize α β = Nat.ceil (α + β) := max_eq_right (Nat.ceil_pos.mpr h)

/-- For $\alpha \ge 0$ and $\beta > 1$, `alphaBetaAlphabetSize α β = Nat.ceil (α + β)`. -/
theorem alphaBetaAlphabetSize_eq_ceil (hα : 0 ≤ α) (hβ : 1 < β) :
    alphaBetaAlphabetSize α β = Nat.ceil (α + β) :=
  alphaBetaAlphabetSize_eq_ceil_of_pos (by linarith)

/-- For $\alpha \ge 0$ and $\beta > 1$, $2 \le \lceil \alpha + \beta \rceil$. -/
theorem two_le_alphaBetaAlphabetSize (hα : 0 ≤ α) (hβ : 1 < β) :
    2 ≤ alphaBetaAlphabetSize α β := by
  rw [alphaBetaAlphabetSize_eq_ceil hα hβ]
  have h1 : (1 : ℕ) < Nat.ceil (α + β) := Nat.lt_ceil.mpr (by push_cast; linarith)
  omega

/-- For $\alpha \ge 0$ and $\beta > 2$, $3 \le \lceil \alpha + \beta \rceil$. -/
theorem three_le_alphaBetaAlphabetSize (hα : 0 ≤ α) (hβ : 2 < β) :
    3 ≤ alphaBetaAlphabetSize α β := by
  rw [alphaBetaAlphabetSize_eq_ceil hα (by linarith)]
  have h2 : (2 : ℕ) < Nat.ceil (α + β) := Nat.lt_ceil.mpr (by push_cast; linarith)
  omega
private lemma add_le_alphaBetaAlphabetSize (α β : ℝ) : α + β ≤ (alphaBetaAlphabetSize α β : ℝ) :=
  (Nat.le_ceil (α + β)).trans (Nat.cast_le.mpr (le_max_right _ _))
private lemma alphaBetaAlphabetSize_lt_add_one (hα : 0 ≤ α) (hβ : 1 < β) :
    (alphaBetaAlphabetSize α β : ℝ) < α + β + 1 := by
  rw [alphaBetaAlphabetSize_eq_ceil hα hβ]; exact Nat.ceil_lt_add_one (by linarith)

/-- The $j$-th fundamental interval $I_j \subseteq [0, 1)$ of $T_{\alpha,\beta}$:
$I_0 = [0, (1-\alpha)/\beta)$, $I_{k-1} = [(k-1-\alpha)/\beta, 1)$, and
$I_j = [(j-\alpha)/\beta, (j+1-\alpha)/\beta)$ for $1 \le j \le k - 2$. -/
noncomputable def alphaBetaInterval (α β : ℝ) (j : Fin (alphaBetaAlphabetSize α β)) : Set ℝ :=
  if j.1 = 0 then Set.Ico 0 ((1 - α) / β)
  else if j.1 + 1 = alphaBetaAlphabetSize α β then Set.Ico (((j.1 : ℝ) - α) / β) 1
  else Set.Ico (((j.1 : ℝ) - α) / β) (((j.1 : ℝ) + 1 - α) / β)
theorem alphaBetaInterval_def (α β : ℝ) (j : Fin (alphaBetaAlphabetSize α β)) :
    alphaBetaInterval α β j =
      if j.1 = 0 then Set.Ico 0 ((1 - α) / β)
      else if j.1 + 1 = alphaBetaAlphabetSize α β then Set.Ico (((j.1 : ℝ) - α) / β) 1
      else Set.Ico (((j.1 : ℝ) - α) / β) (((j.1 : ℝ) + 1 - α) / β) := rfl

/-- Every fundamental interval $I_j$ lies in $[0, 1)$ when $0 \le \alpha < 1$ and $\beta > 1$. -/
theorem alphaBetaInterval_subset_Ico (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 1 < β)
    (j : Fin (alphaBetaAlphabetSize α β)) : alphaBetaInterval α β j ⊆ Set.Ico (0 : ℝ) 1 := by
  have hβ0 : 0 < β := by linarith
  rw [alphaBetaInterval_def]
  split_ifs with hj0 hjk <;> rintro x ⟨hx1, hx2⟩
  · exact ⟨hx1, hx2.trans_le (by rw [div_le_one hβ0]; linarith)⟩
  · have hj1 : (1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
    exact ⟨(div_nonneg (by linarith) hβ0.le).trans hx1, hx2⟩
  · have hj1 : (1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
    have hjle_r : (j.1 : ℝ) + 2 ≤ (alphaBetaAlphabetSize α β : ℝ) := by exact_mod_cast (by omega)
    have hceil := alphaBetaAlphabetSize_lt_add_one hα0 hβ
    exact ⟨(div_nonneg (by linarith) hβ0.le).trans hx1,
      hx2.trans (by rw [div_lt_one hβ0]; linarith)⟩

/-- For $x \in [0, 1)$, $x \in I_j \iff \lfloor \beta x + \alpha \rfloor = j$. -/
theorem mem_alphaBetaInterval_iff_floor_eq {x : ℝ} (hα0 : 0 ≤ α) (hβ : 1 < β)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (j : Fin (alphaBetaAlphabetSize α β)) :
    x ∈ alphaBetaInterval α β j ↔ ⌊β * x + α⌋ = (j.1 : ℤ) := by
  have hβ0 : 0 < β := by linarith
  rw [Int.floor_eq_iff, Int.cast_natCast, alphaBetaInterval_def]
  split_ifs with hj0 hjk
  · simp only [hj0, Nat.cast_zero, zero_add, Set.mem_Ico, lt_div_iff₀ hβ0]
    exact ⟨fun ⟨_, h2⟩ ↦ ⟨by nlinarith [hx.1], by linarith⟩, fun ⟨_, h2⟩ ↦ ⟨hx.1, by linarith⟩⟩
  · simp only [Set.mem_Ico, div_le_iff₀ hβ0]
    have htop : β * x + α < (j.1 : ℝ) + 1 := by
      have hk : (j.1 : ℝ) + 1 = (alphaBetaAlphabetSize α β : ℝ) := by exact_mod_cast hjk
      nlinarith [hx.2, add_le_alphaBetaAlphabetSize α β]
    exact ⟨fun ⟨h1, _⟩ ↦ ⟨by linarith, htop⟩, fun ⟨h1, _⟩ ↦ ⟨by linarith, hx.2⟩⟩
  · simp only [Set.mem_Ico, div_le_iff₀ hβ0, lt_div_iff₀ hβ0]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- The fundamental intervals $I_j$ are pairwise disjoint when $0 \le \alpha < 1$ and
$\beta > 1$. -/
theorem pairwise_disjoint_alphaBetaInterval (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 1 < β) :
    Pairwise (Disjoint on alphaBetaInterval α β) := fun i j hij ↦
  Set.disjoint_left.mpr fun x hxi hxj ↦ hij <| by
    have hx := alphaBetaInterval_subset_Ico hα0 hα1 hβ i hxi
    have hi := (mem_alphaBetaInterval_iff_floor_eq hα0 hβ hx i).mp hxi
    have hj := (mem_alphaBetaInterval_iff_floor_eq hα0 hβ hx j).mp hxj
    exact Fin.ext (Int.ofNat.inj (hi.symm.trans hj))

/-- The fundamental intervals $I_0, \dots, I_{k-1}$ partition $[0, 1)$ when $0 \le \alpha < 1$ and
$\beta > 1$. -/
theorem iUnion_alphaBetaInterval_eq_Ico (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 1 < β) :
    (⋃ j : Fin (alphaBetaAlphabetSize α β), alphaBetaInterval α β j) = Set.Ico (0 : ℝ) 1 := by
  refine Subset.antisymm (iUnion_subset (alphaBetaInterval_subset_Ico hα0 hα1 hβ)) fun x hx ↦ ?_
  have hnonneg : 0 ≤ ⌊β * x + α⌋ := Int.floor_nonneg.mpr (by nlinarith [hx.1])
  have hlt : ⌊β * x + α⌋ < (alphaBetaAlphabetSize α β : ℤ) := by
    rw [Int.floor_lt, Int.cast_natCast]; nlinarith [hx.2, add_le_alphaBetaAlphabetSize α β]
  let j : Fin (alphaBetaAlphabetSize α β) :=
    ⟨(⌊β * x + α⌋).toNat, by have := Int.toNat_of_nonneg hnonneg; omega⟩
  exact mem_iUnion.mpr ⟨j, (mem_alphaBetaInterval_iff_floor_eq hα0 hβ hx j).mpr
    (Int.toNat_of_nonneg hnonneg).symm⟩
end TransformAndIntervals

section CodingMap
variable {α β : ℝ}

private lemma Ico_mem_nhdsWithin_Ici {a b : ℝ} (hab : a < b) : Set.Ico a b ∈ 𝓝[≥] a :=
  mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Set.Iio b, Iio_mem_nhds hab, fun _ ⟨hy1, hy2⟩ ↦ ⟨hy2, hy1⟩⟩
private lemma Ioo_mem_nhdsWithin_Ioi {a b : ℝ} (hab : a < b) : Set.Ioo a b ∈ 𝓝[>] a :=
  mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Set.Iio b, Iio_mem_nhds hab, fun _ ⟨hy1, hy2⟩ ↦ ⟨hy2, hy1⟩⟩
private lemma Ioo_mem_nhdsWithin_Iio {a b : ℝ} (hab : a < b) : Set.Ioo a b ∈ 𝓝[<] b :=
  mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Set.Ioi a, Ioi_mem_nhds hab, fun _ ⟨hy1, hy2⟩ ↦ ⟨hy1, hy2⟩⟩

/-- The $(\alpha,\beta)$-coding map $i_{\alpha,\beta} : \mathbb{R} \to
\{0, \dots, k-1\}^{\mathbb{N}}$ recording $\lfloor \beta T_{\alpha,\beta}^n(x) + \alpha \rfloor$. -/
noncomputable def alphaBetaCoding (α β x : ℝ) (n : ℕ) : Fin (alphaBetaAlphabetSize α β) :=
  let d := (⌊β * (alphaBetaTransform α β)^[n] x + α⌋).toNat
  if hd : d < alphaBetaAlphabetSize α β then ⟨d, hd⟩ else 0
theorem alphaBetaCoding_def (α β x : ℝ) (n : ℕ) :
    alphaBetaCoding α β x n =
      let d := (⌊β * (alphaBetaTransform α β)^[n] x + α⌋).toNat
      if hd : d < alphaBetaAlphabetSize α β then ⟨d, hd⟩ else 0 := rfl
private lemma floor_orbit_bounds {x : ℝ} (hα0 : 0 ≤ α) (hβ : 1 < β)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    0 ≤ ⌊β * (alphaBetaTransform α β)^[n] x + α⌋ ∧
      (⌊β * (alphaBetaTransform α β)^[n] x + α⌋).toNat < alphaBetaAlphabetSize α β := by
  have hy := iterate_alphaBetaTransform_mem_Ico α β hx n
  have h0 : 0 ≤ ⌊β * (alphaBetaTransform α β)^[n] x + α⌋ :=
    Int.floor_nonneg.mpr (by nlinarith [hy.1])
  have hlt : ⌊β * (alphaBetaTransform α β)^[n] x + α⌋ < (alphaBetaAlphabetSize α β : ℤ) := by
    rw [Int.floor_lt, Int.cast_natCast]; nlinarith [hy.2, add_le_alphaBetaAlphabetSize α β]
  exact ⟨h0, by have := Int.toNat_of_nonneg h0; omega⟩

/-- Natural-number digit formula for `alphaBetaCoding` on $[0, 1)$. -/
theorem val_alphaBetaCoding {x : ℝ} (hα0 : 0 ≤ α) (hβ : 1 < β) (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (n : ℕ) : (alphaBetaCoding α β x n : ℕ) = (⌊β * (alphaBetaTransform α β)^[n] x + α⌋).toNat :=
  congrArg Fin.val (dite_eq_left (floor_orbit_bounds hα0 hβ hx n).2)

/-- Integer cast formula for `alphaBetaCoding` on $[0, 1)$. -/
theorem intCast_alphaBetaCoding {x : ℝ} (hα0 : 0 ≤ α) (hβ : 1 < β) (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (n : ℕ) : ((alphaBetaCoding α β x n : ℕ) : ℤ) = ⌊β * (alphaBetaTransform α β)^[n] x + α⌋ := by
  rw [val_alphaBetaCoding hα0 hβ hx n]; exact Int.toNat_of_nonneg (floor_orbit_bounds hα0 hβ hx n).1

/-- Real cast formula for `alphaBetaCoding` on $[0, 1)$. -/
theorem realCast_alphaBetaCoding {x : ℝ} (hα0 : 0 ≤ α) (hβ : 1 < β) (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (n : ℕ) : ((alphaBetaCoding α β x n : ℕ) : ℝ) =
      (⌊β * (alphaBetaTransform α β)^[n] x + α⌋ : ℝ) := by
  exact_mod_cast intCast_alphaBetaCoding hα0 hβ hx n

/-- Linear recurrence relating consecutive iterates of `alphaBetaTransform` and `alphaBetaCoding`
on $[0, 1)$. -/
theorem alphaBetaTransform_iterate_succ_eq {x : ℝ} (hα0 : 0 ≤ α) (hβ : 1 < β)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    β * (alphaBetaTransform α β)^[n] x + α =
      ((alphaBetaCoding α β x n : ℕ) : ℝ) + (alphaBetaTransform α β)^[n + 1] x := by
  rw [Function.iterate_succ_apply', alphaBetaTransform_eq_sub_floor,
    realCast_alphaBetaCoding hα0 hβ hx n]; ring

/-- Interval characterization: for $x \in [0, 1)$, $i_{\alpha,\beta}(x)_n = j \iff
T_{\alpha,\beta}^n(x) \in I_j$. -/
theorem alphaBetaCoding_eq_iff_mem_alphaBetaInterval {x : ℝ} (hα0 : 0 ≤ α) (hβ : 1 < β)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) (j : Fin (alphaBetaAlphabetSize α β)) :
    alphaBetaCoding α β x n = j ↔ (alphaBetaTransform α β)^[n] x ∈ alphaBetaInterval α β j := by
  rw [mem_alphaBetaInterval_iff_floor_eq hα0 hβ (iterate_alphaBetaTransform_mem_Ico α β hx n),
    ← intCast_alphaBetaCoding hα0 hβ hx n, Int.ofNat_inj, Fin.ext_iff]

/-- Shift equivariance $\sigma^m(i_{\alpha,\beta}(x)) = i_{\alpha,\beta}(T_{\alpha,\beta}^m(x))$. -/
@[simp] theorem shift_alphaBetaCoding (α β x : ℝ) (m : ℕ) :
    shift m (alphaBetaCoding α β x) = alphaBetaCoding α β ((alphaBetaTransform α β)^[m] x) := by
  ext n; simp only [shift_apply, alphaBetaCoding_def, add_comm m n, Function.iterate_add_apply]
private lemma hasSum_of_linear_recurrence (hβ : 1 < β) {z c : ℕ → ℝ}
    (hz : ∀ n, z n ∈ Set.Icc (0 : ℝ) 1) (hrec : ∀ n, β * z n + α = c n + z (n + 1)) :
    HasSum (fun n : ℕ ↦ (c n - α) / β ^ (n + 1)) (z 0) := by
  have hβ0 : 0 < β := by linarith
  have hterm : ∀ n : ℕ, (c n - α) / β ^ (n + 1) = z n / β ^ n - z (n + 1) / β ^ (n + 1) :=
    fun n ↦ by rw [show c n - α = β * z n - z (n + 1) by linarith [hrec n], pow_succ', sub_div,
      mul_div_mul_left _ _ hβ0.ne']
  have hgeom : Tendsto (fun N : ℕ ↦ (1 / β) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by rw [div_lt_one hβ0]; exact hβ)
  have hsum_norm : Summable (fun n : ℕ ↦ ‖(c n - α) / β ^ (n + 1)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ (le_of_lt ?_ : ‖(c n - α) / β ^ (n + 1)‖ ≤ ((β + 1) / β) * (1 / β) ^ n))
      ((summable_geometric_of_lt_one (by positivity)
        (by rw [div_lt_one hβ0]; exact hβ)).mul_left _)
    rcases hz n with ⟨hz0_lo, hz0_hi⟩; rcases hz (n + 1) with ⟨hz1_lo, hz1_hi⟩
    have hcn : |c n - α| < β + 1 := by
      rw [show c n - α = β * z n - z (n + 1) by linarith [hrec n], abs_lt]
      exact ⟨by nlinarith, by nlinarith⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hβ0 _), pow_succ', one_div_pow]
    exact (div_lt_div_of_pos_right hcn (mul_pos hβ0 (pow_pos hβ0 n))).trans_eq (by ring)
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsum_norm]
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (c n - α) / β ^ (n + 1) = z 0 - z N / β ^ N := by
    intro N; induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, hterm N]; ring
  simp_rw [hpart]
  suffices hlim : Tendsto (fun N : ℕ ↦ z N / β ^ N) atTop (𝓝 0) by
    simpa using tendsto_const_nhds.sub hlim
  refine squeeze_zero_norm (fun N ↦ ?_) hgeom
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (hz N).1, abs_of_pos (pow_pos hβ0 N), one_div_pow]
  exact div_le_div_of_nonneg_right (hz N).2 (pow_pos hβ0 N).le

/-- Series expansion $\sum_{n=0}^\infty \frac{i_{\alpha,\beta}(x)_n - \alpha}{\beta^{n+1}} = x$ for
$x \in [0, 1)$. -/
theorem hasSum_alphaBetaCoding {x : ℝ} (hα0 : 0 ≤ α) (hβ : 1 < β) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ (((alphaBetaCoding α β x n : ℕ) : ℝ) - α) / β ^ (n + 1)) x :=
  hasSum_of_linear_recurrence hβ
    (fun n ↦ Ico_subset_Icc_self (iterate_alphaBetaTransform_mem_Ico α β hx n))
    (alphaBetaTransform_iterate_succ_eq hα0 hβ hx)

/-- `tsum` recovery formula $x = \sum'_{n=0}^\infty \frac{i_{\alpha,\beta}(x)_n -
\alpha}{\beta^{n+1}}$ for $x \in [0, 1)$. -/
theorem eq_tsum_alphaBetaCoding {x : ℝ} (hα0 : 0 ≤ α) (hβ : 1 < β) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    x = ∑' n : ℕ, (((alphaBetaCoding α β x n : ℕ) : ℝ) - α) / β ^ (n + 1) :=
  (hasSum_alphaBetaCoding hα0 hβ hx).tsum_eq.symm

/-- `alphaBetaCoding α β` is strictly monotone from $[0, 1)$ into the lexicographic order. -/
theorem strictMonoOn_toLex_alphaBetaCoding (hα0 : 0 ≤ α) (hβ : 1 < β) :
    StrictMonoOn (fun x ↦ toLex (alphaBetaCoding α β x)) (Set.Ico (0 : ℝ) 1) := by
  intro x hx y hy hxy; classical
  have hne : ∃ n, alphaBetaCoding α β x n ≠ alphaBetaCoding α β y n := by
    by_contra! heq
    exact hxy.ne ((eq_tsum_alphaBetaCoding hα0 hβ hx).trans
      (funext heq ▸ (eq_tsum_alphaBetaCoding hα0 hβ hy).symm))
  let m := Nat.find hne
  have hm_ne : alphaBetaCoding α β x m ≠ alphaBetaCoding α β y m := Nat.find_spec hne
  have hm_eq : ∀ j < m, alphaBetaCoding α β x j = alphaBetaCoding α β y j := fun j hj ↦
    Decidable.not_not.mp (Nat.find_min hne hj)
  have horb_lt : ∀ j ≤ m,
      (alphaBetaTransform α β)^[j] x < (alphaBetaTransform α β)^[j] y := fun j hj ↦ by
    induction j with
    | zero => exact hxy
    | succ j ih =>
      have hjlt : j < m := Nat.lt_of_succ_le hj
      have hrecx := alphaBetaTransform_iterate_succ_eq hα0 hβ hx j
      have hrecy := alphaBetaTransform_iterate_succ_eq hα0 hβ hy j
      rw [hm_eq j hjlt] at hrecx; nlinarith [ih hjlt.le]
  have hfloor_le :
      ⌊β * (alphaBetaTransform α β)^[m] x + α⌋ ≤ ⌊β * (alphaBetaTransform α β)^[m] y + α⌋ :=
    Int.floor_mono (by nlinarith [horb_lt m le_rfl])
  rw [← intCast_alphaBetaCoding hα0 hβ hx m, ← intCast_alphaBetaCoding hα0 hβ hy m,
    Int.ofNat_le] at hfloor_le
  exact ⟨m, hm_eq, lt_of_le_of_ne (Fin.le_def.mpr hfloor_le) hm_ne⟩

/-- Strict lexicographic order equivalence $i_{\alpha,\beta}(x) \prec i_{\alpha,\beta}(y) \iff
x < y$ on $[0, 1)$. -/
theorem toLex_alphaBetaCoding_lt_iff {x y : ℝ} (hα0 : 0 ≤ α) (hβ : 1 < β)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    toLex (alphaBetaCoding α β x) < toLex (alphaBetaCoding α β y) ↔ x < y :=
  (strictMonoOn_toLex_alphaBetaCoding hα0 hβ).lt_iff_lt hx hy

/-- Weak lexicographic order equivalence $i_{\alpha,\beta}(x) \preceq i_{\alpha,\beta}(y) \iff
x \le y$ on $[0, 1)$. -/
theorem toLex_alphaBetaCoding_le_iff {x y : ℝ} (hα0 : 0 ≤ α) (hβ : 1 < β)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    toLex (alphaBetaCoding α β x) ≤ toLex (alphaBetaCoding α β y) ↔ x ≤ y :=
  (strictMonoOn_toLex_alphaBetaCoding hα0 hβ).le_iff_le hx hy

/-- `alphaBetaCoding α β` is injective on $[0, 1)$. -/
theorem injOn_alphaBetaCoding_Ico (hα0 : 0 ≤ α) (hβ : 1 < β) :
    Set.InjOn (alphaBetaCoding α β) (Set.Ico (0 : ℝ) 1) :=
  fun _ hx _ hy hxy ↦ (strictMonoOn_toLex_alphaBetaCoding hα0 hβ).injOn hx hy (congrArg toLex hxy)
private lemma eventually_floor_eq_nhdsWithin_Ici (α β z : ℝ) (hβ : 1 < β) :
    ∀ᶠ y in 𝓝[≥] z, ⌊β * y + α⌋ = ⌊β * z + α⌋ ∧
      alphaBetaTransform α β y = β * (y - z) + alphaBetaTransform α β z ∧
      alphaBetaTransform α β z ≤ alphaBetaTransform α β y := by
  have hβ0 : 0 < β := by linarith
  let b : ℝ := ((⌊β * z + α⌋ : ℝ) + 1 - α) / β
  have hzb : z < b := (lt_div_iff₀ hβ0).mpr (by linarith [Int.lt_floor_add_one (β * z + α)])
  filter_upwards [Ico_mem_nhdsWithin_Ici hzb] with y ⟨hy1, hy2⟩
  have hm : ⌊β * y + α⌋ = ⌊β * z + α⌋ := Int.floor_eq_iff.mpr
    ⟨by nlinarith [Int.floor_le (β * z + α)], by rw [lt_div_iff₀ hβ0] at hy2; linarith⟩
  exact ⟨hm, by simp only [alphaBetaTransform_eq_sub_floor, hm]; ring,
    by simp only [alphaBetaTransform_eq_sub_floor, hm]; nlinarith⟩
private lemma tendsto_iterate_alphaBetaTransform_nhdsWithin_Ici (α β c : ℝ) (hβ : 1 < β)
    (n : ℕ) : Tendsto (fun x ↦ (alphaBetaTransform α β)^[n] x) (𝓝[≥] c)
      (𝓝[≥] ((alphaBetaTransform α β)^[n] c)) := by
  have hstep : ∀ z : ℝ,
      Tendsto (alphaBetaTransform α β) (𝓝[≥] z) (𝓝[≥] (alphaBetaTransform α β z)) := fun z ↦ by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, (eventually_floor_eq_nhdsWithin_Ici α β z hβ).mono
      fun _ h ↦ h.2.2⟩
    have h1 : Continuous (fun y ↦ β * (y - z) + alphaBetaTransform α β z) := by fun_prop
    have hcont : Tendsto (fun y ↦ β * (y - z) + alphaBetaTransform α β z) (𝓝[≥] z)
        (𝓝 (β * (z - z) + alphaBetaTransform α β z)) :=
      (h1.continuousAt.tendsto : Tendsto _ (𝓝 z) _).mono_left nhdsWithin_le_nhds
    rw [sub_self, mul_zero, zero_add] at hcont
    exact hcont.congr' ((eventually_floor_eq_nhdsWithin_Ici α β z hβ).mono fun _ h ↦ h.2.1.symm)
  induction n with
  | zero => exact tendsto_id
  | succ n ih =>
    simp_rw [Function.iterate_succ_apply']; exact Tendsto.congr (fun _ ↦ rfl) ((hstep _).comp ih)

/-- Right-continuity of `alphaBetaCoding α β` at every $c \in \mathbb{R}$ along
$\mathcal{N}_{\ge c}(c)$. -/
theorem tendsto_alphaBetaCoding_nhdsWithin_Ici {c : ℝ} (hβ : 1 < β) :
    Tendsto (alphaBetaCoding α β) (𝓝[≥] c) (𝓝 (alphaBetaCoding α β c)) := by
  refine tendsto_pi_nhds.mpr fun n ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_iterate_alphaBetaTransform_nhdsWithin_Ici α β c hβ n).eventually
    (eventually_floor_eq_nhdsWithin_Ici α β ((alphaBetaTransform α β)^[n] c) hβ)] with x hx
  simp only [alphaBetaCoding_def, hx.1]

/-- Strict right-limit continuity of `alphaBetaCoding α β` along $\mathcal{N}_{> c}(c)$. -/
theorem tendsto_alphaBetaCoding_nhdsWithin_Ioi {c : ℝ} (hβ : 1 < β) :
    Tendsto (alphaBetaCoding α β) (𝓝[>] c) (𝓝 (alphaBetaCoding α β c)) :=
  (tendsto_alphaBetaCoding_nhdsWithin_Ici hβ).mono_left (nhdsWithin_mono c Set.Ioi_subset_Ici_self)
end CodingMap

/-! ### Endpoint expansions, upper transformation, and lexicographic subshift characterization -/

section EndpointExpansions
variable {α β : ℝ}

/-- The image of $[0, 1)$ under `alphaBetaCoding α β` is invariant under every shift `shift m`. -/
theorem mapsTo_shift_image_alphaBetaCoding_Ico (α β : ℝ) (m : ℕ) :
    Set.MapsTo (shift m) (alphaBetaCoding α β '' Set.Ico (0 : ℝ) 1)
      (alphaBetaCoding α β '' Set.Ico (0 : ℝ) 1) := by
  rintro _ ⟨x, hx, rfl⟩; rw [shift_alphaBetaCoding]
  exact ⟨(alphaBetaTransform α β)^[m] x, iterate_alphaBetaTransform_mem_Ico α β hx m, rfl⟩

/-- The $(\alpha,\beta)$-shift $\Sigma_{\alpha,\beta}$ formed by the closure of $i_{\alpha,\beta}$
on $[0, 1)$ (coinciding with the closure on $(0, 1)$ whenever $\beta > 1$). -/
noncomputable def alphaBetaShift (α β : ℝ) : Subshift (Fin (alphaBetaAlphabetSize α β)) ℕ :=
  Subshift.ofInvariantClosure (alphaBetaCoding α β '' Set.Ico (0 : ℝ) 1)
    (mapsTo_shift_image_alphaBetaCoding_Ico α β)
theorem alphaBetaShift_def (α β : ℝ) :
    alphaBetaShift α β = Subshift.ofInvariantClosure (alphaBetaCoding α β '' Set.Ico (0 : ℝ) 1)
      (mapsTo_shift_image_alphaBetaCoding_Ico α β) := rfl

/-- The carrier of `alphaBetaShift α β` equals `closure (alphaBetaCoding α β '' Set.Ico 0 1)`. -/
@[simp] theorem carrier_alphaBetaShift_eq_closure_Ico (α β : ℝ) :
    (alphaBetaShift α β : Set (ℕ → Fin (alphaBetaAlphabetSize α β))) =
      closure (alphaBetaCoding α β '' Set.Ico (0 : ℝ) 1) := rfl

/-- When $\beta > 1$, the carrier of `alphaBetaShift α β` also equals
`closure (alphaBetaCoding α β '' Set.Ioo 0 1)`. -/
theorem carrier_alphaBetaShift_eq_closure_Ioo (hβ : 1 < β) :
    (alphaBetaShift α β : Set (ℕ → Fin (alphaBetaAlphabetSize α β))) =
      closure (alphaBetaCoding α β '' Set.Ioo (0 : ℝ) 1) := by
  rw [carrier_alphaBetaShift_eq_closure_Ico]
  refine Subset.antisymm (closure_minimal ?_ isClosed_closure)
    (closure_mono (image_mono Set.Ioo_subset_Ico_self))
  rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
  rcases hx0.eq_or_lt with rfl | hxpos
  · have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact mem_closure_of_tendsto (tendsto_alphaBetaCoding_nhdsWithin_Ioi hβ)
      (eventually_of_mem (Ioo_mem_nhdsWithin_Ioi zero_lt_one) fun _ hy ↦ mem_image_of_mem _ hy)
  · exact subset_closure (mem_image_of_mem _ ⟨hxpos, hx1⟩)

/-- Every point $x \in [0, 1)$ has coding $i_{\alpha,\beta}(x) \in \Sigma_{\alpha,\beta}$. -/
theorem alphaBetaCoding_mem_alphaBetaShift (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    alphaBetaCoding α β x ∈ alphaBetaShift α β := subset_closure (mem_image_of_mem _ hx)

/-- The lower endpoint expansion $\underline{u}^{\alpha,\beta} = i_{\alpha,\beta}(0)$. -/
noncomputable def lowerExpansion (α β : ℝ) : ℕ → Fin (alphaBetaAlphabetSize α β) :=
  alphaBetaCoding α β 0
theorem lowerExpansion_def (α β : ℝ) : lowerExpansion α β = alphaBetaCoding α β 0 := rfl
@[simp, grind =] theorem lowerExpansion_apply (α β : ℝ) (n : ℕ) :
    lowerExpansion α β n = alphaBetaCoding α β 0 n := rfl

/-- The lower endpoint expansion belongs to `alphaBetaShift α β`. -/
theorem lowerExpansion_mem_alphaBetaShift (α β : ℝ) :
    lowerExpansion α β ∈ alphaBetaShift α β :=
  alphaBetaCoding_mem_alphaBetaShift α β ⟨le_rfl, zero_lt_one⟩

/-- For $0 \le \alpha < 1$ and $\beta > 1$, the initial digit $u_0^{\alpha,\beta}$ is $0$. -/
theorem lowerExpansion_zero (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 1 < β) :
    lowerExpansion α β 0 = 0 := by
  apply Fin.ext; rw [lowerExpansion_apply, val_alphaBetaCoding hα0 hβ ⟨le_rfl, zero_lt_one⟩ 0]
  have hfl : ⌊α⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hα0, by simpa using hα1⟩
  simp [hfl]

/-- The upper $(\alpha,\beta)$-transformation $\widetilde{T}_{\alpha,\beta}(x) =
\beta x + \alpha - (\lceil \beta x + \alpha \rceil - 1)$ on $(0, 1]$. -/
noncomputable def upperAlphaBetaTransform (α β x : ℝ) : ℝ :=
  β * x + α - ((Nat.ceil (β * x + α) : ℝ) - 1)
theorem upperAlphaBetaTransform_def (α β x : ℝ) :
    upperAlphaBetaTransform α β x = β * x + α - ((Nat.ceil (β * x + α) : ℝ) - 1) := rfl

/-- When $\alpha \ge 0$ and $\beta > 1$, `upperAlphaBetaTransform α β` maps $(0, 1]$ into
$(0, 1]$. -/
theorem mapsTo_upperAlphaBetaTransform_Ioc (hα0 : 0 ≤ α) (hβ : 1 < β) :
    Set.MapsTo (upperAlphaBetaTransform α β) (Set.Ioc (0 : ℝ) 1) (Set.Ioc (0 : ℝ) 1) := by
  rintro x ⟨hx0, _⟩; have hpos : 0 < β * x + α := by nlinarith
  rw [upperAlphaBetaTransform_def]
  exact ⟨by linarith [Nat.ceil_lt_add_one hpos.le], by linarith [Nat.le_ceil (β * x + α)]⟩

/-- Every iterate of `upperAlphaBetaTransform α β` preserves $(0, 1]$. -/
theorem iterate_upperAlphaBetaTransform_mem_Ioc {x : ℝ} (hα0 : 0 ≤ α) (hβ : 1 < β)
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    (upperAlphaBetaTransform α β)^[n] x ∈ Set.Ioc (0 : ℝ) 1 :=
  (mapsTo_upperAlphaBetaTransform_Ioc hα0 hβ).iterate n hx
private noncomputable def upperAlphaBetaCoding (α β x : ℝ) (n : ℕ) :
    Fin (alphaBetaAlphabetSize α β) :=
  let d := Nat.ceil (β * (upperAlphaBetaTransform α β)^[n] x + α) - 1
  if hd : d < alphaBetaAlphabetSize α β then ⟨d, hd⟩ else 0

/-- The upper endpoint expansion $\underline{v}^{\alpha,\beta}$ generated by the orbit of $1$ under
`upperAlphaBetaTransform α β`. -/
noncomputable def upperExpansion (α β : ℝ) (n : ℕ) : Fin (alphaBetaAlphabetSize α β) :=
  let d := Nat.ceil (β * (upperAlphaBetaTransform α β)^[n] 1 + α) - 1
  if hd : d < alphaBetaAlphabetSize α β then ⟨d, hd⟩ else 0
theorem upperExpansion_def (α β : ℝ) (n : ℕ) :
    upperExpansion α β n =
      let d := Nat.ceil (β * (upperAlphaBetaTransform α β)^[n] 1 + α) - 1
      if hd : d < alphaBetaAlphabetSize α β then ⟨d, hd⟩ else 0 := rfl
private lemma shift_upperAlphaBetaCoding (α β x : ℝ) (m : ℕ) :
    shift m (upperAlphaBetaCoding α β x) =
      upperAlphaBetaCoding α β ((upperAlphaBetaTransform α β)^[m] x) := by
  ext n; simp only [shift_apply, upperAlphaBetaCoding, add_comm m n, Function.iterate_add_apply]
private lemma ceil_sub_one_orbit_bounds {x : ℝ} (hα0 : 0 ≤ α) (hβ : 1 < β)
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    1 ≤ Nat.ceil (β * (upperAlphaBetaTransform α β)^[n] x + α) ∧
      Nat.ceil (β * (upperAlphaBetaTransform α β)^[n] x + α) - 1 < alphaBetaAlphabetSize α β := by
  have hy := iterate_upperAlphaBetaTransform_mem_Ioc hα0 hβ hx n
  have h1 : 1 ≤ Nat.ceil (β * (upperAlphaBetaTransform α β)^[n] x + α) :=
    Nat.ceil_pos.mpr (by nlinarith [hy.1])
  have hle : Nat.ceil (β * (upperAlphaBetaTransform α β)^[n] x + α) ≤ alphaBetaAlphabetSize α β :=
    (Nat.ceil_mono (by nlinarith [hy.2])).trans (le_max_right _ _)
  exact ⟨h1, by omega⟩
private lemma val_upperAlphaBetaCoding {x : ℝ} (hα0 : 0 ≤ α) (hβ : 1 < β)
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    (upperAlphaBetaCoding α β x n : ℕ) =
      Nat.ceil (β * (upperAlphaBetaTransform α β)^[n] x + α) - 1 :=
  congrArg Fin.val (dite_eq_left (ceil_sub_one_orbit_bounds hα0 hβ hx n).2)

/-- Natural-number digit formula for `upperExpansion α β`. -/
theorem val_upperExpansion (hα0 : 0 ≤ α) (hβ : 1 < β) (n : ℕ) :
    (upperExpansion α β n : ℕ) = Nat.ceil (β * (upperAlphaBetaTransform α β)^[n] 1 + α) - 1 :=
  val_upperAlphaBetaCoding hα0 hβ ⟨zero_lt_one, le_rfl⟩ n

/-- For $\alpha \ge 0$ and $\beta > 1$, $v_0^{\alpha,\beta} = \lceil \alpha + \beta \rceil - 1$. -/
theorem val_upperExpansion_zero (hα0 : 0 ≤ α) (hβ : 1 < β) :
    (upperExpansion α β 0 : ℕ) = alphaBetaAlphabetSize α β - 1 := by
  rw [val_upperExpansion hα0 hβ 0, alphaBetaAlphabetSize_eq_ceil hα0 hβ]; simp [add_comm]
private lemma upperAlphaBetaTransform_iterate_succ_eq {x : ℝ} (hα0 : 0 ≤ α) (hβ : 1 < β)
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    β * (upperAlphaBetaTransform α β)^[n] x + α =
      ((upperAlphaBetaCoding α β x n : ℕ) : ℝ) + (upperAlphaBetaTransform α β)^[n + 1] x := by
  rw [Function.iterate_succ_apply', upperAlphaBetaTransform_def,
    val_upperAlphaBetaCoding hα0 hβ hx n,
    Nat.cast_sub (ceil_sub_one_orbit_bounds hα0 hβ hx n).1, Nat.cast_one]; ring

/-- Linear recurrence $\beta \widetilde{T}_{\alpha,\beta}^n(1) + \alpha = v_n^{\alpha,\beta} +
\widetilde{T}_{\alpha,\beta}^{n+1}(1)$. -/
theorem upperAlphaBetaTransform_one_iterate_succ_eq (hα0 : 0 ≤ α) (hβ : 1 < β) (n : ℕ) :
    β * (upperAlphaBetaTransform α β)^[n] 1 + α =
      ((upperExpansion α β n : ℕ) : ℝ) + (upperAlphaBetaTransform α β)^[n + 1] 1 :=
  upperAlphaBetaTransform_iterate_succ_eq hα0 hβ ⟨zero_lt_one, le_rfl⟩ n
private lemma eventually_floor_eq_nhdsWithin_Iio (α β z : ℝ) (hα0 : 0 ≤ α) (hβ : 1 < β)
    (hz : z ∈ Set.Ioc (0 : ℝ) 1) :
    ∀ᶠ y in 𝓝[<] z, ⌊β * y + α⌋ = ((Nat.ceil (β * z + α) - 1 : ℕ) : ℤ) ∧
      alphaBetaTransform α β y = β * (y - z) + upperAlphaBetaTransform α β z ∧
      alphaBetaTransform α β y < upperAlphaBetaTransform α β z := by
  have hβ0 : 0 < β := by linarith
  have hwpos : 0 < β * z + α := by nlinarith [hz.1]
  let d : ℕ := Nat.ceil (β * z + α) - 1
  have hd_cast : (d : ℝ) = (Nat.ceil (β * z + α) : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.ceil_pos.mpr hwpos), Nat.cast_one]
  have hd_lt : (d : ℝ) < β * z + α := by linarith [Nat.ceil_lt_add_one hwpos.le]
  have hd_le : β * z + α ≤ (d : ℝ) + 1 := by linarith [Nat.le_ceil (β * z + α)]
  have haz : max 0 (((d : ℝ) - α) / β) < z := max_lt hz.1 ((div_lt_iff₀ hβ0).mpr (by linarith))
  filter_upwards [Ioo_mem_nhdsWithin_Iio haz] with y ⟨hya, hyz⟩
  have hdy : ((d : ℝ) - α) / β < y := (le_max_right _ _).trans_lt hya
  rw [div_lt_iff₀ hβ0] at hdy
  have hfloor : ⌊β * y + α⌋ = (d : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; nlinarith⟩
  exact ⟨hfloor,
    by simp only [alphaBetaTransform_eq_sub_floor, hfloor, Int.cast_natCast,
      upperAlphaBetaTransform_def, ← hd_cast]; ring,
    by simp only [alphaBetaTransform_eq_sub_floor, hfloor, Int.cast_natCast,
      upperAlphaBetaTransform_def, ← hd_cast]; nlinarith⟩
private lemma tendsto_alphaBetaCoding_nhdsWithin_Iio {c : ℝ} (hα0 : 0 ≤ α) (hβ : 1 < β)
    (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    Tendsto (alphaBetaCoding α β) (𝓝[<] c) (𝓝 (upperAlphaBetaCoding α β c)) := by
  have hstep : ∀ {z : ℝ}, z ∈ Set.Ioc (0 : ℝ) 1 →
      Tendsto (alphaBetaTransform α β) (𝓝[<] z) (𝓝[<] (upperAlphaBetaTransform α β z)) := by
    intro z hz
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,
      (eventually_floor_eq_nhdsWithin_Iio α β z hα0 hβ hz).mono fun _ h ↦ h.2.2⟩
    have h1 : Continuous (fun y ↦ β * (y - z) + upperAlphaBetaTransform α β z) := by fun_prop
    have hcont : Tendsto (fun y ↦ β * (y - z) + upperAlphaBetaTransform α β z) (𝓝[<] z)
        (𝓝 (β * (z - z) + upperAlphaBetaTransform α β z)) :=
      (h1.continuousAt.tendsto : Tendsto _ (𝓝 z) _).mono_left nhdsWithin_le_nhds
    rw [sub_self, mul_zero, zero_add] at hcont
    exact hcont.congr'
      ((eventually_floor_eq_nhdsWithin_Iio α β z hα0 hβ hz).mono fun _ h ↦ h.2.1.symm)
  have hiter : ∀ n : ℕ, Tendsto (fun x ↦ (alphaBetaTransform α β)^[n] x) (𝓝[<] c)
      (𝓝[<] ((upperAlphaBetaTransform α β)^[n] c)) := fun n ↦ by
    induction n with
    | zero => exact tendsto_id
    | succ n ih =>
      simp_rw [Function.iterate_succ_apply']
      exact Tendsto.congr (fun _ ↦ rfl)
        ((hstep (iterate_upperAlphaBetaTransform_mem_Ioc hα0 hβ hc n)).comp ih)
  refine tendsto_pi_nhds.mpr fun n ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [(hiter n).eventually (eventually_floor_eq_nhdsWithin_Iio α β
    ((upperAlphaBetaTransform α β)^[n] c) hα0 hβ
    (iterate_upperAlphaBetaTransform_mem_Ioc hα0 hβ hc n))] with x hx
  simp only [alphaBetaCoding_def, upperAlphaBetaCoding, hx.1, Int.toNat_natCast]

/-- Left-limit characterization $\underline{v}^{\alpha,\beta} = \lim_{x \uparrow 1}
i_{\alpha,\beta}(x)$ in the product topology. -/
theorem tendsto_alphaBetaCoding_nhdsWithin_one (hα0 : 0 ≤ α) (hβ : 1 < β) :
    Tendsto (alphaBetaCoding α β) (𝓝[<] (1 : ℝ)) (𝓝 (upperExpansion α β)) :=
  tendsto_alphaBetaCoding_nhdsWithin_Iio hα0 hβ ⟨zero_lt_one, le_rfl⟩
private lemma upperAlphaBetaCoding_mem_alphaBetaShift {c : ℝ} (hα0 : 0 ≤ α) (hβ : 1 < β)
    (hc : c ∈ Set.Ioc (0 : ℝ) 1) : upperAlphaBetaCoding α β c ∈ alphaBetaShift α β := by
  have hne : (𝓝[<] c).NeBot := nhdsWithin_Iio_neBot le_rfl
  exact (alphaBetaShift α β).isClosed.mem_of_tendsto
    (tendsto_alphaBetaCoding_nhdsWithin_Iio hα0 hβ hc)
    (eventually_of_mem (Ioo_mem_nhdsWithin_Iio hc.1) fun _ hy ↦
      alphaBetaCoding_mem_alphaBetaShift α β ⟨hy.1.le, hy.2.trans_le hc.2⟩)

/-- The upper endpoint expansion $\underline{v}^{\alpha,\beta}$ belongs to $\Sigma_{\alpha,\beta}$
when $\alpha \ge 0$ and $\beta > 1$. -/
theorem upperExpansion_mem_alphaBetaShift (hα0 : 0 ≤ α) (hβ : 1 < β) :
    upperExpansion α β ∈ alphaBetaShift α β :=
  upperAlphaBetaCoding_mem_alphaBetaShift hα0 hβ ⟨zero_lt_one, le_rfl⟩

/-- Series expansion $\sum_{i=0}^\infty \frac{v_{m+i}^{\alpha,\beta} - \alpha}{\beta^{i+1}} =
\widetilde{T}_{\alpha,\beta}^m(1)$. -/
theorem hasSum_upperExpansion_shift (hα0 : 0 ≤ α) (hβ : 1 < β) (m : ℕ) :
    HasSum (fun i : ℕ ↦ (((upperExpansion α β (m + i) : ℕ) : ℝ) - α) / β ^ (i + 1))
      ((upperAlphaBetaTransform α β)^[m] 1) :=
  hasSum_of_linear_recurrence hβ (z := fun i ↦ (upperAlphaBetaTransform α β)^[m + i] 1)
    (fun i ↦ Ioc_subset_Icc_self
      (iterate_upperAlphaBetaTransform_mem_Ioc hα0 hβ ⟨zero_lt_one, le_rfl⟩ (m + i)))
    fun i ↦ by
      simpa only [Nat.add_assoc] using upperAlphaBetaTransform_one_iterate_succ_eq hα0 hβ (m + i)

/-- Series expansion $1 = \sum_{i=0}^\infty \frac{v_i^{\alpha,\beta} - \alpha}{\beta^{i+1}}$. -/
theorem hasSum_upperExpansion (hα0 : 0 ≤ α) (hβ : 1 < β) :
    HasSum (fun i : ℕ ↦ (((upperExpansion α β i : ℕ) : ℝ) - α) / β ^ (i + 1)) 1 := by
  simpa using hasSum_upperExpansion_shift hα0 hβ 0

/-- Orbit recognition criterion for `lowerExpansion`. -/
theorem lowerExpansion_eq_of_orbit (hα0 : 0 ≤ α) (hβ : 1 < β)
    {u : ℕ → ℕ} {x : ℕ → ℝ} (hx0 : x 0 = 0) (hx : ∀ n, x n ∈ Set.Ico (0 : ℝ) 1)
    (hrec : ∀ n, β * x n + α = (u n : ℝ) + x (n + 1)) :
    ∀ n, (alphaBetaTransform α β)^[n] 0 = x n ∧ (lowerExpansion α β n : ℕ) = u n := by
  have hfloor : ∀ n, ⌊β * x n + α⌋ = (u n : ℤ) := fun n ↦
    Int.floor_eq_iff.mpr ⟨by rw [hrec n, Int.cast_natCast]; linarith [(hx (n + 1)).1],
      by rw [hrec n, Int.cast_natCast]; linarith [(hx (n + 1)).2]⟩
  have horb : ∀ n, (alphaBetaTransform α β)^[n] 0 = x n := fun n ↦ by
    induction n with
    | zero => exact hx0.symm
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, alphaBetaTransform_eq_sub_floor, hfloor n,
        Int.cast_natCast, hrec n]; ring
  refine fun n ↦ ⟨horb n, ?_⟩
  have hcast := intCast_alphaBetaCoding hα0 hβ ⟨le_rfl, zero_lt_one⟩ n
  rw [horb n, hfloor n] at hcast; exact Int.ofNat.inj hcast

/-- Orbit recognition criterion for `upperExpansion`. -/
theorem upperExpansion_eq_of_orbit (hα0 : 0 ≤ α) (hβ : 1 < β)
    {v : ℕ → ℕ} {y : ℕ → ℝ} (hy0 : y 0 = 1) (hy : ∀ n, y n ∈ Set.Ioc (0 : ℝ) 1)
    (hrec : ∀ n, β * y n + α = (v n : ℝ) + y (n + 1)) :
    ∀ n, (upperAlphaBetaTransform α β)^[n] 1 = y n ∧ (upperExpansion α β n : ℕ) = v n := by
  have hceil : ∀ n, Nat.ceil (β * y n + α) = v n + 1 := fun n ↦
    (Nat.ceil_eq_iff (Nat.succ_ne_zero _)).mpr
      ⟨by simp only [Nat.succ_sub_one]; rw [hrec n]; linarith [(hy (n + 1)).1],
       by rw [hrec n]; push_cast; linarith [(hy (n + 1)).2]⟩
  have horb : ∀ n, (upperAlphaBetaTransform α β)^[n] 1 = y n := fun n ↦ by
    induction n with
    | zero => exact hy0.symm
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, upperAlphaBetaTransform_def, hceil n, hrec n]
      push_cast; ring
  exact fun n ↦ ⟨horb n, by rw [val_upperExpansion hα0 hβ n, horb n, hceil n, Nat.add_sub_cancel]⟩
end EndpointExpansions

section LexCharacterization
variable {α β : ℝ}

private lemma isClosed_toLex_bounds {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [LinearOrder A] (a : ℕ → A) :
    IsClosed {z : ℕ → A | toLex a ≤ toLex z} ∧ IsClosed {z : ℕ → A | toLex z ≤ toLex a} := by
  have hlt1 : {z : ℕ → A | toLex z < toLex a} =
      ⋃ i : ℕ, (⋂ j ∈ Finset.range i, (fun z : ℕ → A ↦ z j) ⁻¹' {a j}) ∩
        (fun z : ℕ → A ↦ z i) ⁻¹' Set.Iio (a i) := by
    ext z; simp only [Set.mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, Finset.mem_range,
      mem_preimage, mem_singleton_iff, mem_Iio]; rfl
  have hlt2 : {z : ℕ → A | toLex a < toLex z} =
      ⋃ i : ℕ, (⋂ j ∈ Finset.range i, (fun z : ℕ → A ↦ z j) ⁻¹' {a j}) ∩
        (fun z : ℕ → A ↦ z i) ⁻¹' Set.Ioi (a i) := by
    ext z; simp only [Set.mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, Finset.mem_range,
      mem_preimage, mem_singleton_iff, mem_Ioi]
    exact exists_congr fun _ ↦ and_congr
      (forall_congr' fun _ ↦ forall_congr' fun _ ↦ eq_comm) Iff.rfl
  refine ⟨?_, ?_⟩
  · rw [show {z : ℕ → A | toLex a ≤ toLex z} = {z | toLex z < toLex a}ᶜ by
      ext z; simp only [Set.mem_ofPred_eq, mem_compl_iff]; exact not_lt.symm,
      isClosed_compl_iff, hlt1]
    exact isOpen_iUnion fun i ↦ IsOpen.inter
      (isOpen_biInter_finset fun j _ ↦ (isOpen_discrete _).preimage (continuous_apply j))
      ((isOpen_discrete _).preimage (continuous_apply i))
  · rw [show {z : ℕ → A | toLex z ≤ toLex a} = {z | toLex a < toLex z}ᶜ by
      ext z; simp only [Set.mem_ofPred_eq, mem_compl_iff]; exact not_lt.symm,
      isClosed_compl_iff, hlt2]
    exact isOpen_iUnion fun i ↦ IsOpen.inter
      (isOpen_biInter_finset fun j _ ↦ (isOpen_discrete _).preimage (continuous_apply j))
      ((isOpen_discrete _).preimage (continuous_apply i))
private lemma toLex_shift_le_of_eq_lt {A : Type*} [LinearOrder A] {x y : ℕ → A} {m : ℕ}
    (hle : toLex x ≤ toLex y) (heq : ∀ j < m, x j = y j) :
    toLex (shift m x) ≤ toLex (shift m y) := by
  rcases hle.lt_or_eq with ⟨i, hi_eq, hi_lt⟩ | h_eq
  · have him : m ≤ i := by by_contra hlt_m; exact hi_lt.ne (heq i (Nat.lt_of_not_ge hlt_m))
    refine le_of_lt ⟨i - m, fun j hj ↦ hi_eq (m + j) (by omega), ?_⟩
    change x (m + (i - m)) < y (m + (i - m)); rwa [Nat.add_sub_cancel' him]
  · rw [toLex_inj.mp h_eq]
private lemma eq_lt_of_toLex_sandwich {A : Type*} [LinearOrder A] {x w y : ℕ → A} {m : ℕ}
    (hxw : toLex x ≤ toLex w) (hwy : toLex w ≤ toLex y) (hxy : ∀ j < m, x j = y j) :
    ∀ j < m, w j = x j := fun j hj ↦ by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have h1 : x j ≤ w j := Pi.apply_le_of_toLex hxw fun i hi ↦ (ih i hi (hi.trans hj)).symm
    have h2 : w j ≤ y j :=
      Pi.apply_le_of_toLex hwy fun i hi ↦ (ih i hi (hi.trans hj)).trans (hxy i (hi.trans hj))
    exact le_antisymm (h2.trans_eq (hxy j hj).symm) h1
private lemma eq_of_eq_lt_and_shift {A : Type*} {u v : ℕ → A} {m : ℕ}
    (hlt : ∀ j < m, u j = v j) (hsh : shift m u = shift m v) : u = v :=
  funext fun n ↦ (lt_or_ge n m).elim (hlt n) fun hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact congrFun hsh k
private lemma interior_cut_mem_alphaBetaShift {c : ℝ} (hα0 : 0 ≤ α) (hβ : 1 < β)
    (hcpos : 0 < c) (hclt1 : c < 1) {w : ℕ → Fin (alphaBetaAlphabetSize α β)}
    (hw : ∀ n : ℕ, toLex (lowerExpansion α β) ≤ toLex (shift n w) ∧
      toLex (shift n w) ≤ toLex (upperExpansion α β))
    (hzMinus_le : toLex (upperAlphaBetaCoding α β c) ≤ toLex w)
    (hw_le_zPlus : toLex w ≤ toLex (alphaBetaCoding α β c)) :
    w ∈ alphaBetaShift α β := by
  let zMinus := upperAlphaBetaCoding α β c; let zPlus := alphaBetaCoding α β c
  have hcIoc : c ∈ Set.Ioc (0 : ℝ) 1 := ⟨hcpos, hclt1.le⟩
  have hcIco : c ∈ Set.Ico (0 : ℝ) 1 := ⟨hcpos.le, hclt1⟩
  have hzMinus_mem := upperAlphaBetaCoding_mem_alphaBetaShift hα0 hβ hcIoc
  have hzPlus_mem := alphaBetaCoding_mem_alphaBetaShift α β hcIco
  classical
  by_cases hzz : zMinus = zPlus
  · have hzPlus_le : toLex zPlus ≤ toLex w := hzz ▸ (hzMinus_le : toLex zMinus ≤ toLex w)
    exact (toLex_inj.mp (le_antisymm hw_le_zPlus hzPlus_le)) ▸ hzPlus_mem
  · have hex : ∃ n, zMinus n ≠ zPlus n := Function.ne_iff.mp hzz
    let p := Nat.find hex
    have hp_ne : zMinus p ≠ zPlus p := Nat.find_spec hex
    have hp_eq : ∀ j < p, zMinus j = zPlus j := fun j hj ↦
      Decidable.not_not.mp (Nat.find_min hex hj)
    have horb_eq : ∀ j ≤ p,
        (upperAlphaBetaTransform α β)^[j] c = (alphaBetaTransform α β)^[j] c := fun j hj ↦ by
      induction j with
      | zero => rfl
      | succ j ih =>
        have hjlt : j < p := Nat.lt_of_succ_le hj
        have hrec1 := upperAlphaBetaTransform_iterate_succ_eq hα0 hβ hcIoc j
        have hrec2 := alphaBetaTransform_iterate_succ_eq hα0 hβ hcIco j
        have hdig : ((zMinus j : ℕ) : ℝ) = ((zPlus j : ℕ) : ℝ) := by
          exact_mod_cast congrArg Fin.val (hp_eq j hjlt)
        rw [ih hjlt.le] at hrec1; linarith
    let r := (alphaBetaTransform α β)^[p] c
    have hr_eq : (upperAlphaBetaTransform α β)^[p] c = r := horb_eq p le_rfl
    let ξ := β * r + α
    have hb_pos := hr_eq ▸ (ceil_sub_one_orbit_bounds hα0 hβ hcIoc p).1
    have ha_cast : ((zMinus p : ℕ) : ℝ) = (Nat.ceil ξ : ℝ) - 1 := by
      have ha_val : (zMinus p : ℕ) = Nat.ceil ξ - 1 := by
        simpa [zMinus, hr_eq, ξ] using val_upperAlphaBetaCoding hα0 hβ hcIoc p
      rw [ha_val, Nat.cast_sub hb_pos, Nat.cast_one]
    have hb_cast : ((zPlus p : ℕ) : ℝ) = (⌊ξ⌋ : ℝ) := realCast_alphaBetaCoding hα0 hβ hcIco p
    have hξ_pos : 0 < ξ := by
      nlinarith [hr_eq ▸ (iterate_upperAlphaBetaTransform_mem_Ioc hα0 hβ hcIoc p).1]
    have hab_lt1 : (zMinus p : ℕ) < (zPlus p : ℕ) + 1 := by
      exact_mod_cast (show ((zMinus p : ℕ) : ℝ) < ((zPlus p : ℕ) : ℝ) + 1 by
        linarith [Nat.ceil_lt_add_one hξ_pos.le, Int.lt_floor_add_one ξ])
    have hba_le1 : (zPlus p : ℕ) ≤ (zMinus p : ℕ) + 1 := by
      exact_mod_cast (show ((zPlus p : ℕ) : ℝ) ≤ ((zMinus p : ℕ) : ℝ) + 1 by
        linarith [Int.floor_le ξ, Nat.le_ceil ξ])
    have hab_ne : (zMinus p : ℕ) ≠ (zPlus p : ℕ) := fun h ↦ hp_ne (Fin.ext h)
    have hsucc_dig : (zPlus p : ℕ) = (zMinus p : ℕ) + 1 := by omega
    have hadd1 : ((zMinus p : ℕ) : ℝ) + 1 = ((zPlus p : ℕ) : ℝ) := by exact_mod_cast hsucc_dig.symm
    have hξ_eq : ξ = ((zPlus p : ℕ) : ℝ) := by linarith [Int.floor_le ξ, Nat.le_ceil ξ]
    have horb_plus : (alphaBetaTransform α β)^[p + 1] c = 0 := by
      linarith [alphaBetaTransform_iterate_succ_eq hα0 hβ hcIco p, hξ_eq]
    have horb_minus : (upperAlphaBetaTransform α β)^[p + 1] c = 1 := by
      have hrec := upperAlphaBetaTransform_iterate_succ_eq hα0 hβ hcIoc p
      rw [hr_eq] at hrec; linarith [hξ_eq]
    have hshift_plus : shift (p + 1) zPlus = lowerExpansion α β := by
      rw [shift_alphaBetaCoding, horb_plus, lowerExpansion_def]
    have hshift_minus : shift (p + 1) zMinus = upperExpansion α β := by
      rw [shift_upperAlphaBetaCoding, horb_minus]; rfl
    have hw_prefix := eq_lt_of_toLex_sandwich hzMinus_le hw_le_zPlus hp_eq
    have hwp_ge : (zMinus p : ℕ) ≤ (w p : ℕ) := Fin.le_def.mp <|
      Pi.apply_le_of_toLex hzMinus_le fun j hj ↦ (hw_prefix j hj).symm
    have hwp_le : (w p : ℕ) ≤ (zPlus p : ℕ) := Fin.le_def.mp <|
      Pi.apply_le_of_toLex hw_le_zPlus fun j hj ↦ (hw_prefix j hj).trans (hp_eq j hj)
    rcases (show (w p : ℕ) = (zMinus p : ℕ) ∨ (w p : ℕ) = (zPlus p : ℕ) by omega) with h | h
    · have heq_p1 : ∀ j < p + 1, zMinus j = w j := fun j hj ↦
        (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (fun hlt ↦ (hw_prefix j hlt).symm)
          (fun hjp ↦ hjp ▸ (Fin.ext h).symm)
      have hsh_eq : shift (p + 1) w = shift (p + 1) zMinus :=
        (toLex_inj.mp (le_antisymm (hw (p + 1)).2
          (hshift_minus ▸ toLex_shift_le_of_eq_lt hzMinus_le heq_p1))).trans hshift_minus.symm
      exact (eq_of_eq_lt_and_shift (fun j hj ↦ (heq_p1 j hj).symm) hsh_eq) ▸ hzMinus_mem
    · have heq_p1 : ∀ j < p + 1, w j = zPlus j := fun j hj ↦
        (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (fun hlt ↦ (hw_prefix j hlt).trans (hp_eq j hlt))
          (fun hjp ↦ hjp ▸ Fin.ext h)
      have hsh_eq : shift (p + 1) w = shift (p + 1) zPlus :=
        (toLex_inj.mp (le_antisymm (hshift_plus ▸ toLex_shift_le_of_eq_lt hw_le_zPlus heq_p1)
          (hw (p + 1)).1)).trans hshift_plus.symm
      exact (eq_of_eq_lt_and_shift heq_p1 hsh_eq) ▸ hzPlus_mem

/-- **Lexicographic interval characterization of the $(\alpha,\beta)$-shift**: for $\alpha \ge 0$
and $\beta > 1$, $\Sigma_{\alpha,\beta} = \{x \in A^{\mathbb{N}} : \forall n \in \mathbb{N},\
\underline{u}^{\alpha,\beta} \preceq \sigma^n(x) \preceq \underline{v}^{\alpha,\beta}\}$. -/
theorem carrier_alphaBetaShift_eq_lex_interval (hα0 : 0 ≤ α) (hβ : 1 < β) :
    (alphaBetaShift α β : Set (ℕ → Fin (alphaBetaAlphabetSize α β))) =
      {x | ∀ n : ℕ, toLex (lowerExpansion α β) ≤ toLex (shift n x) ∧
        toLex (shift n x) ≤ toLex (upperExpansion α β)} := by
  let k := alphaBetaAlphabetSize α β
  have hclosed : IsClosed {x : ℕ → Fin k | ∀ n : ℕ,
      toLex (lowerExpansion α β) ≤ toLex (shift n x) ∧
      toLex (shift n x) ≤ toLex (upperExpansion α β)} := by
    rw [show {x : ℕ → Fin k | ∀ n : ℕ, toLex (lowerExpansion α β) ≤ toLex (shift n x) ∧
        toLex (shift n x) ≤ toLex (upperExpansion α β)} =
        ⋂ n : ℕ, (shift n) ⁻¹' ({z | toLex (lowerExpansion α β) ≤ toLex z} ∩
          {z | toLex z ≤ toLex (upperExpansion α β)}) by
      ext x; simp only [Set.mem_ofPred_eq, mem_iInter, mem_preimage, mem_inter_iff]]
    exact isClosed_iInter fun n ↦
      ((isClosed_toLex_bounds _).1.inter (isClosed_toLex_bounds _).2).preimage (continuous_shift n)
  refine Subset.antisymm ?_ ?_
  · rw [carrier_alphaBetaShift_eq_closure_Ico]; refine closure_minimal ?_ hclosed
    rintro _ ⟨x, hx, rfl⟩ n; rw [shift_alphaBetaCoding]
    have hy := iterate_alphaBetaTransform_mem_Ico α β hx n
    refine ⟨(toLex_alphaBetaCoding_le_iff hα0 hβ ⟨le_rfl, zero_lt_one⟩ hy).mpr hy.1, ?_⟩
    have hne : (𝓝[<] (1 : ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
    exact (isClosed_toLex_bounds _).1.mem_of_tendsto
      (tendsto_alphaBetaCoding_nhdsWithin_one hα0 hβ)
      (eventually_of_mem (Ioo_mem_nhdsWithin_Iio hy.2) fun z hz ↦
        (toLex_alphaBetaCoding_le_iff hα0 hβ hy ⟨hy.1.trans hz.1.le, hz.2⟩).mpr hz.1.le)
  · intro w hw
    have hw0L : toLex (lowerExpansion α β) ≤ toLex w := by simpa using (hw 0).1
    have hw0R : toLex w ≤ toLex (upperExpansion α β) := by simpa using (hw 0).2
    let S : Set ℝ := {x ∈ Set.Ico (0 : ℝ) 1 | toLex (alphaBetaCoding α β x) ≤ toLex w}
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_lt_one⟩, hw0L⟩
    have hbdd : BddAbove S := ⟨1, fun _ hx ↦ hx.1.2.le⟩
    let c : ℝ := sSup S
    have hc0 : 0 ≤ c := le_csSup hbdd h0S
    have hc1 : c ≤ 1 := csSup_le ⟨0, h0S⟩ fun _ hx ↦ hx.1.2.le
    have hlt_c : ∀ x ∈ Set.Ico (0 : ℝ) 1, x < c → toLex (alphaBetaCoding α β x) ≤ toLex w := by
      intro x hx hxc; obtain ⟨y, hyS, hxy⟩ := (lt_csSup_iff hbdd ⟨0, h0S⟩).mp hxc
      exact ((toLex_alphaBetaCoding_le_iff hα0 hβ hx hyS.1).mpr hxy.le).trans hyS.2
    have hgt_c : ∀ x ∈ Set.Ico (0 : ℝ) 1, c < x → toLex w ≤ toLex (alphaBetaCoding α β x) := by
      intro x hx hcx; by_contra hnot; exact (le_csSup hbdd ⟨hx, (not_le.mp hnot).le⟩).not_gt hcx
    rcases hc1.eq_or_lt with hceq1 | hclt1
    · have hne : (𝓝[<] (1 : ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
      have hle : toLex (upperExpansion α β) ≤ toLex w :=
        (isClosed_toLex_bounds w).2.mem_of_tendsto (tendsto_alphaBetaCoding_nhdsWithin_one hα0 hβ)
          (eventually_of_mem (Ioo_mem_nhdsWithin_Iio zero_lt_one) fun x hx ↦
            hlt_c x ⟨hx.1.le, hx.2⟩ (hceq1 ▸ hx.2))
      exact (toLex_inj.mp (le_antisymm hw0R hle)) ▸ upperExpansion_mem_alphaBetaShift hα0 hβ
    · rcases hc0.eq_or_lt with hceq0 | hcpos
      · have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
        have hle : toLex w ≤ toLex (lowerExpansion α β) :=
          (isClosed_toLex_bounds w).1.mem_of_tendsto (tendsto_alphaBetaCoding_nhdsWithin_Ioi hβ)
            (eventually_of_mem (Ioo_mem_nhdsWithin_Ioi zero_lt_one) fun x hx ↦
              hgt_c x ⟨hx.1.le, hx.2⟩ (hceq0 ▸ hx.1))
        exact (toLex_inj.mp (le_antisymm hle hw0L)) ▸ lowerExpansion_mem_alphaBetaShift α β
      · have hneL : (𝓝[<] c).NeBot := nhdsWithin_Iio_neBot le_rfl
        have hneR : (𝓝[>] c).NeBot := nhdsWithin_Ioi_neBot le_rfl
        exact interior_cut_mem_alphaBetaShift hα0 hβ hcpos hclt1 hw
          ((isClosed_toLex_bounds w).2.mem_of_tendsto
            (tendsto_alphaBetaCoding_nhdsWithin_Iio hα0 hβ ⟨hcpos, hclt1.le⟩)
            (eventually_of_mem (Ioo_mem_nhdsWithin_Iio hcpos) fun x hx ↦
              hlt_c x ⟨hx.1.le, hx.2.trans hclt1⟩ hx.2))
          ((isClosed_toLex_bounds w).1.mem_of_tendsto (tendsto_alphaBetaCoding_nhdsWithin_Ioi hβ)
            (eventually_of_mem (Ioo_mem_nhdsWithin_Ioi hclt1) fun x hx ↦
              hgt_c x ⟨hcpos.le.trans hx.1.le, hx.2⟩ hx.1))

/-- Shift-order inequalities $\underline{u}^{\alpha,\beta} \preceq \sigma^n(\underline{u}^{\alpha,
\beta}) \preceq \underline{v}^{\alpha,\beta}$ for all $n \in \mathbb{N}$. -/
theorem lowerExpansion_shift_mem_lex_interval (hα0 : 0 ≤ α) (hβ : 1 < β) (n : ℕ) :
    toLex (lowerExpansion α β) ≤ toLex (shift n (lowerExpansion α β)) ∧
      toLex (shift n (lowerExpansion α β)) ≤ toLex (upperExpansion α β) := by
  have hmem : lowerExpansion α β ∈ (alphaBetaShift α β : Set _) :=
    lowerExpansion_mem_alphaBetaShift α β
  rw [carrier_alphaBetaShift_eq_lex_interval hα0 hβ] at hmem; exact hmem n

/-- Shift-order inequalities $\underline{u}^{\alpha,\beta} \preceq \sigma^n(\underline{v}^{\alpha,
\beta}) \preceq \underline{v}^{\alpha,\beta}$ for all $n \in \mathbb{N}$. -/
theorem upperExpansion_shift_mem_lex_interval (hα0 : 0 ≤ α) (hβ : 1 < β) (n : ℕ) :
    toLex (lowerExpansion α β) ≤ toLex (shift n (upperExpansion α β)) ∧
      toLex (shift n (upperExpansion α β)) ≤ toLex (upperExpansion α β) := by
  have hmem : upperExpansion α β ∈ (alphaBetaShift α β : Set _) :=
    upperExpansion_mem_alphaBetaShift hα0 hβ
  rw [carrier_alphaBetaShift_eq_lex_interval hα0 hβ] at hmem; exact hmem n
end LexCharacterization

/-! ### Cylinder interval structure on $[0, 1)$ -/

section CodingCylinders
variable {α β : ℝ}

/-- The real cylinder preimage $\{x \in [0, 1) : i_{\alpha,\beta}(x)_0 \cdots
i_{\alpha,\beta}(x)_{|w|-1} = w\}$ of a word `w`. -/
def codingCylinder (α β : ℝ) (w : List (Fin (alphaBetaAlphabetSize α β))) : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) 1 | ∀ r (hr : r < w.length), alphaBetaCoding α β x r = w[r]}
theorem codingCylinder_def (α β : ℝ) (w : List (Fin (alphaBetaAlphabetSize α β))) :
    codingCylinder α β w =
      {x ∈ Set.Ico (0 : ℝ) 1 | ∀ r (hr : r < w.length), alphaBetaCoding α β x r = w[r]} := rfl
@[simp, grind =] theorem mem_codingCylinder_iff {x : ℝ}
    {w : List (Fin (alphaBetaAlphabetSize α β))} : x ∈ codingCylinder α β w ↔
      x ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ r (hr : r < w.length), alphaBetaCoding α β x r = w[r] := Iff.rfl

/-- `x ∈ codingCylinder α β w` iff `x ∈ [0, 1)` and `alphaBetaCoding α β x ∈ wordCylinder w`. -/
theorem mem_codingCylinder_iff_wordCylinder {x : ℝ} {w : List (Fin (alphaBetaAlphabetSize α β))} :
    x ∈ codingCylinder α β w ↔
      x ∈ Set.Ico (0 : ℝ) 1 ∧ alphaBetaCoding α β x ∈ PiNat.wordCylinder w := by
  rw [mem_codingCylinder_iff, PiNat.mem_wordCylinder_iff]
@[simp] theorem codingCylinder_nil (α β : ℝ) : codingCylinder α β [] = Set.Ico (0 : ℝ) 1 := by
  ext x; simp

/-- Extending `w` by a single digit `d` intersects `codingCylinder α β w` with the `|w|`-th
preimage of `alphaBetaInterval α β d`. -/
theorem mem_codingCylinder_append_singleton_iff {x : ℝ} (hα0 : 0 ≤ α) (hβ : 1 < β)
    (w : List (Fin (alphaBetaAlphabetSize α β))) (d : Fin (alphaBetaAlphabetSize α β)) :
    x ∈ codingCylinder α β (w ++ [d]) ↔
      x ∈ codingCylinder α β w ∧
        (alphaBetaTransform α β)^[w.length] x ∈ alphaBetaInterval α β d := by
  rw [mem_codingCylinder_iff, mem_codingCylinder_iff]
  refine ⟨fun ⟨hx, hw⟩ ↦ ⟨⟨hx, fun r hr ↦ ?_⟩, ?_⟩, fun ⟨⟨hx, hw⟩, hd⟩ ↦ ⟨hx, fun r hr ↦ ?_⟩⟩
  · have h1 := hw r (by simp; omega); rwa [List.getElem_append_left hr] at h1
  · rw [← alphaBetaCoding_eq_iff_mem_alphaBetaInterval hα0 hβ hx w.length d]
    simpa using hw w.length (by simp)
  · rw [List.length_append, List.length_singleton] at hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · rw [List.getElem_append_left hlt, hw r hlt]
    · simp [(alphaBetaCoding_eq_iff_mem_alphaBetaInterval hα0 hβ hx w.length d).mpr hd]

/-- A word `w` belongs to `subshiftLanguage (alphaBetaShift α β)` iff `w ≠ []` and
`codingCylinder α β w` is nonempty. -/
theorem mem_subshiftLanguage_alphaBetaShift_iff (α β : ℝ)
    {w : List (Fin (alphaBetaAlphabetSize α β))} :
    w ∈ subshiftLanguage (alphaBetaShift α β) ↔ w ≠ [] ∧ (codingCylinder α β w).Nonempty := by
  rw [mem_subshiftLanguage_iff, nonempty_subshiftWordCylinder_iff,
    carrier_alphaBetaShift_eq_closure_Ico]
  refine and_congr_right' ⟨fun ⟨y, hycl, hycyl⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨_, ⟨hzcyl, x, hxIco, rfl⟩⟩ :=
      mem_closure_iff.mp hycl (PiNat.wordCylinder w) (PiNat.isOpen_wordCylinder w) hycyl
    exact ⟨x, mem_codingCylinder_iff_wordCylinder.mpr ⟨hxIco, hzcyl⟩⟩
  · rw [mem_codingCylinder_iff_wordCylinder] at hx
    exact ⟨alphaBetaCoding α β x, subset_closure (mem_image_of_mem _ hx.1), hx.2⟩
private lemma image_Ico_of_affine {f : ℝ → ℝ} {a b m c d : ℝ} (hm : 0 < m)
    (hd : d = m * (b - a) + c) (hf : ∀ x ∈ Set.Ico a b, f x = m * (x - a) + c) :
    f '' Set.Ico a b = Set.Ico c d := by
  ext y; simp only [mem_image, Set.mem_Ico]
  refine ⟨fun ⟨x, ⟨hxa, hxb⟩, hxy⟩ ↦ ?_, fun ⟨hy1, hy2⟩ ↦ ?_⟩
  · rw [← hxy, hf x ⟨hxa, hxb⟩, hd]; exact ⟨by nlinarith, by nlinarith⟩
  · let x := a + (y - c) / m
    have hx : x ∈ Set.Ico a b :=
      ⟨by linarith [div_nonneg (show 0 ≤ y - c by linarith) hm.le],
       by linarith [(div_lt_iff₀ hm).mpr (show y - c < (b - a) * m by linarith [hd])]⟩
    exact ⟨x, hx, by rw [hf x hx]; dsimp [x]; field_simp [hm.ne']; ring⟩

/-- **Affine interval structure of $(\alpha,\beta)$-coding cylinders**: every nonempty
`codingCylinder α β w` is a half-open interval $[a, b) \subseteq [0, 1)$ on which
`T_{\alpha,\beta}^{|w|}` acts affinely with slope $\beta^{|w|}$, mapping $[a, b)$ onto
$[T_{\alpha,\beta}^p(0), \widetilde{T}_{\alpha,\beta}^q(1))$ for some $p, q \in \mathbb{N}$. -/
theorem codingCylinder_eq_Ico_and_image (hα0 : 0 ≤ α) (hβ : 1 < β)
    (w : List (Fin (alphaBetaAlphabetSize α β))) (hne : (codingCylinder α β w).Nonempty) :
    ∃ (a b : ℝ) (p q : ℕ),
      0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ codingCylinder α β w = Set.Ico a b ∧
      (alphaBetaTransform α β)^[w.length] a = (alphaBetaTransform α β)^[p] 0 ∧
      (upperAlphaBetaTransform α β)^[q] 1 =
        β ^ w.length * (b - a) + (alphaBetaTransform α β)^[p] 0 ∧
      (∀ x ∈ Set.Ico a b,
        (alphaBetaTransform α β)^[w.length] x =
          β ^ w.length * (x - a) + (alphaBetaTransform α β)^[p] 0) ∧
      (alphaBetaTransform α β)^[w.length] '' codingCylinder α β w =
        Set.Ico ((alphaBetaTransform α β)^[p] 0) ((upperAlphaBetaTransform α β)^[q] 1) := by
  have hβ0 : 0 < β := by linarith
  induction w using List.reverseRecOn with
  | nil =>
    exact ⟨0, 1, 0, 0, le_rfl, zero_lt_one, le_rfl, codingCylinder_nil α β, rfl, by simp,
      fun _ _ ↦ by simp, by simp⟩
  | append_singleton w d ih =>
    rcases hne with ⟨x₀, hx₀⟩
    obtain ⟨a, b, p, q, ha0, _, hb1, hcyl, _, hb_eq, haff, _⟩ :=
      ih ⟨x₀, ((mem_codingCylinder_append_singleton_iff hα0 hβ w d).mp hx₀).1⟩
    let n := w.length; have hpow : 0 < β ^ n := pow_pos hβ0 n
    let L := (alphaBetaTransform α β)^[p] 0; let R := (upperAlphaBetaTransform α β)^[q] 1
    let ld := ((d.1 : ℝ) - α) / β; let rd := ((d.1 : ℝ) + 1 - α) / β
    let L' := max L ld; let R' := min R rd
    let a' := a + (L' - L) / β ^ n; let b' := a + (R' - L) / β ^ n
    have ha'_ge_a : a ≤ a' := by
      have h0 : 0 ≤ (L' - L) / β ^ n := div_nonneg (sub_nonneg.mpr (le_max_left L ld)) hpow.le
      change a ≤ a + (L' - L) / β ^ n; linarith
    have hb'_le_b : b' ≤ b := by
      have h0 : (R' - L) / β ^ n ≤ b - a :=
        (div_le_iff₀ hpow).mpr (show R' - L ≤ (b - a) * β ^ n by linarith [min_le_left R rd, hb_eq])
      change a + (R' - L) / β ^ n ≤ b; linarith
    have hcyl' : codingCylinder α β (w ++ [d]) = Set.Ico a' b' := by
      ext x; rw [mem_codingCylinder_append_singleton_iff hα0 hβ w d, hcyl]
      refine ⟨fun ⟨hxab, hxd⟩ ↦ ?_, fun hx' ↦ ?_⟩
      · have hyIco :=
          iterate_alphaBetaTransform_mem_Ico α β ⟨ha0.trans hxab.1, hxab.2.trans_le hb1⟩ n
        have hfl := Int.floor_eq_iff.mp ((mem_alphaBetaInterval_iff_floor_eq hα0 hβ hyIco d).mp hxd)
        rw [Int.cast_natCast, haff x hxab] at hfl
        change (d.1 : ℝ) ≤ β * (β ^ n * (x - a) + L) + α ∧
          β * (β ^ n * (x - a) + L) + α < (d.1 : ℝ) + 1 at hfl
        have hbR : R = β ^ n * (b - a) + L := hb_eq
        have hL1 : L' ≤ β ^ n * (x - a) + L := max_le (by nlinarith [hxab.1])
          ((div_le_iff₀ hβ0).mpr (by nlinarith [hfl.1]))
        have hR1 : β ^ n * (x - a) + L < R' := lt_min (by nlinarith [hbR, hxab.2])
          ((lt_div_iff₀ hβ0).mpr (by nlinarith [hfl.2]))
        have hd1 : (L' - L) / β ^ n ≤ x - a :=
          (div_le_iff₀ hpow).mpr (by nlinarith)
        have hd2 : x - a < (R' - L) / β ^ n :=
          (lt_div_iff₀ hpow).mpr (by nlinarith)
        change a + (L' - L) / β ^ n ≤ x ∧ x < a + (R' - L) / β ^ n
        exact ⟨by linarith, by linarith⟩
      · have hxab : x ∈ Set.Ico a b := ⟨ha'_ge_a.trans hx'.1, hx'.2.trans_le hb'_le_b⟩
        have hyIco :=
          iterate_alphaBetaTransform_mem_Ico α β ⟨ha0.trans hxab.1, hxab.2.trans_le hb1⟩ n
        refine ⟨hxab, ?_⟩
        rw [mem_alphaBetaInterval_iff_floor_eq hα0 hβ hyIco d, Int.floor_eq_iff, Int.cast_natCast,
          haff x hxab]
        have hx1 : a + (L' - L) / β ^ n ≤ x := hx'.1
        have hx2 : x < a + (R' - L) / β ^ n := hx'.2
        have h1 : L' - L ≤ (x - a) * β ^ n := (div_le_iff₀ hpow).mp (by linarith)
        have h2 : (x - a) * β ^ n < R' - L := (lt_div_iff₀ hpow).mp (by linarith)
        have hld : ld ≤ β ^ n * (x - a) + L := (le_max_right L ld).trans (by nlinarith)
        have hrd : β ^ n * (x - a) + L < rd :=
          (show β ^ n * (x - a) + L < R' by nlinarith).trans_le (min_le_right R rd)
        rw [div_le_iff₀ hβ0] at hld; rw [lt_div_iff₀ hβ0] at hrd
        exact ⟨by linarith, by linarith⟩
    have ha'b' : a' < b' := Set.nonempty_Ico.mp (hcyl' ▸ ⟨x₀, hx₀⟩)
    have hL'R' : L' < R' := by
      have hdiv : (L' - L) / β ^ n < (R' - L) / β ^ n := by
        change a + (L' - L) / β ^ n < a + (R' - L) / β ^ n at ha'b'; linarith
      linarith [(div_lt_div_iff_of_pos_right hpow).mp hdiv]
    have hstep_aff : ∀ x ∈ Set.Ico a' b',
        (alphaBetaTransform α β)^[n + 1] x =
          β ^ (n + 1) * (x - a') + (β * L' + α - (d.1 : ℝ)) := fun x hx' ↦ by
      have hxab : x ∈ Set.Ico a b := ⟨ha'_ge_a.trans hx'.1, hx'.2.trans_le hb'_le_b⟩
      have hyIco := iterate_alphaBetaTransform_mem_Ico α β ⟨ha0.trans hxab.1, hxab.2.trans_le hb1⟩ n
      have hxd := ((mem_codingCylinder_append_singleton_iff hα0 hβ w d).mp (hcyl' ▸ hx')).2
      have hfl := (mem_alphaBetaInterval_iff_floor_eq hα0 hβ hyIco d).mp hxd
      rw [Function.iterate_succ_apply', alphaBetaTransform_eq_sub_floor, hfl, Int.cast_natCast,
        haff x hxab]
      have ha'_rel : β ^ n * (a' - a) = L' - L := by dsimp [a']; field_simp [hpow.ne']; ring
      calc
        β * (β ^ n * (x - a) + L) + α - (d.1 : ℝ)
            = β * (β ^ n * (x - a') + β ^ n * (a' - a) + L) + α - (d.1 : ℝ) := by ring
        _ = β ^ (n + 1) * (x - a') + (β * L' + α - (d.1 : ℝ)) := by rw [ha'_rel, pow_succ']; ring
    have hp_choice : ∃ p' : ℕ, (alphaBetaTransform α β)^[p'] 0 = β * L' + α - (d.1 : ℝ) := by
      rcases le_or_gt L ld with hLld | hldL
      · refine ⟨0, ?_⟩
        dsimp only [L']; rw [max_eq_right hLld]; dsimp [ld]; field_simp [hβ0.ne']; ring
      · refine ⟨p + 1, ?_⟩
        have hL' : L' = L := max_eq_left hldL.le
        have hLrd : L < rd := (hL' ▸ hL'R').trans_le (min_le_right R rd)
        rw [div_lt_iff₀ hβ0] at hldL; rw [lt_div_iff₀ hβ0] at hLrd
        have hfl : ⌊β * L + α⌋ = (d.1 : ℤ) :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        rw [Function.iterate_succ_apply', alphaBetaTransform_eq_sub_floor, hL', hfl,
          Int.cast_natCast]
    have hq_choice : ∃ q' : ℕ,
        (upperAlphaBetaTransform α β)^[q'] 1 = β * R' + α - (d.1 : ℝ) := by
      rcases le_or_gt rd R with hrdR | hRrd
      · refine ⟨0, ?_⟩
        dsimp only [R']; rw [min_eq_right hrdR]; dsimp [rd]; field_simp [hβ0.ne']; ring
      · refine ⟨q + 1, ?_⟩
        have hR' : R' = R := min_eq_left hRrd.le
        have hldR : ld < R := (le_max_right L ld).trans_lt (hR' ▸ hL'R')
        rw [div_lt_iff₀ hβ0] at hldR; rw [lt_div_iff₀ hβ0] at hRrd
        have hceil : Nat.ceil (β * R + α) = d.1 + 1 :=
          (Nat.ceil_eq_iff (Nat.succ_ne_zero _)).mpr
            ⟨by simp only [Nat.succ_sub_one]; linarith, by push_cast; linarith⟩
        rw [Function.iterate_succ_apply', upperAlphaBetaTransform_def, hR', hceil]; push_cast; ring
    obtain ⟨p', hp'⟩ := hp_choice; obtain ⟨q', hq'⟩ := hq_choice
    have hlen : (w ++ [d]).length = n + 1 := by rw [List.length_append, List.length_singleton]
    have hb_eq' : (upperAlphaBetaTransform α β)^[q'] 1 =
        β ^ (n + 1) * (b' - a') + (alphaBetaTransform α β)^[p'] 0 := by
      rw [hq', hp']
      have hb'a' : β ^ n * (b' - a') = R' - L' := by dsimp [a', b']; field_simp [hpow.ne']; ring
      calc
        β * R' + α - (d.1 : ℝ) = β * (R' - L') + (β * L' + α - (d.1 : ℝ)) := by ring
        _ = β ^ (n + 1) * (b' - a') + (β * L' + α - (d.1 : ℝ)) := by rw [← hb'a', pow_succ']; ring
    have haff' : ∀ x ∈ Set.Ico a' b', (alphaBetaTransform α β)^[n + 1] x =
        β ^ (n + 1) * (x - a') + (alphaBetaTransform α β)^[p'] 0 := fun x hx' ↦ by
      rw [hstep_aff x hx', hp']
    refine ⟨a', b', p', q', ha0.trans ha'_ge_a, ha'b', hb'_le_b.trans hb1, hcyl', ?_, ?_, ?_, ?_⟩
    · rw [hlen, haff' a' ⟨le_rfl, ha'b'⟩]; ring
    · rwa [hlen]
    · intro x hx'; rw [hlen, haff' x hx']
    · rw [hcyl', hlen]
      exact image_Ico_of_affine (pow_pos hβ0 (n + 1)) hb_eq' haff'

/-- Full-cylinder prepending property: if `T_{\alpha,\beta}^{|u|}` maps `codingCylinder α β u` onto
$[0, 1)$, then prepending `u` preserves membership in `alphaBetaShift α β`. -/
theorem prependWord_mem_alphaBetaShift_of_image_codingCylinder
    {u : List (Fin (alphaBetaAlphabetSize α β))}
    (himg : (alphaBetaTransform α β)^[u.length] '' codingCylinder α β u = Set.Ico (0 : ℝ) 1)
    {y : ℕ → Fin (alphaBetaAlphabetSize α β)} (hy : y ∈ alphaBetaShift α β) :
    PiNat.prependWord u y ∈ alphaBetaShift α β := by
  have hmaps : MapsTo (PiNat.prependWord u) (alphaBetaCoding α β '' Set.Ico (0 : ℝ) 1)
      (alphaBetaShift α β : Set (ℕ → Fin (alphaBetaAlphabetSize α β))) := by
    rintro _ ⟨z, hzIco, rfl⟩
    obtain ⟨x, hxcyl, hxz⟩ := himg.symm.subset hzIco
    have hx_eq : PiNat.prependWord u (alphaBetaCoding α β z) = alphaBetaCoding α β x := by
      rw [← hxz, ← shift_alphaBetaCoding]
      exact PiNat.prependWord_eq_self (mem_codingCylinder_iff.mp hxcyl).2
    rw [hx_eq]; exact alphaBetaCoding_mem_alphaBetaShift α β (mem_codingCylinder_iff.mp hxcyl).1
  exact (alphaBetaShift α β).isClosed.closure_subset
    ((hmaps.closure (PiNat.continuous_prependWord u)) hy)
end CodingCylinders

end Papers.arxiv_2403_14230
