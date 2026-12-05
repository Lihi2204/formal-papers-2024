module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Andrews, Steffen Lempp, Alberto
   Marcone, Joseph S. Miller, Manlio Valenti, "A jump operator on the Weihrauch degrees",
   arXiv:2402.13163, https://arxiv.org/abs/2402.13163v2, DOI:
   https://doi.org/10.1177/22113568241309768. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.ComputableAnalysis.Omniscience.Parallelization
public import Papers.arxiv_2402_13163.AbstractJump

/-!
# Computable Reduction from Ill-Founded Linear Orders to Jump Partial Orders

This module formalizes the computable reduction $F : \mathrm{LO} \to \mathrm{PO}_0$ characterizing
ill-founded countable linear orders by existence of an abstract jump operator from Section 5 of
Uri Andrews, Steffen Lempp, Alberto Marcone, Joseph S. Miller, and Manlio Valenti, *A jump
operator on the Weihrauch degrees* (`arXiv:2402.13163v2`), under standard Lean axioms:

- Test poset $F(L) = 1 + \sum_{x \in L^*} (2 \times \omega)$ (`JumpTestPoset L`) and abstract
  characterization `not_wellFounded_lt_iff_exists_isJumpOperator_jumpTestPoset`.
- Characteristic-function encodings `IsCodedPartialOrder`, `IsCodedNoMaxPartialOrder`,
  `IsCodedLinearOrder`, and `CodedOrder`, together with the Type-2 computable reduction
  `jumpTestCodeMap` (`isType2Computable_jumpTestCodeMap`,
  `isCodedNoMaxPartialOrder_jumpTestCodeMap`, `codedJumpTestOrderIso`,
  `not_wellFounded_iff_exists_isJumpOperator_jumpTestCodeMap`) and witnesses `natLeCode`,
  `natGeCode`.

## Main declarations

- `Papers.arxiv_2402_13163.JumpTestPoset`,
  `Papers.arxiv_2402_13163.not_wellFounded_lt_iff_exists_isJumpOperator_jumpTestPoset`.
- `Papers.arxiv_2402_13163.IsCodedPartialOrder`,
  `Papers.arxiv_2402_13163.IsCodedNoMaxPartialOrder`,
  `Papers.arxiv_2402_13163.IsCodedLinearOrder`, `Papers.arxiv_2402_13163.CodedOrder`.
- `Papers.arxiv_2402_13163.jumpTestCodeMap`,
  `Papers.arxiv_2402_13163.isType2Computable_jumpTestCodeMap`,
  `Papers.arxiv_2402_13163.isCodedNoMaxPartialOrder_jumpTestCodeMap`,
  `Papers.arxiv_2402_13163.codedJumpTestOrderIso`,
  `Papers.arxiv_2402_13163.not_wellFounded_iff_exists_isJumpOperator_jumpTestCodeMap`.

## Source correspondence

- `jump.tex` (`arXiv:2402.13163v2`, Section 5, Theorem 5.2, lines 1970–2018): computable map $F
  : \mathrm{LO} \to \mathrm{PO}_0$
  such that $L$ is ill-founded iff $F(L)$ admits a jump operator.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_13163

open Computability

/-! ### Test partial order $F(L) = 1 + \sum_{x \in L^*} (2 \times \omega)$ -/

section JumpTestPoset

/-- Given a type `L`, `JumpTestPoset L` is the carrier of $F(L) = 1 + \sum_{x \in L^*} (2 \times
\omega)$, where `none` represents $\bot$ and `some (x, b, n)` represents $(b, n)_x$. -/
@[expose] def JumpTestPoset (L : Type*) : Type _ := Option (L × Bool × ℕ)

/-- Canonical bijection between `Option (L × Bool × ℕ)` and `JumpTestPoset L`. -/
def JumpTestPoset.ofOption {L : Type*} : Option (L × Bool × ℕ) ≃ JumpTestPoset L := Equiv.refl _

/-- Bottom element $\bot$ of `JumpTestPoset L`. -/
def JumpTestPoset.bot {L : Type*} : JumpTestPoset L := JumpTestPoset.ofOption none

/-- Fiber element $(b, n)_x$ of `JumpTestPoset L`. -/
def JumpTestPoset.fiber {L : Type*} (x : L) (b : Bool) (n : ℕ) : JumpTestPoset L :=
  JumpTestPoset.ofOption (some (x, b, n))

/-- `JumpTestPoset.ofOption none` is `JumpTestPoset.bot`. -/
@[simp, grind =] theorem JumpTestPoset.ofOption_none {L : Type*} :
    JumpTestPoset.ofOption (none : Option (L × Bool × ℕ)) = JumpTestPoset.bot := by rfl

/-- `JumpTestPoset.ofOption (some (x, b, n))` is `JumpTestPoset.fiber x b n`. -/
@[simp, grind =] theorem JumpTestPoset.ofOption_some {L : Type*} (x : L) (b : Bool) (n : ℕ) :
    JumpTestPoset.ofOption (some (x, b, n)) = JumpTestPoset.fiber x b n := by rfl

/-- Explicit partial order relation on `JumpTestPoset L`. -/
def jumpTestPosetLe {L : Type*} [LT L] (u v : JumpTestPoset L) : Prop :=
  match JumpTestPoset.ofOption.symm u, JumpTestPoset.ofOption.symm v with
  | none, _ => True
  | some _, none => False
  | some (x, b₁, n₁), some (y, b₂, n₂) => y < x ∨ (x = y ∧ b₁ = b₂ ∧ n₁ ≤ n₂)

/-- Partial order instance on `JumpTestPoset L` for any preordered type `L`. -/
instance instPartialOrderJumpTestPoset {L : Type*} [Preorder L] :
    PartialOrder (JumpTestPoset L) where
  le := jumpTestPosetLe
  le_refl u := by
    rcases JumpTestPoset.ofOption.surjective u with ⟨_ | ⟨x, b, n⟩, rfl⟩
    · trivial
    · exact Or.inr ⟨rfl, rfl, le_rfl⟩
  le_trans u v w huv hvw := by
    rcases JumpTestPoset.ofOption.surjective u with ⟨_ | ⟨x, b₁, n₁⟩, rfl⟩
    · trivial
    · rcases JumpTestPoset.ofOption.surjective v with ⟨_ | ⟨y, b₂, n₂⟩, rfl⟩
      · exact False.elim huv
      · rcases JumpTestPoset.ofOption.surjective w with ⟨_ | ⟨z, b₃, n₃⟩, rfl⟩
        · exact False.elim hvw
        · rcases huv with hyx | ⟨rfl, rfl, h₁⟩ <;> rcases hvw with hzy | ⟨rfl, rfl, h₂⟩
          · exact Or.inl (hzy.trans hyx)
          · exact Or.inl hyx
          · exact Or.inl hzy
          · exact Or.inr ⟨rfl, rfl, h₁.trans h₂⟩
  le_antisymm u v huv hvu := by
    rcases JumpTestPoset.ofOption.surjective u with ⟨_ | ⟨x, b₁, n₁⟩, rfl⟩ <;>
      rcases JumpTestPoset.ofOption.surjective v with ⟨_ | ⟨y, b₂, n₂⟩, rfl⟩
    · rfl
    · exact False.elim hvu
    · exact False.elim huv
    · rcases huv with hyx | ⟨rfl, rfl, h₁⟩ <;> rcases hvu with hxy | ⟨hxy_eq, _, h₂⟩
      · exact False.elim (lt_asymm hyx hxy)
      · exact False.elim (lt_irrefl y (hxy_eq ▸ hyx))
      · exact False.elim (lt_irrefl x hxy)
      · exact congrArg JumpTestPoset.ofOption
          (congrArg some (Prod.ext rfl (Prod.ext rfl (le_antisymm h₁ h₂))))

/-- `JumpTestPoset.bot` is the bottom element of `JumpTestPoset L`. -/
@[simp] theorem jumpTestPoset_bot_le {L : Type*} [Preorder L] (u : JumpTestPoset L) :
    JumpTestPoset.bot ≤ u := by trivial

/-- No fiber element lies below `JumpTestPoset.bot`. -/
@[simp] theorem not_jumpTestPoset_fiber_le_bot {L : Type*} [Preorder L] (x : L) (b : Bool)
    (n : ℕ) : ¬ (JumpTestPoset.fiber x b n ≤ JumpTestPoset.bot) := fun h ↦ h

/-- Fiber comparison criterion in `JumpTestPoset L` for `≤`. -/
@[simp, grind =] theorem jumpTestPoset_fiber_le_fiber_iff {L : Type*} [Preorder L]
    {x y : L} {b₁ b₂ : Bool} {n₁ n₂ : ℕ} :
    JumpTestPoset.fiber x b₁ n₁ ≤ JumpTestPoset.fiber y b₂ n₂ ↔
      y < x ∨ (x = y ∧ b₁ = b₂ ∧ n₁ ≤ n₂) := by rfl

/-- `JumpTestPoset.bot` is strictly below every fiber element. -/
@[simp] theorem jumpTestPoset_bot_lt_fiber {L : Type*} [Preorder L] (x : L) (b : Bool) (n : ℕ) :
    JumpTestPoset.bot < JumpTestPoset.fiber x b n :=
  lt_of_le_not_ge (jumpTestPoset_bot_le _) (not_jumpTestPoset_fiber_le_bot x b n)

/-- Fiber comparison criterion in `JumpTestPoset L` for `<`. -/
@[simp, grind =] theorem jumpTestPoset_fiber_lt_fiber_iff {L : Type*} [Preorder L]
    {x y : L} {b₁ b₂ : Bool} {n₁ n₂ : ℕ} :
    JumpTestPoset.fiber x b₁ n₁ < JumpTestPoset.fiber y b₂ n₂ ↔
      y < x ∨ (x = y ∧ b₁ = b₂ ∧ n₁ < n₂) := by
  rw [lt_iff_le_not_ge, jumpTestPoset_fiber_le_fiber_iff, jumpTestPoset_fiber_le_fiber_iff]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h₁ with hyx | ⟨rfl, rfl, hn₁₂⟩
    · exact Or.inl hyx
    · exact Or.inr ⟨rfl, rfl, lt_of_le_of_ne hn₁₂ fun hneq ↦ h₂ (Or.inr ⟨rfl, rfl, hneq.ge⟩)⟩
  · rcases h with hyx | ⟨rfl, rfl, hn₁₂⟩
    · exact ⟨Or.inl hyx,
        fun h' ↦ h'.elim (lt_asymm hyx) fun ⟨heq, _, _⟩ ↦ lt_irrefl _ (heq ▸ hyx)⟩
    · exact ⟨Or.inr ⟨rfl, rfl, hn₁₂.le⟩,
        fun h' ↦ h'.elim (lt_irrefl _) fun ⟨_, _, hn₂₁⟩ ↦ hn₁₂.not_ge hn₂₁⟩

/-- Whenever `L` is nonempty, `JumpTestPoset L` has no maximum element. -/
instance instNoMaxOrderJumpTestPoset {L : Type*} [Preorder L] [Nonempty L] :
    NoMaxOrder (JumpTestPoset L) where
  exists_gt u := by
    rcases JumpTestPoset.ofOption.surjective u with ⟨_ | ⟨x, b, n⟩, rfl⟩
    · obtain ⟨x₀⟩ := ‹Nonempty L›
      exact ⟨JumpTestPoset.fiber x₀ false 0, jumpTestPoset_bot_lt_fiber x₀ false 0⟩
    · exact ⟨JumpTestPoset.fiber x b (n + 1),
        jumpTestPoset_fiber_lt_fiber_iff.mpr (Or.inr ⟨rfl, rfl, Nat.lt_succ_self n⟩)⟩

private noncomputable def jumpOnJumpTestPoset {L : Type*} [LinearOrder L] (xseq : ℕ → L)
    (u : JumpTestPoset L) : JumpTestPoset L :=
  match JumpTestPoset.ofOption.symm u with
  | none => JumpTestPoset.fiber (xseq 0) false 0
  | some (x, b, n) => by
    classical
    exact if h : ∃ k : ℕ, xseq k < x then JumpTestPoset.fiber (xseq (Nat.find h)) false 0
      else JumpTestPoset.fiber x b (n + 1)

private lemma isJumpOperator_jumpOnJumpTestPoset {L : Type*} [LinearOrder L] {xseq : ℕ → L}
    (hx : StrictAnti xseq) : IsJumpOperator (jumpOnJumpTestPoset xseq) := by
  classical
  refine isJumpOperator_iff.mpr ⟨fun u ↦ ?_, fun u v huv ↦ ?_⟩
  · rcases JumpTestPoset.ofOption.surjective u with ⟨_ | ⟨x, b, n⟩, rfl⟩
    · exact jumpTestPoset_bot_lt_fiber (xseq 0) false 0
    · change JumpTestPoset.fiber x b n <
        if h : ∃ k : ℕ, xseq k < x then JumpTestPoset.fiber (xseq (Nat.find h)) false 0
        else JumpTestPoset.fiber x b (n + 1)
      split_ifs with h
      · exact jumpTestPoset_fiber_lt_fiber_iff.mpr (Or.inl (Nat.find_spec h))
      · exact jumpTestPoset_fiber_lt_fiber_iff.mpr (Or.inr ⟨rfl, rfl, Nat.lt_succ_self n⟩)
  · rcases JumpTestPoset.ofOption.surjective u with ⟨_ | ⟨x, b₁, n₁⟩, rfl⟩ <;>
      rcases JumpTestPoset.ofOption.surjective v with ⟨_ | ⟨y, b₂, n₂⟩, rfl⟩
    · exact le_rfl
    · change JumpTestPoset.fiber (xseq 0) false 0 ≤
        if hy : ∃ k : ℕ, xseq k < y then JumpTestPoset.fiber (xseq (Nat.find hy)) false 0
        else JumpTestPoset.fiber y b₂ (n₂ + 1)
      split_ifs with hy
      · rcases Nat.eq_zero_or_pos (Nat.find hy) with hk0 | hkpos
        · rw [hk0]
        · exact jumpTestPoset_fiber_le_fiber_iff.mpr (Or.inl (hx hkpos))
      · push Not at hy
        exact jumpTestPoset_fiber_le_fiber_iff.mpr (Or.inl ((hy 1).trans_lt (hx Nat.zero_lt_one)))
    · exact False.elim (not_jumpTestPoset_fiber_le_bot x b₁ n₁ huv)
    · rw [JumpTestPoset.ofOption_some, JumpTestPoset.ofOption_some] at huv
      have hy_le_x : y ≤ x :=
        (jumpTestPoset_fiber_le_fiber_iff.mp huv).elim le_of_lt fun h ↦ h.1.ge
      change (if hx_ex : ∃ k : ℕ, xseq k < x
          then JumpTestPoset.fiber (xseq (Nat.find hx_ex)) false 0
          else JumpTestPoset.fiber x b₁ (n₁ + 1)) ≤
        (if hy_ex : ∃ k : ℕ, xseq k < y
          then JumpTestPoset.fiber (xseq (Nat.find hy_ex)) false 0
          else JumpTestPoset.fiber y b₂ (n₂ + 1))
      by_cases hx_ex : ∃ k : ℕ, xseq k < x <;> by_cases hy_ex : ∃ k : ℕ, xseq k < y <;>
        simp only [hx_ex, hy_ex, ↓reduceDIte]
      · rcases (Nat.find_min' hx_ex ((Nat.find_spec hy_ex).trans_le hy_le_x)).eq_or_lt with
          hkeq | hklt
        · rw [hkeq]
        · exact jumpTestPoset_fiber_le_fiber_iff.mpr (Or.inl (hx hklt))
      · push Not at hy_ex
        exact jumpTestPoset_fiber_le_fiber_iff.mpr
          (Or.inl ((hy_ex (Nat.find hx_ex + 1)).trans_lt (hx (Nat.lt_succ_self _))))
      · exact False.elim (hx_ex ⟨Nat.find hy_ex, (Nat.find_spec hy_ex).trans_le hy_le_x⟩)
      · rcases jumpTestPoset_fiber_le_fiber_iff.mp huv with hyx | ⟨rfl, rfl, hn₁₂⟩
        · exact jumpTestPoset_fiber_le_fiber_iff.mpr (Or.inl hyx)
        · exact jumpTestPoset_fiber_le_fiber_iff.mpr
            (Or.inr ⟨rfl, rfl, Nat.succ_le_succ hn₁₂⟩)

/-- For any linear order `L`, `<` on `L` is ill-founded if and only if `JumpTestPoset L` admits a
jump operator. -/
theorem not_wellFounded_lt_iff_exists_isJumpOperator_jumpTestPoset {L : Type*} [LinearOrder L] :
    ¬ WellFounded ((· < ·) : L → L → Prop) ↔
      ∃ j : JumpTestPoset L → JumpTestPoset L, IsJumpOperator j := by
  classical
  refine ⟨fun hnotwf ↦ ?_, fun ⟨j, hj⟩ hwf ↦ ?_⟩
  · rw [WellFounded.wellFounded_iff_has_min] at hnotwf; push Not at hnotwf
    obtain ⟨S, hSne, hS_nomin⟩ := hnotwf
    have hstep : ∀ x : S, ∃ y : S, (y : L) < (x : L) := fun x ↦
      let ⟨y, hyS, hyx⟩ := hS_nomin x.1 x.2; ⟨⟨y, hyS⟩, hyx⟩
    let sSeq : ℕ → S := Nat.rec ⟨hSne.some, hSne.some_mem⟩ fun _ sn ↦ (hstep sn).choose
    exact ⟨jumpOnJumpTestPoset fun k ↦ (sSeq k).1,
      isJumpOperator_jumpOnJumpTestPoset
        (strictAnti_nat_of_succ_lt fun k ↦ (hstep (sSeq k)).choose_spec)⟩
  · have hj_some : ∀ u : JumpTestPoset L,
        ∃ t : L × Bool × ℕ, j u = JumpTestPoset.fiber t.1 t.2.1 t.2.2 := fun u ↦ by
      have hlt := hj.lt u
      rcases JumpTestPoset.ofOption.surjective (j u) with ⟨_ | ⟨x, b, n⟩, ho⟩
      · rw [JumpTestPoset.ofOption_none] at ho; rw [← ho] at hlt
        exact False.elim (not_lt_of_ge (jumpTestPoset_bot_le u) hlt)
      · exact ⟨(x, b, n), ho.symm⟩
    let unbot : JumpTestPoset L → L × Bool × ℕ := fun u ↦ (hj_some u).choose
    have hunbot_eq : ∀ u, j u = JumpTestPoset.fiber (unbot u).1 (unbot u).2.1 (unbot u).2.2 :=
      fun u ↦ (hj_some u).choose_spec
    let twin : L × Bool × ℕ → JumpTestPoset L := fun t ↦ JumpTestPoset.fiber t.1 (!t.2.1) t.2.2
    have hdesc : ∀ {u : JumpTestPoset L} {t : L × Bool × ℕ},
        u ≤ twin t → j u = JumpTestPoset.fiber t.1 t.2.1 t.2.2 →
          (unbot (twin t)).1 < t.1 := by
      rintro u ⟨x, b, n⟩ hu_le hju
      rcases hnext : unbot (twin (x, b, n)) with ⟨x', b', n'⟩
      have hj_twin : j (JumpTestPoset.fiber x (!b) n) = JumpTestPoset.fiber x' b' n' := by
        have h := hunbot_eq (twin (x, b, n)); dsimp only [twin] at h hnext; rwa [hnext] at h
      have hmono_le : JumpTestPoset.fiber x b n ≤ JumpTestPoset.fiber x' b' n' := by
        have hm := hj.monotone hu_le; rwa [hju, hj_twin] at hm
      have hstrict_lt : JumpTestPoset.fiber x (!b) n < JumpTestPoset.fiber x' b' n' := by
        have hs := hj.lt (JumpTestPoset.fiber x (!b) n); rwa [hj_twin] at hs
      rcases jumpTestPoset_fiber_le_fiber_iff.mp hmono_le with hx'x | ⟨rfl, rfl, _⟩
      · exact hx'x
      · rcases jumpTestPoset_fiber_lt_fiber_iff.mp hstrict_lt with hxx | ⟨_, hbeq, _⟩
        · exact False.elim (lt_irrefl x hxx)
        · cases b <;> simp at hbeq
    let state : ℕ → {p : JumpTestPoset L × (L × Bool × ℕ) //
        p.1 ≤ twin p.2 ∧ j p.1 = JumpTestPoset.fiber p.2.1 p.2.2.1 p.2.2.2} :=
      Nat.rec ⟨(JumpTestPoset.bot, unbot JumpTestPoset.bot),
          jumpTestPoset_bot_le _, hunbot_eq JumpTestPoset.bot⟩ fun _ st ↦
        ⟨(twin st.1.2, unbot (twin st.1.2)),
          jumpTestPoset_fiber_le_fiber_iff.mpr (Or.inl (hdesc st.2.1 st.2.2)),
          hunbot_eq (twin st.1.2)⟩
    let xseq : ℕ → L := fun k ↦ (state k).1.2.1
    obtain ⟨m, hm⟩ := hwf.min_mem (Set.range xseq) ⟨xseq 0, 0, rfl⟩
    exact hwf.not_lt_min (Set.range xseq) ⟨m + 1, rfl⟩
      (hm ▸ hdesc (state m).2.1 (state m).2.2)

end JumpTestPoset

/-! ### Computable reduction $F : \mathrm{LO} \to \mathrm{PO}_0$ on coded countable orders -/

section CodedOrders

/-- Binary relation on `ℕ` decoded from `{0, 1}`-valued `p : ℕ → ℕ` via Cantor pairing. -/
def relOfCode (p : ℕ → ℕ) (a b : ℕ) : Prop := p (Nat.pair a b) = 1

/-- Definitional equality for `relOfCode`. -/
theorem relOfCode_def (p : ℕ → ℕ) (a b : ℕ) : relOfCode p a b = (p (Nat.pair a b) = 1) := by rfl

/-- Unfolded characterization of `relOfCode`. -/
@[simp, grind =] theorem relOfCode_iff {p : ℕ → ℕ} {a b : ℕ} :
    relOfCode p a b ↔ p (Nat.pair a b) = 1 := by rfl

/-- Strict relation induced by `relOfCode p`: `a` is strictly below `b` iff `relOfCode p a b` and
`¬ relOfCode p b a`. -/
def ltOfCode (p : ℕ → ℕ) (a b : ℕ) : Prop := relOfCode p a b ∧ ¬ relOfCode p b a

/-- Definitional equality for `ltOfCode`. -/
theorem ltOfCode_def (p : ℕ → ℕ) (a b : ℕ) :
    ltOfCode p a b = (relOfCode p a b ∧ ¬ relOfCode p b a) := by rfl

/-- Unfolded characterization of `ltOfCode`. -/
@[simp, grind =] theorem ltOfCode_iff {p : ℕ → ℕ} {a b : ℕ} :
    ltOfCode p a b ↔ relOfCode p a b ∧ ¬ relOfCode p b a := by rfl

/-- A stream `p : ℕ → ℕ` codes a partial order on `ℕ` via its `{0, 1}`-valued characteristic
function if every entry lies in `{0, 1}` and `relOfCode p` is reflexive, transitive, and
antisymmetric. -/
def IsCodedPartialOrder (p : ℕ → ℕ) : Prop :=
  (∀ k : ℕ, p k ≤ 1) ∧ (∀ a : ℕ, relOfCode p a a) ∧
  (∀ ⦃a b c : ℕ⦄, relOfCode p a b → relOfCode p b c → relOfCode p a c) ∧
  (∀ ⦃a b : ℕ⦄, relOfCode p a b → relOfCode p b a → a = b)

/-- Definitional equality for `IsCodedPartialOrder`. -/
theorem isCodedPartialOrder_def (p : ℕ → ℕ) :
    IsCodedPartialOrder p =
      ((∀ k : ℕ, p k ≤ 1) ∧ (∀ a : ℕ, relOfCode p a a) ∧
        (∀ ⦃a b c : ℕ⦄, relOfCode p a b → relOfCode p b c → relOfCode p a c) ∧
        (∀ ⦃a b : ℕ⦄, relOfCode p a b → relOfCode p b a → a = b)) := by rfl

/-- Unfolded characterization of `IsCodedPartialOrder`. -/
@[simp, grind =] theorem isCodedPartialOrder_iff {p : ℕ → ℕ} :
    IsCodedPartialOrder p ↔
      (∀ k : ℕ, p k ≤ 1) ∧ (∀ a : ℕ, relOfCode p a a) ∧
      (∀ ⦃a b c : ℕ⦄, relOfCode p a b → relOfCode p b c → relOfCode p a c) ∧
      (∀ ⦃a b : ℕ⦄, relOfCode p a b → relOfCode p b a → a = b) := by rfl

/-- A stream `p : ℕ → ℕ` codes a countable partial order without maximum element ($\mathrm{PO}_0$)
if `IsCodedPartialOrder p` holds and every `a : ℕ` admits `b : ℕ` with `ltOfCode p a b`. -/
def IsCodedNoMaxPartialOrder (p : ℕ → ℕ) : Prop :=
  IsCodedPartialOrder p ∧ ∀ a : ℕ, ∃ b : ℕ, ltOfCode p a b

/-- Definitional equality for `IsCodedNoMaxPartialOrder`. -/
theorem isCodedNoMaxPartialOrder_def (p : ℕ → ℕ) :
    IsCodedNoMaxPartialOrder p = (IsCodedPartialOrder p ∧ ∀ a : ℕ, ∃ b : ℕ, ltOfCode p a b) := by
  rfl

/-- Unfolded characterization of `IsCodedNoMaxPartialOrder`. -/
@[simp, grind =] theorem isCodedNoMaxPartialOrder_iff {p : ℕ → ℕ} :
    IsCodedNoMaxPartialOrder p ↔ IsCodedPartialOrder p ∧ ∀ a : ℕ, ∃ b : ℕ, ltOfCode p a b := by
  rfl

/-- A stream `p : ℕ → ℕ` codes a countable linear order on `ℕ` ($\mathrm{LO}$) if
`IsCodedPartialOrder p` holds and `relOfCode p` is total. -/
def IsCodedLinearOrder (p : ℕ → ℕ) : Prop :=
  IsCodedPartialOrder p ∧ ∀ a b : ℕ, relOfCode p a b ∨ relOfCode p b a

/-- Definitional equality for `IsCodedLinearOrder`. -/
theorem isCodedLinearOrder_def (p : ℕ → ℕ) :
    IsCodedLinearOrder p =
      (IsCodedPartialOrder p ∧ ∀ a b : ℕ, relOfCode p a b ∨ relOfCode p b a) := by rfl

/-- Unfolded characterization of `IsCodedLinearOrder`. -/
@[simp, grind =] theorem isCodedLinearOrder_iff {p : ℕ → ℕ} :
    IsCodedLinearOrder p ↔
      IsCodedPartialOrder p ∧ ∀ a b : ℕ, relOfCode p a b ∨ relOfCode p b a := by rfl

/-- Carrier type synonym for `ℕ` equipped with the order structure coded by `p : ℕ → ℕ`. -/
@[expose] def CodedOrder (_p : ℕ → ℕ) : Type := ℕ

/-- Canonical bijection between `CodedOrder p` and `ℕ`. -/
def codedOrderEquiv (p : ℕ → ℕ) : CodedOrder p ≃ ℕ := Equiv.refl ℕ

/-- `CodedOrder p` is nonempty, witnessed by `0 : ℕ`. -/
instance instNonemptyCodedOrder (p : ℕ → ℕ) : Nonempty (CodedOrder p) :=
  ⟨(codedOrderEquiv p).symm 0⟩

/-- The `PartialOrder` structure on `CodedOrder p` induced by `IsCodedPartialOrder p`. -/
@[instance_reducible]
def IsCodedPartialOrder.partialOrder {p : ℕ → ℕ} (hp : IsCodedPartialOrder p) :
    PartialOrder (CodedOrder p) where
  le a b := relOfCode p (codedOrderEquiv p a) (codedOrderEquiv p b)
  lt a b := ltOfCode p (codedOrderEquiv p a) (codedOrderEquiv p b)
  le_refl a := hp.2.1 (codedOrderEquiv p a)
  le_trans _ _ _ hab hbc := hp.2.2.1 hab hbc
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ hab hba := (codedOrderEquiv p).injective (hp.2.2.2 hab hba)

/-- The `PartialOrder` structure on `CodedOrder p` induced by `IsCodedNoMaxPartialOrder p`. -/
@[instance_reducible]
def IsCodedNoMaxPartialOrder.partialOrder {p : ℕ → ℕ} (hp : IsCodedNoMaxPartialOrder p) :
    PartialOrder (CodedOrder p) := hp.1.partialOrder

/-- The `NoMaxOrder` instance on `CodedOrder p` under `IsCodedNoMaxPartialOrder p`. -/
theorem IsCodedNoMaxPartialOrder.noMaxOrder {p : ℕ → ℕ} (hp : IsCodedNoMaxPartialOrder p) :
    @NoMaxOrder (CodedOrder p) hp.partialOrder.toLT := by
  let _ : PartialOrder (CodedOrder p) := hp.partialOrder
  exact ⟨fun a ↦ let ⟨b, hb⟩ := hp.2 (codedOrderEquiv p a); ⟨(codedOrderEquiv p).symm b, hb⟩⟩

/-- The classical `LinearOrder` structure on `CodedOrder p` induced by `IsCodedLinearOrder p`. -/
@[instance_reducible]
noncomputable def IsCodedLinearOrder.linearOrder {p : ℕ → ℕ} (hp : IsCodedLinearOrder p) :
    LinearOrder (CodedOrder p) := by
  let po : PartialOrder (CodedOrder p) := hp.1.partialOrder
  classical
  exact { po with
    le_total := fun a b ↦ hp.2 (codedOrderEquiv p a) (codedOrderEquiv p b)
    toDecidableLE := Classical.decRel _
    toDecidableEq := Classical.decEq _
    toDecidableLT := Classical.decRel _ }

end CodedOrders

section JumpTestCodeReduction

private def decodeJumpTestNode : ℕ → Option (ℕ × Bool × ℕ)
  | 0 => none
  | k + 1 => let xm := Nat.unpair k; some (xm.1, xm.2.bodd, xm.2.div2)

private def encodeJumpTestNode : Option (ℕ × Bool × ℕ) → ℕ
  | none => 0
  | some (x, b, n) => Nat.pair x (2 * n + b.toNat) + 1

/-- Primitive recursive bijection `ℕ ≃ Option (ℕ × Bool × ℕ)` matching `0 ↔ none` and
`Nat.pair x (2 * n + b.toNat) + 1 ↔ some (x, b, n)`. -/
def jumpTestNodeEquiv : ℕ ≃ Option (ℕ × Bool × ℕ) where
  toFun := decodeJumpTestNode
  invFun := encodeJumpTestNode
  left_inv u := by
    rcases u with _ | k
    · rfl
    · simp only [decodeJumpTestNode, encodeJumpTestNode]
      have hm : 2 * (Nat.unpair k).2.div2 + (Nat.unpair k).2.bodd.toNat = (Nat.unpair k).2 := by
        rw [Nat.div2_val, ← Nat.mod_two_of_bodd]; omega
      rw [hm, Nat.pair_unpair]
  right_inv v := by
    rcases v with _ | ⟨x, b, n⟩
    · rfl
    · simp only [encodeJumpTestNode, decodeJumpTestNode, Nat.unpair_pair]
      cases b
      · have hd : (2 * n).div2 = n := by rw [Nat.div2_val]; omega
        change some (x, (2 * n).bodd, (2 * n).div2) = some (x, false, n); rw [hd]; simp
      · have hd : (2 * n + 1).div2 = n := by rw [Nat.div2_val]; omega
        change some (x, (2 * n + 1).bodd, (2 * n + 1).div2) = some (x, true, n); rw [hd]; simp

/-- `jumpTestNodeEquiv 0` decodes to `none` (the bottom element). -/
@[simp, grind =] theorem jumpTestNodeEquiv_zero : jumpTestNodeEquiv 0 = none := by rfl

/-- `jumpTestNodeEquiv (k + 1)` decodes to `some (x, m.bodd, m.div2)` for `(x, m) = k.unpair`. -/
@[simp, grind =] theorem jumpTestNodeEquiv_succ (k : ℕ) :
    jumpTestNodeEquiv (k + 1) =
      some ((Nat.unpair k).1, (Nat.unpair k).2.bodd, (Nat.unpair k).2.div2) := by rfl

/-- `jumpTestNodeEquiv.symm none` encodes to `0`. -/
@[simp, grind =] theorem jumpTestNodeEquiv_symm_none : jumpTestNodeEquiv.symm none = 0 := by rfl

/-- `jumpTestNodeEquiv.symm (some (x, b, n))` encodes to `Nat.pair x (2 * n + b.toNat) + 1`. -/
@[simp, grind =] theorem jumpTestNodeEquiv_symm_some (x : ℕ) (b : Bool) (n : ℕ) :
    jumpTestNodeEquiv.symm (some (x, b, n)) = Nat.pair x (2 * n + b.toNat) + 1 := by rfl

private lemma primrec_decodeJumpTestNode : Primrec decodeJumpTestNode := by
  have hsnd : Primrec fun p : ℕ × ℕ ↦ (Nat.unpair p.2).2 :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have hsome : Primrec fun p : ℕ × ℕ ↦
      some ((Nat.unpair p.2).1, (Nat.unpair p.2).2.bodd, (Nat.unpair p.2).2.div2) :=
    Primrec.option_some.comp
      (Primrec.pair (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
        (Primrec.pair (Primrec.nat_bodd.comp hsnd) (Primrec.nat_div2.comp hsnd)))
  exact (Primrec.nat_casesOn Primrec.id (Primrec.const none) hsome.to₂).of_eq fun u ↦ by
    rcases u with _ | k <;> rfl

/-- Total stream map $F : (\mathbb{N} \to \mathbb{N}) \to (\mathbb{N} \to \mathbb{N})$ sending the
characteristic code `p` of a binary relation on `ℕ` to the `{0, 1}`-valued characteristic code of
`JumpTestPoset` transported to `ℕ` along `jumpTestNodeEquiv`. -/
def jumpTestCodeMap (p : ℕ → ℕ) (i : ℕ) : ℕ :=
  match jumpTestNodeEquiv (Nat.unpair i).1, jumpTestNodeEquiv (Nat.unpair i).2 with
  | none, _ => 1
  | some _, none => 0
  | some (x, b₁, n₁), some (y, b₂, n₂) =>
    if (p (Nat.pair y x) = 1 ∧ p (Nat.pair x y) ≠ 1) ∨ (x = y ∧ b₁ = b₂ ∧ n₁ ≤ n₂)
      then 1 else 0

/-- Definitional equality for `jumpTestCodeMap`. -/
theorem jumpTestCodeMap_def (p : ℕ → ℕ) (i : ℕ) :
    jumpTestCodeMap p i =
      match jumpTestNodeEquiv (Nat.unpair i).1, jumpTestNodeEquiv (Nat.unpair i).2 with
      | none, _ => 1
      | some _, none => 0
      | some (x, b₁, n₁), some (y, b₂, n₂) =>
        if (p (Nat.pair y x) = 1 ∧ p (Nat.pair x y) ≠ 1) ∨ (x = y ∧ b₁ = b₂ ∧ n₁ ≤ n₂)
          then 1 else 0 := by rfl

private def jumpTestCoordX (u : ℕ) : ℕ := (Nat.unpair (u - 1)).1

private def jumpTestBound (i : ℕ) : ℕ :=
  Nat.max (Nat.pair (jumpTestCoordX (Nat.unpair i).1) (jumpTestCoordX (Nat.unpair i).2))
    (Nat.pair (jumpTestCoordX (Nat.unpair i).2) (jumpTestCoordX (Nat.unpair i).1)) + 1

private def jumpTestCond (w : List ℕ) (t₁ t₂ : ℕ × Bool × ℕ) : ℕ :=
  if (w.getD (Nat.pair t₂.1 t₁.1) 0 = 1 ∧ w.getD (Nat.pair t₁.1 t₂.1) 0 ≠ 1) ∨
      (t₁.1 = t₂.1 ∧ t₁.2.1 = t₂.2.1 ∧ t₁.2.2 ≤ t₂.2.2) then 1 else 0

private def jumpTestPrefixStep (w : List ℕ) (i : ℕ) : ℕ :=
  match jumpTestNodeEquiv (Nat.unpair i).1, jumpTestNodeEquiv (Nat.unpair i).2 with
  | none, _ => 1
  | some _, none => 0
  | some t₁, some t₂ => jumpTestCond w t₁ t₂

private lemma primrec_jumpTestBound : Primrec jumpTestBound := by
  have hcx : Primrec jumpTestCoordX := Primrec.fst.comp (Primrec.unpair.comp Primrec.pred)
  have hx := hcx.comp (Primrec.fst.comp Primrec.unpair)
  have hy := hcx.comp (Primrec.snd.comp Primrec.unpair)
  exact Primrec.succ.comp
    (Primrec.nat_max.comp (Primrec₂.natPair.comp hx hy) (Primrec₂.natPair.comp hy hx))

private lemma primrec_jumpTestCond :
    Primrec fun q : List ℕ × (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) ↦
      jumpTestCond q.1 q.2.1 q.2.2 := by
  let T := List ℕ × (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ)
  have ht₁ : Primrec fun q : T ↦ q.2.1 := Primrec.fst.comp Primrec.snd
  have ht₂ : Primrec fun q : T ↦ q.2.2 := Primrec.snd.comp Primrec.snd
  have hx := Primrec.fst.comp ht₁; have hy := Primrec.fst.comp ht₂
  have hb₁ := Primrec.fst.comp (Primrec.snd.comp ht₁)
  have hn₁ := Primrec.snd.comp (Primrec.snd.comp ht₁)
  have hb₂ := Primrec.fst.comp (Primrec.snd.comp ht₂)
  have hn₂ := Primrec.snd.comp (Primrec.snd.comp ht₂)
  have hpyx := (Primrec.list_getD (0 : ℕ)).comp Primrec.fst (Primrec₂.natPair.comp hy hx)
  have hpxy := (Primrec.list_getD (0 : ℕ)).comp Primrec.fst (Primrec₂.natPair.comp hx hy)
  exact Primrec.ite
    (((Primrec.eq.comp hpyx (Primrec.const 1)).and
      (Primrec.eq.comp hpxy (Primrec.const 1)).not).or
      ((Primrec.eq.comp hx hy).and
        ((Primrec.eq.comp hb₁ hb₂).and (Primrec.nat_le.comp hn₁ hn₂))))
    (Primrec.const 1) (Primrec.const 0)

private lemma primrec_jumpTestPrefixStep : Primrec₂ jumpTestPrefixStep := by
  have hdec : Primrec jumpTestNodeEquiv := primrec_decodeJumpTestNode
  have hinner : Primrec fun r : (List ℕ × ℕ) × (ℕ × Bool × ℕ) ↦
      Option.casesOn (motive := fun _ ↦ ℕ) (jumpTestNodeEquiv (Nat.unpair r.1.2).2) 0
        fun t₂ ↦ jumpTestCond r.1.1 r.2 t₂ :=
    Primrec.option_casesOn
      (hdec.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.const 0)
      (primrec_jumpTestCond.comp
        (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂
  refine (Primrec.option_casesOn
      (hdec.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
      (Primrec.const 1) hinner.to₂).to₂.of_eq fun w i ↦ ?_
  dsimp only [jumpTestPrefixStep]
  rcases jumpTestNodeEquiv (Nat.unpair i).1 with _ | ⟨x, b₁, n₁⟩ <;>
    rcases jumpTestNodeEquiv (Nat.unpair i).2 with _ | ⟨y, b₂, n₂⟩ <;> rfl

/-- `jumpTestCodeMap` is a Type-2 computable total operator on Baire space. -/
theorem isType2Computable_jumpTestCodeMap :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (jumpTestCodeMap p)) := by
  have hcomp := isType2Computable_of_bounded_prefix
    primrec_jumpTestBound.to_comp primrec_jumpTestPrefixStep.to_comp
  have hcoord : ∀ {u x b n}, jumpTestNodeEquiv u = some (x, b, n) → jumpTestCoordX u = x := by
    rintro (_ | k) x b n h
    · cases h
    · simp only [jumpTestNodeEquiv_succ, Option.some.injEq, Prod.mk.injEq] at h
      simpa [jumpTestCoordX] using h.1
  have heq :
      (fun p : ℕ → ℕ ↦
          Part.some fun i ↦ jumpTestPrefixStep (prefixWord p (jumpTestBound i)) i) =
        (fun p : ℕ → ℕ ↦ Part.some (jumpTestCodeMap p)) := by
    funext p; refine congrArg Part.some (funext fun i ↦ ?_)
    dsimp only [jumpTestPrefixStep, jumpTestCodeMap]
    rcases hu : jumpTestNodeEquiv (Nat.unpair i).1 with _ | ⟨x, b₁, n₁⟩
    · rfl
    · rcases hv : jumpTestNodeEquiv (Nat.unpair i).2 with _ | ⟨y, b₂, n₂⟩
      · rfl
      · dsimp only [jumpTestCond]
        have hlt_yx : Nat.pair y x < jumpTestBound i := by
          dsimp only [jumpTestBound]; rw [hcoord hu, hcoord hv]
          exact Nat.lt_succ_of_le (le_max_right _ _)
        have hlt_xy : Nat.pair x y < jumpTestBound i := by
          dsimp only [jumpTestBound]; rw [hcoord hu, hcoord hv]
          exact Nat.lt_succ_of_le (le_max_left _ _)
        rw [getD_prefixWord p hlt_yx 0, getD_prefixWord p hlt_xy 0]
  exact heq ▸ hcomp

/-- Equivalence between `CodedOrder (jumpTestCodeMap p)` and `JumpTestPoset (CodedOrder p)`
induced by `jumpTestNodeEquiv`. -/
def codedJumpTestEquiv (p : ℕ → ℕ) :
    CodedOrder (jumpTestCodeMap p) ≃ JumpTestPoset (CodedOrder p) :=
  (codedOrderEquiv (jumpTestCodeMap p)).trans
    (jumpTestNodeEquiv.trans
      ((Equiv.optionCongr
        ((codedOrderEquiv p).symm.prodCongr (Equiv.refl (Bool × ℕ)))).trans
          JumpTestPoset.ofOption))

private lemma relOfCode_jumpTestCodeMap_iff {p : ℕ → ℕ} (hp : IsCodedPartialOrder p)
    (u v : CodedOrder (jumpTestCodeMap p)) :
    let _ : PartialOrder (CodedOrder p) := hp.partialOrder
    relOfCode (jumpTestCodeMap p) (codedOrderEquiv _ u) (codedOrderEquiv _ v) ↔
      codedJumpTestEquiv p u ≤ codedJumpTestEquiv p v := by
  let _ : PartialOrder (CodedOrder p) := hp.partialOrder
  have hdecode : ∀ w : CodedOrder (jumpTestCodeMap p),
      codedJumpTestEquiv p w =
        JumpTestPoset.ofOption
          (Option.map (fun t : ℕ × Bool × ℕ ↦ ((codedOrderEquiv p).symm t.1, t.2))
            (jumpTestNodeEquiv (codedOrderEquiv (jumpTestCodeMap p) w))) := fun _ ↦ rfl
  rw [relOfCode_iff, jumpTestCodeMap_def, Nat.unpair_pair, hdecode u, hdecode v]
  rcases jumpTestNodeEquiv (codedOrderEquiv (jumpTestCodeMap p) u) with _ | ⟨x, b₁, n₁⟩
  · dsimp only [Option.map_none]; rw [JumpTestPoset.ofOption_none]
    exact ⟨fun _ ↦ jumpTestPoset_bot_le _, fun _ ↦ rfl⟩
  · rcases jumpTestNodeEquiv (codedOrderEquiv (jumpTestCodeMap p) v) with _ | ⟨y, b₂, n₂⟩
    · dsimp only [Option.map_some, Option.map_none]
      rw [JumpTestPoset.ofOption_some, JumpTestPoset.ofOption_none]
      exact ⟨fun h ↦ absurd h zero_ne_one,
        fun h ↦ False.elim (not_jumpTestPoset_fiber_le_bot _ _ _ h)⟩
    · dsimp only [Option.map_some]
      rw [JumpTestPoset.ofOption_some, JumpTestPoset.ofOption_some,
        jumpTestPoset_fiber_le_fiber_iff]
      simp only [ite_eq_left_iff, zero_ne_one, imp_false, Decidable.not_not,
        EmbeddingLike.apply_eq_iff_eq]
      rfl

/-- For every coded linear order `p`, `jumpTestCodeMap p` codes a countable partial order without
maximum element. -/
theorem isCodedNoMaxPartialOrder_jumpTestCodeMap {p : ℕ → ℕ} (hp : IsCodedLinearOrder p) :
    IsCodedNoMaxPartialOrder (jumpTestCodeMap p) := by
  let _ : PartialOrder (CodedOrder p) := hp.1.partialOrder
  let e : ℕ ≃ JumpTestPoset (CodedOrder p) :=
    (codedOrderEquiv (jumpTestCodeMap p)).symm.trans (codedJumpTestEquiv p)
  have hrel : ∀ a b : ℕ, relOfCode (jumpTestCodeMap p) a b ↔ e a ≤ e b := fun a b ↦ by
    simpa [e] using relOfCode_jumpTestCodeMap_iff hp.1
      ((codedOrderEquiv (jumpTestCodeMap p)).symm a)
      ((codedOrderEquiv (jumpTestCodeMap p)).symm b)
  refine ⟨⟨fun i ↦ ?_, fun a ↦ (hrel a a).mpr le_rfl,
      fun a b c hab hbc ↦ (hrel a c).mpr (((hrel a b).mp hab).trans ((hrel b c).mp hbc)),
      fun a b hab hba ↦ e.injective (le_antisymm ((hrel a b).mp hab) ((hrel b a).mp hba))⟩,
    fun a ↦ ?_⟩
  · rw [jumpTestCodeMap_def]
    rcases jumpTestNodeEquiv (Nat.unpair i).1 with _ | ⟨x, b₁, n₁⟩
    · exact le_rfl
    · rcases jumpTestNodeEquiv (Nat.unpair i).2 with _ | ⟨y, b₂, n₂⟩
      · exact Nat.zero_le 1
      · dsimp only; split_ifs <;> omega
  · obtain ⟨w, hw⟩ := exists_gt (e a)
    refine ⟨e.symm w, ?_⟩
    rwa [ltOfCode_iff, hrel, hrel, Equiv.apply_symm_apply, ← lt_iff_le_not_ge]

/-- Order isomorphism between `CodedOrder (jumpTestCodeMap p)` and `JumpTestPoset (CodedOrder p)`
for any coded linear order `p`. -/
noncomputable def codedJumpTestOrderIso {p : ℕ → ℕ} (hp : IsCodedLinearOrder p) :
    @OrderIso (CodedOrder (jumpTestCodeMap p)) (JumpTestPoset (CodedOrder p))
      (isCodedNoMaxPartialOrder_jumpTestCodeMap hp).partialOrder.toLE
      (@instPartialOrderJumpTestPoset (CodedOrder p) hp.linearOrder.toPreorder).toLE :=
  { codedJumpTestEquiv p with
    map_rel_iff' := fun {u v} ↦ (relOfCode_jumpTestCodeMap_iff hp.1 u v).symm }

/-- Main correctness theorem of the computable reduction $F : \mathrm{LO} \to \mathrm{PO}_0$: for
every coded linear order `p`, the strict order `ltOfCode p` is ill-founded if and only if
`CodedOrder (jumpTestCodeMap p)` admits a jump operator. -/
theorem not_wellFounded_iff_exists_isJumpOperator_jumpTestCodeMap {p : ℕ → ℕ}
    (hp : IsCodedLinearOrder p) :
    ¬ WellFounded (ltOfCode p) ↔
      ∃ j : CodedOrder (jumpTestCodeMap p) → CodedOrder (jumpTestCodeMap p),
        @IsJumpOperator (CodedOrder (jumpTestCodeMap p))
          (isCodedNoMaxPartialOrder_jumpTestCodeMap hp).partialOrder.toPreorder j := by
  let lo : LinearOrder (CodedOrder p) := hp.linearOrder
  let poOut : PartialOrder (CodedOrder (jumpTestCodeMap p)) :=
    (isCodedNoMaxPartialOrder_jumpTestCodeMap hp).partialOrder
  have hwf_eq : WellFounded (ltOfCode p) ↔
      WellFounded ((· < ·) : CodedOrder p → CodedOrder p → Prop) := Iff.rfl
  rw [hwf_eq, @not_wellFounded_lt_iff_exists_isJumpOperator_jumpTestPoset (CodedOrder p) lo]
  exact (@exists_isJumpOperator_iff_of_orderIso
    (CodedOrder (jumpTestCodeMap p)) (JumpTestPoset (CodedOrder p))
    poOut.toPreorder (@instPartialOrderJumpTestPoset (CodedOrder p) lo.toPreorder).toPreorder
    (codedJumpTestOrderIso hp)).symm

/-! ### Well-founded and ill-founded non-vacuity witnesses in $\mathrm{LO}$ -/

/-- Characteristic code of the standard well-founded linear order $(\mathbb{N}, \le)$. -/
def natLeCode (k : ℕ) : ℕ := if (Nat.unpair k).1 ≤ (Nat.unpair k).2 then 1 else 0

/-- Decoded relation of `natLeCode` is standard `≤` on `ℕ`. -/
@[grind =] theorem relOfCode_natLeCode_iff {a b : ℕ} : relOfCode natLeCode a b ↔ a ≤ b := by
  simp [relOfCode_iff, natLeCode]

/-- Decoded strict relation of `natLeCode` is standard `<` on `ℕ`. -/
@[grind =] theorem ltOfCode_natLeCode_iff {a b : ℕ} : ltOfCode natLeCode a b ↔ a < b := by
  rw [ltOfCode_iff, relOfCode_natLeCode_iff, relOfCode_natLeCode_iff]; omega

/-- `natLeCode` is a valid characteristic code of a countable linear order ($\omega \in
\mathrm{LO}$). -/
theorem isCodedLinearOrder_natLeCode : IsCodedLinearOrder natLeCode :=
  ⟨⟨fun _ ↦ by simp only [natLeCode]; split_ifs <;> omega,
    fun _ ↦ relOfCode_natLeCode_iff.mpr le_rfl,
    fun _ _ _ hab hbc ↦ relOfCode_natLeCode_iff.mpr
      ((relOfCode_natLeCode_iff.mp hab).trans (relOfCode_natLeCode_iff.mp hbc)),
    fun _ _ hab hba ↦ le_antisymm
      (relOfCode_natLeCode_iff.mp hab) (relOfCode_natLeCode_iff.mp hba)⟩,
    fun a b ↦ by simp only [relOfCode_natLeCode_iff]; exact le_total a b⟩

/-- Positive well-founded non-vacuity witness: `natLeCode` codes a well-founded linear order, and
`CodedOrder (jumpTestCodeMap natLeCode)` admits no jump operator. -/
theorem wellFounded_ltOfCode_natLeCode :
    WellFounded (ltOfCode natLeCode) ∧
      ¬ ∃ j : CodedOrder (jumpTestCodeMap natLeCode) → CodedOrder (jumpTestCodeMap natLeCode),
        @IsJumpOperator (CodedOrder (jumpTestCodeMap natLeCode))
          (isCodedNoMaxPartialOrder_jumpTestCodeMap
            isCodedLinearOrder_natLeCode).partialOrder.toPreorder j := by
  have hwf : WellFounded (ltOfCode natLeCode) := by
    have heq : ltOfCode natLeCode = ((· < ·) : ℕ → ℕ → Prop) := by
      ext; exact ltOfCode_natLeCode_iff
    exact heq ▸ wellFounded_lt
  exact ⟨hwf, fun hj ↦
    (not_wellFounded_iff_exists_isJumpOperator_jumpTestCodeMap isCodedLinearOrder_natLeCode).mpr
      hj hwf⟩

/-- Characteristic code of the reversed ill-founded linear order $(\mathbb{N}, \ge) \cong
\omega^*$. -/
def natGeCode (k : ℕ) : ℕ := if (Nat.unpair k).2 ≤ (Nat.unpair k).1 then 1 else 0

/-- Decoded relation of `natGeCode` is reversed `≤` on `ℕ`. -/
@[grind =] theorem relOfCode_natGeCode_iff {a b : ℕ} : relOfCode natGeCode a b ↔ b ≤ a := by
  simp [relOfCode_iff, natGeCode]

/-- Decoded strict relation of `natGeCode` is reversed `<` on `ℕ`. -/
@[grind =] theorem ltOfCode_natGeCode_iff {a b : ℕ} : ltOfCode natGeCode a b ↔ b < a := by
  rw [ltOfCode_iff, relOfCode_natGeCode_iff, relOfCode_natGeCode_iff]; omega

/-- `natGeCode` is a valid characteristic code of a countable linear order ($\omega^* \in
\mathrm{LO}$). -/
theorem isCodedLinearOrder_natGeCode : IsCodedLinearOrder natGeCode :=
  ⟨⟨fun _ ↦ by simp only [natGeCode]; split_ifs <;> omega,
    fun _ ↦ relOfCode_natGeCode_iff.mpr le_rfl,
    fun _ _ _ hab hbc ↦ relOfCode_natGeCode_iff.mpr
      ((relOfCode_natGeCode_iff.mp hbc).trans (relOfCode_natGeCode_iff.mp hab)),
    fun _ _ hab hba ↦ le_antisymm
      (relOfCode_natGeCode_iff.mp hba) (relOfCode_natGeCode_iff.mp hab)⟩,
    fun a b ↦ by simp only [relOfCode_natGeCode_iff]; exact le_total b a⟩

/-- Positive ill-founded non-vacuity witness: `natGeCode` codes an ill-founded linear order, and
`CodedOrder (jumpTestCodeMap natGeCode)` admits a jump operator. -/
theorem not_wellFounded_ltOfCode_natGeCode :
    ¬ WellFounded (ltOfCode natGeCode) ∧
      ∃ j : CodedOrder (jumpTestCodeMap natGeCode) → CodedOrder (jumpTestCodeMap natGeCode),
        @IsJumpOperator (CodedOrder (jumpTestCodeMap natGeCode))
          (isCodedNoMaxPartialOrder_jumpTestCodeMap
            isCodedLinearOrder_natGeCode).partialOrder.toPreorder j := by
  have hnotwf : ¬ WellFounded (ltOfCode natGeCode) := fun hwf ↦ by
    let m := hwf.min Set.univ ⟨0, trivial⟩
    exact hwf.not_lt_min Set.univ (Set.mem_univ (m + 1))
      (ltOfCode_natGeCode_iff.mpr (Nat.lt_succ_self m))
  exact ⟨hnotwf,
    (not_wellFounded_iff_exists_isJumpOperator_jumpTestCodeMap isCodedLinearOrder_natGeCode).mp
      hnotwf⟩

end JumpTestCodeReduction

end Papers.arxiv_2402_13163
