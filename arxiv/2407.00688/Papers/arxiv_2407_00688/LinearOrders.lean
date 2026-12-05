module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carmosino, Ronald Fagin, Neil
   Immerman, Phokion Kolaitis, Jonathan Lenchner, Rik Sengupta, "On the Number of Quantifiers
   Needed to Define Boolean Functions", arXiv:2407.00688, https://arxiv.org/abs/2407.00688.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00688.LinearOrderPatterns

/-!
# Linear Orders: CMA Winning Strategy, `r(ℓ) ≤ q(ℓ) ≤ r(ℓ) + 1`, and Alternation Theorems

This module proves the game-theoretic core of Section 4 and Appendix A of
*On the Number of Quantifiers Needed to Define Boolean Functions* (`arXiv:2407.00688`):

## Main definitions

- `OrdLt`, `HasIntervalLen`: finite `τ_ord`-boards with a designated interval `[lo, hi]` of
  length `d`.

## Main results

- `cma_interval_win` (Claim `claim:splitrules` and Lemma `lem:cma-is-well-defined`).
- `irreducible_all_one`, `irreducible_ex_one`, `irreducible_all_two`, `irreducible_all_three_two`,
  `not_msl_ex_one_one` (Proposition `prop:irreduciblepatterns`).
- `minQR_le_minQN_le_succ` (Theorem `thm:q_vs_r`): `r(ℓ) ≤ q(ℓ) ≤ r(ℓ) + 1`.
- `alternation_smaller_vs_larger` (Theorem `thm:alternation1`) and its interval version
  `alternation_interval_smaller_vs_larger`.
- `alternation_one_vs_all` (Theorem `thm:alternation2`) and its interval version
  `alternation_interval_one_vs_all` (used directly in Section 5 for strings).
-/

public section

namespace Papers.arxiv_2407_00688

open FirstOrder Language

/-! ### Interval linear-order boards -/

/-- Lift a pebble/constant atom index across adding one new pebble. -/
@[expose] def liftAtom {k : ℕ} (x : Fin k ⊕ ordLang.Constants) : Fin (k + 1) ⊕ ordLang.Constants :=
  Sum.map Fin.castSucc id x

@[simp]
theorem evalAtom_addPebble_liftAtom {k : ℕ} (A : PebbledStructure.{0, 0, 0} ordLang k)
    (a : A.carrier) (x : Fin k ⊕ ordLang.Constants) :
    (A.addPebble a).evalAtom (liftAtom x) = A.evalAtom x := by
  rcases x with i | c
  · exact A.evalAtom_addPebble_castSucc a i
  · exact A.evalAtom_addPebble_inr a c

theorem evalAtom_addPebble_last {k : ℕ} (A : PebbledStructure.{0, 0, 0} ordLang k)
    (a : A.carrier) :
    (A.addPebble a).evalAtom (.inl (Fin.last k)) = a :=
  A.evalAtom_addPebble_last a

/-- Strict order relation `<` on a `τ_ord`-structure. Exposed so `OrdLt (A.addPebble a)` reduces
definitionally to `OrdLt A`. -/
@[expose] def OrdLt {k : ℕ} (A : PebbledStructure.{0, 0, 0} ordLang k) (x y : A.carrier) : Prop :=
  A.struct.RelMap (n := 2) (OrdRel.lt : ordLang.Relations 2) ![x, y]

@[simp]
theorem ordLt_addPebble {k : ℕ} (A : PebbledStructure.{0, 0, 0} ordLang k)
    (a x y : A.carrier) : OrdLt (A.addPebble a) x y ↔ OrdLt A x y :=
  Iff.rfl

theorem MatchingPair.ordLt_iff {k : ℕ} {A B : PebbledStructure.{0, 0, 0} ordLang k}
    (hm : MatchingPair A B) (x y : Fin k ⊕ ordLang.Constants) :
    OrdLt A (A.evalAtom x) (A.evalAtom y) ↔ OrdLt B (B.evalAtom x) (B.evalAtom y) := by
  have hrel := hm.rel_iff (OrdRel.lt : ordLang.Relations 2) ![x, y]
  have hcomp : ∀ (C : PebbledStructure.{0, 0, 0} ordLang k),
      C.evalAtom ∘ ![x, y] = ![C.evalAtom x, C.evalAtom y] := by
    intro C; funext i; fin_cases i <;> rfl
  rw [hcomp A, hcomp B] at hrel
  exact hrel

/-- `HasIntervalLen A lo hi d` asserts that `A` is a finite strict linear order in `τ_ord`
in which `lo` precedes `hi` by `d` steps (`rank(lo) + d = rank(hi)`). -/
@[expose] def HasIntervalLen {k : ℕ} (A : PebbledStructure.{0, 0, 0} ordLang k)
    (lo hi : Fin k ⊕ ordLang.Constants) (d : ℕ) : Prop :=
  ∃ (N : ℕ) (e : A.carrier ≃ Fin N),
    (∀ x y : A.carrier, OrdLt A x y ↔ e x < e y) ∧
    (e (A.evalAtom lo)).val + d = (e (A.evalAtom hi)).val

theorem hasIntervalLen_linearOrderBoard (m : ℕ) :
    HasIntervalLen (linearOrderBoard m) (.inr .min) (.inr .max) m := by
  refine ⟨m + 1, Equiv.refl (Fin (m + 1)), fun x y => Iff.rfl, ?_⟩
  let cMin : ordLang.Constants := OrdConst.min
  let cMax : ordLang.Constants := OrdConst.max
  have hmin : ((linearOrderBoard m).evalAtom (.inr cMin) : Fin (m + 1)).val = 0 := by
    rw [PebbledStructure.evalAtom_inr]; rfl
  have hmax : ((linearOrderBoard m).evalAtom (.inr cMax) : Fin (m + 1)).val = m := by
    rw [PebbledStructure.evalAtom_inr]; rfl
  change ((linearOrderBoard m).evalAtom (.inr cMin) : Fin (m + 1)).val + m =
    ((linearOrderBoard m).evalAtom (.inr cMax) : Fin (m + 1)).val
  rw [hmin, hmax]
  omega

theorem HasIntervalLen.addPebble {k : ℕ} {A : PebbledStructure.{0, 0, 0} ordLang k}
    {lo hi : Fin k ⊕ ordLang.Constants} {d : ℕ} (h : HasIntervalLen A lo hi d) (a : A.carrier) :
    HasIntervalLen (A.addPebble a) (liftAtom lo) (liftAtom hi) d := by
  obtain ⟨N, e, hlt, hd⟩ := h
  refine ⟨N, e, hlt, ?_⟩
  change (e ((A.addPebble a).evalAtom (liftAtom lo))).val + d =
    (e ((A.addPebble a).evalAtom (liftAtom hi))).val
  rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_liftAtom]
  exact hd

theorem HasIntervalLen.unique {k : ℕ} {A : PebbledStructure.{0, 0, 0} ordLang k}
    {lo hi : Fin k ⊕ ordLang.Constants} {d₁ d₂ : ℕ}
    (h₁ : HasIntervalLen A lo hi d₁) (h₂ : HasIntervalLen A lo hi d₂) : d₁ = d₂ := by
  obtain ⟨N₁, e₁, hlt₁, hd₁⟩ := h₁
  obtain ⟨N₂, e₂, hlt₂, hd₂⟩ := h₂
  classical
  let _ : Fintype A.carrier := Fintype.ofEquiv (Fin N₁) e₁.symm
  have hcard₁ : ∀ (x : A.carrier),
      Fintype.card { y : A.carrier // e₁ y < e₁ x } = (e₁ x).val := fun x => by
    have hbij : { y : A.carrier // e₁ y < e₁ x } ≃ Fin (e₁ x).val :=
      { toFun := fun y => ⟨(e₁ y.1).val, y.2⟩
        invFun := fun i => ⟨e₁.symm ⟨i.val, lt_trans i.isLt (e₁ x).isLt⟩, by simp [Fin.lt_def]⟩
        left_inv := fun y => by ext; simp
        right_inv := fun i => by ext; simp }
    simpa using Fintype.card_congr hbij
  have hcard₂ : ∀ (x : A.carrier),
      Fintype.card { y : A.carrier // e₂ y < e₂ x } = (e₂ x).val := fun x => by
    have hbij : { y : A.carrier // e₂ y < e₂ x } ≃ Fin (e₂ x).val :=
      { toFun := fun y => ⟨(e₂ y.1).val, y.2⟩
        invFun := fun i => ⟨e₂.symm ⟨i.val, lt_trans i.isLt (e₂ x).isLt⟩, by simp [Fin.lt_def]⟩
        left_inv := fun y => by ext; simp
        right_inv := fun i => by ext; simp }
    simpa using Fintype.card_congr hbij
  have heq : ∀ x : A.carrier, (e₁ x).val = (e₂ x).val := fun x => by
    rw [← hcard₁ x, ← hcard₂ x]
    exact Fintype.card_congr
      (Equiv.subtypeEquivRight fun y => (hlt₁ y x).symm.trans (hlt₂ y x))
  have hlo := heq (A.evalAtom lo)
  have hhi := heq (A.evalAtom hi)
  omega

/-- Pick the element at offset `s` (`s ≤ d`) from `lo` inside `[lo, hi]`. -/
private theorem HasIntervalLen.exists_step {k : ℕ} {A : PebbledStructure.{0, 0, 0} ordLang k}
    {lo hi : Fin k ⊕ ordLang.Constants} {d : ℕ} (h : HasIntervalLen A lo hi d) {s : ℕ}
    (hs : s ≤ d) :
    ∃ a : A.carrier,
      HasIntervalLen (A.addPebble a) (liftAtom lo) (.inl (Fin.last k)) s ∧
      HasIntervalLen (A.addPebble a) (.inl (Fin.last k)) (liftAtom hi) (d - s) ∧
      (0 < s → OrdLt A (A.evalAtom lo) a) ∧
      (s = 0 → a = A.evalAtom lo) ∧
      (s < d → OrdLt A a (A.evalAtom hi)) ∧
      ¬ OrdLt A a (A.evalAtom lo) := by
  obtain ⟨N, e, hlt, hd⟩ := h
  have hbound : (e (A.evalAtom lo)).val + s < N := by
    have := (e (A.evalAtom hi)).isLt; omega
  let a : A.carrier := e.symm ⟨(e (A.evalAtom lo)).val + s, hbound⟩
  have haval : (e a).val = (e (A.evalAtom lo)).val + s := by
    change (e (e.symm ⟨(e (A.evalAtom lo)).val + s, hbound⟩)).val = _
    simp
  refine ⟨a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨N, e, hlt, ?_⟩
    change (e ((A.addPebble a).evalAtom (liftAtom lo))).val + s =
      (e ((A.addPebble a).evalAtom (.inl (Fin.last k)))).val
    rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_last, haval]
  · refine ⟨N, e, hlt, ?_⟩
    change (e ((A.addPebble a).evalAtom (.inl (Fin.last k)))).val + (d - s) =
      (e ((A.addPebble a).evalAtom (liftAtom hi))).val
    rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_last, haval]
    omega
  · intro hs0
    rw [hlt, Fin.lt_def, haval]
    omega
  · intro hs0
    apply e.injective
    rw [Fin.ext_iff, haval]
    omega
  · intro hsd
    rw [hlt, Fin.lt_def, haval]
    omega
  · rw [hlt, Fin.lt_def, haval]
    omega

/-- Any element `a` satisfying `lo ≤ a < hi` splits an interval of length `d` into two pieces
summing to `d` with positive right piece. -/
private theorem HasIntervalLen.split_at {k : ℕ} {A : PebbledStructure.{0, 0, 0} ordLang k}
    {lo hi : Fin k ⊕ ordLang.Constants} {d : ℕ} (h : HasIntervalLen A lo hi d) (a : A.carrier)
    (hlo : ¬ OrdLt A a (A.evalAtom lo)) (hhi : OrdLt A a (A.evalAtom hi)) :
    ∃ s₁ s₂ : ℕ, s₁ + s₂ = d ∧ 1 ≤ s₂ ∧
      HasIntervalLen (A.addPebble a) (liftAtom lo) (.inl (Fin.last k)) s₁ ∧
      HasIntervalLen (A.addPebble a) (.inl (Fin.last k)) (liftAtom hi) s₂ ∧
      (OrdLt A (A.evalAtom lo) a → 1 ≤ s₁) := by
  obtain ⟨N, e, hlt, hd⟩ := h
  have h1 : (e (A.evalAtom lo)).val ≤ (e a).val := by
    have := (hlt a (A.evalAtom lo)).not.1 hlo
    rw [Fin.lt_def] at this; omega
  have h2 : (e a).val < (e (A.evalAtom hi)).val := by
    rw [← Fin.lt_def]; exact (hlt a (A.evalAtom hi)).1 hhi
  refine ⟨(e a).val - (e (A.evalAtom lo)).val, (e (A.evalAtom hi)).val - (e a).val,
    by omega, by omega, ?_, ?_, ?_⟩
  · refine ⟨N, e, hlt, ?_⟩
    change (e ((A.addPebble a).evalAtom (liftAtom lo))).val + _ =
      (e ((A.addPebble a).evalAtom (.inl (Fin.last k)))).val
    rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_last]
    omega
  · refine ⟨N, e, hlt, ?_⟩
    change (e ((A.addPebble a).evalAtom (.inl (Fin.last k)))).val + _ =
      (e ((A.addPebble a).evalAtom (liftAtom hi))).val
    rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_last]
    omega
  · intro hlt'
    have := (hlt (A.evalAtom lo) a).1 hlt'
    rw [Fin.lt_def] at this; omega

/-- No element lies strictly between `lo` and `hi` in an interval of length `≤ 1`. -/
private theorem HasIntervalLen.no_strict_between_of_le_one {k : ℕ}
    {A : PebbledStructure.{0, 0, 0} ordLang k} {lo hi : Fin k ⊕ ordLang.Constants} {d : ℕ}
    (h : HasIntervalLen A lo hi d) (hd : d ≤ 1) (a : A.carrier) :
    ¬ (OrdLt A (A.evalAtom lo) a ∧ OrdLt A a (A.evalAtom hi)) := by
  obtain ⟨N, e, hlt, hlen⟩ := h
  rintro ⟨h1, h2⟩
  have h1' := (hlt _ _).1 h1
  have h2' := (hlt _ _).1 h2
  rw [Fin.lt_def] at h1' h2'
  omega

/-- No two elements satisfy `lo < a₁ < a₂ < hi` in an interval of length `≤ 2`. -/
private theorem HasIntervalLen.no_two_between_of_le_two {k : ℕ}
    {A : PebbledStructure.{0, 0, 0} ordLang k} {lo hi : Fin k ⊕ ordLang.Constants} {d : ℕ}
    (h : HasIntervalLen A lo hi d) (hd : d ≤ 2) (a₁ a₂ : A.carrier) :
    ¬ (OrdLt A (A.evalAtom lo) a₁ ∧ OrdLt A a₁ a₂ ∧ OrdLt A a₂ (A.evalAtom hi)) := by
  obtain ⟨N, e, hlt, hlen⟩ := h
  rintro ⟨h1, h2, h3⟩
  have h1' := (hlt _ _).1 h1
  have h2' := (hlt _ _).1 h2
  have h3' := (hlt _ _).1 h3
  rw [Fin.lt_def] at h1' h2' h3'
  omega

/-! ### The `CMA` interval winning strategy (Claim `claim:splitrules`,
Lemma `lem:cma-is-well-defined`) -/

/-- Core inductive theorem for the `CMA` strategy: for every `ℓ ≥ 1`, Spoiler wins the interval
game on `[lo, hi]` with pattern `cmaPattern Q ℓ` while placing his Round-1 pebble strictly below
`hi` (and strictly above `lo` when `Q = ∀`). -/
theorem cma_interval_win_round1 :
    ∀ (ℓ : ℕ), 1 ≤ ℓ →
      (∀ {k : ℕ} (lo hi : Fin k ⊕ ordLang.Constants)
          (𝒜 ℬ : Set (PebbledStructure.{0, 0, 0} ordLang k)),
        (∀ A ∈ 𝒜, ∃ d, 1 ≤ d ∧ d ≤ ℓ ∧ HasIntervalLen A lo hi d) →
        (∀ B ∈ ℬ, ∃ d, ℓ < d ∧ HasIntervalLen B lo hi d) →
        ∃ move : ∀ B : ℬ, B.1.carrier,
          (∀ B : ℬ, OrdLt B.1 (B.1.evalAtom lo) (move B) ∧
            OrdLt B.1 (move B) (B.1.evalAtom hi)) ∧
          SpoilerWinsWithPattern ordLang (cmaPattern .all ℓ).tail
            (obliviousExtend 𝒜) { B' | ∃ B : ℬ, B' = B.1.addPebble (move B) }) ∧
      (∀ {k : ℕ} (lo hi : Fin k ⊕ ordLang.Constants)
          (𝒜 ℬ : Set (PebbledStructure.{0, 0, 0} ordLang k)),
        (∀ A ∈ 𝒜, ∃ d, 1 ≤ d ∧ d ≤ ℓ ∧ HasIntervalLen A lo hi d) →
        (∀ B ∈ ℬ, ∃ d, ℓ < d ∧ HasIntervalLen B lo hi d) →
        ∃ move : ∀ A : 𝒜, A.1.carrier,
          (∀ A : 𝒜, ¬ OrdLt A.1 (move A) (A.1.evalAtom lo) ∧
            OrdLt A.1 (move A) (A.1.evalAtom hi)) ∧
          SpoilerWinsWithPattern ordLang (cmaPattern .ex ℓ).tail
            { A' | ∃ A : 𝒜, A' = A.1.addPebble (move A) } (obliviousExtend ℬ)) := by
  intro ℓ
  induction ℓ using Nat.strongRecOn with
  | ind ℓ ih =>
    intro hℓ
    match ℓ, hℓ with
    | 1, _ =>
      have hall1 : ∀ {k : ℕ} (lo hi : Fin k ⊕ ordLang.Constants)
            (𝒜 ℬ : Set (PebbledStructure.{0, 0, 0} ordLang k)),
          (∀ A ∈ 𝒜, ∃ d, 1 ≤ d ∧ d ≤ 1 ∧ HasIntervalLen A lo hi d) →
          (∀ B ∈ ℬ, ∃ d, 1 < d ∧ HasIntervalLen B lo hi d) →
          ∃ move : ∀ B : ℬ, B.1.carrier,
            (∀ B : ℬ, OrdLt B.1 (B.1.evalAtom lo) (move B) ∧
              OrdLt B.1 (move B) (B.1.evalAtom hi)) ∧
            SpoilerWinsWithPattern ordLang []
              (obliviousExtend 𝒜) { B' | ∃ B : ℬ, B' = B.1.addPebble (move B) } := by
        intro k lo hi 𝒜 ℬ h𝒜 hℬ
        have hex : ∀ B : ℬ, ∃ b : B.1.carrier,
            OrdLt B.1 (B.1.evalAtom lo) b ∧ OrdLt B.1 b (B.1.evalAtom hi) := fun B => by
          obtain ⟨d, hd, hlen⟩ := hℬ B.1 B.2
          obtain ⟨b, _, _, h1, _, h2, _⟩ := hlen.exists_step (s := 1) (by omega)
          exact ⟨b, h1 (by omega), h2 (by omega)⟩
        refine ⟨fun B => (hex B).choose, fun B => (hex B).choose_spec, ?_⟩
        rw [spoilerWinsWithPattern_nil_iff]
        rintro A' hA' B' ⟨B, rfl⟩ hm
        obtain ⟨A, hA, a, rfl⟩ := mem_obliviousExtend_iff.1 hA'
        obtain ⟨d, _, hd, hlen⟩ := h𝒜 A hA
        have hb := (hex B).choose_spec
        have hlt1 : OrdLt A (A.evalAtom lo) a := by
          have h := (hm.ordLt_iff (liftAtom lo) (.inl (Fin.last k))).2
          rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_last,
            evalAtom_addPebble_liftAtom, evalAtom_addPebble_last] at h
          exact h hb.1
        have hlt2 : OrdLt A a (A.evalAtom hi) := by
          have h := (hm.ordLt_iff (.inl (Fin.last k)) (liftAtom hi)).2
          rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_last,
            evalAtom_addPebble_liftAtom, evalAtom_addPebble_last] at h
          exact h hb.2
        exact hlen.no_strict_between_of_le_one hd a ⟨hlt1, hlt2⟩
      refine ⟨fun lo hi 𝒜 ℬ h𝒜 hℬ => by
        rw [cmaPattern_all_one, List.tail_cons]; exact hall1 lo hi 𝒜 ℬ h𝒜 hℬ, ?_⟩
      intro k lo hi 𝒜 ℬ h𝒜 hℬ
      let move : ∀ A : 𝒜, A.1.carrier := fun A => A.1.evalAtom lo
      refine ⟨move, fun A => ?_, ?_⟩
      · obtain ⟨d, hd1, _, hlen⟩ := h𝒜 A.1 A.2
        obtain ⟨a₀, _, _, _, h0, hlt, hnot⟩ := hlen.exists_step (s := 0) (by omega)
        have heq : a₀ = move A := h0 rfl
        rw [← heq]
        exact ⟨hnot, hlt (by omega)⟩
      · rw [cmaPattern_ex_one, List.tail_cons]
        have hstep := hall1 (liftAtom lo) (liftAtom hi)
          { A' | ∃ A : 𝒜, A' = A.1.addPebble (move A) } (obliviousExtend ℬ)
          (by
            rintro _ ⟨A, rfl⟩
            obtain ⟨d, hd1, hd2, hlen⟩ := h𝒜 A.1 A.2
            exact ⟨d, hd1, hd2, hlen.addPebble _⟩)
          (by
            rintro _ hB'
            obtain ⟨B, hB, b, rfl⟩ := mem_obliviousExtend_iff.1 hB'
            obtain ⟨d, hd, hlen⟩ := hℬ B hB
            exact ⟨d, hd, hlen.addPebble _⟩)
        obtain ⟨move2, _, hwin2⟩ := hstep
        exact spoilerWinsWithPattern_all_iff.2 ⟨move2, hwin2⟩
    | 2, _ =>
      constructor
      · intro k lo hi 𝒜 ℬ h𝒜 hℬ
        have hex : ∀ B : ℬ, ∃ b₁ : B.1.carrier,
            OrdLt B.1 (B.1.evalAtom lo) b₁ ∧ OrdLt B.1 b₁ (B.1.evalAtom hi) ∧
            ∃ d₂, 1 < d₂ ∧ HasIntervalLen (B.1.addPebble b₁) (.inl (Fin.last k))
              (liftAtom hi) d₂ := fun B => by
          obtain ⟨d, hd, hlen⟩ := hℬ B.1 B.2
          obtain ⟨b₁, _, hR, h1, _, h2, _⟩ := hlen.exists_step (s := 1) (by omega)
          exact ⟨b₁, h1 (by omega), h2 (by omega), d - 1, by omega, hR⟩
        let move₁ : ∀ B : ℬ, B.1.carrier := fun B => (hex B).choose
        refine ⟨move₁, fun B => ⟨(hex B).choose_spec.1, (hex B).choose_spec.2.1⟩, ?_⟩
        rw [cmaPattern_all_two, List.tail_cons, spoilerWinsWithPattern_all_iff]
        let ℬ₁ : Set (PebbledStructure.{0, 0, 0} ordLang (k + 1)) :=
          { B' | ∃ B : ℬ, B' = B.1.addPebble (move₁ B) }
        have hex₂ : ∀ B' : ℬ₁, ∃ b₂ : B'.1.carrier,
            OrdLt B'.1 (B'.1.evalAtom (.inl (Fin.last k))) b₂ ∧
            OrdLt B'.1 b₂ (B'.1.evalAtom (liftAtom hi)) := fun B' => by
          obtain ⟨B, hB'⟩ := B'.2
          obtain ⟨_, _, d₂, hd₂, hR⟩ := (hex B).choose_spec
          rw [← hB'] at hR
          obtain ⟨b₂, _, _, h1, _, h2, _⟩ := hR.exists_step (s := 1) (by omega)
          exact ⟨b₂, h1 (by omega), h2 (by omega)⟩
        refine ⟨fun B' => (hex₂ B').choose, ?_⟩
        rw [spoilerWinsWithPattern_nil_iff]
        rintro A'' hA'' B'' ⟨B', rfl⟩ hm
        obtain ⟨A', hA', a₂, rfl⟩ := mem_obliviousExtend_iff.1 hA''
        obtain ⟨A, hA, a₁, rfl⟩ := mem_obliviousExtend_iff.1 hA'
        obtain ⟨d, _, hd, hlen⟩ := h𝒜 A hA
        obtain ⟨B, hB'⟩ := B'.2
        have hb₁ := (hex B).choose_spec
        have hb₂ := (hex₂ B').choose_spec
        have hlo1 : OrdLt (B'.1.addPebble (hex₂ B').choose)
            ((B'.1.addPebble _).evalAtom (liftAtom (liftAtom lo)))
            ((B'.1.addPebble _).evalAtom (liftAtom (.inl (Fin.last k)))) := by
          rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_liftAtom]
          change OrdLt B'.1 (B'.1.evalAtom (liftAtom lo)) (B'.1.evalAtom (.inl (Fin.last k)))
          rw [hB', evalAtom_addPebble_liftAtom, evalAtom_addPebble_last]
          exact hb₁.1
        have h12 : OrdLt (B'.1.addPebble (hex₂ B').choose)
            ((B'.1.addPebble _).evalAtom (liftAtom (.inl (Fin.last k))))
            ((B'.1.addPebble _).evalAtom (.inl (Fin.last (k + 1)))) := by
          rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_last]
          exact hb₂.1
        have h2hi : OrdLt (B'.1.addPebble (hex₂ B').choose)
            ((B'.1.addPebble _).evalAtom (.inl (Fin.last (k + 1))))
            ((B'.1.addPebble _).evalAtom (liftAtom (liftAtom hi))) := by
          rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_last]
          exact hb₂.2
        have hA1 : OrdLt A (A.evalAtom lo) a₁ := by
          have h := (hm.ordLt_iff (liftAtom (liftAtom lo)) (liftAtom (.inl (Fin.last k)))).2 hlo1
          rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_liftAtom,
            evalAtom_addPebble_liftAtom, evalAtom_addPebble_last] at h
          exact h
        have hA2 : OrdLt A a₁ a₂ := by
          have h := (hm.ordLt_iff (liftAtom (.inl (Fin.last k))) (.inl (Fin.last (k + 1)))).2 h12
          rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_last,
            evalAtom_addPebble_last] at h
          exact h
        have hA3 : OrdLt A a₂ (A.evalAtom hi) := by
          have h := (hm.ordLt_iff (.inl (Fin.last (k + 1))) (liftAtom (liftAtom hi))).2 h2hi
          rw [evalAtom_addPebble_last, evalAtom_addPebble_liftAtom,
            evalAtom_addPebble_liftAtom] at h
          exact h
        exact hlen.no_two_between_of_le_two hd a₁ a₂ ⟨hA1, hA2, hA3⟩
      · intro k lo hi 𝒜 ℬ h𝒜 hℬ
        have hex : ∀ A : 𝒜, ∃ a₁ : A.1.carrier,
            ¬ OrdLt A.1 a₁ (A.1.evalAtom lo) ∧ OrdLt A.1 a₁ (A.1.evalAtom hi) ∧
            (∃ s₁ ≤ 1, HasIntervalLen (A.1.addPebble a₁) (liftAtom lo) (.inl (Fin.last k)) s₁) ∧
            (∃ s₂ ≤ 1, HasIntervalLen (A.1.addPebble a₁) (.inl (Fin.last k)) (liftAtom hi) s₂) :=
          fun A => by
            obtain ⟨d, hd1, hd2, hlen⟩ := h𝒜 A.1 A.2
            obtain ⟨a₁, hL, hR, _, _, hlt, hnot⟩ := hlen.exists_step (s := d / 2) (by omega)
            exact ⟨a₁, hnot, hlt (by omega), ⟨d / 2, by omega, hL⟩, ⟨d - d / 2, by omega, hR⟩⟩
        let move₁ : ∀ A : 𝒜, A.1.carrier := fun A => (hex A).choose
        refine ⟨move₁, fun A => ⟨(hex A).choose_spec.1, (hex A).choose_spec.2.1⟩, ?_⟩
        rw [cmaPattern_ex_two, List.tail_cons]
        let 𝒜₁ : Set (PebbledStructure.{0, 0, 0} ordLang (k + 1)) :=
          { A' | ∃ A : 𝒜, A' = A.1.addPebble (move₁ A) }
        let ℬ₁' : Set (PebbledStructure.{0, 0, 0} ordLang (k + 1)) :=
          { B' ∈ obliviousExtend ℬ |
            ¬ OrdLt B' (B'.evalAtom (.inl (Fin.last k))) (B'.evalAtom (liftAtom lo)) ∧
            OrdLt B' (B'.evalAtom (.inl (Fin.last k))) (B'.evalAtom (liftAtom hi)) }
        refine spoilerWinsWithPattern_filter_right (ℬ' := ℬ₁') ?_ ?_
        · rintro B' hB' hnot A' ⟨A, rfl⟩ hm
          have hA := (hex A).choose_spec
          have h1 : ¬ OrdLt B' (B'.evalAtom (.inl (Fin.last k))) (B'.evalAtom (liftAtom lo)) := by
            rw [← hm.ordLt_iff, evalAtom_addPebble_liftAtom, evalAtom_addPebble_last]
            exact hA.1
          have h2 : OrdLt B' (B'.evalAtom (.inl (Fin.last k))) (B'.evalAtom (liftAtom hi)) := by
            rw [← hm.ordLt_iff, evalAtom_addPebble_liftAtom, evalAtom_addPebble_last]
            exact hA.2.1
          exact hnot ⟨hB', h1, h2⟩
        · rw [spoilerWinsWithPattern_all_iff]
          have hex₂ : ∀ B' : ℬ₁', ∃ b₂ : B'.1.carrier,
              (OrdLt B'.1 (B'.1.evalAtom (liftAtom lo)) b₂ ∧
                OrdLt B'.1 b₂ (B'.1.evalAtom (.inl (Fin.last k)))) ∨
              (OrdLt B'.1 (B'.1.evalAtom (.inl (Fin.last k))) b₂ ∧
                OrdLt B'.1 b₂ (B'.1.evalAtom (liftAtom hi))) := fun B' => by
            obtain ⟨hmem, h1, h2⟩ := B'.2
            obtain ⟨B, hB, b₁, hBeq⟩ := mem_obliviousExtend_iff.1 hmem
            obtain ⟨d, hd, hlen⟩ := hℬ B hB
            have h1' : ¬ OrdLt B b₁ (B.evalAtom lo) := by
              rw [hBeq, evalAtom_addPebble_liftAtom, evalAtom_addPebble_last] at h1
              exact h1
            have h2' : OrdLt B b₁ (B.evalAtom hi) := by
              rw [hBeq, evalAtom_addPebble_liftAtom, evalAtom_addPebble_last] at h2
              exact h2
            obtain ⟨s₁, s₂, hsum, _, hL, hR, _⟩ := hlen.split_at b₁ h1' h2'
            rw [← hBeq] at hL hR
            by_cases hs1 : 1 < s₁
            · obtain ⟨b₂, _, _, ha, _, hb, _⟩ := hL.exists_step (s := 1) (by omega)
              exact ⟨b₂, Or.inl ⟨ha (by omega), hb (by omega)⟩⟩
            · obtain ⟨b₂, _, _, ha, _, hb, _⟩ := hR.exists_step (s := 1) (by omega)
              exact ⟨b₂, Or.inr ⟨ha (by omega), hb (by omega)⟩⟩
          refine ⟨fun B' => (hex₂ B').choose, ?_⟩
          rw [spoilerWinsWithPattern_nil_iff]
          rintro A'' hA'' B'' ⟨B', rfl⟩ hm
          obtain ⟨A', ⟨A, rfl⟩, a₂, rfl⟩ := mem_obliviousExtend_iff.1 hA''
          obtain ⟨_, _, ⟨s₁, hs₁, hL⟩, ⟨s₂, hs₂, hR⟩⟩ := (hex A).choose_spec
          rcases (hex₂ B').choose_spec with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hA1 : OrdLt (A.1.addPebble (move₁ A))
                ((A.1.addPebble (move₁ A)).evalAtom (liftAtom lo)) a₂ := by
              have h := (hm.ordLt_iff (liftAtom (liftAtom lo)) (.inl (Fin.last (k + 1)))).2
              rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_last,
                evalAtom_addPebble_liftAtom, evalAtom_addPebble_last] at h
              exact h h1
            have hA2 : OrdLt (A.1.addPebble (move₁ A)) a₂
                ((A.1.addPebble (move₁ A)).evalAtom (.inl (Fin.last k))) := by
              have h := (hm.ordLt_iff (.inl (Fin.last (k + 1))) (liftAtom (.inl (Fin.last k)))).2
              rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_last,
                evalAtom_addPebble_liftAtom, evalAtom_addPebble_last] at h
              exact h h2
            exact hL.no_strict_between_of_le_one hs₁ a₂ ⟨hA1, hA2⟩
          · have hA1 : OrdLt (A.1.addPebble (move₁ A))
                ((A.1.addPebble (move₁ A)).evalAtom (.inl (Fin.last k))) a₂ := by
              have h := (hm.ordLt_iff (liftAtom (.inl (Fin.last k))) (.inl (Fin.last (k + 1)))).2
              simp only [evalAtom_addPebble_liftAtom, evalAtom_addPebble_last,
                ordLt_addPebble] at h ⊢
              exact h h1
            have hA2 : OrdLt (A.1.addPebble (move₁ A)) a₂
                ((A.1.addPebble (move₁ A)).evalAtom (liftAtom hi)) := by
              have h := (hm.ordLt_iff (.inl (Fin.last (k + 1))) (liftAtom (liftAtom hi))).2
              rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_last,
                evalAtom_addPebble_liftAtom, evalAtom_addPebble_last] at h
              exact h h2
            exact hR.no_strict_between_of_le_one hs₂ a₂ ⟨hA1, hA2⟩
    | n + 3, _ =>
      let m := n + 3
      constructor
      · -- Case `Q = .all`, `m = n + 3 ≥ 3`
        intro k lo hi 𝒜 ℬ h𝒜 hℬ
        let ℓL := (m - 1) / 2
        let ℓR := m / 2
        let step := (m + 1) / 2
        have hℓL_pos : 1 ≤ ℓL := by omega
        have hℓR_pos : 1 ≤ ℓR := by omega
        have hℓL_lt : ℓL < m := by omega
        have hℓR_lt : ℓR < m := by omega
        have hex₁ : ∀ B : ℬ, ∃ b₁ : B.1.carrier,
            OrdLt B.1 (B.1.evalAtom lo) b₁ ∧ OrdLt B.1 b₁ (B.1.evalAtom hi) ∧
            (∃ dL, ℓL < dL ∧ HasIntervalLen (B.1.addPebble b₁) (liftAtom lo)
              (.inl (Fin.last k)) dL) ∧
            (∃ dR, ℓR < dR ∧ HasIntervalLen (B.1.addPebble b₁) (.inl (Fin.last k))
              (liftAtom hi) dR) := fun B => by
          obtain ⟨d, hd, hlen⟩ := hℬ B.1 B.2
          obtain ⟨b₁, hL, hR, h1, _, h2, _⟩ := hlen.exists_step (s := step) (by omega)
          exact ⟨b₁, h1 (by omega), h2 (by omega), ⟨step, by omega, hL⟩, ⟨d - step, by omega, hR⟩⟩
        let move₁ : ∀ B : ℬ, B.1.carrier := fun B => (hex₁ B).choose
        refine ⟨move₁, fun B => ⟨(hex₁ B).choose_spec.1, (hex₁ B).choose_spec.2.1⟩, ?_⟩
        rw [cmaPattern_all_ge_three (by omega), List.tail_cons]
        let ℬ₁ : Set (PebbledStructure.{0, 0, 0} ordLang (k + 1)) :=
          { B' | ∃ B : ℬ, B' = B.1.addPebble (move₁ B) }
        let 𝒜₁' : Set (PebbledStructure.{0, 0, 0} ordLang (k + 1)) :=
          { A' ∈ obliviousExtend 𝒜 |
            OrdLt A' (A'.evalAtom (liftAtom lo)) (A'.evalAtom (.inl (Fin.last k))) ∧
            OrdLt A' (A'.evalAtom (.inl (Fin.last k))) (A'.evalAtom (liftAtom hi)) }
        refine spoilerWinsWithPattern_filter_left (𝒜' := 𝒜₁') ?_ ?_
        · rintro A' hA' hnot B' ⟨B, rfl⟩ hm
          have hB := (hex₁ B).choose_spec
          have h1 : OrdLt A' (A'.evalAtom (liftAtom lo)) (A'.evalAtom (.inl (Fin.last k))) := by
            rw [hm.ordLt_iff, evalAtom_addPebble_liftAtom, evalAtom_addPebble_last]
            exact hB.1
          have h2 : OrdLt A' (A'.evalAtom (.inl (Fin.last k))) (A'.evalAtom (liftAtom hi)) := by
            rw [hm.ordLt_iff, evalAtom_addPebble_liftAtom, evalAtom_addPebble_last]
            exact hB.2.1
          exact hnot ⟨hA', h1, h2⟩
        · let 𝒜L : Set (PebbledStructure.{0, 0, 0} ordLang (k + 1)) :=
            { A' ∈ 𝒜₁' | ∃ dL, 1 ≤ dL ∧ dL ≤ ℓL ∧
              HasIntervalLen A' (liftAtom lo) (.inl (Fin.last k)) dL }
          let 𝒜R : Set (PebbledStructure.{0, 0, 0} ordLang (k + 1)) := 𝒜₁' \ 𝒜L
          have h𝒜R : ∀ A' ∈ 𝒜R, ∃ dR, 1 ≤ dR ∧ dR ≤ ℓR ∧
              HasIntervalLen A' (.inl (Fin.last k)) (liftAtom hi) dR := by
            rintro A' ⟨⟨hmem, h1, h2⟩, hnotL⟩
            obtain ⟨A, hA, a₁, rfl⟩ := mem_obliviousExtend_iff.1 hmem
            obtain ⟨d, _, hd, hlen⟩ := h𝒜 A hA
            have h1' : OrdLt A (A.evalAtom lo) a₁ := by
              rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_last] at h1; exact h1
            have h2' : OrdLt A a₁ (A.evalAtom hi) := by
              rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_last] at h2; exact h2
            have hnot1 : ¬ OrdLt A a₁ (A.evalAtom lo) := by
              obtain ⟨N, e, hlt, _⟩ := hlen
              have := (hlt _ _).1 h1'
              rw [hlt]; exact not_lt.2 this.le
            obtain ⟨s₁, s₂, hsum, hs₂, hL, hR, hs₁⟩ := hlen.split_at a₁ hnot1 h2'
            have hs₁_gt : ℓL < s₁ := by
              by_contra hle
              exact hnotL ⟨⟨hmem, h1, h2⟩, s₁, hs₁ h1', by omega, hL⟩
            exact ⟨s₂, hs₂, by omega, hR⟩
          have hℬL : ∀ B' ∈ ℬ₁, ∃ dL, ℓL < dL ∧
              HasIntervalLen B' (liftAtom lo) (.inl (Fin.last k)) dL := by
            rintro _ ⟨B, rfl⟩; exact (hex₁ B).choose_spec.2.2.1
          have hℬR : ∀ B' ∈ ℬ₁, ∃ dR, ℓR < dR ∧
              HasIntervalLen B' (.inl (Fin.last k)) (liftAtom hi) dR := by
            rintro _ ⟨B, rfl⟩; exact (hex₁ B).choose_spec.2.2.2
          obtain ⟨moveL, hmoveL, hwinL⟩ :=
            (ih ℓL hℓL_lt hℓL_pos).2 (liftAtom lo) (.inl (Fin.last k)) 𝒜L ℬ₁
              (fun _ h => h.2) hℬL
          obtain ⟨moveR, hmoveR, hwinR⟩ :=
            (ih ℓR hℓR_lt hℓR_pos).2 (.inl (Fin.last k)) (liftAtom hi) 𝒜R ℬ₁ h𝒜R hℬR
          have hcons : cmaPattern .ex ℓR = .ex :: (cmaPattern .ex ℓR).tail := by
            cases hpat : cmaPattern .ex ℓR with
            | nil =>
              have := cmaPattern_head? .ex ℓR; rw [hpat] at this; cases this
            | cons q t =>
              have := cmaPattern_head? .ex ℓR; rw [hpat] at this
              injection this with hq; subst hq; rfl
          rw [hcons, spoilerWinsWithPattern_ex_iff]
          classical
          let move₂ : ∀ A' : 𝒜₁', A'.1.carrier := fun A' =>
            if h : A'.1 ∈ 𝒜L then moveL ⟨A'.1, h⟩ else moveR ⟨A'.1, ⟨A'.2, h⟩⟩
          refine ⟨move₂, ?_⟩
          let 𝒜₂L : Set (PebbledStructure.{0, 0, 0} ordLang (k + 2)) :=
            { A'' | ∃ A' : 𝒜L, A'' = A'.1.addPebble (moveL A') }
          let 𝒜₂R : Set (PebbledStructure.{0, 0, 0} ordLang (k + 2)) :=
            { A'' | ∃ A' : 𝒜R, A'' = A'.1.addPebble (moveR A') }
          let ℬ₂L : Set (PebbledStructure.{0, 0, 0} ordLang (k + 2)) :=
            { B'' ∈ obliviousExtend ℬ₁ |
              OrdLt B'' (B''.evalAtom (.inl (Fin.last (k + 1))))
                (B''.evalAtom (liftAtom (.inl (Fin.last k)))) }
          let ℬ₂R : Set (PebbledStructure.{0, 0, 0} ordLang (k + 2)) :=
            { B'' ∈ obliviousExtend ℬ₁ |
              ¬ OrdLt B'' (B''.evalAtom (.inl (Fin.last (k + 1))))
                (B''.evalAtom (liftAtom (.inl (Fin.last k)))) }
          have hsub_tail : List.Sublist (cmaPattern .ex ℓL).tail (cmaPattern .ex ℓR).tail := by
            have hsub := cmaPattern_sublist_of_le .ex hℓL_pos (by omega : ℓL ≤ ℓR)
            have hLcons : cmaPattern .ex ℓL = .ex :: (cmaPattern .ex ℓL).tail := by
              cases hpat : cmaPattern .ex ℓL with
              | nil =>
                have := cmaPattern_head? .ex ℓL; rw [hpat] at this; cases this
              | cons q t =>
                have := cmaPattern_head? .ex ℓL; rw [hpat] at this
                injection this with hq; subst hq; rfl
            rw [hLcons, hcons] at hsub
            exact sublist_tail_of_cons_sublist hsub
          have hℬ₂L_sub : ℬ₂L ⊆ obliviousExtend ℬ₁ := fun _ h => h.1
          have hℬ₂R_sub : ℬ₂R ⊆ obliviousExtend ℬ₁ := fun _ h => h.1
          have hwinL' : SpoilerWinsWithPattern ordLang (cmaPattern .ex ℓR).tail 𝒜₂L ℬ₂L :=
            (hwinL.mono Set.Subset.rfl hℬ₂L_sub).of_sublist hsub_tail
          have hwinR' : SpoilerWinsWithPattern ordLang (cmaPattern .ex ℓR).tail 𝒜₂R ℬ₂R :=
            hwinR.mono Set.Subset.rfl hℬ₂R_sub
          have hpartA : { A'' | ∃ A' : 𝒜₁', A'' = A'.1.addPebble (move₂ A') } ⊆ 𝒜₂L ∪ 𝒜₂R := by
            rintro A'' ⟨A', rfl⟩
            by_cases h : A'.1 ∈ 𝒜L
            · exact Or.inl ⟨⟨A'.1, h⟩, by simp [move₂, h]⟩
            · exact Or.inr ⟨⟨A'.1, ⟨A'.2, h⟩⟩, by simp [move₂, h]⟩
          have hpartB : obliviousExtend ℬ₁ ⊆ ℬ₂L ∪ ℬ₂R := by
            intro B'' hB''
            by_cases h : OrdLt B'' (B''.evalAtom (.inl (Fin.last (k + 1))))
                (B''.evalAtom (liftAtom (.inl (Fin.last k))))
            · exact Or.inl ⟨hB'', h⟩
            · exact Or.inr ⟨hB'', h⟩
          refine (parallelPlay_preseparated hwinL' hwinR' ?_ ?_).mono hpartA hpartB
          · rintro A'' ⟨A', rfl⟩ B'' hB'' hm
            have hltA := (hmoveL A').2
            apply hB''.2
            rw [← hm.ordLt_iff, evalAtom_addPebble_liftAtom, evalAtom_addPebble_last]
            exact hltA
          · rintro A'' ⟨A', rfl⟩ B'' hB'' hm
            have hnot := (hmoveR A').1
            have hltB := hB''.2
            rw [← hm.ordLt_iff, evalAtom_addPebble_liftAtom, evalAtom_addPebble_last] at hltB
            exact hnot hltB
      · -- Case `Q = .ex`, `m = n + 3 ≥ 3`
        intro k lo hi 𝒜 ℬ h𝒜 hℬ
        let ℓL := m / 2
        let ℓR := (m + 1) / 2
        have hℓL_pos : 1 ≤ ℓL := by omega
        have hℓR_pos : 1 ≤ ℓR := by omega
        have hℓL_lt : ℓL < m := by omega
        have hℓR_lt : ℓR < m := by omega
        have hex₁ : ∀ A : 𝒜, ∃ a₁ : A.1.carrier,
            ¬ OrdLt A.1 a₁ (A.1.evalAtom lo) ∧ OrdLt A.1 a₁ (A.1.evalAtom hi) ∧
            (∃ dL ≤ ℓL, HasIntervalLen (A.1.addPebble a₁) (liftAtom lo)
              (.inl (Fin.last k)) dL) ∧
            (∃ dR, 1 ≤ dR ∧ dR ≤ ℓR ∧ HasIntervalLen (A.1.addPebble a₁) (.inl (Fin.last k))
              (liftAtom hi) dR) := fun A => by
          obtain ⟨d, hd1, hd2, hlen⟩ := h𝒜 A.1 A.2
          obtain ⟨a₁, hL, hR, _, _, hlt, hnot⟩ := hlen.exists_step (s := d / 2) (by omega)
          exact ⟨a₁, hnot, hlt (by omega), ⟨d / 2, by omega, hL⟩,
            ⟨d - d / 2, by omega, by omega, hR⟩⟩
        let move₁ : ∀ A : 𝒜, A.1.carrier := fun A => (hex₁ A).choose
        refine ⟨move₁, fun A => ⟨(hex₁ A).choose_spec.1, (hex₁ A).choose_spec.2.1⟩, ?_⟩
        rw [cmaPattern_ex_ge_two (by omega), List.tail_cons]
        let 𝒜₁ : Set (PebbledStructure.{0, 0, 0} ordLang (k + 1)) :=
          { A' | ∃ A : 𝒜, A' = A.1.addPebble (move₁ A) }
        let ℬ₁' : Set (PebbledStructure.{0, 0, 0} ordLang (k + 1)) :=
          { B' ∈ obliviousExtend ℬ |
            ¬ OrdLt B' (B'.evalAtom (.inl (Fin.last k))) (B'.evalAtom (liftAtom lo)) ∧
            OrdLt B' (B'.evalAtom (.inl (Fin.last k))) (B'.evalAtom (liftAtom hi)) }
        refine spoilerWinsWithPattern_filter_right (ℬ' := ℬ₁') ?_ ?_
        · rintro B' hB' hnot A' ⟨A, rfl⟩ hm
          have hA := (hex₁ A).choose_spec
          have h1 : ¬ OrdLt B' (B'.evalAtom (.inl (Fin.last k))) (B'.evalAtom (liftAtom lo)) := by
            rw [← hm.ordLt_iff, evalAtom_addPebble_liftAtom, evalAtom_addPebble_last]
            exact hA.1
          have h2 : OrdLt B' (B'.evalAtom (.inl (Fin.last k))) (B'.evalAtom (liftAtom hi)) := by
            rw [← hm.ordLt_iff, evalAtom_addPebble_liftAtom, evalAtom_addPebble_last]
            exact hA.2.1
          exact hnot ⟨hB', h1, h2⟩
        · let ℬL : Set (PebbledStructure.{0, 0, 0} ordLang (k + 1)) :=
            { B' ∈ ℬ₁' | ∃ dL, ℓL < dL ∧
              HasIntervalLen B' (liftAtom lo) (.inl (Fin.last k)) dL }
          let ℬR : Set (PebbledStructure.{0, 0, 0} ordLang (k + 1)) := ℬ₁' \ ℬL
          have hℬR : ∀ B' ∈ ℬR, ∃ dR, ℓR < dR ∧
              HasIntervalLen B' (.inl (Fin.last k)) (liftAtom hi) dR := by
            rintro B' ⟨⟨hmem, h1, h2⟩, hnotL⟩
            obtain ⟨B, hB, b₁, rfl⟩ := mem_obliviousExtend_iff.1 hmem
            obtain ⟨d, hd, hlen⟩ := hℬ B hB
            have h1' : ¬ OrdLt B b₁ (B.evalAtom lo) := by
              rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_last] at h1; exact h1
            have h2' : OrdLt B b₁ (B.evalAtom hi) := by
              rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_last] at h2; exact h2
            obtain ⟨s₁, s₂, hsum, _, hL, hR, _⟩ := hlen.split_at b₁ h1' h2'
            have hs₁_le : s₁ ≤ ℓL := by
              by_contra hgt
              exact hnotL ⟨⟨hmem, h1, h2⟩, s₁, by omega, hL⟩
            exact ⟨s₂, by omega, hR⟩
          let 𝒜₁_pos : Set (PebbledStructure.{0, 0, 0} ordLang (k + 1)) :=
            { A' ∈ 𝒜₁ | ∃ dL, 1 ≤ dL ∧ dL ≤ ℓL ∧
              HasIntervalLen A' (liftAtom lo) (.inl (Fin.last k)) dL }
          have h𝒜R : ∀ A' ∈ 𝒜₁, ∃ dR, 1 ≤ dR ∧ dR ≤ ℓR ∧
              HasIntervalLen A' (.inl (Fin.last k)) (liftAtom hi) dR := by
            rintro _ ⟨A, rfl⟩; exact (hex₁ A).choose_spec.2.2.2
          obtain ⟨moveL, hmoveL, hwinL⟩ :=
            (ih ℓL hℓL_lt hℓL_pos).1 (liftAtom lo) (.inl (Fin.last k)) 𝒜₁_pos ℬL
              (fun _ h => h.2) (fun _ h => h.2)
          obtain ⟨moveR, hmoveR, hwinR⟩ :=
            (ih ℓR hℓR_lt hℓR_pos).1 (.inl (Fin.last k)) (liftAtom hi) 𝒜₁ ℬR h𝒜R hℬR
          have hcons : cmaPattern .all ℓR = .all :: (cmaPattern .all ℓR).tail := by
            cases hpat : cmaPattern .all ℓR with
            | nil =>
              have := cmaPattern_head? .all ℓR; rw [hpat] at this; cases this
            | cons q t =>
              have := cmaPattern_head? .all ℓR; rw [hpat] at this
              injection this with hq; subst hq; rfl
          rw [hcons, spoilerWinsWithPattern_all_iff]
          classical
          let move₂ : ∀ B' : ℬ₁', B'.1.carrier := fun B' =>
            if h : B'.1 ∈ ℬL then moveL ⟨B'.1, h⟩ else moveR ⟨B'.1, ⟨B'.2, h⟩⟩
          refine ⟨move₂, ?_⟩
          let ℬ₂L : Set (PebbledStructure.{0, 0, 0} ordLang (k + 2)) :=
            { B'' | ∃ B' : ℬL, B'' = B'.1.addPebble (moveL B') }
          let ℬ₂R : Set (PebbledStructure.{0, 0, 0} ordLang (k + 2)) :=
            { B'' | ∃ B' : ℬR, B'' = B'.1.addPebble (moveR B') }
          let 𝒜₂L : Set (PebbledStructure.{0, 0, 0} ordLang (k + 2)) :=
            { A'' ∈ obliviousExtend 𝒜₁ |
              OrdLt A'' (A''.evalAtom (liftAtom (liftAtom lo)))
                (A''.evalAtom (.inl (Fin.last (k + 1)))) ∧
              OrdLt A'' (A''.evalAtom (.inl (Fin.last (k + 1))))
                (A''.evalAtom (liftAtom (.inl (Fin.last k)))) }
          let 𝒜₂R : Set (PebbledStructure.{0, 0, 0} ordLang (k + 2)) :=
            { A'' ∈ obliviousExtend 𝒜₁ |
              OrdLt A'' (A''.evalAtom (liftAtom (.inl (Fin.last k))))
                (A''.evalAtom (.inl (Fin.last (k + 1)))) ∧
              OrdLt A'' (A''.evalAtom (.inl (Fin.last (k + 1))))
                (A''.evalAtom (liftAtom (liftAtom hi))) }
          refine spoilerWinsWithPattern_filter_left (𝒜' := 𝒜₂L ∪ 𝒜₂R) ?_ ?_
          · rintro A'' hA'' hnot B'' ⟨B', rfl⟩ hm
            by_cases hL : B'.1 ∈ ℬL
            · have hmv := hmoveL ⟨B'.1, hL⟩
              have h1 : OrdLt A'' (A''.evalAtom (liftAtom (liftAtom lo)))
                  (A''.evalAtom (.inl (Fin.last (k + 1)))) := by
                rw [hm.ordLt_iff, evalAtom_addPebble_liftAtom, evalAtom_addPebble_last]
                simpa only [move₂, hL, ↓reduceDIte, ordLt_addPebble] using hmv.1
              have h2 : OrdLt A'' (A''.evalAtom (.inl (Fin.last (k + 1))))
                  (A''.evalAtom (liftAtom (.inl (Fin.last k)))) := by
                rw [hm.ordLt_iff, evalAtom_addPebble_liftAtom, evalAtom_addPebble_last]
                simpa only [move₂, hL, ↓reduceDIte, ordLt_addPebble] using hmv.2
              exact hnot (Or.inl ⟨hA'', h1, h2⟩)
            · have hmv := hmoveR ⟨B'.1, ⟨B'.2, hL⟩⟩
              have h1 : OrdLt A'' (A''.evalAtom (liftAtom (.inl (Fin.last k))))
                  (A''.evalAtom (.inl (Fin.last (k + 1)))) := by
                rw [hm.ordLt_iff, evalAtom_addPebble_liftAtom, evalAtom_addPebble_last]
                simpa only [move₂, hL, ↓reduceDIte, ordLt_addPebble] using hmv.1
              have h2 : OrdLt A'' (A''.evalAtom (.inl (Fin.last (k + 1))))
                  (A''.evalAtom (liftAtom (liftAtom hi))) := by
                rw [hm.ordLt_iff, evalAtom_addPebble_liftAtom, evalAtom_addPebble_last]
                simpa only [move₂, hL, ↓reduceDIte, ordLt_addPebble] using hmv.2
              exact hnot (Or.inr ⟨hA'', h1, h2⟩)
          · have hsub_tail : List.Sublist (cmaPattern .all ℓL).tail (cmaPattern .all ℓR).tail := by
              have hsub := cmaPattern_sublist_of_le .all hℓL_pos (by omega : ℓL ≤ ℓR)
              have hLcons : cmaPattern .all ℓL = .all :: (cmaPattern .all ℓL).tail := by
                cases hpat : cmaPattern .all ℓL with
                | nil =>
                  have := cmaPattern_head? .all ℓL; rw [hpat] at this; cases this
                | cons q t =>
                  have := cmaPattern_head? .all ℓL; rw [hpat] at this
                  injection this with hq; subst hq; rfl
              rw [hLcons, hcons] at hsub
              exact sublist_tail_of_cons_sublist hsub
            have h𝒜₂L_sub : 𝒜₂L ⊆ obliviousExtend 𝒜₁_pos := by
              rintro A'' ⟨hmem, h1, h2⟩
              obtain ⟨A', hA', a₂, rfl⟩ := mem_obliviousExtend_iff.1 hmem
              obtain ⟨A, rfl⟩ := hA'
              obtain ⟨_, _, ⟨dL, hdL, hlenL⟩, _⟩ := (hex₁ A).choose_spec
              have hdL_pos : 1 ≤ dL := by
                by_contra h0
                have hle : dL ≤ 1 := by omega
                have h1' : OrdLt (A.1.addPebble (move₁ A))
                    ((A.1.addPebble (move₁ A)).evalAtom (liftAtom lo)) a₂ := by
                  rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_last] at h1; exact h1
                have h2' : OrdLt (A.1.addPebble (move₁ A)) a₂
                    ((A.1.addPebble (move₁ A)).evalAtom (.inl (Fin.last k))) := by
                  rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_last] at h2; exact h2
                exact hlenL.no_strict_between_of_le_one hle a₂ ⟨h1', h2'⟩
              exact mem_obliviousExtend_iff.2 ⟨_, ⟨⟨A, rfl⟩, dL, hdL_pos, hdL, hlenL⟩, a₂, rfl⟩
            have h𝒜₂R_sub : 𝒜₂R ⊆ obliviousExtend 𝒜₁ := fun _ h => h.1
            have hwinL' : SpoilerWinsWithPattern ordLang (cmaPattern .all ℓR).tail 𝒜₂L ℬ₂L :=
              (hwinL.mono h𝒜₂L_sub Set.Subset.rfl).of_sublist hsub_tail
            have hwinR' : SpoilerWinsWithPattern ordLang (cmaPattern .all ℓR).tail 𝒜₂R ℬ₂R :=
              hwinR.mono h𝒜₂R_sub Set.Subset.rfl
            have hpartB : { B'' | ∃ B' : ℬ₁', B'' = B'.1.addPebble (move₂ B') } ⊆ ℬ₂L ∪ ℬ₂R := by
              rintro B'' ⟨B', rfl⟩
              by_cases hL : B'.1 ∈ ℬL
              · exact Or.inl ⟨⟨B'.1, hL⟩, by simp [move₂, hL]⟩
              · exact Or.inr ⟨⟨B'.1, ⟨B'.2, hL⟩⟩, by simp [move₂, hL]⟩
            refine (parallelPlay_preseparated hwinL' hwinR' ?_ ?_).mono Set.Subset.rfl hpartB
            · rintro A'' hA'' B'' ⟨B', rfl⟩ hm
              have hB1 : OrdLt (B'.1.addPebble (moveR B'))
                  ((B'.1.addPebble (moveR B')).evalAtom (liftAtom (.inl (Fin.last k))))
                  ((B'.1.addPebble (moveR B')).evalAtom (.inl (Fin.last (k + 1)))) := by
                rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_last]
                exact (hmoveR B').1
              have hA1 : OrdLt A'' (A''.evalAtom (liftAtom (.inl (Fin.last k))))
                  (A''.evalAtom (.inl (Fin.last (k + 1)))) := (hm.ordLt_iff _ _).2 hB1
              have hA2 := hA''.2.2
              obtain ⟨A', ⟨A, rfl⟩, a₂, rfl⟩ := mem_obliviousExtend_iff.1 hA''.1
              obtain ⟨_, _, _, ⟨_, _, _, hlenR⟩⟩ := (hex₁ A).choose_spec
              obtain ⟨N, e, hlt, _⟩ := hlenR
              exact lt_asymm ((hlt _ _).1 hA1) ((hlt _ _).1 hA2)
            · rintro A'' hA'' B'' ⟨B', rfl⟩ hm
              have hB1 : OrdLt (B'.1.addPebble (moveL B'))
                  ((B'.1.addPebble (moveL B')).evalAtom (.inl (Fin.last (k + 1))))
                  ((B'.1.addPebble (moveL B')).evalAtom (liftAtom (.inl (Fin.last k)))) := by
                rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_last]
                exact (hmoveL B').2
              have hA1 : OrdLt A'' (A''.evalAtom (.inl (Fin.last (k + 1))))
                  (A''.evalAtom (liftAtom (.inl (Fin.last k)))) := (hm.ordLt_iff _ _).2 hB1
              have hA2 := hA''.2.1
              obtain ⟨A', ⟨A, rfl⟩, a₂, rfl⟩ := mem_obliviousExtend_iff.1 hA''.1
              obtain ⟨_, _, _, ⟨_, _, _, hlenR⟩⟩ := (hex₁ A).choose_spec
              obtain ⟨N, e, hlt, _⟩ := hlenR
              exact lt_asymm ((hlt _ _).1 hA1) ((hlt _ _).1 hA2)

/-- Spoiler wins the interval game on `[lo, hi]` with pattern `cmaPattern Q ℓ` for every `Q` and
`ℓ ≥ 1` (Lemma `lem:cma-is-well-defined` and Claim `claim:splitrules`). -/
theorem cma_interval_win {Q : Quantifier} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {k : ℕ}
    (lo hi : Fin k ⊕ ordLang.Constants) (𝒜 ℬ : Set (PebbledStructure.{0, 0, 0} ordLang k))
    (h𝒜 : ∀ A ∈ 𝒜, ∃ d, 1 ≤ d ∧ d ≤ ℓ ∧ HasIntervalLen A lo hi d)
    (hℬ : ∀ B ∈ ℬ, ∃ d, ℓ < d ∧ HasIntervalLen B lo hi d) :
    SpoilerWinsWithPattern ordLang (cmaPattern Q ℓ) 𝒜 ℬ := by
  have hcons : cmaPattern Q ℓ = Q :: (cmaPattern Q ℓ).tail := by
    cases hpat : cmaPattern Q ℓ with
    | nil =>
      have := cmaPattern_head? Q ℓ; rw [hpat] at this; cases this
    | cons q t =>
      have := cmaPattern_head? Q ℓ; rw [hpat] at this
      injection this with hq; subst hq; rfl
  rw [hcons]
  cases Q with
  | all =>
    obtain ⟨move, _, hwin⟩ := (cma_interval_win_round1 ℓ hℓ).1 lo hi 𝒜 ℬ h𝒜 hℬ
    exact spoilerWinsWithPattern_all_iff.2 ⟨move, hwin⟩
  | ex =>
    obtain ⟨move, _, hwin⟩ := (cma_interval_win_round1 ℓ hℓ).2 lo hi 𝒜 ℬ h𝒜 hℬ
    exact spoilerWinsWithPattern_ex_iff.2 ⟨move, hwin⟩

/-- Spoiler wins `(L_{≤ ℓ}, L_{> ℓ})` with pattern `cmaPattern Q ℓ` for every `Q` and `ℓ ≥ 1`. -/
theorem cma_linearOrder_win (Q : Quantifier) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    SpoilerWinsWithPattern ordLang (cmaPattern Q ℓ) (LLe ℓ) (LGt ℓ) :=
  cma_interval_win hℓ (.inr .min) (.inr .max) (LLe ℓ) (LGt ℓ)
    (by
      intro A hA
      obtain ⟨m, hm1, hm2, rfl⟩ := mem_LLe_iff.1 hA
      exact ⟨m, hm1, hm2, hasIntervalLen_linearOrderBoard m⟩)
    (by
      intro B hB
      obtain ⟨m, hm, rfl⟩ := mem_LGt_iff.1 hB
      exact ⟨m, hm, hasIntervalLen_linearOrderBoard m⟩)

/-! ### Proposition `prop:irreduciblepatterns` and non-winnability of `MSL_{∃, 1}(1)` -/

/-- **Proposition `prop:irreduciblepatterns` (1)**: `MSL_{∀, 1}(1)` is winnable with `(∀)`. -/
theorem irreducible_all_one :
    SpoilerWinsWithPattern ordLang [.all] (LLe 1) (LGt 1) := by
  simpa only [cmaPattern_all_one] using cma_linearOrder_win .all (le_refl 1)

/-- **Proposition `prop:irreduciblepatterns` (2)**: `MSL_{∃, 2}(1)` is winnable with `(∃, ∀)`. -/
theorem irreducible_ex_one :
    SpoilerWinsWithPattern ordLang [.ex, .all] (LLe 1) (LGt 1) := by
  simpa only [cmaPattern_ex_one] using cma_linearOrder_win .ex (le_refl 1)

/-- **Proposition `prop:irreduciblepatterns` (3)**: `MSL_{∀, 2}(2)` is winnable with `(∀, ∀)`. -/
theorem irreducible_all_two :
    SpoilerWinsWithPattern ordLang [.all, .all] (LLe 2) (LGt 2) := by
  simpa only [cmaPattern_all_two] using cma_linearOrder_win .all (by omega : 1 ≤ 2)

/-- **Proposition `prop:irreduciblepatterns` (4)**: `MSL_{∀, 3}(2)` is winnable with
`(∀, ∃, ∀)`. -/
theorem irreducible_all_three_two :
    SpoilerWinsWithPattern ordLang [.all, .ex, .all] (LLe 2) (LGt 2) :=
  irreducible_all_two.of_sublist
    (.cons_cons Quantifier.all (.cons Quantifier.ex (.cons_cons Quantifier.all .slnil)))

/-- As remarked in Section 4.2, `MSL_{∃, 1}(1)` is not winnable by Spoiler. -/
theorem not_msl_ex_one_one :
    ¬ SpoilerWinsWithPattern ordLang [.ex] (LLe 1) (LGt 1) := by
  intro hwin
  obtain ⟨move, hnext⟩ := spoilerWinsWithPattern_ex_iff.1 hwin
  rw [spoilerWinsWithPattern_nil_iff] at hnext
  have hmem1 : linearOrderBoard 1 ∈ LLe 1 := mem_LLe_iff.2 ⟨1, le_refl 1, le_refl 1, rfl⟩
  have hmem2 : linearOrderBoard 2 ∈ LGt 1 := mem_LGt_iff.2 ⟨2, by omega, rfl⟩
  let a : Fin 2 := move ⟨linearOrderBoard 1, hmem1⟩
  let b : Fin 3 := if a.val = 0 then ⟨0, by omega⟩ else ⟨2, by omega⟩
  have hmatch : MatchingPair ((linearOrderBoard 1).addPebble a)
      ((linearOrderBoard 2).addPebble b) := by
    have ha : a.val = 0 ∨ a.val = 1 := by omega
    let valA : Fin 1 ⊕ ordLang.Constants → ℕ := fun x =>
      match x with | .inl _ => a.val | .inr .min => 0 | .inr .max => 1
    let valB : Fin 1 ⊕ ordLang.Constants → ℕ := fun x =>
      match x with | .inl _ => b.val | .inr .min => 0 | .inr .max => 2
    have hevA : ∀ x : Fin 1 ⊕ ordLang.Constants,
        (((linearOrderBoard 1).addPebble a).evalAtom x : Fin 2).val = valA x := by
      rintro (i | c)
      · have hi : i = Fin.last 0 := Subsingleton.elim _ _
        subst hi
        rw [evalAtom_addPebble_last]
      · rw [PebbledStructure.evalAtom_inr]
        cases c <;> rfl
    have hevB : ∀ x : Fin 1 ⊕ ordLang.Constants,
        (((linearOrderBoard 2).addPebble b).evalAtom x : Fin 3).val = valB x := by
      rintro (i | c)
      · have hi : i = Fin.last 0 := Subsingleton.elim _ _
        subst hi
        exact congrArg Fin.val (evalAtom_addPebble_last (linearOrderBoard 2) b)
      · rw [PebbledStructure.evalAtom_inr]
        cases c <;> rfl
    have hval_lt : ∀ x y, valA x < valA y ↔ valB x < valB y := by
      intro x y
      rcases x with i | c₁ <;> rcases y with j | c₂
      · simp [valA, valB]
      · cases c₂ <;> rcases ha with h | h <;> simp [valA, valB, b, h]
      · cases c₁ <;> rcases ha with h | h <;> simp [valA, valB, b, h]
      · cases c₁ <;> cases c₂ <;> simp [valA, valB]
    have hval_eq : ∀ x y, valA x = valA y ↔ valB x = valB y := by
      intro x y
      rcases x with i | c₁ <;> rcases y with j | c₂
      · simp [valA, valB]
      · cases c₂ <;> rcases ha with h | h <;> simp [valA, valB, b, h]
      · cases c₁ <;> rcases ha with h | h <;> simp [valA, valB, b, h]
      · cases c₁ <;> cases c₂ <;> simp [valA, valB]
    refine ⟨fun x y => ?_, fun R f => ?_⟩
    · let xA : Fin 2 := ((linearOrderBoard 1).addPebble a).evalAtom x
      let yA : Fin 2 := ((linearOrderBoard 1).addPebble a).evalAtom y
      let xB : Fin 3 := ((linearOrderBoard 2).addPebble b).evalAtom x
      let yB : Fin 3 := ((linearOrderBoard 2).addPebble b).evalAtom y
      change xA = yA ↔ xB = yB
      rw [Fin.ext_iff, Fin.ext_iff]
      change (((linearOrderBoard 1).addPebble a).evalAtom x : Fin 2).val =
        (((linearOrderBoard 1).addPebble a).evalAtom y : Fin 2).val ↔
        (((linearOrderBoard 2).addPebble b).evalAtom x : Fin 3).val =
        (((linearOrderBoard 2).addPebble b).evalAtom y : Fin 3).val
      rw [hevA x, hevA y, hevB x, hevB y]
      exact hval_eq x y
    · cases R with
      | lt =>
        let a0 : Fin 2 := ((linearOrderBoard 1).addPebble a).evalAtom (f 0)
        let a1 : Fin 2 := ((linearOrderBoard 1).addPebble a).evalAtom (f 1)
        let b0 : Fin 3 := ((linearOrderBoard 2).addPebble b).evalAtom (f 0)
        let b1 : Fin 3 := ((linearOrderBoard 2).addPebble b).evalAtom (f 1)
        change a0 < a1 ↔ b0 < b1
        rw [Fin.lt_def, Fin.lt_def]
        change (((linearOrderBoard 1).addPebble a).evalAtom (f 0) : Fin 2).val <
          (((linearOrderBoard 1).addPebble a).evalAtom (f 1) : Fin 2).val ↔
          (((linearOrderBoard 2).addPebble b).evalAtom (f 0) : Fin 3).val <
          (((linearOrderBoard 2).addPebble b).evalAtom (f 1) : Fin 3).val
        rw [hevA (f 0), hevA (f 1), hevB (f 0), hevB (f 1)]
        exact hval_lt (f 0) (f 1)
  exact hnext _ ⟨⟨linearOrderBoard 1, hmem1⟩, rfl⟩ _
    (mem_obliviousExtend_iff.2 ⟨_, hmem2, b, rfl⟩) hmatch

/-! ### Theorem `thm:q_vs_r` (`r(ℓ) ≤ q(ℓ) ≤ r(ℓ) + 1`) -/

/-- `q_Q(ℓ) ≤ q*_Q(ℓ)` for both `Q ∈ {∃, ∀}` and all `ℓ ≥ 1`. -/
theorem minQNStarting_le_qStar (Q : Quantifier) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    minQNStarting Q ℓ ≤ (cmaPattern Q ℓ).length := by
  obtain ⟨φ, hpre, hsep⟩ :=
    (spoilerWinsWithPattern_iff_exists_hasPrefix (L := ordLang)).1 (cma_linearOrder_win Q hℓ)
  exact minQNStarting_le (cmaPattern_head? Q ℓ) hpre hsep

/-- `q(ℓ) ≤ q*(ℓ)` for all `ℓ ≥ 1`. -/
theorem minQN_le_qStar {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : minQN ℓ ≤ qStar ℓ := by
  have hQ : ∀ Q : Quantifier, minQN ℓ ≤ (cmaPattern Q ℓ).length := fun Q => by
    obtain ⟨φ, hpre, hsep⟩ :=
      (spoilerWinsWithPattern_iff_exists_hasPrefix (L := ordLang)).1 (cma_linearOrder_win Q hℓ)
    exact minQN_le hpre.quantifierCount_eq.le hsep
  exact le_min (hQ .ex) (hQ .all)

/-- **Theorem `thm:q_vs_r` (Section 4)**: for every `ℓ ≥ 1`, `r(ℓ) ≤ q(ℓ) ≤ r(ℓ) + 1`. -/
theorem minQR_le_minQN_le_succ {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    minQR ℓ ≤ minQN ℓ ∧ minQN ℓ ≤ minQR ℓ + 1 := by
  constructor
  · have hne : ∃ r, ∃ φ : ordLang.Sentence,
        quantifierCount φ ≤ r ∧ Separates φ (LLe ℓ) (LGt ℓ) := by
      obtain ⟨φ, hpre, hsep⟩ :=
        (spoilerWinsWithPattern_iff_exists_hasPrefix (L := ordLang)).1 (cma_linearOrder_win .all hℓ)
      exact ⟨_, φ, hpre.quantifierCount_eq.le, hsep⟩
    refine le_minQN hne ?_
    rintro r ⟨φ, hqc, hsep⟩
    exact minQR_le ((quantifierRank_le_quantifierCount φ).trans hqc) hsep
  · exact (minQN_le_qStar hℓ).trans
      ((min_le_left _ _).trans (qStar_le_minQR_add_one hℓ).1)

/-! ### Alternation Theorems (`thm:alternation1` and `thm:alternation2`) -/

/-- Interval version of **Theorem `thm:alternation1`** (Smaller vs. Larger) with the Round-1
strictly-below-`hi` invariant. -/
theorem alternation_interval_smaller_vs_larger_round1 {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {k : ℕ}
    (lo hi : Fin k ⊕ ordLang.Constants) (𝒜 ℬ : Set (PebbledStructure.{0, 0, 0} ordLang k))
    (h𝒜 : ∀ A ∈ 𝒜, ∃ d, 1 ≤ d ∧ d ≤ ℓ ∧ HasIntervalLen A lo hi d)
    (hℬ : ∀ B ∈ ℬ, ∃ d, ℓ < d ∧ HasIntervalLen B lo hi d) :
    (qStar ℓ % 2 = 1 →
      ∃ move : ∀ B : ℬ, B.1.carrier,
        (∀ B : ℬ, OrdLt B.1 (B.1.evalAtom lo) (move B) ∧
          OrdLt B.1 (move B) (B.1.evalAtom hi)) ∧
        SpoilerWinsWithPattern ordLang (altEndingAll (qStar ℓ)).tail
          (obliviousExtend 𝒜) { B' | ∃ B : ℬ, B' = B.1.addPebble (move B) }) ∧
    (qStar ℓ % 2 = 0 →
      ∃ move : ∀ A : 𝒜, A.1.carrier,
        (∀ A : 𝒜, ¬ OrdLt A.1 (move A) (A.1.evalAtom lo) ∧
          OrdLt A.1 (move A) (A.1.evalAtom hi)) ∧
        SpoilerWinsWithPattern ordLang (altEndingAll (qStar ℓ)).tail
          { A' | ∃ A : 𝒜, A' = A.1.addPebble (move A) } (obliviousExtend ℬ)) := by
  have hopt := qStar_optimal_cmaPattern hℓ
  constructor
  · intro hodd
    have hpat := (hopt.1 hodd).2
    rw [← hpat]
    exact (cma_interval_win_round1 ℓ hℓ).1 lo hi 𝒜 ℬ h𝒜 hℬ
  · intro heven
    have hpat := (hopt.2 heven).2
    rw [← hpat]
    exact (cma_interval_win_round1 ℓ hℓ).2 lo hi 𝒜 ℬ h𝒜 hℬ

/-- Interval version of **Theorem `thm:alternation1`**: Spoiler wins the interval game with pattern
`altEndingAll (qStar ℓ)`. -/
theorem alternation_interval_smaller_vs_larger {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {k : ℕ}
    (lo hi : Fin k ⊕ ordLang.Constants) (𝒜 ℬ : Set (PebbledStructure.{0, 0, 0} ordLang k))
    (h𝒜 : ∀ A ∈ 𝒜, ∃ d, 1 ≤ d ∧ d ≤ ℓ ∧ HasIntervalLen A lo hi d)
    (hℬ : ∀ B ∈ ℬ, ∃ d, ℓ < d ∧ HasIntervalLen B lo hi d) :
    SpoilerWinsWithPattern ordLang (altEndingAll (qStar ℓ)) 𝒜 ℬ := by
  have hopt := qStar_optimal_cmaPattern hℓ
  by_cases hodd : qStar ℓ % 2 = 1
  · rw [← (hopt.1 hodd).2]
    exact cma_interval_win hℓ lo hi 𝒜 ℬ h𝒜 hℬ
  · rw [← (hopt.2 (by omega)).2]
    exact cma_interval_win hℓ lo hi 𝒜 ℬ h𝒜 hℬ

/-- **Theorem `thm:alternation1` (Alternation Theorem, Smaller vs. Larger)**: for every `ℓ ≥ 1`,
there is a separating sentence `σ_ℓ` for `(L_{≤ ℓ}, L_{> ℓ})` with a strictly alternating prenex
prefix of length `q*(ℓ)` ending in `∀` (and hence at most `log₂ ℓ + 2` quantifiers). -/
theorem alternation_smaller_vs_larger {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ σ : ordLang.Sentence,
      HasPrefix (altEndingAll (qStar ℓ)) σ ∧
      Separates σ (LLe ℓ) (LGt ℓ) ∧
      quantifierCount σ = qStar ℓ ∧
      (quantifierCount σ : ℝ) ≤ Real.logb 2 ℓ + 2 := by
  have hwin : SpoilerWinsWithPattern ordLang (altEndingAll (qStar ℓ)) (LLe ℓ) (LGt ℓ) :=
    alternation_interval_smaller_vs_larger hℓ (.inr .min) (.inr .max) (LLe ℓ) (LGt ℓ)
      (by
        intro A hA
        obtain ⟨m, hm1, hm2, rfl⟩ := mem_LLe_iff.1 hA
        exact ⟨m, hm1, hm2, hasIntervalLen_linearOrderBoard m⟩)
      (by
        intro B hB
        obtain ⟨m, hm, rfl⟩ := mem_LGt_iff.1 hB
        exact ⟨m, hm, hasIntervalLen_linearOrderBoard m⟩)
  obtain ⟨σ, hpre, hsep⟩ :=
    (spoilerWinsWithPattern_iff_exists_hasPrefix (L := ordLang)).1 hwin
  have hqc : quantifierCount σ = qStar ℓ := by
    rw [hpre.quantifierCount_eq, altEndingAll_length]
  have hqle : qStar ℓ ≤ Nat.log 2 ℓ + 2 := by
    have := (qStar_le_minQR_add_one hℓ).1
    rw [minQR_eq hℓ] at this
    exact (min_le_left _ _).trans (by omega)
  have hlog : (Nat.log 2 ℓ : ℝ) ≤ Real.logb 2 ℓ := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  refine ⟨σ, hpre, hsep, hqc, ?_⟩
  rw [hqc]
  have hqle' : (qStar ℓ : ℝ) ≤ (Nat.log 2 ℓ : ℝ) + 2 := by exact_mod_cast hqle
  linarith

/-- Interval version of **Theorem `thm:alternation2`** (One vs. All): for every `ℓ ≥ 1`, Spoiler
wins the interval game `len = ℓ` vs. `len ≥ 1 ∧ len ≠ ℓ` with the strictly alternating pattern
`altEndingAll (qStar ℓ + 2)` ending in `∀` (length `q*(ℓ) + 2 ≤ Nat.log 2 ℓ + 4`). -/
theorem alternation_interval_one_vs_all {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {k : ℕ}
    (lo hi : Fin k ⊕ ordLang.Constants) (𝒜 ℬ : Set (PebbledStructure.{0, 0, 0} ordLang k))
    (h𝒜 : ∀ A ∈ 𝒜, HasIntervalLen A lo hi ℓ)
    (hℬ : ∀ B ∈ ℬ, ∃ d, 1 ≤ d ∧ d ≠ ℓ ∧ HasIntervalLen B lo hi d) :
    SpoilerWinsWithPattern ordLang (altEndingAll (qStar ℓ + 2)) 𝒜 ℬ := by
  by_cases hℓ1 : ℓ = 1
  · subst hℓ1
    have hwin1 : SpoilerWinsWithPattern ordLang (altEndingAll (qStar 1)) 𝒜 ℬ :=
      alternation_interval_smaller_vs_larger (le_refl 1) lo hi 𝒜 ℬ
        (fun A hA => ⟨1, le_refl 1, le_refl 1, h𝒜 A hA⟩)
        (fun B hB => by obtain ⟨d, hd1, hdne, hlen⟩ := hℬ B hB; exact ⟨d, by omega, hlen⟩)
    exact hwin1.of_sublist (altEndingAll_sublist_of_le (by omega))
  · have hℓ2 : 2 ≤ ℓ := by omega
    let ℬ₁ : Set (PebbledStructure.{0, 0, 0} ordLang k) :=
      { B ∈ ℬ | ∃ d, 1 ≤ d ∧ d ≤ ℓ - 1 ∧ HasIntervalLen B lo hi d }
    let ℬ₂ : Set (PebbledStructure.{0, 0, 0} ordLang k) :=
      { B ∈ ℬ | ∃ d, ℓ < d ∧ HasIntervalLen B lo hi d }
    have hℬ_union : ℬ ⊆ ℬ₁ ∪ ℬ₂ := by
      intro B hB
      obtain ⟨d, hd1, hdne, hlen⟩ := hℬ B hB
      rcases lt_or_gt_of_ne hdne with hlt | hgt
      · exact Or.inl ⟨hB, d, hd1, by omega, hlen⟩
      · exact Or.inr ⟨hB, d, hgt, hlen⟩
    have hq_mono : qStar (ℓ - 1) ≤ qStar ℓ := qStar_mono (by omega) (by omega)
    have hq_pos : 1 ≤ qStar ℓ := qStar_ge_one hℓ
    by_cases hodd : qStar ℓ % 2 = 1
    · have hhead : altEndingAll (qStar ℓ + 2) = .all :: altEndingAll (qStar ℓ + 1) :=
        altEndingAll_succ_even (by omega)
      rw [hhead, spoilerWinsWithPattern_all_iff]
      obtain ⟨move₂, hmove₂, hwin₂⟩ :=
        (alternation_interval_smaller_vs_larger_round1 hℓ lo hi 𝒜 ℬ₂
          (fun A hA => ⟨ℓ, hℓ, le_refl ℓ, h𝒜 A hA⟩) (fun _ h => h.2)).1 hodd
      classical
      let move : ∀ B : ℬ, B.1.carrier := fun B =>
        if h : B.1 ∈ ℬ₂ then move₂ ⟨B.1, h⟩ else B.1.evalAtom hi
      refine ⟨move, ?_⟩
      let 𝒜₁ : Set (PebbledStructure.{0, 0, 0} ordLang (k + 1)) :=
        { A' ∈ obliviousExtend 𝒜 | A'.evalAtom (.inl (Fin.last k)) = A'.evalAtom (liftAtom hi) }
      let 𝒜₂ : Set (PebbledStructure.{0, 0, 0} ordLang (k + 1)) :=
        { A' ∈ obliviousExtend 𝒜 | A'.evalAtom (.inl (Fin.last k)) ≠ A'.evalAtom (liftAtom hi) }
      let ℬ₁' : Set (PebbledStructure.{0, 0, 0} ordLang (k + 1)) :=
        { B' | ∃ B : ℬ, B.1 ∉ ℬ₂ ∧ B' = B.1.addPebble (B.1.evalAtom hi) }
      let ℬ₂' : Set (PebbledStructure.{0, 0, 0} ordLang (k + 1)) :=
        { B' | ∃ B : ℬ₂, B' = B.1.addPebble (move₂ B) }
      have hwin₁_base : SpoilerWinsWithPattern ordLang
          ((altEndingAll (qStar (ℓ - 1))).map Quantifier.dual) 𝒜₁ ℬ₁' := by
        have hswap := alternation_interval_smaller_vs_larger (ℓ := ℓ - 1) (by omega)
          (liftAtom lo) (liftAtom hi) ℬ₁' 𝒜₁
          (by
            rintro _ ⟨B, hnot2, rfl⟩
            rcases hℬ_union B.2 with h1 | h2
            · obtain ⟨d, hd1, hd2, hlen⟩ := h1.2
              exact ⟨d, hd1, hd2, hlen.addPebble _⟩
            · exact (hnot2 h2).elim)
          (by
            rintro _ ⟨hmem, _⟩
            obtain ⟨A, hA, a, rfl⟩ := mem_obliviousExtend_iff.1 hmem
            exact ⟨ℓ, by omega, (h𝒜 A hA).addPebble a⟩)
        exact hswap.swap
      have hwin₁ : SpoilerWinsWithPattern ordLang (altEndingAll (qStar ℓ + 1)) 𝒜₁ ℬ₁' :=
        hwin₁_base.of_sublist ((map_dual_altEndingAll_sublist _).trans
          (altEndingAll_sublist_of_le (by omega)))
      have htail2 : (altEndingAll (qStar ℓ)).tail = altEndingAll (qStar ℓ - 1) :=
        altEndingAll_tail hq_pos
      have h𝒜₂_sub : 𝒜₂ ⊆ obliviousExtend 𝒜 := fun _ h => h.1
      have hwin₂' : SpoilerWinsWithPattern ordLang (altEndingAll (qStar ℓ + 1)) 𝒜₂ ℬ₂' := by
        rw [htail2] at hwin₂
        exact (hwin₂.mono h𝒜₂_sub Set.Subset.rfl).of_sublist
          (altEndingAll_sublist_of_le (by omega))
      have hpartA : obliviousExtend 𝒜 ⊆ 𝒜₁ ∪ 𝒜₂ := by
        intro A' hA'
        by_cases h : A'.evalAtom (.inl (Fin.last k)) = A'.evalAtom (liftAtom hi)
        · exact Or.inl ⟨hA', h⟩
        · exact Or.inr ⟨hA', h⟩
      have hpartB : { B' | ∃ B : ℬ, B' = B.1.addPebble (move B) } ⊆ ℬ₁' ∪ ℬ₂' := by
        rintro B' ⟨B, rfl⟩
        by_cases h2 : B.1 ∈ ℬ₂
        · exact Or.inr ⟨⟨B.1, h2⟩, by simp [move, h2]⟩
        · exact Or.inl ⟨B, h2, by simp [move, h2]⟩
      refine (parallelPlay_preseparated hwin₁ hwin₂' ?_ ?_).mono hpartA hpartB
      · rintro A' hA' B' ⟨B, rfl⟩ hm
        have hltB := (hmove₂ B).2
        have hneB : (B.1.addPebble (move₂ B)).evalAtom (.inl (Fin.last k)) ≠
            (B.1.addPebble (move₂ B)).evalAtom (liftAtom hi) := by
          rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_last]
          intro heq
          obtain ⟨_, _, hlen⟩ := B.2.2
          obtain ⟨N, e, hlt, _⟩ := hlen
          rw [heq] at hltB
          exact lt_irrefl _ ((hlt _ _).1 hltB)
        exact hneB ((hm.eq_iff _ _).1 hA'.2)
      · rintro A' hA' B' ⟨B, _, rfl⟩ hm
        have hEqB : (B.1.addPebble (B.1.evalAtom hi)).evalAtom (.inl (Fin.last k)) =
            (B.1.addPebble (B.1.evalAtom hi)).evalAtom (liftAtom hi) := by
          rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_last]
        exact hA'.2 ((hm.eq_iff _ _).2 hEqB)
    · suffices h1 : SpoilerWinsWithPattern ordLang (altEndingAll (qStar ℓ + 1)) 𝒜 ℬ by
        exact h1.of_sublist (altEndingAll_sublist_of_le (by omega))
      have hhead : altEndingAll (qStar ℓ + 1) = .all :: altEndingAll (qStar ℓ) :=
        altEndingAll_succ_even (by omega)
      rw [hhead, spoilerWinsWithPattern_all_iff]
      by_cases hqeq : qStar (ℓ - 1) = qStar ℓ
      · obtain ⟨move₁, hmove₁, hwin₁⟩ :=
          (alternation_interval_smaller_vs_larger_round1 (ℓ := ℓ - 1) (by omega) lo hi ℬ₁ 𝒜
            (fun _ h => h.2) (fun A hA => ⟨ℓ, by omega, h𝒜 A hA⟩)).2 (by omega)
        classical
        let move : ∀ B : ℬ, B.1.carrier := fun B =>
          if h : B.1 ∈ ℬ₁ then move₁ ⟨B.1, h⟩ else B.1.evalAtom hi
        refine ⟨move, ?_⟩
        let 𝒜₁ : Set (PebbledStructure.{0, 0, 0} ordLang (k + 1)) :=
          { A' ∈ obliviousExtend 𝒜 | A'.evalAtom (.inl (Fin.last k)) ≠ A'.evalAtom (liftAtom hi) }
        let 𝒜₂ : Set (PebbledStructure.{0, 0, 0} ordLang (k + 1)) :=
          { A' ∈ obliviousExtend 𝒜 | A'.evalAtom (.inl (Fin.last k)) = A'.evalAtom (liftAtom hi) }
        let ℬ₁' : Set (PebbledStructure.{0, 0, 0} ordLang (k + 1)) :=
          { B' | ∃ B : ℬ₁, B' = B.1.addPebble (move₁ B) }
        let ℬ₂' : Set (PebbledStructure.{0, 0, 0} ordLang (k + 1)) :=
          { B' | ∃ B : ℬ, B.1 ∉ ℬ₁ ∧ B' = B.1.addPebble (B.1.evalAtom hi) }
        have htail1 : (altEndingAll (qStar (ℓ - 1))).tail = altEndingAll (qStar ℓ - 1) := by
          rw [hqeq]
          exact altEndingAll_tail hq_pos
        have h𝒜₁_sub : 𝒜₁ ⊆ obliviousExtend 𝒜 := fun _ h => h.1
        have hwin₁' : SpoilerWinsWithPattern ordLang (altEndingAll (qStar ℓ)) 𝒜₁ ℬ₁' := by
          rw [htail1] at hwin₁
          have hsw := (hwin₁.mono Set.Subset.rfl h𝒜₁_sub).swap
          have hsub : List.Sublist ((altEndingAll (qStar ℓ - 1)).map Quantifier.dual)
              (altEndingAll (qStar ℓ)) := by
            have := map_dual_altEndingAll_sublist (qStar ℓ - 1)
            rwa [Nat.sub_add_cancel hq_pos] at this
          exact hsw.of_sublist hsub
        have hwin₂' : SpoilerWinsWithPattern ordLang (altEndingAll (qStar ℓ)) 𝒜₂ ℬ₂' :=
          alternation_interval_smaller_vs_larger hℓ (liftAtom lo) (liftAtom hi) 𝒜₂ ℬ₂'
            (by
              rintro _ ⟨hmem, _⟩
              obtain ⟨A, hA, a, rfl⟩ := mem_obliviousExtend_iff.1 hmem
              exact ⟨ℓ, hℓ, le_refl ℓ, (h𝒜 A hA).addPebble a⟩)
            (by
              rintro _ ⟨B, hnot1, rfl⟩
              rcases hℬ_union B.2 with h1 | h2
              · exact (hnot1 h1).elim
              · obtain ⟨d, hd, hlen⟩ := h2.2
                exact ⟨d, hd, hlen.addPebble _⟩)
        have hpartA : obliviousExtend 𝒜 ⊆ 𝒜₁ ∪ 𝒜₂ := by
          intro A' hA'
          by_cases h : A'.evalAtom (.inl (Fin.last k)) = A'.evalAtom (liftAtom hi)
          · exact Or.inr ⟨hA', h⟩
          · exact Or.inl ⟨hA', h⟩
        have hpartB : { B' | ∃ B : ℬ, B' = B.1.addPebble (move B) } ⊆ ℬ₁' ∪ ℬ₂' := by
          rintro B' ⟨B, rfl⟩
          by_cases h1 : B.1 ∈ ℬ₁
          · exact Or.inl ⟨⟨B.1, h1⟩, by simp [move, h1]⟩
          · exact Or.inr ⟨B, h1, by simp [move, h1]⟩
        refine (parallelPlay_preseparated hwin₁' hwin₂' ?_ ?_).mono hpartA hpartB
        · rintro A' hA' B' ⟨B, _, rfl⟩ hm
          have hEqB : (B.1.addPebble (B.1.evalAtom hi)).evalAtom (.inl (Fin.last k)) =
              (B.1.addPebble (B.1.evalAtom hi)).evalAtom (liftAtom hi) := by
            rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_last]
          exact hA'.2 ((hm.eq_iff _ _).2 hEqB)
        · rintro A' hA' B' ⟨B, rfl⟩ hm
          have hltB := (hmove₁ B).2
          have hneB : (B.1.addPebble (move₁ B)).evalAtom (.inl (Fin.last k)) ≠
              (B.1.addPebble (move₁ B)).evalAtom (liftAtom hi) := by
            rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_last]
            intro heq
            obtain ⟨_, _, _, hlen⟩ := B.2.2
            obtain ⟨N, e, hlt, _⟩ := hlen
            rw [heq] at hltB
            exact lt_irrefl _ ((hlt _ _).1 hltB)
          exact hneB ((hm.eq_iff _ _).1 hA'.2)
      · classical
        let move : ∀ B : ℬ, B.1.carrier := fun B =>
          if B.1 ∈ ℬ₁ then B.1.evalAtom lo else B.1.evalAtom hi
        refine ⟨move, ?_⟩
        let 𝒜₁ : Set (PebbledStructure.{0, 0, 0} ordLang (k + 1)) :=
          { A' ∈ obliviousExtend 𝒜 | A'.evalAtom (.inl (Fin.last k)) ≠ A'.evalAtom (liftAtom hi) }
        let 𝒜₂ : Set (PebbledStructure.{0, 0, 0} ordLang (k + 1)) :=
          { A' ∈ obliviousExtend 𝒜 | A'.evalAtom (.inl (Fin.last k)) = A'.evalAtom (liftAtom hi) }
        let ℬ₁' : Set (PebbledStructure.{0, 0, 0} ordLang (k + 1)) :=
          { B' | ∃ B : ℬ₁, B' = B.1.addPebble (B.1.evalAtom lo) }
        let ℬ₂' : Set (PebbledStructure.{0, 0, 0} ordLang (k + 1)) :=
          { B' | ∃ B : ℬ, B.1 ∉ ℬ₁ ∧ B' = B.1.addPebble (B.1.evalAtom hi) }
        have hwin₁' : SpoilerWinsWithPattern ordLang (altEndingAll (qStar ℓ)) 𝒜₁ ℬ₁' := by
          have hsw := (alternation_interval_smaller_vs_larger (ℓ := ℓ - 1) (by omega)
            (liftAtom lo) (liftAtom hi) ℬ₁' 𝒜₁
            (by
              rintro _ ⟨B, rfl⟩
              obtain ⟨d, hd1, hd2, hlen⟩ := B.2.2
              exact ⟨d, hd1, hd2, hlen.addPebble _⟩)
            (by
              rintro _ ⟨hmem, _⟩
              obtain ⟨A, hA, a, rfl⟩ := mem_obliviousExtend_iff.1 hmem
              exact ⟨ℓ, by omega, (h𝒜 A hA).addPebble a⟩)).swap
          exact hsw.of_sublist ((map_dual_altEndingAll_sublist _).trans
            (altEndingAll_sublist_of_le (by omega)))
        have hwin₂' : SpoilerWinsWithPattern ordLang (altEndingAll (qStar ℓ)) 𝒜₂ ℬ₂' :=
          alternation_interval_smaller_vs_larger hℓ (liftAtom lo) (liftAtom hi) 𝒜₂ ℬ₂'
            (by
              rintro _ ⟨hmem, _⟩
              obtain ⟨A, hA, a, rfl⟩ := mem_obliviousExtend_iff.1 hmem
              exact ⟨ℓ, hℓ, le_refl ℓ, (h𝒜 A hA).addPebble a⟩)
            (by
              rintro _ ⟨B, hnot1, rfl⟩
              rcases hℬ_union B.2 with h1 | h2
              · exact (hnot1 h1).elim
              · obtain ⟨d, hd, hlen⟩ := h2.2
                exact ⟨d, hd, hlen.addPebble _⟩)
        have hpartA : obliviousExtend 𝒜 ⊆ 𝒜₁ ∪ 𝒜₂ := by
          intro A' hA'
          by_cases h : A'.evalAtom (.inl (Fin.last k)) = A'.evalAtom (liftAtom hi)
          · exact Or.inr ⟨hA', h⟩
          · exact Or.inl ⟨hA', h⟩
        have hpartB : { B' | ∃ B : ℬ, B' = B.1.addPebble (move B) } ⊆ ℬ₁' ∪ ℬ₂' := by
          rintro B' ⟨B, rfl⟩
          by_cases h1 : B.1 ∈ ℬ₁
          · exact Or.inl ⟨⟨B.1, h1⟩, by simp [move, h1]⟩
          · exact Or.inr ⟨B, h1, by simp [move, h1]⟩
        refine (parallelPlay_preseparated hwin₁' hwin₂' ?_ ?_).mono hpartA hpartB
        · rintro A' hA' B' ⟨B, _, rfl⟩ hm
          have hEqB : (B.1.addPebble (B.1.evalAtom hi)).evalAtom (.inl (Fin.last k)) =
              (B.1.addPebble (B.1.evalAtom hi)).evalAtom (liftAtom hi) := by
            rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_last]
          exact hA'.2 ((hm.eq_iff _ _).2 hEqB)
        · rintro A' hA' B' ⟨B, rfl⟩ hm
          obtain ⟨d, hd1, _, hlen⟩ := B.2.2
          obtain ⟨N, e, _, hdist⟩ := hlen
          have hneB : (B.1.addPebble (B.1.evalAtom lo)).evalAtom (.inl (Fin.last k)) ≠
              (B.1.addPebble (B.1.evalAtom lo)).evalAtom (liftAtom hi) := by
            rw [evalAtom_addPebble_liftAtom, evalAtom_addPebble_last]
            intro heq
            have := congrArg (fun x => (e x).val) heq
            omega
          exact hneB ((hm.eq_iff _ _).1 hA'.2)

/-- **Theorem `thm:alternation2` (Alternation Theorem, One vs. All)**: for every `ℓ ≥ 1`, there is
a separating sentence `φ_ℓ` for `({L_ℓ}, L_{≠ ℓ})` with a strictly alternating prenex prefix of
length `q*(ℓ) + 2` ending in `∀` (and hence at most `log₂ ℓ + 4` quantifiers). -/
theorem alternation_one_vs_all {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ φ : ordLang.Sentence,
      HasPrefix (altEndingAll (qStar ℓ + 2)) φ ∧
      Separates φ {linearOrderBoard ℓ} (LNe ℓ) ∧
      quantifierCount φ = qStar ℓ + 2 ∧
      (quantifierCount φ : ℝ) ≤ Real.logb 2 ℓ + 4 := by
  have hwin : SpoilerWinsWithPattern ordLang (altEndingAll (qStar ℓ + 2))
      {linearOrderBoard ℓ} (LNe ℓ) :=
    alternation_interval_one_vs_all hℓ (.inr .min) (.inr .max) {linearOrderBoard ℓ} (LNe ℓ)
      (by rintro _ rfl; exact hasIntervalLen_linearOrderBoard ℓ)
      (by
        intro B hB
        obtain ⟨m, hm1, hmne, rfl⟩ := mem_LNe_iff.1 hB
        exact ⟨m, hm1, hmne, hasIntervalLen_linearOrderBoard m⟩)
  obtain ⟨φ, hpre, hsep⟩ :=
    (spoilerWinsWithPattern_iff_exists_hasPrefix (L := ordLang)).1 hwin
  have hqc : quantifierCount φ = qStar ℓ + 2 := by
    rw [hpre.quantifierCount_eq, altEndingAll_length]
  have hqle : qStar ℓ ≤ Nat.log 2 ℓ + 2 := by
    have := (qStar_le_minQR_add_one hℓ).1
    rw [minQR_eq hℓ] at this
    exact (min_le_left _ _).trans (by omega)
  have hlog : (Nat.log 2 ℓ : ℝ) ≤ Real.logb 2 ℓ := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  refine ⟨φ, hpre, hsep, hqc, ?_⟩
  rw [hqc]
  push_cast
  have hqle' : (qStar ℓ : ℝ) ≤ (Nat.log 2 ℓ : ℝ) + 2 := by exact_mod_cast hqle
  linarith

end Papers.arxiv_2407_00688
