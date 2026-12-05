module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carmosino, Ronald Fagin, Neil Immerman,
   Phokion G. Kolaitis, Jonathan Lenchner, and Rik Sengupta, "On the Number of Quantifiers Needed
   to Define Boolean Functions", lipics-mfcs-2024-34, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2024.34. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2024_34.AlternationOneVsAll
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Max
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Linear Orders and the Closest-to-Midpoint with Alternation (CMA) Strategy

This module formalizes Section 4 of the paper:
- Vocabulary `tauOrd = ⟨<; min, max⟩` and linear orders `L_ord ℓ` of length `ℓ ≥ 1`,
- Theorem 7: `rOrd ℓ = 1 + Nat.log 2 ℓ`,
- Irreducible base games, Claim 8 (Splitting Rules), Lemma 9 (CMA well-specified),
  Lemma 10 (CMA recurrences),
- Theorem 11: `rOrd ℓ ≤ qOrd ℓ ≤ rOrd ℓ + 1`,
- Theorem 12 (Alternation Theorem, Smaller vs. Larger),
- Theorem 13 (Alternation Theorem, One vs. All), together with general interval versions
  reusable over `tauString`.
-/

public section

open FirstOrder Language Structure

namespace Papers.lipics_mfcs_2024_34

/-! ### Vocabulary of linear orders -/

/-- Constant symbols `min` and `max` for ordered structures. -/
inductive OrdConst : Type
  | min
  | max
  deriving DecidableEq, Repr

instance : Fintype OrdConst where
  elems := {.min, .max}
  complete x := by cases x <;> simp

/-- Binary `<` relation symbol token for `tauOrd`. -/
inductive OrdLtSymb : Type
  | lt
  deriving DecidableEq

/-- The vocabulary `τ_ord = ⟨<; min, max⟩` of linear orders with endpoints. -/
@[expose] def tauOrd : Language.{0, 0} where
  Functions
    | 0 => OrdConst
    | _ + 1 => PEmpty
  Relations
    | 2 => OrdLtSymb
    | _ => PEmpty

theorem hasNoPositiveArityFunctions_tauOrd : HasNoPositiveArityFunctions tauOrd :=
  fun _ => inferInstanceAs (IsEmpty PEmpty)

instance : Finite tauOrd.Constants :=
  inferInstanceAs (Finite OrdConst)

instance : Finite (Σ l, tauOrd.Relations l) := by
  refine Finite.of_surjective
    (f := fun (_ : Unit) => (⟨2, OrdLtSymb.lt⟩ : Σ l, tauOrd.Relations l)) ?_
  rintro ⟨l, R⟩
  match l with
  | 2 => exact ⟨(), by cases R; rfl⟩
  | 0 | 1 | _ + 3 => exact R.elim

/-- The binary `<` relation symbol in `tauOrd`. -/
@[expose] def ordLtSymb : tauOrd.Relations 2 := OrdLtSymb.lt

/-- Standard `tauOrd`-structure on `Fin (ℓ + 1)` representing the linear order `L_ℓ` of length
`ℓ`. -/
@[reducible, expose] def ordStruct (ℓ : ℕ) : tauOrd.Structure (Fin (ℓ + 1)) where
  funMap {n} f _ :=
    match n, f with
    | 0, .min => 0
    | 0, .max => Fin.last ℓ
    | _ + 1, f => f.elim
  RelMap {n} R v :=
    match n, R with
    | 2, .lt => v 0 < v 1
    | 0, R | 1, R | _ + 3, R => R.elim

private local instance (ℓ : ℕ) : tauOrd.Structure (Fin (ℓ + 1)) := ordStruct ℓ

/-- The unpebbled linear order `L_ℓ` of length `ℓ` (universe `Fin (ℓ + 1)`). -/
@[expose] def L_ord (ℓ : ℕ) : PebbledStructure.{0, 0, 0} tauOrd 0 where
  Carrier := Fin (ℓ + 1)
  str := ordStruct ℓ
  nonempty := ⟨0⟩
  pebbles := Fin.elim0

/-- The set `L_{≤ ℓ}` of linear orders of positive length at most `ℓ`. -/
def L_le (ℓ : ℕ) : Set (PebbledStructure.{0, 0, 0} tauOrd 0) :=
  { A | ∃ m, 1 ≤ m ∧ m ≤ ℓ ∧ A = L_ord m }

/-- The set `L_{> ℓ}` of linear orders of length greater than `ℓ`. -/
def L_gt (ℓ : ℕ) : Set (PebbledStructure.{0, 0, 0} tauOrd 0) :=
  { A | ∃ m, ℓ < m ∧ A = L_ord m }

/-- The set of all linear orders of positive length different from `ℓ`. -/
def L_ne (ℓ : ℕ) : Set (PebbledStructure.{0, 0, 0} tauOrd 0) :=
  { A | ∃ m, 1 ≤ m ∧ m ≠ ℓ ∧ A = L_ord m }

/-- Minimum quantifier rank needed to separate `L_{≤ ℓ}` from `L_{> ℓ}`. -/
noncomputable def rOrd (ℓ : ℕ) : ℕ :=
  sInf { n : ℕ | ∃ φ : tauOrd.Sentence,
    Cslib.Logic.FO.quantifierRank φ ≤ n ∧ Separates φ (L_le ℓ) (L_gt ℓ) }

/-- Minimum quantifier number needed to separate `L_{≤ ℓ}` from `L_{> ℓ}`. -/
noncomputable def qOrd (ℓ : ℕ) : ℕ :=
  sInf { n : ℕ | ∃ φ : tauOrd.Sentence, quantifierNumber φ ≤ n ∧ Separates φ (L_le ℓ) (L_gt ℓ) }

/-- Minimum quantifier number to separate `L_{≤ ℓ}` from `L_{> ℓ}` starting with `∀`. -/
noncomputable def qForall (ℓ : ℕ) : ℕ :=
  sInf { n : ℕ | ∃ P : List Quantifier, P.length = n ∧ P.head? = some .all ∧
    ∃ φ : tauOrd.Sentence, HasPrefix P φ ∧ Separates φ (L_le ℓ) (L_gt ℓ) }

/-- Minimum quantifier number to separate `L_{≤ ℓ}` from `L_{> ℓ}` starting with `∃`. -/
noncomputable def qExists (ℓ : ℕ) : ℕ :=
  sInf { n : ℕ | ∃ P : List Quantifier, P.length = n ∧ P.head? = some .ex ∧
    ∃ φ : tauOrd.Sentence, HasPrefix P φ ∧ Separates φ (L_le ℓ) (L_gt ℓ) }

/-! ### Gap-closeness and Ehrenfeucht–Fraïssé lower bound for Theorem 7 -/

/-- Two integer gaps are indistinguishable at threshold `P`: they are equal, both at least `P`,
or both at most `-P`. -/
@[expose] def GapClose (P x y : ℤ) : Prop :=
  x = y ∨ (P ≤ x ∧ P ≤ y) ∨ (x ≤ -P ∧ y ≤ -P)

theorem gapClose_iff {P x y : ℤ} :
    GapClose P x y ↔ x = y ∨ (P ≤ x ∧ P ≤ y) ∨ (x ≤ -P ∧ y ≤ -P) := Iff.rfl

@[simp] theorem gapClose_self (P x : ℤ) : GapClose P x x := Or.inl rfl

theorem GapClose.mono {P Q x y : ℤ} (hPQ : Q ≤ P) (h : GapClose P x y) : GapClose Q x y := by
  unfold GapClose at *; omega

theorem GapClose.neg {P x y : ℤ} (h : GapClose P x y) : GapClose P (-x) (-y) := by
  unfold GapClose at *; omega

theorem GapClose.symm {P x y : ℤ} (h : GapClose P x y) : GapClose P y x := by
  unfold GapClose at *; omega

theorem GapClose.split {P G H u : ℤ} (hP : 1 ≤ P) (hH : 0 < H)
    (h : GapClose (2 * P) G H) (hu : 0 < u) (huG : u < G) :
    ∃ v, 0 < v ∧ v < H ∧ GapClose P u v ∧ GapClose P (G - u) (H - v) := by
  unfold GapClose at *
  rcases h with h | h | h
  · exact ⟨u, by omega, by omega, by omega, by omega⟩
  · by_cases hu' : u < P
    · exact ⟨u, by omega, by omega, by omega, by omega⟩
    · by_cases hu'' : G - u < P
      · exact ⟨H - (G - u), by omega, by omega, by omega, by omega⟩
      · exact ⟨P, by omega, by omega, by omega, by omega⟩
  · omega

private def ordVal {ℓ k : ℕ} (a : Fin k → Fin (ℓ + 1)) : OrdConst ⊕ Fin k → ℤ
  | .inl .min => 0
  | .inl .max => ℓ
  | .inr i => (a i).val

private theorem ordVal_bounds {ℓ k : ℕ} (a : Fin k → Fin (ℓ + 1)) (p : OrdConst ⊕ Fin k) :
    0 ≤ ordVal a p ∧ ordVal a p ≤ ℓ := by
  rcases p with (_ | _) | i
  · simp [ordVal]
  · simp [ordVal]
  · simp only [ordVal]; omega

private def OrdGood {ℓ₁ ℓ₂ k : ℕ} (r : ℕ) (a : Fin k → Fin (ℓ₁ + 1))
    (b : Fin k → Fin (ℓ₂ + 1)) : Prop :=
  ∀ p q : OrdConst ⊕ Fin k, GapClose (2 ^ r) (ordVal a q - ordVal a p) (ordVal b q - ordVal b p)

private theorem OrdGood.symm {ℓ₁ ℓ₂ k r : ℕ} {a : Fin k → Fin (ℓ₁ + 1)} {b : Fin k → Fin (ℓ₂ + 1)}
    (h : OrdGood r a b) : OrdGood r b a :=
  fun p q => (h p q).symm

private def liftOrdIdx {k : ℕ} : OrdConst ⊕ Fin k → OrdConst ⊕ Fin (k + 1)
  | .inl c => .inl c
  | .inr i => .inr i.castSucc

private theorem ordVal_snoc_lift {ℓ k : ℕ} (a : Fin k → Fin (ℓ + 1)) (c : Fin (ℓ + 1))
    (p : OrdConst ⊕ Fin k) :
    ordVal (Fin.snoc a c : Fin (k + 1) → Fin (ℓ + 1)) (liftOrdIdx p) = ordVal a p := by
  rcases p with (_ | _) | i <;> simp [liftOrdIdx, ordVal]

private theorem ordVal_snoc_last {ℓ k : ℕ} (a : Fin k → Fin (ℓ + 1)) (c : Fin (ℓ + 1)) :
    ordVal (Fin.snoc a c : Fin (k + 1) → Fin (ℓ + 1)) (.inr (Fin.last k)) = c.val := by
  simp [ordVal]

private theorem eq_liftOrdIdx_or_last {k : ℕ} (p : OrdConst ⊕ Fin (k + 1)) :
    (∃ p', p = liftOrdIdx p') ∨ p = .inr (Fin.last k) := by
  rcases p with c | i
  · exact .inl ⟨.inl c, rfl⟩
  · induction i using Fin.lastCases with
    | last => exact .inr rfl
    | cast i => exact .inl ⟨.inr i, rfl⟩

private theorem OrdGood.forth {ℓ₁ ℓ₂ k r : ℕ} {a : Fin k → Fin (ℓ₁ + 1)}
    {b : Fin k → Fin (ℓ₂ + 1)} (h : OrdGood (r + 1) a b) (c : Fin (ℓ₁ + 1)) :
    ∃ d : Fin (ℓ₂ + 1),
      OrdGood r (Fin.snoc a c : Fin (k + 1) → Fin (ℓ₁ + 1))
        (Fin.snoc b d : Fin (k + 1) → Fin (ℓ₂ + 1)) := by
  have hP : (1 : ℤ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have h2 : ∀ p q, GapClose (2 * 2 ^ r) (ordVal a q - ordVal a p) (ordVal b q - ordVal b p) := by
    intro p q
    have hpq := h p q
    simpa only [pow_succ, mul_comm] using hpq
  have snoc_of : ∀ (d : Fin (ℓ₂ + 1)),
      (∀ p, GapClose (2 ^ r) ((c.val : ℤ) - ordVal a p) ((d.val : ℤ) - ordVal b p)) →
      OrdGood r (Fin.snoc a c : Fin (k + 1) → Fin (ℓ₁ + 1))
        (Fin.snoc b d : Fin (k + 1) → Fin (ℓ₂ + 1)) := by
    intro d hnew p q
    rcases eq_liftOrdIdx_or_last p with ⟨p, rfl⟩ | rfl <;>
      rcases eq_liftOrdIdx_or_last q with ⟨q, rfl⟩ | rfl <;>
      simp only [ordVal_snoc_lift, ordVal_snoc_last]
    · exact (h p q).mono (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r))
    · exact hnew p
    · have := (hnew q).neg
      rwa [neg_sub, neg_sub] at this
    · simp [GapClose]
  by_cases hx : ∃ p : OrdConst ⊕ Fin k, ordVal a p = c.val
  · obtain ⟨p₀, hp₀⟩ := hx
    have hbd := ordVal_bounds b p₀
    let d : Fin (ℓ₂ + 1) := ⟨(ordVal b p₀).toNat, by omega⟩
    have hd : (d.val : ℤ) = ordVal b p₀ := by dsimp [d]; omega
    refine ⟨d, snoc_of d fun p => ?_⟩
    have := h2 p p₀
    rw [hd, ← hp₀]
    unfold GapClose at this ⊢
    omega
  · simp only [not_exists] at hx
    classical
    have hmin_lt : ordVal a (.inl .min) < c.val := by
      have hne := hx (.inl .min)
      simp only [ordVal] at hne ⊢
      omega
    have hmax_gt : (c.val : ℤ) < ordVal a (.inl .max) := by
      have hne := hx (.inl .max)
      simp only [ordVal] at hne ⊢
      omega
    obtain ⟨pl, hmem_l, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun p : OrdConst ⊕ Fin k => ordVal a p < c.val) (ordVal a)
      ⟨.inl .min, Finset.mem_filter.2 ⟨Finset.mem_univ _, hmin_lt⟩⟩
    obtain ⟨pr, hmem_r, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun p : OrdConst ⊕ Fin k => (c.val : ℤ) < ordVal a p) (ordVal a)
      ⟨.inl .max, Finset.mem_filter.2 ⟨Finset.mem_univ _, hmax_gt⟩⟩
    have hpl := (Finset.mem_filter.1 hmem_l).2
    have hpr := (Finset.mem_filter.1 hmem_r).2
    have hG := h2 pl pr
    have hHpos : 0 < ordVal b pr - ordVal b pl := by unfold GapClose at hG; omega
    obtain ⟨v, hv0, hvH, hv1, hv2⟩ :=
      GapClose.split (u := (c.val : ℤ) - ordVal a pl) hP hHpos hG (by omega) (by omega)
    have hbl := ordVal_bounds b pl
    have hbr := ordVal_bounds b pr
    let d : Fin (ℓ₂ + 1) := ⟨(ordVal b pl + v).toNat, by omega⟩
    have hd : (d.val : ℤ) = ordVal b pl + v := by dsimp [d]; omega
    refine ⟨d, snoc_of d fun p => ?_⟩
    rw [hd]
    rcases lt_or_gt_of_ne (hx p) with hlt | hgt
    · have hle := hmax p (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
      have hp := h2 p pl
      unfold GapClose at hp hv1 ⊢
      omega
    · have hle := hmin p (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩)
      have hp := h2 pr p
      unfold GapClose at hp hv2 ⊢
      omega

private theorem OrdGood.back {ℓ₁ ℓ₂ k r : ℕ} {a : Fin k → Fin (ℓ₁ + 1)}
    {b : Fin k → Fin (ℓ₂ + 1)} (h : OrdGood (r + 1) a b) (d : Fin (ℓ₂ + 1)) :
    ∃ c : Fin (ℓ₁ + 1),
      OrdGood r (Fin.snoc a c : Fin (k + 1) → Fin (ℓ₁ + 1))
        (Fin.snoc b d : Fin (k + 1) → Fin (ℓ₂ + 1)) :=
  (h.symm.forth d).imp fun _ hc => hc.symm

private theorem OrdGood.isMatchingPair {ℓ₁ ℓ₂ k r : ℕ} {a : Fin k → Fin (ℓ₁ + 1)}
    {b : Fin k → Fin (ℓ₂ + 1)} (h : OrdGood r a b) :
    (⟨Fin (ℓ₁ + 1), ordStruct ℓ₁, ⟨0⟩, a⟩ : PebbledStructure.{0, 0, 0} tauOrd k).IsMatchingPair
      ⟨Fin (ℓ₂ + 1), ordStruct ℓ₂, ⟨0⟩, b⟩ := by
  have h1 : (1 : ℤ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have heval1 : ∀ x, ((⟨Fin (ℓ₁ + 1), ordStruct ℓ₁, ⟨0⟩, a⟩ :
      PebbledStructure tauOrd k).eval x).val = (ordVal a x).toNat := by
    rintro ((_ | _) | i)
    · rfl
    · change (Fin.last ℓ₁ : Fin (ℓ₁ + 1)).val = (ℓ₁ : ℤ).toNat; simp
    · simp [PebbledStructure.eval_inr, ordVal]
  have heval2 : ∀ x, ((⟨Fin (ℓ₂ + 1), ordStruct ℓ₂, ⟨0⟩, b⟩ :
      PebbledStructure tauOrd k).eval x).val = (ordVal b x).toNat := by
    rintro ((_ | _) | i)
    · rfl
    · change (Fin.last ℓ₂ : Fin (ℓ₂ + 1)).val = (ℓ₂ : ℤ).toNat; simp
    · simp [PebbledStructure.eval_inr, ordVal]
  have hlt : ∀ x y, ordVal a x < ordVal a y ↔ ordVal b x < ordVal b y := fun x y => by
    have hxy := h x y
    unfold GapClose at hxy
    omega
  have heq : ∀ x y, ordVal a x = ordVal a y ↔ ordVal b x = ordVal b y := fun x y => by
    have hxy := h x y
    unfold GapClose at hxy
    omega
  refine ⟨fun x y => ?_, fun {l} R f => ?_⟩
  · rw [← Fin.val_eq_val, ← Fin.val_eq_val, heval1, heval1, heval2, heval2]
    have hax := ordVal_bounds a x; have hay := ordVal_bounds a y
    have hbx := ordVal_bounds b x; have hby := ordVal_bounds b y
    have := heq x y
    omega
  · match l, R with
    | 2, .lt =>
      change _ < _ ↔ _ < _
      rw [Fin.lt_def, Fin.lt_def]
      simp only [Function.comp_apply, heval1, heval2]
      have ha0 := ordVal_bounds a (f 0); have ha1 := ordVal_bounds a (f 1)
      have hb0 := ordVal_bounds b (f 0); have hb1 := ordVal_bounds b (f 1)
      have := hlt (f 0) (f 1)
      omega
    | 0, R | 1, R | _ + 3, R => exact R.elim

private theorem OrdGood.realize_iff {ℓ₁ ℓ₂ : ℕ} :
    ∀ {k r : ℕ} {a : Fin k → Fin (ℓ₁ + 1)} {b : Fin k → Fin (ℓ₂ + 1)},
      OrdGood r a b → ∀ {φ : tauOrd.BoundedFormula Empty k},
        Cslib.Logic.FO.quantifierRank φ ≤ r →
        (@BoundedFormula.Realize tauOrd (Fin (ℓ₁ + 1)) (ordStruct ℓ₁) Empty k φ default a ↔
         @BoundedFormula.Realize tauOrd (Fin (ℓ₂ + 1)) (ordStruct ℓ₂) Empty k φ default b)
  | _, _, _, _, _, .falsum, _ => Iff.rfl
  | _, _, _, _, h, .equal t₁ t₂, _ => by
      have hq := h.isMatchingPair.realize_iff_of_isQF hasNoPositiveArityFunctions_tauOrd
        (BoundedFormula.IsAtomic.equal t₁ t₂).isQF
      change (t₁ =' t₂).Realize _ _ ↔ (t₁ =' t₂).Realize _ _
      simpa only [Subsingleton.elim (default : Empty → Fin (ℓ₁ + 1))
        (@default _ Unique.instInhabited),
        Subsingleton.elim (default : Empty → Fin (ℓ₂ + 1))
        (@default _ Unique.instInhabited)] using hq
  | _, _, _, _, h, .rel R ts, _ => by
      have hq := h.isMatchingPair.realize_iff_of_isQF hasNoPositiveArityFunctions_tauOrd
        (BoundedFormula.IsAtomic.rel R ts).isQF
      change (R.boundedFormula ts).Realize _ _ ↔ (R.boundedFormula ts).Realize _ _
      simpa only [Subsingleton.elim (default : Empty → Fin (ℓ₁ + 1))
        (@default _ Unique.instInhabited),
        Subsingleton.elim (default : Empty → Fin (ℓ₂ + 1))
        (@default _ Unique.instInhabited)] using hq
  | _, _, _, _, h, .imp φ ψ, hqr => by
      rw [Cslib.Logic.FO.quantifierRank_imp, max_le_iff] at hqr
      exact imp_congr (h.realize_iff hqr.1) (h.realize_iff hqr.2)
  | _, r, _, _, h, .all φ, hqr => by
      rw [Cslib.Logic.FO.quantifierRank_all] at hqr
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
      simp only [BoundedFormula.realize_all]
      constructor
      · intro hA d
        obtain ⟨c, hc⟩ := h.back d
        exact (hc.realize_iff (by omega)).1 (hA c)
      · intro hB c
        obtain ⟨d, hd⟩ := h.forth c
        exact (hd.realize_iff (by omega)).2 (hB d)

theorem ord_realize_iff_of_two_pow_le {ℓ₁ ℓ₂ r : ℕ} (h₁ : 2 ^ r ≤ ℓ₁) (h₂ : 2 ^ r ≤ ℓ₂)
    {φ : tauOrd.Sentence} (hqr : Cslib.Logic.FO.quantifierRank φ ≤ r) :
    @BoundedFormula.Realize tauOrd (Fin (ℓ₁ + 1)) (ordStruct ℓ₁) Empty 0 φ default Fin.elim0 ↔
    @BoundedFormula.Realize tauOrd (Fin (ℓ₂ + 1)) (ordStruct ℓ₂) Empty 0 φ default Fin.elim0 := by
  have hgood : OrdGood r (Fin.elim0 : Fin 0 → Fin (ℓ₁ + 1)) (Fin.elim0 : Fin 0 → Fin (ℓ₂ + 1)) := by
    rintro ((_ | _) | i) ((_ | _) | j)
    all_goals try exact i.elim0
    all_goals try exact j.elim0
    all_goals simp only [ordVal, GapClose, sub_self, true_or]
    · have h1z : (2 : ℤ) ^ r ≤ ℓ₁ := by exact_mod_cast h₁
      have h2z : (2 : ℤ) ^ r ≤ ℓ₂ := by exact_mod_cast h₂
      right; left; omega
    · have h1z : (2 : ℤ) ^ r ≤ ℓ₁ := by exact_mod_cast h₁
      have h2z : (2 : ℤ) ^ r ≤ ℓ₂ := by exact_mod_cast h₂
      right; right; omega
  exact hgood.realize_iff hqr

/-! ### Explicit quantifier-rank-optimal formulas for Theorem 7 -/

private def ordLtF {n : ℕ} (t₁ t₂ : tauOrd.Term (Empty ⊕ Fin n)) : tauOrd.BoundedFormula Empty n :=
  BoundedFormula.rel ordLtSymb ![t₁, t₂]

private def ordLeF {n : ℕ} (t₁ t₂ : tauOrd.Term (Empty ⊕ Fin n)) : tauOrd.BoundedFormula Empty n :=
  ordLtF t₁ t₂ ⊔ t₁.bdEqual t₂

private def ordConstT {n : ℕ} (c : OrdConst) : tauOrd.Term (Empty ⊕ Fin n) :=
  Term.func (l := 0) c Fin.elim0

private theorem realize_ordLtF {ℓ n : ℕ} (t₁ t₂ : tauOrd.Term (Empty ⊕ Fin n))
    (v : Empty → Fin (ℓ + 1)) (xs : Fin n → Fin (ℓ + 1)) :
    (@BoundedFormula.Realize tauOrd (Fin (ℓ + 1)) (ordStruct ℓ) Empty n
      (ordLtF t₁ t₂) v xs) ↔
      @Term.realize tauOrd (Fin (ℓ + 1)) (ordStruct ℓ) _ (Sum.elim v xs) t₁ <
      @Term.realize tauOrd (Fin (ℓ + 1)) (ordStruct ℓ) _ (Sum.elim v xs) t₂ :=
  Iff.rfl

private theorem realize_ordLeF {ℓ n : ℕ} (t₁ t₂ : tauOrd.Term (Empty ⊕ Fin n))
    (v : Empty → Fin (ℓ + 1)) (xs : Fin n → Fin (ℓ + 1)) :
    (@BoundedFormula.Realize tauOrd (Fin (ℓ + 1)) (ordStruct ℓ) Empty n
      (ordLeF t₁ t₂) v xs) ↔
      @Term.realize tauOrd (Fin (ℓ + 1)) (ordStruct ℓ) _ (Sum.elim v xs) t₁ ≤
      @Term.realize tauOrd (Fin (ℓ + 1)) (ordStruct ℓ) _ (Sum.elim v xs) t₂ := by
  rw [ordLeF, BoundedFormula.realize_sup, realize_ordLtF, BoundedFormula.realize_bdEqual,
    le_iff_lt_or_eq]

private theorem qr_ordLtF {n : ℕ} (t₁ t₂ : tauOrd.Term (Empty ⊕ Fin n)) :
    Cslib.Logic.FO.quantifierRank (ordLtF t₁ t₂) = 0 := by
  simp [ordLtF]

private theorem qr_ordLeF {n : ℕ} (t₁ t₂ : tauOrd.Term (Empty ⊕ Fin n)) :
    Cslib.Logic.FO.quantifierRank (ordLeF t₁ t₂) = 0 := by
  simp [ordLeF, qr_ordLtF]

/-- Formula asserting `t₁ ≤ t₂` and `t₂ - t₁ ≤ d` with quantifier rank `1 + Nat.log 2 d`
for `d ≥ 1`. -/
private def distLeF : ℕ → ∀ {n : ℕ},
    tauOrd.Term (Empty ⊕ Fin n) → tauOrd.Term (Empty ⊕ Fin n) → tauOrd.BoundedFormula Empty n
  | 0, _, t₁, t₂ => t₁.bdEqual t₂
  | 1, n, t₁, t₂ =>
      let t₁' := t₁.liftAt 1 n
      let t₂' := t₂.liftAt 1 n
      let z := Term.var (Sum.inr (Fin.last n))
      ordLeF t₁ t₂ ⊓ (ordLtF t₁' z ⊓ ordLtF z t₂').not.all
  | d + 2, n, t₁, t₂ =>
      let h := (d + 2) / 2
      let t₁' := t₁.liftAt 1 n
      let t₂' := t₂.liftAt 1 n
      let z := Term.var (Sum.inr (Fin.last n))
      if Even (d + 2) then
        (distLeF h t₁' z ⊓ distLeF h z t₂').ex
      else
        ordLeF t₁ t₂ ⊓
          ((ordLtF t₁' z ⊓ ordLtF z t₂').imp (distLeF h t₁' z ⊔ distLeF h z t₂')).all
termination_by d => d

private theorem realize_liftAt_snoc {ℓ n : ℕ} (t : tauOrd.Term (Empty ⊕ Fin n))
    (v : Empty → Fin (ℓ + 1)) (xs : Fin n → Fin (ℓ + 1)) (z : Fin (ℓ + 1)) :
    @Term.realize tauOrd (Fin (ℓ + 1)) (ordStruct ℓ) _
      (Sum.elim v (Fin.snoc xs z)) (t.liftAt 1 n) =
    @Term.realize tauOrd (Fin (ℓ + 1)) (ordStruct ℓ) _ (Sum.elim v xs) t := by
  cases t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · simp only [Term.realize_liftAt, Fin.is_lt, ↓reduceIte, Term.realize_var,
        Function.comp_apply, Sum.map_inr, Sum.elim_inr]
      rw [show Fin.castAdd 1 i = i.castSucc from rfl, Fin.snoc_castSucc]
  | @func m f ts =>
    match m, f with
    | 0, c =>
      rw [Term.liftAt, Term.realize_relabel, Term.realize_func, Term.realize_func]
      congr 1
      funext j
      exact j.elim0
    | _ + 1, f => exact f.elim

private theorem realize_distLeF (d : ℕ) : ∀ {ℓ n : ℕ}
    (t₁ t₂ : tauOrd.Term (Empty ⊕ Fin n))
    (v : Empty → Fin (ℓ + 1)) (xs : Fin n → Fin (ℓ + 1)),
    @BoundedFormula.Realize tauOrd (Fin (ℓ + 1)) (ordStruct ℓ) Empty n
      (distLeF d t₁ t₂) v xs ↔
      let x := @Term.realize tauOrd (Fin (ℓ + 1)) (ordStruct ℓ) _ (Sum.elim v xs) t₁
      let y := @Term.realize tauOrd (Fin (ℓ + 1)) (ordStruct ℓ) _ (Sum.elim v xs) t₂
      x ≤ y ∧ y.val - x.val ≤ d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro ℓ n t₁ t₂ v xs
    let x := @Term.realize tauOrd (Fin (ℓ + 1)) (ordStruct ℓ) _ (Sum.elim v xs) t₁
    let y := @Term.realize tauOrd (Fin (ℓ + 1)) (ordStruct ℓ) _ (Sum.elim v xs) t₂
    match d with
    | 0 =>
      rw [distLeF]
      change x = y ↔ x ≤ y ∧ y.val - x.val ≤ 0
      constructor
      · intro hxy
        exact ⟨le_of_eq hxy, by rw [hxy, Nat.sub_self]⟩
      · rintro ⟨hle, hsub⟩
        exact Fin.ext (by have : x.val ≤ y.val := hle; omega)
    | 1 =>
      rw [distLeF, BoundedFormula.realize_inf, realize_ordLeF, BoundedFormula.realize_all]
      simp only [BoundedFormula.realize_not, BoundedFormula.realize_inf, realize_ordLtF,
        realize_liftAt_snoc, Term.realize_var, Sum.elim_inr, Fin.snoc_last]
      change (x ≤ y ∧ ∀ z : Fin (ℓ + 1), ¬(x < z ∧ z < y)) ↔ x ≤ y ∧ y.val - x.val ≤ 1
      constructor
      · rintro ⟨hle, hno⟩
        refine ⟨hle, ?_⟩
        by_contra hgt
        have hlt : x.val + 1 < y.val := by omega
        exact hno ⟨x.val + 1, by omega⟩ ⟨by exact Fin.mk_lt_mk.2 (by omega),
          by exact Fin.mk_lt_mk.2 hlt⟩
      · rintro ⟨hle, hsub⟩
        refine ⟨hle, fun z ⟨hxz, hzy⟩ => ?_⟩
        have h1 : x.val < z.val := hxz
        have h2 : z.val < y.val := hzy
        omega
    | k + 2 =>
      rw [distLeF]
      have hlt : (k + 2) / 2 < k + 2 := by omega
      split_ifs with hev
      · rw [BoundedFormula.realize_ex]
        simp only [BoundedFormula.realize_inf, ih _ hlt, realize_liftAt_snoc,
          Term.realize_var, Sum.elim_inr, Fin.snoc_last]
        change (∃ z : Fin (ℓ + 1), (x ≤ z ∧ z.val - x.val ≤ (k + 2) / 2) ∧
          (z ≤ y ∧ y.val - z.val ≤ (k + 2) / 2)) ↔ x ≤ y ∧ y.val - x.val ≤ k + 2
        constructor
        · rintro ⟨z, ⟨hxz, h1⟩, ⟨hzy, h2⟩⟩
          have : x.val ≤ z.val := hxz
          have : z.val ≤ y.val := hzy
          exact ⟨hxz.trans hzy, by omega⟩
        · rintro ⟨hxy, hsub⟩
          have : x.val ≤ y.val := hxy
          let z : Fin (ℓ + 1) := ⟨x.val + (y.val - x.val) / 2, by omega⟩
          have hzval : z.val = x.val + (y.val - x.val) / 2 := rfl
          refine ⟨z, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
          · exact Fin.le_iff_val_le_val.2 (by omega)
          · omega
          · exact Fin.le_iff_val_le_val.2 (by omega)
          · rcases hev with ⟨m, hm⟩
            omega
      · rw [BoundedFormula.realize_inf, realize_ordLeF, BoundedFormula.realize_all]
        simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf,
          BoundedFormula.realize_sup, realize_ordLtF, ih _ hlt, realize_liftAt_snoc,
          Term.realize_var, Sum.elim_inr, Fin.snoc_last]
        change (x ≤ y ∧ ∀ z : Fin (ℓ + 1), x < z ∧ z < y →
            (x ≤ z ∧ z.val - x.val ≤ (k + 2) / 2) ∨ (z ≤ y ∧ y.val - z.val ≤ (k + 2) / 2)) ↔
          x ≤ y ∧ y.val - x.val ≤ k + 2
        constructor
        · rintro ⟨hxy, hall⟩
          refine ⟨hxy, ?_⟩
          by_contra hgt
          let z : Fin (ℓ + 1) := ⟨x.val + (k + 2) / 2 + 1, by omega⟩
          have hzval : z.val = x.val + (k + 2) / 2 + 1 := rfl
          have hz := hall z ⟨Fin.lt_def.2 (by omega), Fin.lt_def.2 (by omega)⟩
          rcases hz with ⟨_, h1⟩ | ⟨_, h2⟩
          · omega
          · have hodd : (k + 2) % 2 = 1 := by
              have : ¬ (k + 2) % 2 = 0 := fun h0 => hev ⟨(k + 2) / 2, by omega⟩
              omega
            omega
        · rintro ⟨hxy, hsub⟩
          refine ⟨hxy, fun z ⟨hxz, hzy⟩ => ?_⟩
          have h1 : x.val < z.val := hxz
          have h2 : z.val < y.val := hzy
          have hodd : (k + 2) % 2 = 1 := by
            have : ¬ (k + 2) % 2 = 0 := fun h0 => hev ⟨(k + 2) / 2, by omega⟩
            omega
          by_cases hle : z.val - x.val ≤ (k + 2) / 2
          · left; exact ⟨hxz.le, hle⟩
          · right; exact ⟨hzy.le, by omega⟩

private theorem qr_distLeF (d : ℕ) (hd : 1 ≤ d) : ∀ {n : ℕ}
    (t₁ t₂ : tauOrd.Term (Empty ⊕ Fin n)),
    Cslib.Logic.FO.quantifierRank (distLeF d t₁ t₂) = 1 + Nat.log 2 d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro n t₁ t₂
    match d with
    | 0 => omega
    | 1 =>
      rw [distLeF]
      simp [qr_ordLeF, qr_ordLtF]
    | k + 2 =>
      rw [distLeF]
      have hlt : (k + 2) / 2 < k + 2 := by omega
      have hpos : 1 ≤ (k + 2) / 2 := by omega
      have hlog : Nat.log 2 (k + 2) = Nat.log 2 ((k + 2) / 2) + 1 :=
        Nat.log_of_one_lt_of_le (by norm_num) (by omega)
      split_ifs
      · simp only [Cslib.Logic.FO.quantifierRank_ex, Cslib.Logic.FO.quantifierRank_inf,
          ih _ hlt hpos, max_self, hlog]
        omega
      · simp only [Cslib.Logic.FO.quantifierRank_inf, qr_ordLeF, Cslib.Logic.FO.quantifierRank_all,
          Cslib.Logic.FO.quantifierRank_imp, qr_ordLtF, Cslib.Logic.FO.quantifierRank_sup,
          ih _ hlt hpos, max_self, Nat.zero_max, hlog]
        omega

/-- **Theorem 7 (Quantifier Rank, [17])** (`paper.md:171`): For every `ℓ ≥ 1`, the minimum
quantifier rank needed to separate `L_{≤ ℓ}` from `L_{> ℓ}` is `1 + ⌊log₂ ℓ⌋`. -/
theorem theorem7_quantifier_rank {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : rOrd ℓ = 1 + Nat.log 2 ℓ := by
  let S : Set ℕ := { n : ℕ | ∃ φ : tauOrd.Sentence,
    Cslib.Logic.FO.quantifierRank φ ≤ n ∧ Separates φ (L_le ℓ) (L_gt ℓ) }
  have hmem : 1 + Nat.log 2 ℓ ∈ S := by
    let φ : tauOrd.Sentence := distLeF ℓ (ordConstT .min) (ordConstT .max)
    refine ⟨φ, (qr_distLeF ℓ hℓ _ _).le, ?_, ?_⟩
    · rintro A ⟨m, hm1, hmle, rfl⟩
      have hgoal : @BoundedFormula.Realize tauOrd (Fin (m + 1)) (ordStruct m) Empty 0 φ
          (@default _ Unique.instInhabited) Fin.elim0 := by
        rw [realize_distLeF]
        have h0 : @Term.realize tauOrd (Fin (m + 1)) (ordStruct m) _
            (Sum.elim (@default _ Unique.instInhabited) Fin.elim0)
            (ordConstT .min) = 0 := rfl
        have h1 : @Term.realize tauOrd (Fin (m + 1)) (ordStruct m) _
            (Sum.elim (@default _ Unique.instInhabited) Fin.elim0)
            (ordConstT .max) = Fin.last m := rfl
        simp only [h0, h1, Fin.val_zero, Fin.val_last, Nat.sub_zero]
        exact ⟨Fin.zero_le _, hmle⟩
      exact hgoal
    · rintro B ⟨m, hmgt, rfl⟩ hreal
      have hreal' : @BoundedFormula.Realize tauOrd (Fin (m + 1)) (ordStruct m) Empty 0 φ
          (@default _ Unique.instInhabited) Fin.elim0 := hreal
      rw [realize_distLeF] at hreal'
      have h0 : @Term.realize tauOrd (Fin (m + 1)) (ordStruct m) _
          (Sum.elim (@default _ Unique.instInhabited) Fin.elim0)
          (ordConstT .min) = 0 := rfl
      have h1 : @Term.realize tauOrd (Fin (m + 1)) (ordStruct m) _
          (Sum.elim (@default _ Unique.instInhabited) Fin.elim0)
          (ordConstT .max) = Fin.last m := rfl
      simp only [h0, h1, Fin.val_zero, Fin.val_last, Nat.sub_zero] at hreal'
      omega
  have hlb : ∀ n ∈ S, 1 + Nat.log 2 ℓ ≤ n := by
    rintro n ⟨φ, hqr, hle, hgt⟩
    by_contra hlt
    have hqr' : Cslib.Logic.FO.quantifierRank φ ≤ Nat.log 2 ℓ := by omega
    have hpow : 2 ^ Nat.log 2 ℓ ≤ ℓ := Nat.pow_log_le_self 2 (by omega)
    have hiff := ord_realize_iff_of_two_pow_le hpow (hpow.trans (Nat.le_succ ℓ)) hqr'
    have hA0 := hle (L_ord ℓ) ⟨ℓ, hℓ, le_rfl, rfl⟩
    dsimp only [L_ord] at hA0
    have hA : @BoundedFormula.Realize tauOrd (Fin (ℓ + 1)) (ordStruct ℓ) Empty 0 φ
        default Fin.elim0 := by
      rwa [Subsingleton.elim (default : Empty → Fin (ℓ + 1)) (@default _ Unique.instInhabited)]
    have hB0 := hgt (L_ord (ℓ + 1)) ⟨ℓ + 1, by omega, rfl⟩
    dsimp only [L_ord] at hB0
    have hB : ¬ @BoundedFormula.Realize tauOrd (Fin (ℓ + 1 + 1)) (ordStruct (ℓ + 1)) Empty 0 φ
        default Fin.elim0 := by
      rwa [Subsingleton.elim (default : Empty → Fin (ℓ + 1 + 1)) (@default _ Unique.instInhabited)]
    exact hB (hiff.1 hA)
  exact le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ hlb)

theorem isFinOrdBoard_L_ord (ℓ : ℕ) : IsFinOrdBoard ordLtSymb (L_ord ℓ).Carrier :=
  ⟨{ size := ℓ + 1, coord := Equiv.refl _, lt_iff := fun _ _ => Iff.rfl }⟩

theorem boardSize_L_ord (m : ℕ) : boardSize ordLtSymb (L_ord m).Carrier = m + 1 := by
  have hord := isFinOrdBoard_L_ord m
  rw [@boardSize_eq_card tauOrd ordLtSymb (L_ord m).Carrier (L_ord m).str
    (Fin.fintype (m + 1)) hord]
  exact Fintype.card_fin (m + 1)

theorem boardPos_L_ord_min (m : ℕ) :
    boardPos ordLtSymb ((L_ord m).eval (.inl .min)) = 0 := by
  have hord := isFinOrdBoard_L_ord m
  have hlt : ∀ x : (L_ord m).Carrier, ¬ boardPos ordLtSymb x <
      boardPos ordLtSymb ((L_ord m).eval (.inl .min)) := by
    intro x hlt
    rw [boardPos_lt_iff_relMap ordLtSymb hord] at hlt
    let x' : Fin (m + 1) := x
    change x' < (0 : Fin (m + 1)) at hlt
    exact Nat.not_lt_zero _ hlt
  have hpos0 := boardPos_lt_size ordLtSymb hord ((L_ord m).eval (.inl .min))
  by_contra hne
  let z := boardAt ordLtSymb hord 0 (by omega)
  exact hlt z (by rw [boardPos_boardAt]; omega)

theorem boardPos_L_ord_max (m : ℕ) :
    boardPos ordLtSymb ((L_ord m).eval (.inl .max)) = m := by
  have hord := isFinOrdBoard_L_ord m
  have hgt : ∀ x : (L_ord m).Carrier, ¬ boardPos ordLtSymb ((L_ord m).eval (.inl .max)) <
      boardPos ordLtSymb x := by
    intro x hgt
    rw [boardPos_lt_iff_relMap ordLtSymb hord] at hgt
    let x' : Fin (m + 1) := x
    change Fin.last m < x' at hgt
    exact not_lt_of_ge (Fin.le_last x') hgt
  have hposM := boardPos_lt_size ordLtSymb hord ((L_ord m).eval (.inl .max))
  rw [boardSize_L_ord] at hposM
  by_contra hne
  let z := boardAt ordLtSymb hord m (by rw [boardSize_L_ord]; omega)
  exact hgt z (by rw [boardPos_boardAt]; omega)

/-- **Lemma 9** (`paper.md:233`, applied to linear orders): Spoiler wins `(L_{≤ ℓ}, L_{> ℓ})`
with pattern `cmaPattern Q ℓ` for every `ℓ ≥ 1` and `Q ∈ {∃, ∀}`. -/
theorem lemma9_cma_well_specified {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (Q : Quantifier) :
    SpoilerWinsPattern (cmaPattern Q ℓ) (L_le ℓ) (L_gt ℓ) := by
  have hhead : Q :: (cmaPattern Q ℓ).tail = cmaPattern Q ℓ := by
    have := cmaPattern_head Q ℓ
    cases h : cmaPattern Q ℓ with
    | nil => rw [h] at this; simp at this
    | cons q t =>
      rw [h, List.head?_cons] at this; injection this with hq; subst hq; rfl
  rw [← hhead]
  have hinst : IsIntervalInstance ordLtSymb ℓ (.inl .min) (.inl .max) (L_le ℓ) (L_gt ℓ) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro _ ⟨m, _, _, rfl⟩; exact isFinOrdBoard_L_ord m
    · rintro _ ⟨m, _, rfl⟩; exact isFinOrdBoard_L_ord m
    · rintro _ ⟨m, hm1, hmle, rfl⟩
      rw [boardPos_L_ord_min, boardPos_L_ord_max]
      omega
    · rintro _ ⟨m, hmgt, rfl⟩
      rw [boardPos_L_ord_min, boardPos_L_ord_max]
      omega
  exact (cma_interval_wins ordLtSymb ℓ hℓ Q hinst).toWinsPattern ordLtSymb

/-- Section 4.2 (`paper.md:213`): `MSL_{∃, 1}(1)` is not winnable by Spoiler. -/
theorem not_msl_exists_1_1 : ¬ SpoilerWinsPattern [.ex] (L_le 1) (L_gt 1) := by
  rintro ⟨S, hwin⟩
  cases S with
  | ex move next =>
    cases next with
    | nil =>
      rw [SpoilerStrategy.isWinning_ex, SpoilerStrategy.isWinning_nil] at hwin
      have hA : L_ord 1 ∈ L_le 1 := ⟨1, le_rfl, le_rfl, rfl⟩
      have hB : L_ord 2 ∈ L_gt 1 := ⟨2, by omega, rfl⟩
      let a : Fin 2 := move (L_ord 1) hA
      let g : Fin 2 → Fin 3 := fun i => if i = 0 then 0 else 2
      have g_eq : ∀ i j : Fin 2, i = j ↔ g i = g j := by decide
      have g_lt : ∀ i j : Fin 2, i < j ↔ g i < g j := by decide
      let b : Fin 3 := g a
      have heval : ∀ x : tauOrd.Constants ⊕ Fin 1,
          (((L_ord 2).addPebble b).eval x : Fin 3) = g (((L_ord 1).addPebble a).eval x) := by
        rintro ((_ | _) | i)
        · rfl
        · rfl
        · cases Subsingleton.elim i (Fin.last 0)
          rfl
      have hmatch : ((L_ord 1).addPebble a).IsMatchingPair ((L_ord 2).addPebble b) := by
        refine ⟨fun x y => ?_, fun {l} R f => ?_⟩
        · rw [heval x, heval y]
          exact g_eq _ _
        · match l, R with
          | 2, .lt =>
            change (@LT.lt (Fin 2) _ (((L_ord 1).addPebble a).eval (f 0))
                (((L_ord 1).addPebble a).eval (f 1))) ↔
              (@LT.lt (Fin 3) _ (((L_ord 2).addPebble b).eval (f 0))
                (((L_ord 2).addPebble b).eval (f 1)))
            rw [heval (f 0), heval (f 1)]
            exact g_lt _ _
          | 0, R | 1, R | _ + 3, R => exact R.elim
      exact hwin _ ⟨L_ord 1, hA, rfl⟩ _ ⟨L_ord 2, hB, b, rfl⟩ hmatch

/-! ### Theorem 11: `r(ℓ) ≤ q(ℓ) ≤ r(ℓ) + 1` -/

theorem qForallStar_two_pow (k : ℕ) (hk : 1 ≤ k) :
    qForallStar (2 ^ k) = k + 1 ∧ qExistsStar (2 ^ k) = k + 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · exact ⟨lemma10_cma_recurrences.2.2.1, by
        rw [show (2 ^ 1 : ℕ) = 2 * 1 by norm_num, lemma10_cma_recurrences.2.2.2.1 1 le_rfl,
          lemma10_cma_recurrences.1]⟩
    · have ihm := ih hm
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
      have h2m : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      rw [hpow, lemma10_cma_recurrences.2.2.2.2.2.1 (2 ^ m) h2m,
        lemma10_cma_recurrences.2.2.2.1 (2 ^ m) (by omega), ihm.1, ihm.2]
      exact ⟨rfl, rfl⟩

theorem qStar_le_rOrd_add_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    qForallStar ℓ ≤ rOrd ℓ + 1 ∧ qExistsStar ℓ ≤ rOrd ℓ + 1 := by
  rw [theorem7_quantifier_rank hℓ]
  let k := Nat.log 2 ℓ
  have hlt : ℓ < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) ℓ
  have h2 := qForallStar_two_pow (k + 1) (by omega)
  exact ⟨(qForallStar_mono hℓ hlt.le).trans (by omega),
    (qExistsStar_mono hℓ hlt.le).trans (by omega)⟩

theorem qOrd_le_qStar {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : qOrd ℓ ≤ qStar ℓ := by
  have hle : ∀ Q : Quantifier, qOrd ℓ ≤ (cmaPattern Q ℓ).length := by
    intro Q
    obtain ⟨φ, hpref, hsep⟩ :=
      (lemma4_pattern_iff_prefix hasNoPositiveArityFunctions_tauOrd).1
        (lemma9_cma_well_specified hℓ Q)
    exact Nat.sInf_le ⟨φ, hpref.quantifierNumber.le, hsep⟩
  exact le_min (hle .all) (hle .ex)

/-- **Theorem 11** (`paper.md:252`): For all `ℓ ≥ 1`, `r(ℓ) ≤ q(ℓ) ≤ r(ℓ) + 1`. -/
theorem theorem11_q_bounds {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : rOrd ℓ ≤ qOrd ℓ ∧ qOrd ℓ ≤ rOrd ℓ + 1 := by
  constructor
  · have hne : ({ n : ℕ | ∃ φ : tauOrd.Sentence,
        quantifierNumber φ ≤ n ∧ Separates φ (L_le ℓ) (L_gt ℓ) }).Nonempty := by
      obtain ⟨φ, hpref, hsep⟩ :=
        (lemma4_pattern_iff_prefix hasNoPositiveArityFunctions_tauOrd).1
          (lemma9_cma_well_specified hℓ .all)
      exact ⟨_, φ, hpref.quantifierNumber.le, hsep⟩
    refine le_csInf hne ?_
    rintro n ⟨φ, hqn, hsep⟩
    exact Nat.sInf_le ⟨φ, (quantifierRank_le_quantifierNumber φ).trans hqn, hsep⟩
  · exact (qOrd_le_qStar hℓ).trans ((min_le_left _ _).trans (qStar_le_rOrd_add_one hℓ).1)

/-- **Theorem 12 (Alternation Theorem, Smaller vs. Larger)** (`paper.md:256`):
For every `ℓ ≥ 1`, there is a prenex sentence separating `L_{≤ ℓ}` from `L_{> ℓ}` whose
quantifier prefix is `altPat (qStar ℓ)` — strictly alternating, ending with `∀`, of length
`qStar ℓ ≤ rOrd ℓ + 1` (hence `≤ Nat.log 2 ℓ + 2`). -/
theorem theorem12_alternation_smaller_vs_larger {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ φ : tauOrd.Sentence,
      HasPrefix (altPat (qStar ℓ)) φ ∧
      IsAlternatingEndingAll (altPat (qStar ℓ)) ∧
      (altPat (qStar ℓ)).length ≤ Nat.log 2 ℓ + 2 ∧
      quantifierNumber φ = qStar ℓ ∧
      Separates φ (L_le ℓ) (L_gt ℓ) := by
  have hm : 1 ≤ qStar ℓ := qStar_pos hℓ
  have hmax : ℓ ≤ maxAlt (qStar ℓ) := le_maxAlt_qStar ℓ hℓ
  have hinst : IsIntervalInstance ordLtSymb ℓ (.inl .min) (.inl .max) (L_le ℓ) (L_gt ℓ) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro _ ⟨m, _, _, rfl⟩; exact isFinOrdBoard_L_ord m
    · rintro _ ⟨m, _, rfl⟩; exact isFinOrdBoard_L_ord m
    · rintro _ ⟨m, hm1, hmle, rfl⟩
      rw [boardPos_L_ord_min, boardPos_L_ord_max]
      omega
    · rintro _ ⟨m, hmgt, rfl⟩
      rw [boardPos_L_ord_min, boardPos_L_ord_max]
      omega
  obtain ⟨φ, hpref, hsep⟩ := (lemma4_pattern_iff_prefix hasNoPositiveArityFunctions_tauOrd).1
    (interval_smaller_vs_larger_alt ordLtSymb hm hℓ hmax hinst)
  have hlen : qStar ℓ ≤ Nat.log 2 ℓ + 2 := by
    have hbd := (min_le_left (qForallStar ℓ) (qExistsStar ℓ)).trans (qStar_le_rOrd_add_one hℓ).1
    rw [theorem7_quantifier_rank hℓ] at hbd
    change qStar ℓ ≤ 1 + Nat.log 2 ℓ + 1 at hbd
    omega
  refine ⟨φ, hpref, isAlternatingEndingAll_altPat hm, ?_, ?_, hsep⟩
  · simpa [altPat_length] using hlen
  · rw [hpref.quantifierNumber, altPat_length]

/-- **Theorem 13 (Alternation Theorem, One vs. All)** (`paper.md:260`):
For every `ℓ ≥ 1`, there is a prenex sentence separating `{L_ord ℓ}` from `L_{≠ ℓ}` whose
quantifier prefix is `altPat (qStar ℓ + 2)` — strictly alternating, ending with `∀`, of length
`qStar ℓ + 2 ≤ Nat.log 2 ℓ + 4`. -/
theorem theorem13_alternation_one_vs_all {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ φ : tauOrd.Sentence,
      HasPrefix (altPat (qStar ℓ + 2)) φ ∧
      IsAlternatingEndingAll (altPat (qStar ℓ + 2)) ∧
      (altPat (qStar ℓ + 2)).length ≤ Nat.log 2 ℓ + 4 ∧
      quantifierNumber φ = qStar ℓ + 2 ∧
      Separates φ {L_ord ℓ} (L_ne ℓ) := by
  have hm : 1 ≤ qStar ℓ + 2 := by omega
  have hinst : IsExactIntervalInstance ordLtSymb ℓ (.inl .min) (.inl .max)
      {L_ord ℓ} (L_ne ℓ) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro A rfl; exact isFinOrdBoard_L_ord ℓ
    · rintro _ ⟨m, _, _, rfl⟩; exact isFinOrdBoard_L_ord m
    · rintro A rfl
      rw [boardPos_L_ord_min, boardPos_L_ord_max]
      omega
    · rintro _ ⟨m, hm1, hmne, rfl⟩
      rw [boardPos_L_ord_min, boardPos_L_ord_max]
      omega
  obtain ⟨φ, hpref, hsep⟩ := (lemma4_pattern_iff_prefix hasNoPositiveArityFunctions_tauOrd).1
    (interval_one_vs_all_alt ordLtSymb hℓ hinst)
  have hlen : qStar ℓ + 2 ≤ Nat.log 2 ℓ + 4 := by
    have hbd := (min_le_left (qForallStar ℓ) (qExistsStar ℓ)).trans (qStar_le_rOrd_add_one hℓ).1
    rw [theorem7_quantifier_rank hℓ] at hbd
    change qStar ℓ ≤ 1 + Nat.log 2 ℓ + 1 at hbd
    omega
  refine ⟨φ, hpref, isAlternatingEndingAll_altPat hm, ?_, ?_, hsep⟩
  · simpa [altPat_length] using hlen
  · rw [hpref.quantifierNumber, altPat_length]

end Papers.lipics_mfcs_2024_34
