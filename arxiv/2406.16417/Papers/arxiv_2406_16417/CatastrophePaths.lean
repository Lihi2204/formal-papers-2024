module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Schager, Michael Wallner, "A
   Bijection between Stacked Directed Polyominoes and Motzkin Paths with Alternative
   Catastrophes", arXiv:2406.16417 (v2), https://arxiv.org/abs/2406.16417, DOI:
   https://doi.org/10.4204/EPTCS.403.34. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16417.LatticePaths
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.LinearCombination

/-!
# Lattice Paths with Alternative Catastrophes

Formalization of lattice paths with alternative catastrophes from Florian Schager and Michael
Wallner, *A Bijection between Stacked Directed Polyominoes and Motzkin Paths with Alternative
Catastrophes* (`arXiv:2406.16417v2`, Sections 1.2 and 2): `CatStep` (`nextAlt?_cat_eq_some_iff`),
`CatMeander`, `CatExcursion`, catastrophe-free and horizontal-catastrophe predicates, catastrophe
size and `SE` step statistics, last-catastrophe and arch decompositions, and formal power series
factorization identities, proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_16417

private theorem coeff_finset_sum {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

/-! ### Lattice paths with alternative catastrophes (Sections 1.2 and 2) -/

/-- Step alphabet enriched with alternative catastrophes `-s` valid at altitude `s ≥ 0`. -/
inductive CatStep (S : Finset ℤ) : Type
  | reg (s : ℤ) (hs : s ∈ S) : CatStep S
  | cat (s : ℕ) : CatStep S
  deriving DecidableEq

namespace CatStep

variable {S : Finset ℤ}

/-- Altitude transition from `h : ℕ` along a `CatStep S`, returning `none` if invalid. -/
def nextAlt? (h : ℕ) : CatStep S → Option ℕ
  | .reg s _ => if 0 ≤ (h : ℤ) + s then some ((h : ℤ) + s).toNat else none
  | .cat s => if s = h then some 0 else none

@[simp] theorem nextAlt?_reg (h : ℕ) (s : ℤ) (hs : s ∈ S) :
    (reg s hs).nextAlt? h =
      if 0 ≤ (h : ℤ) + s then some ((h : ℤ) + s).toNat else none := by rfl
@[simp] theorem nextAlt?_cat (h s : ℕ) :
    (cat (S := S) s).nextAlt? h = if s = h then some 0 else none := by rfl
/-- Characterization of a valid catastrophe transition `(cat s).nextAlt? h = some k`. -/
theorem nextAlt?_cat_eq_some_iff {h s k : ℕ} :
    (cat (S := S) s).nextAlt? h = some k ↔ s = h ∧ k = 0 := by
  rw [nextAlt?_cat]; split_ifs with hsh <;> simp [hsh, eq_comm]
private theorem nextAlt?_reg_eq_some_iff {h k : ℕ} {s : ℤ} {hs : s ∈ S} :
    (reg s hs).nextAlt? h = some k ↔ 0 ≤ (h : ℤ) + s ∧ (k : ℤ) = (h : ℤ) + s := by
  rw [nextAlt?_reg]; split_ifs with h0
  · simp only [Option.some.injEq]; omega
  · simp [h0]

/-- Predicate asserting that a step is a regular step from `S`. -/
def IsReg : CatStep S → Prop | .reg _ _ => True | .cat _ => False
@[simp] theorem isReg_reg (s : ℤ) (hs : s ∈ S) : (reg s hs).IsReg := by trivial
@[simp] theorem isReg_cat (s : ℕ) : ¬ (cat (S := S) s).IsReg := by exact id
instance instDecidableIsReg : (st : CatStep S) → Decidable st.IsReg
  | .reg _ _ => decidable_of_iff True (by simp) | .cat _ => decidable_of_iff False (by simp)

/-- Predicate asserting that a step is a catastrophe step. -/
def IsCat : CatStep S → Prop | .reg _ _ => False | .cat _ => True
@[simp] theorem isCat_reg (s : ℤ) (hs : s ∈ S) : ¬ (reg s hs).IsCat := by exact id
@[simp] theorem isCat_cat (s : ℕ) : (cat (S := S) s).IsCat := by trivial
instance instDecidableIsCat : (st : CatStep S) → Decidable st.IsCat
  | .reg _ _ => decidable_of_iff False (by simp) | .cat _ => decidable_of_iff True (by simp)
@[simp] theorem not_isCat_iff_isReg (st : CatStep S) : ¬ st.IsCat ↔ st.IsReg := by
  cases st <;> simp

/-- Predicate asserting that a step is either regular or a horizontal catastrophe `cat 0`. -/
def IsRegOrHorizCat : CatStep S → Prop | .reg _ _ => True | .cat s => s = 0
@[simp] theorem isRegOrHorizCat_reg (s : ℤ) (hs : s ∈ S) :
    (reg s hs).IsRegOrHorizCat := by trivial
@[simp] theorem isRegOrHorizCat_cat (s : ℕ) :
    (cat (S := S) s).IsRegOrHorizCat ↔ s = 0 := by rfl
instance instDecidableIsRegOrHorizCat : (st : CatStep S) → Decidable st.IsRegOrHorizCat
  | .reg _ _ => decidable_of_iff True (by simp)
  | .cat s => decidable_of_iff (s = 0) (by simp)

/-- Size `s` of a catastrophe `cat s` (`0` on regular steps). -/
def catSize : CatStep S → ℕ | .reg _ _ => 0 | .cat s => s
@[simp] theorem catSize_reg (s : ℤ) (hs : s ∈ S) : (reg s hs).catSize = 0 := by rfl
@[simp] theorem catSize_cat (s : ℕ) : (cat (S := S) s).catSize = s := by rfl

/-- Indicator (`1` or `0`) of a regular down step `reg (-1) _`. -/
def seWeight : CatStep S → ℕ | .reg s _ => if s = -1 then 1 else 0 | .cat _ => 0
@[simp] theorem seWeight_reg (s : ℤ) (hs : s ∈ S) :
    (reg s hs).seWeight = if s = -1 then 1 else 0 := by rfl
@[simp] theorem seWeight_cat (s : ℕ) : (cat (S := S) s).seWeight = 0 := by rfl

end CatStep

/-- Non-negative lattice path of length `n` with alternative catastrophes over step set `S`,
starting at altitude `j` and ending at altitude `l`. -/
inductive CatMeander (S : Finset ℤ) : ℕ → ℕ → ℕ → Type
  | nil (j : ℕ) : CatMeander S 0 j j
  | cons {n j k l : ℕ} (st : CatStep S) (hst : st.nextAlt? j = some k)
      (tail : CatMeander S n k l) : CatMeander S (n + 1) j l

/-- Excursion of length `n` with alternative catastrophes over step set `S`. -/
abbrev CatExcursion (S : Finset ℤ) (n : ℕ) : Type := CatMeander S n 0 0
/-- Step alphabet of Motzkin paths with alternative catastrophes. -/
abbrev MotzkinCatStep : Type := CatStep motzkinStepSet
/-- Motzkin meander of length `n` with alternative catastrophes from altitude `j` to `l`. -/
abbrev MotzkinCatMeander (n j l : ℕ) : Type := CatMeander motzkinStepSet n j l
/-- Motzkin excursion of length `n` with alternative catastrophes. -/
abbrev MotzkinCatExcursion (n : ℕ) : Type := CatExcursion motzkinStepSet n

namespace CatMeander

variable {S : Finset ℤ}

/-- Step at index `i : Fin n` of a catastrophe meander. -/
def step {n j l : ℕ} : CatMeander S n j l → Fin n → CatStep S
  | .nil _, i => i.elim0
  | .cons st _ tail, i => Fin.cases st tail.step i

@[simp] theorem step_cons_zero {n j k l : ℕ} (st : CatStep S) (hst : st.nextAlt? j = some k)
    (tail : CatMeander S n k l) : (cons st hst tail).step 0 = st := by rfl
@[simp] theorem step_cons_succ {n j k l : ℕ} (st : CatStep S) (hst : st.nextAlt? j = some k)
    (tail : CatMeander S n k l) (i : Fin n) :
    (cons st hst tail).step i.succ = tail.step i := by rfl

theorem step_injective {n j l : ℕ} : Function.Injective (@step S n j l) := by
  induction n generalizing j l with
  | zero => intro w₁ w₂ _; cases w₁; cases w₂; rfl
  | succ _ ih =>
    intro w₁ w₂ h; cases w₁ with
    | cons st₁ hst₁ t₁ =>
      cases w₂ with
      | cons st₂ hst₂ t₂ =>
        have h0 : st₁ = st₂ := by simpa using congrFun h 0
        subst h0
        cases Option.some.inj (hst₁.symm.trans hst₂)
        exact congrArg (cons st₁ hst₁) (ih (funext fun i ↦ by simpa using congrFun h i.succ))

instance instDecidableEq {n j l : ℕ} : DecidableEq (CatMeander S n j l) :=
  fun a b ↦ decidable_of_iff (a.step = b.step) step_injective.eq_iff

/-- Altitude profile `t ↦ y_t` of a catastrophe meander at `t : Fin (n + 1)`. -/
def altitude {n j l : ℕ} : CatMeander S n j l → Fin (n + 1) → ℕ
  | .nil j, _ => j
  | .cons (j := j) _ _ tail, t => Fin.cases j tail.altitude t

@[simp] theorem altitude_nil (j : ℕ) (t : Fin 1) : (nil (S := S) j).altitude t = j := by rfl
theorem altitude_cons_zero {n j k l : ℕ} (st : CatStep S)
    (hst : st.nextAlt? j = some k) (tail : CatMeander S n k l) :
    (cons st hst tail).altitude 0 = j := by rfl
@[simp] theorem altitude_cons_succ {n j k l : ℕ} (st : CatStep S)
    (hst : st.nextAlt? j = some k) (tail : CatMeander S n k l) (t : Fin (n + 1)) :
    (cons st hst tail).altitude t.succ = tail.altitude t := by rfl
@[simp] theorem altitude_zero {n j l : ℕ} (w : CatMeander S n j l) : w.altitude 0 = j := by
  cases w <;> rfl
@[simp] theorem altitude_last {n j l : ℕ} (w : CatMeander S n j l) :
    w.altitude (Fin.last n) = l := by
  induction w with
  | nil _ => rfl
  | @cons m _ _ _ st hst tail ih =>
    change (cons st hst tail).altitude (Fin.last m).succ = _; rw [altitude_cons_succ, ih]

theorem nextAlt?_altitude_castSucc {n j l : ℕ} (w : CatMeander S n j l) (i : Fin n) :
    (w.step i).nextAlt? (w.altitude i.castSucc) = some (w.altitude i.succ) := by
  induction w with
  | nil _ => exact i.elim0
  | cons _ hst _ ih =>
    refine Fin.cases ?_ (fun r ↦ ih r) i
    rw [step_cons_zero, Fin.castSucc_zero, altitude_cons_zero, altitude_cons_succ, altitude_zero]
    exact hst

/-- Construct a `CatMeander` from a step function and a verified altitude profile. -/
def ofSteps {n j l : ℕ} (f : Fin n → CatStep S) (h : Fin (n + 1) → ℕ) (h0 : h 0 = j)
    (hlast : h (Fin.last n) = l)
    (hstep : ∀ i : Fin n, (f i).nextAlt? (h i.castSucc) = some (h i.succ)) :
    CatMeander S n j l :=
  match n with
  | 0 => (h0.symm.trans hlast) ▸ .nil j
  | _ + 1 => .cons (f 0) (h0 ▸ hstep 0)
      (ofSteps (fun i ↦ f i.succ) (fun t ↦ h t.succ) rfl hlast (fun i ↦ hstep i.succ))

@[simp] theorem step_ofSteps {n j l : ℕ} (f : Fin n → CatStep S) (h : Fin (n + 1) → ℕ)
    (h0 : h 0 = j) (hlast : h (Fin.last n) = l)
    (hstep : ∀ i : Fin n, (f i).nextAlt? (h i.castSucc) = some (h i.succ)) (i : Fin n) :
    (ofSteps f h h0 hlast hstep).step i = f i := by
  induction n generalizing j with
  | zero => exact i.elim0
  | succ _ ih =>
    exact Fin.cases rfl (fun r ↦ ih (fun x ↦ f x.succ) (fun x ↦ h x.succ) rfl hlast _ r) i

@[simp] theorem altitude_ofSteps {n j l : ℕ} (f : Fin n → CatStep S) (h : Fin (n + 1) → ℕ)
    (h0 : h 0 = j) (hlast : h (Fin.last n) = l)
    (hstep : ∀ i : Fin n, (f i).nextAlt? (h i.castSucc) = some (h i.succ)) (t : Fin (n + 1)) :
    (ofSteps f h h0 hlast hstep).altitude t = h t := by
  induction n generalizing j with
  | zero => obtain rfl := Fin.eq_zero t; obtain rfl := h0.symm.trans hlast; exact h0.symm
  | succ _ ih =>
    exact Fin.cases h0.symm (fun r ↦ ih (fun x ↦ f x.succ) (fun x ↦ h x.succ) rfl hlast _ r) t

/-- Append a single step at the right endpoint of a `CatMeander`. -/
def snoc {n j k l : ℕ} : CatMeander S n j k → (st : CatStep S) → st.nextAlt? k = some l →
    CatMeander S (n + 1) j l
  | .nil _, st, hst => .cons st hst (.nil l)
  | .cons st₀ hst₀ tail, st, hst => .cons st₀ hst₀ (tail.snoc st hst)

@[simp] theorem snoc_nil {j l : ℕ} (st : CatStep S) (hst : st.nextAlt? j = some l) :
    (nil j).snoc st hst = cons st hst (nil l) := by rfl
@[simp] theorem snoc_cons {n j k m l : ℕ} (st₀ : CatStep S) (hst₀ : st₀.nextAlt? j = some k)
    (tail : CatMeander S n k m) (st : CatStep S) (hst : st.nextAlt? m = some l) :
    (cons st₀ hst₀ tail).snoc st hst = cons st₀ hst₀ (tail.snoc st hst) := by rfl
@[simp] theorem step_snoc_castSucc {n j k l : ℕ} (w : CatMeander S n j k) (st : CatStep S)
    (hst : st.nextAlt? k = some l) (i : Fin n) :
    (w.snoc st hst).step i.castSucc = w.step i := by
  induction n generalizing j with
  | zero => exact i.elim0
  | succ _ ih => cases w with | cons _ _ tail => exact Fin.cases rfl (fun r ↦ ih tail r) i
@[simp] theorem step_snoc_last {n j k l : ℕ} (w : CatMeander S n j k) (st : CatStep S)
    (hst : st.nextAlt? k = some l) : (w.snoc st hst).step (Fin.last n) = st := by
  induction n generalizing j with
  | zero => cases w; rfl
  | succ m ih =>
    cases w with | cons _ _ tail =>
      change (cons _ _ (tail.snoc st hst)).step (Fin.last m).succ = st; exact ih tail

/-- Concatenate two compatible catastrophe meanders into target length `r` given `m + n = r`. -/
def appendCast {m n r j k l : ℕ} (hr : m + n = r) (w₁ : CatMeander S m j k)
    (w₂ : CatMeander S n k l) : CatMeander S r j l :=
  ofSteps
    (fun i ↦ if h : i.1 < m then w₁.step ⟨i.1, h⟩ else w₂.step ⟨i.1 - m, by have := i.2; omega⟩)
    (fun t ↦ if h : t.1 ≤ m then w₁.altitude ⟨t.1, Nat.lt_succ_of_le h⟩
      else w₂.altitude ⟨t.1 - m, by have := t.2; omega⟩)
    (by simp)
    (by
      cases n with
      | zero =>
        cases w₂; have hl : (Fin.last r).1 ≤ m := by simp; omega
        simp only [hl, ↓reduceDIte]
        rw [show (⟨(Fin.last r).1, _⟩ : Fin (m + 1)) = Fin.last m from Fin.ext (by simp; omega),
          w₁.altitude_last]
      | succ n' =>
        have hnot : ¬ (Fin.last r).1 ≤ m := by simp; omega
        simp only [hnot, ↓reduceDIte]
        rw [show (⟨(Fin.last r).1 - m, _⟩ : Fin (n' + 2)) = Fin.last (n' + 1) from
          Fin.ext (by simp; omega), w₂.altitude_last])
    (fun i ↦ by
      have hi := i.2
      by_cases hlt : i.1 < m
      · have h1 : i.1 ≤ m := Nat.le_of_lt hlt; have h2 : i.1 + 1 ≤ m := hlt
        simp only [Fin.val_castSucc, Fin.val_succ, hlt, h1, h2, ↓reduceDIte]
        exact w₁.nextAlt?_altitude_castSucc ⟨i.1, hlt⟩
      · have h2 : ¬ i.1 + 1 ≤ m := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, hlt, h2, ↓reduceDIte]
        let idx : Fin n := ⟨i.1 - m, by omega⟩
        have hst := w₂.nextAlt?_altitude_castSucc idx
        have e3 : w₂.altitude idx.succ = w₂.altitude ⟨i.1 + 1 - m, by omega⟩ :=
          congrArg w₂.altitude (Fin.ext (by simp [idx]; omega))
        by_cases heq : i.1 = m
        · have h1 : i.1 ≤ m := Nat.le_of_eq heq; simp only [h1, ↓reduceDIte]
          rw [show (⟨i.1, _⟩ : Fin (m + 1)) = Fin.last m from Fin.ext heq, w₁.altitude_last]
          rwa [show idx.castSucc = 0 from Fin.ext (by simp [idx]; omega),
            w₂.altitude_zero, e3] at hst
        · have h1 : ¬ i.1 ≤ m := by omega
          simp only [h1, ↓reduceDIte]; rwa [e3] at hst)

@[simp] theorem step_appendCast {m n r j k l : ℕ} (hr : m + n = r) (w₁ : CatMeander S m j k)
    (w₂ : CatMeander S n k l) (i : Fin r) : (appendCast hr w₁ w₂).step i =
      if h : i.1 < m then w₁.step ⟨i.1, h⟩ else w₂.step ⟨i.1 - m, by have := i.2; omega⟩ := by
  simp [appendCast]

/-- Concatenate two compatible catastrophe meanders. -/
def append {m n j k l : ℕ} (w₁ : CatMeander S m j k) (w₂ : CatMeander S n k l) :
    CatMeander S (m + n) j l :=
  appendCast rfl w₁ w₂
theorem step_append {m n j k l : ℕ} (w₁ : CatMeander S m j k) (w₂ : CatMeander S n k l)
    (i : Fin (m + n)) : (w₁.append w₂).step i =
      if h : i.1 < m then w₁.step ⟨i.1, h⟩ else w₂.step ⟨i.1 - m, by have := i.2; omega⟩ := by
  simp [append]
@[simp] theorem append_nil {m j k : ℕ} (w : CatMeander S m j k) : w.append (nil k) = w :=
  step_injective (funext fun i ↦ by simp [step_append])
@[simp] theorem append_snoc {m n j k p l : ℕ} (w₁ : CatMeander S m j k)
    (w₂ : CatMeander S n k p) (st : CatStep S) (hst : st.nextAlt? p = some l) :
    w₁.append (w₂.snoc st hst) = (w₁.append w₂).snoc st hst := by
  apply step_injective; ext i; refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · change (w₁.append (w₂.snoc st hst)).step (Fin.last (m + n)) =
      ((w₁.append w₂).snoc st hst).step (Fin.last (m + n))
    rw [step_snoc_last, step_append]; have hnot : ¬ (Fin.last (m + n)).1 < m := by simp
    simp only [hnot, ↓reduceDIte]
    rw [show (⟨(Fin.last (m + n)).1 - m, _⟩ : Fin (n + 1)) = Fin.last n from Fin.ext (by simp),
      step_snoc_last]
  · change (w₁.append (w₂.snoc st hst)).step r.castSucc =
      ((w₁.append w₂).snoc st hst).step r.castSucc
    have hr : r.1 < m + n := by simp
    rw [step_snoc_castSucc, step_append, step_append]; simp only [Fin.val_castSucc]
    split_ifs with h
    · rfl
    · exact step_snoc_castSucc w₂ st hst ⟨r.1 - m, by omega⟩

/-- Prefix of `w` of length `m.1` ending at altitude `k` given `w.altitude m = k`. -/
def takeAt {n j l k : ℕ} (w : CatMeander S n j l) (m : Fin (n + 1)) (hk : w.altitude m = k) :
    CatMeander S m.1 j k :=
  ofSteps (fun i ↦ w.step ⟨i.1, by have := i.2; have := m.2; omega⟩)
    (fun t ↦ w.altitude ⟨t.1, by have := t.2; have := m.2; omega⟩)
    (show w.altitude ⟨(0 : Fin (m.1 + 1)).1, _⟩ = j from w.altitude_zero)
    (show w.altitude ⟨(Fin.last m.1).1, _⟩ = k from hk)
    (fun i ↦ w.nextAlt?_altitude_castSucc ⟨i.1, by have := i.2; have := m.2; omega⟩)
@[simp] theorem step_takeAt {n j l k : ℕ} (w : CatMeander S n j l) (m : Fin (n + 1))
    (hk : w.altitude m = k) (i : Fin m.1) :
    (w.takeAt m hk).step i = w.step ⟨i.1, by have := i.2; have := m.2; omega⟩ := by
  simp [takeAt]

/-- Suffix of `w` after step `m.1` of length `r` given `n - m.1 = r` and `w.altitude m = k`. -/
def dropAtCast {n r j k l : ℕ} (w : CatMeander S n j l) (m : Fin (n + 1)) (hlen : n - m.1 = r)
    (hk : w.altitude m = k) : CatMeander S r k l :=
  ofSteps (fun i ↦ w.step ⟨m.1 + i.1, by have := i.2; omega⟩)
    (fun t ↦ w.altitude ⟨m.1 + t.1, by have := t.2; have := m.2; omega⟩)
    (by rw [show (⟨m.1 + (0 : Fin (r + 1)).1, _⟩ : Fin (n + 1)) = m from Fin.ext (by simp), hk])
    (by rw [show (⟨m.1 + (Fin.last r).1, _⟩ : Fin (n + 1)) = Fin.last n from
          Fin.ext (by have := m.2; simp; omega), w.altitude_last])
    (fun i ↦ by
      have := i.2
      rw [show (⟨m.1 + i.succ.1, by omega⟩ : Fin (n + 1)) =
        (⟨m.1 + i.1, by omega⟩ : Fin n).succ from Fin.ext (by dsimp; omega)]
      exact w.nextAlt?_altitude_castSucc ⟨m.1 + i.1, by omega⟩)
@[simp] theorem step_dropAtCast {n r j k l : ℕ} (w : CatMeander S n j l) (m : Fin (n + 1))
    (hlen : n - m.1 = r) (hk : w.altitude m = k) (i : Fin r) :
    (w.dropAtCast m hlen hk).step i = w.step ⟨m.1 + i.1, by have := i.2; omega⟩ := by
  simp [dropAtCast]

/-- Upper bound `j + n * S.sup Int.toNat` on any altitude reachable in `n` steps from `j`. -/
theorem altitude_last_le {n j l : ℕ} (w : CatMeander S n j l) : l ≤ j + n * S.sup Int.toNat := by
  induction w with
  | nil _ => simp
  | @cons _ j₀ k₀ _ st hst _ ih =>
    have hk : k₀ ≤ j₀ + S.sup Int.toNat := by
      cases st with
      | cat _ => obtain ⟨_, rfl⟩ := CatStep.nextAlt?_cat_eq_some_iff.mp hst; omega
      | reg s hs =>
        obtain ⟨_, hk0⟩ := CatStep.nextAlt?_reg_eq_some_iff.mp hst
        have := Finset.le_sup (f := Int.toNat) hs; omega
    linarith

/-- First-step (`cons`) decomposition of `CatMeander S (n + 1) j l`. -/
def equivSuccLeft (S : Finset ℤ) (n j l : ℕ) :
    CatMeander S (n + 1) j l ≃
      CatMeander S n 0 l ⊕
        Σ s : { s : ℤ // s ∈ S.filter (fun s ↦ 0 ≤ (j : ℤ) + s) },
          CatMeander S n ((j : ℤ) + s.1).toNat l where
  toFun
    | .cons (.cat _) hst tail => Sum.inl ((CatStep.nextAlt?_cat_eq_some_iff.mp hst).2 ▸ tail)
    | @cons _ _ _ k₀ _ (.reg s hs) hst tail =>
      have h := CatStep.nextAlt?_reg_eq_some_iff.mp hst
      Sum.inr ⟨⟨s, Finset.mem_filter.mpr ⟨hs, h.1⟩⟩,
        (show k₀ = ((j : ℤ) + s).toNat by omega) ▸ tail⟩
  invFun
    | Sum.inl tail => .cons (.cat j) (by simp) tail
    | Sum.inr ⟨s, tail⟩ => .cons (.reg s.1 (Finset.mem_filter.mp s.2).1)
        (by simp [(Finset.mem_filter.mp s.2).2]) tail
  left_inv w := by
    cases w with
    | @cons _ _ k₀ _ st hst tail =>
      cases st with
      | cat _ => obtain ⟨rfl, rfl⟩ := CatStep.nextAlt?_cat_eq_some_iff.mp hst; rfl
      | reg s _ =>
        obtain ⟨_, hk0⟩ := CatStep.nextAlt?_reg_eq_some_iff.mp hst
        obtain rfl : k₀ = ((j : ℤ) + s).toNat := by omega
        rfl
  right_inv := by rintro (tail | ⟨⟨s, hs⟩, tail⟩) <;> rfl

instance instFintype : ∀ {n j l : ℕ}, Fintype (CatMeander S n j l)
  | 0, j, l =>
    if h : j = l then ⟨{h ▸ nil j}, fun w ↦ by cases w; simp⟩
    else ⟨∅, fun w ↦ by cases w; exact False.elim (h rfl)⟩
  | n + 1, j, l =>
    let _ : Fintype (CatMeander S n 0 l) := instFintype
    let _ : ∀ s : { s : ℤ // s ∈ S.filter (fun s ↦ 0 ≤ (j : ℤ) + s) },
        Fintype (CatMeander S n ((j : ℤ) + s.1).toNat l) := fun _ ↦ instFintype
    Fintype.ofEquiv _ (equivSuccLeft S n j l).symm

/-- Target sum type for the right-endpoint (`snoc`) decomposition of `CatMeander`. -/
abbrev SnocDomain (S : Finset ℤ) (n j l : ℕ) : Type :=
  (match l with
    | 0 => Σ k : Fin (j + n * S.sup Int.toNat + 1), CatMeander S n j k.1
    | _ + 1 => Empty) ⊕
  Σ s : { s : ℤ // s ∈ S.filter (fun s ↦ s ≤ (l : ℤ)) },
    CatMeander S n j ((l : ℤ) - s.1).toNat

private def snocSplit {n j l : ℕ} (w : CatMeander S (n + 1) j l) :
    (st : CatStep S) → st.nextAlt? (w.altitude (Fin.last n).castSucc) = some l →
      SnocDomain S n j l := by
  intro st hl
  cases st with
  | reg s hs =>
    have hr := CatStep.nextAlt?_reg_eq_some_iff.mp hl
    exact Sum.inr ⟨⟨s, Finset.mem_filter.mpr ⟨hs, by omega⟩⟩,
      w.takeAt (Fin.last n).castSucc (by dsimp only; omega)⟩
  | cat s =>
    cases l with
    | zero =>
      let w₀ := w.takeAt (Fin.last n).castSucc rfl
      exact Sum.inl ⟨⟨_, Nat.lt_succ_of_le w₀.altitude_last_le⟩, w₀⟩
    | succ l' => exact False.elim (by simp at hl)

private def snocJoin {n j l : ℕ} : SnocDomain S n j l → CatMeander S (n + 1) j l := by
  rintro (x | ⟨s, w₀⟩)
  · cases l with
    | zero => exact x.2.snoc (.cat x.1.1) (by simp)
    | succ _ => exact x.elim
  · have hs := Finset.mem_filter.mp s.2
    exact w₀.snoc (.reg s.1 hs.1) (by rw [CatStep.nextAlt?_reg_eq_some_iff]; have := hs.2; omega)

/-- Last-step (`snoc`) decomposition of `CatMeander S (n + 1) j l`. -/
def equivSuccRight (S : Finset ℤ) (n j l : ℕ) :
    CatMeander S (n + 1) j l ≃ SnocDomain S n j l where
  toFun w := snocSplit w (w.step (Fin.last n))
    (by simpa only [Fin.succ_last, w.altitude_last] using w.nextAlt?_altitude_castSucc (Fin.last n))
  invFun := snocJoin
  left_inv w := by
    suffices ∀ (st : CatStep S) (hst : w.step (Fin.last n) = st)
        (hl : st.nextAlt? (w.altitude (Fin.last n).castSucc) = some l),
        snocJoin (snocSplit w st hl) = w from this _ rfl _
    rintro (_ | s) hst hl
    · apply step_injective; ext i; exact Fin.lastCases
        (by dsimp [snocJoin, snocSplit]; rw [step_snoc_last, hst])
        (fun r ↦ by simp [snocJoin, snocSplit]; rfl) i
    · cases l with
      | succ _ => simp at hl
      | zero =>
        obtain ⟨rfl, _⟩ := CatStep.nextAlt?_cat_eq_some_iff.mp hl
        apply step_injective; ext i; exact Fin.lastCases
          (by dsimp [snocJoin, snocSplit]; rw [step_snoc_last, hst])
          (fun r ↦ by simp [snocJoin, snocSplit]; rfl) i
  right_inv x := by
    suffices ∀ (st : CatStep S) (hst : (snocJoin x).step (Fin.last n) = st)
        (hl : st.nextAlt? ((snocJoin x).altitude (Fin.last n).castSucc) = some l),
        snocSplit (snocJoin x) st hl = x from this _ rfl _
    rcases x with (x | ⟨⟨s, hs⟩, w₀⟩)
    · cases l with
      | succ _ => exact x.elim
      | zero =>
        rcases x with ⟨k, w₀⟩; intro st hst hl; dsimp [snocJoin] at hst hl ⊢
        rw [step_snoc_last] at hst; subst hst
        obtain ⟨hk, _⟩ := CatStep.nextAlt?_cat_eq_some_iff.mp hl
        have hpair : ∀ (k' : Fin (j + n * S.sup Int.toNat + 1)) (hk' : k = k')
            (w' : CatMeander S n j k'.1), (∀ i : Fin n, w'.step i = w₀.step i) →
            (⟨k', w'⟩ : Σ x : Fin (j + n * S.sup Int.toNat + 1), CatMeander S n j x.1) =
              ⟨k, w₀⟩ := by
          rintro _ rfl w' hw'
          exact congrArg (Sigma.mk k) (step_injective (funext hw'))
        refine congrArg Sum.inl (hpair _ (Fin.ext hk) _ fun i ↦ ?_)
        rw [step_takeAt]; exact step_snoc_castSucc _ _ _ i
    · intro st hst hl; dsimp [snocJoin] at hst hl ⊢
      rw [step_snoc_last] at hst; subst hst
      refine congrArg Sum.inr (Sigma.ext rfl ?_); simp only [heq_eq_eq]
      exact step_injective (funext fun i ↦ by rw [step_takeAt]; exact step_snoc_castSucc _ _ _ i)

/-! #### Predicates and statistics on `CatMeander` -/

private theorem forall_step_append {m n j k l : ℕ} (P : CatStep S → Prop)
    (w₁ : CatMeander S m j k) (w₂ : CatMeander S n k l) :
    (∀ i : Fin (m + n), P ((w₁.append w₂).step i)) ↔
      (∀ i : Fin m, P (w₁.step i)) ∧ ∀ i : Fin n, P (w₂.step i) := by
  simp only [step_append]
  refine ⟨fun h ↦ ⟨fun i ↦ by simpa [i.2] using h ⟨i.1, by omega⟩, fun i ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ i ↦ by
      have := i.2; split_ifs with hi; exacts [h₁ ⟨i.1, hi⟩, h₂ ⟨i.1 - m, by omega⟩]⟩
  have := h ⟨m + i.1, by omega⟩; have hnot : ¬ m + i.1 < m := by omega
  simpa [hnot, Fin.eta] using this

private theorem forall_step_snoc {n j k l : ℕ} (P : CatStep S → Prop)
    (w : CatMeander S n j k) (st : CatStep S) (hst : st.nextAlt? k = some l) :
    (∀ i : Fin (n + 1), P ((w.snoc st hst).step i)) ↔ (∀ i : Fin n, P (w.step i)) ∧ P st := by
  rw [Fin.forall_fin_succ']; simp

private theorem sum_step_append {m n j k l : ℕ} (f : CatStep S → ℕ)
    (w₁ : CatMeander S m j k) (w₂ : CatMeander S n k l) :
    ∑ i : Fin (m + n), f ((w₁.append w₂).step i) =
      (∑ i : Fin m, f (w₁.step i)) + ∑ i : Fin n, f (w₂.step i) := by
  rw [Fin.sum_univ_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by simp [step_append, i.2])
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hnot : ¬ m + i.1 < m := by omega
  simp [step_append, hnot, Fin.eta]

/-- Predicate asserting that a `CatMeander` contains no catastrophe steps. -/
def HasNoCat {n j l : ℕ} (w : CatMeander S n j l) : Prop := ∀ i : Fin n, (w.step i).IsReg
theorem hasNoCat_iff {n j l : ℕ} (w : CatMeander S n j l) :
    w.HasNoCat ↔ ∀ i : Fin n, (w.step i).IsReg := by rfl
instance instDecidableHasNoCat {n j l : ℕ} (w : CatMeander S n j l) : Decidable w.HasNoCat :=
  decidable_of_iff _ w.hasNoCat_iff.symm
@[simp] theorem hasNoCat_nil (j : ℕ) : (nil (S := S) j).HasNoCat := by simp [hasNoCat_iff]
@[simp] theorem hasNoCat_cons {n j k l : ℕ} (st : CatStep S) (hst : st.nextAlt? j = some k)
    (tail : CatMeander S n k l) : (cons st hst tail).HasNoCat ↔ st.IsReg ∧ tail.HasNoCat := by
  simp [hasNoCat_iff, Fin.forall_fin_succ]
@[simp] theorem hasNoCat_snoc {n j k l : ℕ} (w : CatMeander S n j k) (st : CatStep S)
    (hst : st.nextAlt? k = some l) : (w.snoc st hst).HasNoCat ↔ w.HasNoCat ∧ st.IsReg :=
  forall_step_snoc CatStep.IsReg w st hst
@[simp] theorem hasNoCat_append {m n j k l : ℕ} (w₁ : CatMeander S m j k)
    (w₂ : CatMeander S n k l) : (w₁.append w₂).HasNoCat ↔ w₁.HasNoCat ∧ w₂.HasNoCat :=
  forall_step_append CatStep.IsReg w₁ w₂

/-- Predicate asserting that every catastrophe step in a `CatMeander` occurs at altitude `0`. -/
def HasOnlyHorizCat {n j l : ℕ} (w : CatMeander S n j l) : Prop :=
  ∀ i : Fin n, (w.step i).IsRegOrHorizCat
theorem hasOnlyHorizCat_iff {n j l : ℕ} (w : CatMeander S n j l) :
    w.HasOnlyHorizCat ↔ ∀ i : Fin n, (w.step i).IsRegOrHorizCat := by rfl
instance instDecidableHasOnlyHorizCat {n j l : ℕ} (w : CatMeander S n j l) :
    Decidable w.HasOnlyHorizCat := decidable_of_iff _ w.hasOnlyHorizCat_iff.symm
@[simp] theorem hasOnlyHorizCat_nil (j : ℕ) : (nil (S := S) j).HasOnlyHorizCat := by
  simp [hasOnlyHorizCat_iff]
@[simp] theorem hasOnlyHorizCat_cons {n j k l : ℕ} (st : CatStep S) (hst : st.nextAlt? j = some k)
    (tail : CatMeander S n k l) :
    (cons st hst tail).HasOnlyHorizCat ↔ st.IsRegOrHorizCat ∧ tail.HasOnlyHorizCat := by
  simp [hasOnlyHorizCat_iff, Fin.forall_fin_succ]
@[simp] theorem hasOnlyHorizCat_snoc {n j k l : ℕ} (w : CatMeander S n j k) (st : CatStep S)
    (hst : st.nextAlt? k = some l) :
    (w.snoc st hst).HasOnlyHorizCat ↔ w.HasOnlyHorizCat ∧ st.IsRegOrHorizCat :=
  forall_step_snoc CatStep.IsRegOrHorizCat w st hst
@[simp] theorem hasOnlyHorizCat_append {m n j k l : ℕ} (w₁ : CatMeander S m j k)
    (w₂ : CatMeander S n k l) :
    (w₁.append w₂).HasOnlyHorizCat ↔ w₁.HasOnlyHorizCat ∧ w₂.HasOnlyHorizCat :=
  forall_step_append CatStep.IsRegOrHorizCat w₁ w₂

/-- Predicate asserting that `w` is empty (`n = 0`) or its final step is a catastrophe. -/
def EndsWithCatOrNil : ∀ {n j l : ℕ}, CatMeander S n j l → Prop
  | 0, _, _, _ => True
  | n + 1, _, _, w => (w.step (Fin.last n)).IsCat
@[simp] theorem endsWithCatOrNil_nil (j : ℕ) : (nil (S := S) j).EndsWithCatOrNil := by trivial
theorem endsWithCatOrNil_succ_iff {n j l : ℕ} (w : CatMeander S (n + 1) j l) :
    w.EndsWithCatOrNil ↔ (w.step (Fin.last n)).IsCat := by rfl
@[simp] theorem endsWithCatOrNil_cons_nil {j l : ℕ} (st : CatStep S)
    (hst : st.nextAlt? j = some l) : (cons st hst (nil l)).EndsWithCatOrNil ↔ st.IsCat := by
  rw [endsWithCatOrNil_succ_iff, Fin.last_zero, step_cons_zero]
@[simp] theorem endsWithCatOrNil_cons_succ {n j k l : ℕ} (st : CatStep S)
    (hst : st.nextAlt? j = some k) (tail : CatMeander S (n + 1) k l) :
    (cons st hst tail).EndsWithCatOrNil ↔ tail.EndsWithCatOrNil := by
  change ((cons st hst tail).step (Fin.last n).succ).IsCat ↔ _
  rw [step_cons_succ]; rfl
@[simp] theorem endsWithCatOrNil_snoc {n j k l : ℕ} (w : CatMeander S n j k) (st : CatStep S)
    (hst : st.nextAlt? k = some l) : (w.snoc st hst).EndsWithCatOrNil ↔ st.IsCat := by
  rw [endsWithCatOrNil_succ_iff, step_snoc_last]
@[simp] theorem endsWithCatOrNil_append_succ {m n j k l : ℕ} (w₁ : CatMeander S m j k)
    (w₂ : CatMeander S (n + 1) k l) :
    (w₁.append w₂).EndsWithCatOrNil ↔ w₂.EndsWithCatOrNil := by
  change ((w₁.append w₂).step (Fin.last (m + n))).IsCat ↔ (w₂.step (Fin.last n)).IsCat
  rw [step_append]; have hnot : ¬ (Fin.last (m + n)).1 < m := by simp
  simp only [hnot, ↓reduceDIte]
  rw [show (⟨(Fin.last (m + n)).1 - m, _⟩ : Fin (n + 1)) = Fin.last n from Fin.ext (by simp)]
instance instDecidableEndsWithCatOrNil {n j l : ℕ} (w : CatMeander S n j l) :
    Decidable w.EndsWithCatOrNil := by
  cases n with
  | zero => exact decidable_of_iff True (by cases w; simp)
  | succ m => exact decidable_of_iff (w.step (Fin.last m)).IsCat (endsWithCatOrNil_succ_iff w).symm

/-- Predicate asserting that `w` has length `n + 1`, no catastrophe before its last step, and a
catastrophe as its last step. -/
def SingleCatAtEnd : ∀ {n j l : ℕ}, CatMeander S n j l → Prop
  | 0, _, _, _ => False
  | n + 1, _, _, w => (∀ i : Fin n, (w.step i.castSucc).IsReg) ∧ (w.step (Fin.last n)).IsCat
@[simp] theorem singleCatAtEnd_nil (j : ℕ) : ¬ (nil (S := S) j).SingleCatAtEnd := by exact id
theorem singleCatAtEnd_succ_iff {n j l : ℕ} (w : CatMeander S (n + 1) j l) : w.SingleCatAtEnd ↔
    (∀ i : Fin n, (w.step i.castSucc).IsReg) ∧ (w.step (Fin.last n)).IsCat := by rfl
@[simp] theorem singleCatAtEnd_cons_nil {j l : ℕ} (st : CatStep S) (hst : st.nextAlt? j = some l) :
    (cons st hst (nil l)).SingleCatAtEnd ↔ st.IsCat := by
  rw [singleCatAtEnd_succ_iff]; simp [Fin.last_zero]
@[simp] theorem singleCatAtEnd_cons_succ {n j k l : ℕ} (st : CatStep S)
    (hst : st.nextAlt? j = some k) (tail : CatMeander S (n + 1) k l) :
    (cons st hst tail).SingleCatAtEnd ↔ st.IsReg ∧ tail.SingleCatAtEnd := by
  rw [singleCatAtEnd_succ_iff, singleCatAtEnd_succ_iff, Fin.forall_fin_succ]
  rw [show (cons st hst tail).step (Fin.last (n + 1)) = tail.step (Fin.last n) from
    step_cons_succ st hst tail (Fin.last n), Fin.castSucc_zero, step_cons_zero]
  simp only [← Fin.succ_castSucc, step_cons_succ, and_assoc]
@[simp] theorem singleCatAtEnd_snoc {n j k l : ℕ} (w : CatMeander S n j k) (st : CatStep S)
    (hst : st.nextAlt? k = some l) : (w.snoc st hst).SingleCatAtEnd ↔ w.HasNoCat ∧ st.IsCat := by
  rw [singleCatAtEnd_succ_iff, hasNoCat_iff]; simp
@[simp] theorem singleCatAtEnd_append_succ {m n j k l : ℕ} (w₁ : CatMeander S m j k)
    (w₂ : CatMeander S (n + 1) k l) :
    (w₁.append w₂).SingleCatAtEnd ↔ w₁.HasNoCat ∧ w₂.SingleCatAtEnd := by
  change (∀ i : Fin (m + n), ((w₁.append w₂).step i.castSucc).IsReg) ∧
      ((w₁.append w₂).step (Fin.last (m + n))).IsCat ↔ _
  rw [show ((w₁.append w₂).step (Fin.last (m + n))).IsCat ↔ (w₂.step (Fin.last n)).IsCat from
    endsWithCatOrNil_append_succ w₁ w₂, hasNoCat_iff, singleCatAtEnd_succ_iff, ← and_assoc]
  refine and_congr_left fun _ ↦ ⟨fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨h₁, h₂⟩ i ↦ ?_⟩
  · have hi := h ⟨i.1, by omega⟩; rw [Fin.castSucc_mk, step_append] at hi; simpa [i.2] using hi
  · have hi := h ⟨m + i.1, by omega⟩; rw [Fin.castSucc_mk, step_append] at hi; dsimp only at hi
    have hnot : ¬ m + i.1 < m := by omega
    simp only [hnot, ↓reduceDIte] at hi
    rwa [show (⟨m + i.1 - m, _⟩ : Fin (n + 1)) = i.castSucc from Fin.ext (by simp)] at hi
  · have := i.2; rw [step_append]; split_ifs with hi
    · exact h₁ ⟨i.1, hi⟩
    · exact h₂ ⟨i.1 - m, by simp at hi ⊢; omega⟩
instance instDecidableSingleCatAtEnd {n j l : ℕ} (w : CatMeander S n j l) :
    Decidable w.SingleCatAtEnd := by
  cases n with
  | zero => exact decidable_of_iff False (by cases w; simp)
  | succ _ => exact decidable_of_iff _ (singleCatAtEnd_succ_iff w).symm
theorem SingleCatAtEnd.endsWithCatOrNil {n j l : ℕ} {w : CatMeander S n j l}
    (hw : w.SingleCatAtEnd) : w.EndsWithCatOrNil := by
  cases n with
  | zero => cases w; simp at hw | succ _ => exact ((singleCatAtEnd_succ_iff w).mp hw).2

/-- Cumulative catastrophe size `∑_{cat s} s` along a `CatMeander`. -/
def cumCatSize {n j l : ℕ} (w : CatMeander S n j l) : ℕ := ∑ i : Fin n, (w.step i).catSize
theorem cumCatSize_def {n j l : ℕ} (w : CatMeander S n j l) :
    w.cumCatSize = ∑ i : Fin n, (w.step i).catSize := by rfl
@[simp] theorem cumCatSize_nil (j : ℕ) : (nil (S := S) j).cumCatSize = 0 := by simp [cumCatSize_def]
@[simp] theorem cumCatSize_cons {n j k l : ℕ} (st : CatStep S) (hst : st.nextAlt? j = some k)
    (tail : CatMeander S n k l) : (cons st hst tail).cumCatSize = st.catSize + tail.cumCatSize := by
  simp [cumCatSize_def, Fin.sum_univ_succ]
@[simp] theorem cumCatSize_snoc {n j k l : ℕ} (w : CatMeander S n j k) (st : CatStep S)
    (hst : st.nextAlt? k = some l) : (w.snoc st hst).cumCatSize = w.cumCatSize + st.catSize := by
  simp [cumCatSize_def, Fin.sum_univ_castSucc]
@[simp] theorem cumCatSize_append {m n j k l : ℕ} (w₁ : CatMeander S m j k)
    (w₂ : CatMeander S n k l) : (w₁.append w₂).cumCatSize = w₁.cumCatSize + w₂.cumCatSize :=
  sum_step_append CatStep.catSize w₁ w₂

/-- Count of regular down steps `reg (-1) _` along a `CatMeander` (SE steps in Motzkin paths). -/
def seStepCount {n j l : ℕ} (w : CatMeander S n j l) : ℕ := ∑ i : Fin n, (w.step i).seWeight
theorem seStepCount_def {n j l : ℕ} (w : CatMeander S n j l) :
    w.seStepCount = ∑ i : Fin n, (w.step i).seWeight := by rfl
@[simp] theorem seStepCount_nil (j : ℕ) : (nil (S := S) j).seStepCount = 0 := by
  simp [seStepCount_def]
@[simp] theorem seStepCount_cons {n j k l : ℕ} (st : CatStep S) (hst : st.nextAlt? j = some k)
    (tail : CatMeander S n k l) :
    (cons st hst tail).seStepCount = st.seWeight + tail.seStepCount := by
  simp [seStepCount_def, Fin.sum_univ_succ]
@[simp] theorem seStepCount_snoc {n j k l : ℕ} (w : CatMeander S n j k) (st : CatStep S)
    (hst : st.nextAlt? k = some l) :
    (w.snoc st hst).seStepCount = w.seStepCount + st.seWeight := by
  simp [seStepCount_def, Fin.sum_univ_castSucc]
@[simp] theorem seStepCount_append {m n j k l : ℕ} (w₁ : CatMeander S m j k)
    (w₂ : CatMeander S n k l) : (w₁.append w₂).seStepCount = w₁.seStepCount + w₂.seStepCount :=
  sum_step_append CatStep.seWeight w₁ w₂

end CatMeander

/-! #### Catastrophe-free, single-catastrophe, last-catastrophe, and arch decompositions -/

private def extractRegStep {S : Finset ℤ} : (st : CatStep S) → st.IsReg → { s : ℤ // s ∈ S }
  | .reg s hs, _ => ⟨s, hs⟩ | .cat _, h => False.elim h
private theorem reg_extractRegStep {S : Finset ℤ} (st : CatStep S) (h : st.IsReg) :
    CatStep.reg (extractRegStep st h).1 (extractRegStep st h).2 = st := by
  cases st with | reg _ _ => rfl | cat _ => exact False.elim h
private theorem nextAlt?_extractRegStep {S : Finset ℤ} {st : CatStep S} {j k : ℕ}
    (h : st.IsReg) (hn : st.nextAlt? j = some k) :
    (k : ℤ) = (j : ℤ) + (extractRegStep st h).1 := by
  cases st with
  | reg _ _ => exact (CatStep.nextAlt?_reg_eq_some_iff.mp hn).2
  | cat _ => exact False.elim h
private theorem eq_cat_of_isCat_nextAlt? {S : Finset ℤ} {st : CatStep S} {k l : ℕ}
    (hc : st.IsCat) (hn : st.nextAlt? k = some l) : st = .cat k := by
  cases st with
  | reg _ _ => exact False.elim hc
  | cat _ => rw [(CatStep.nextAlt?_cat_eq_some_iff.mp hn).1]
private theorem appendCast_takeAt_dropAtCast {S : Finset ℤ} {n r j k l : ℕ}
    (w : CatMeander S n j l) (m : Fin (n + 1)) (hlen : n - m.1 = r) (hk : w.altitude m = k)
    (hr : m.1 + r = n) : CatMeander.appendCast hr (w.takeAt m hk) (w.dropAtCast m hlen hk) = w := by
  apply CatMeander.step_injective; ext i; rw [CatMeander.step_appendCast]
  split_ifs with hi
  · simp
  · rw [CatMeander.step_dropAtCast]; congr 1; exact Fin.ext (by simp; omega)

/-- Equivalence identifying catastrophe-free `CatMeander`s with `MeanderAt S n k`. -/
def hasNoCatEquivMeanderAt (S : Finset ℤ) (n k : ℕ) :
    { w : CatMeander S n 0 k // w.HasNoCat } ≃ MeanderAt S n k where
  toFun := fun ⟨w, hw⟩ ↦
    have hreg := w.hasNoCat_iff.mp hw
    let lw : LatticeWalk S n := ⟨fun i ↦ extractRegStep (w.step i) (hreg i)⟩
    have halt : ∀ t : Fin (n + 1), lw.altitude t = (w.altitude t : ℤ) :=
      Fin.induction (by simp) fun i ih ↦ by
        rw [LatticeWalk.altitude_succ, ih]
        exact (nextAlt?_extractRegStep (hreg i) (w.nextAlt?_altitude_castSucc i)).symm
    ⟨lw, lw.isMeander_iff.mpr fun t ↦ by rw [halt t]; positivity,
      by rw [LatticeWalk.finalAltitude_def, halt]; simp⟩
  invFun μ :=
    ⟨CatMeander.ofSteps (fun i ↦ .reg (μ.1.steps i).1 (μ.1.steps i).2)
      (fun t ↦ (μ.1.altitude t).toNat) (by simp)
      (by simp [← LatticeWalk.finalAltitude_def, μ.2.2])
      (fun i ↦ by
        rw [CatStep.nextAlt?_reg_eq_some_iff]
        have := (μ.1.isMeander_iff.mp μ.2.1) i.castSucc
        have := (μ.1.isMeander_iff.mp μ.2.1) i.succ
        have := μ.1.altitude_succ i; omega),
      by rw [CatMeander.hasNoCat_iff]; intro i; simp⟩
  left_inv := fun ⟨w, _⟩ ↦ Subtype.ext <| CatMeander.step_injective <| funext fun i ↦ by
    dsimp only; rw [CatMeander.step_ofSteps]; exact reg_extractRegStep (w.step i) _
  right_inv μ := Subtype.ext <| LatticeWalk.ext <| funext fun i ↦ by
    suffices ∀ (st : CatStep S) (h : st.IsReg) (hst : st = .reg (μ.1.steps i).1 (μ.1.steps i).2),
        extractRegStep st h = μ.1.steps i from this _ _ (by simp)
    rintro _ _ rfl; rfl

@[simp] theorem step_symm_hasNoCatEquivMeanderAt {S : Finset ℤ} {n k : ℕ} (μ : MeanderAt S n k)
    (i : Fin n) : (((hasNoCatEquivMeanderAt S n k).symm μ).1).step i =
      .reg (μ.1.steps i).1 (μ.1.steps i).2 := by simp [hasNoCatEquivMeanderAt]

private theorem steps_hasNoCatEquivMeanderAt {S : Finset ℤ} {n k : ℕ}
    (w : { w : CatMeander S n 0 k // w.HasNoCat }) (i : Fin n) :
    (hasNoCatEquivMeanderAt S n k w).1.steps i =
      extractRegStep (w.1.step i) (w.1.hasNoCat_iff.mp w.2 i) := by rfl

/-- Bijection between length-`(n + 1)` excursions with a single catastrophe at the end and
meanders of length `n`. -/
def singleCatAtEndEquivMeander (S : Finset ℤ) (n : ℕ) :
    { d : CatExcursion S (n + 1) // d.SingleCatAtEnd } ≃ Meander S n where
  toFun := fun ⟨d, hd⟩ ↦
    have hs := (CatMeander.singleCatAtEnd_succ_iff d).mp hd
    let w₀ := d.takeAt (Fin.last n).castSucc rfl
    have hw₀ : w₀.HasNoCat :=
      w₀.hasNoCat_iff.mpr fun i ↦ by rw [CatMeander.step_takeAt]; exact hs.1 i
    ⟨(hasNoCatEquivMeanderAt S n _ ⟨w₀, hw₀⟩).1, (hasNoCatEquivMeanderAt S n _ ⟨w₀, hw₀⟩).2.1⟩
  invFun μ :=
    let k := μ.1.finalAltitude.toNat
    have hk : μ.1.finalAltitude = (k : ℤ) := by have := μ.2.finalAltitude_nonneg; omega
    let w₀ := (hasNoCatEquivMeanderAt S n k).symm ⟨μ.1, μ.2, hk⟩
    ⟨w₀.1.snoc (.cat k) (by simp),
      (CatMeander.singleCatAtEnd_snoc _ _ _).mpr ⟨w₀.2, CatStep.isCat_cat k⟩⟩
  left_inv := fun ⟨d, hd⟩ ↦ by
    ext1; apply CatMeander.step_injective; ext i
    have hs := (CatMeander.singleCatAtEnd_succ_iff d).mp hd
    have hlast := d.nextAlt?_altitude_castSucc (Fin.last n)
    rw [Fin.succ_last, d.altitude_last] at hlast
    set k := d.altitude (Fin.last n).castSucc
    set w₀ := d.takeAt (Fin.last n).castSucc (rfl : d.altitude (Fin.last n).castSucc = k)
    have hw₀ : w₀.HasNoCat :=
      w₀.hasNoCat_iff.mpr fun j ↦ by rw [CatMeander.step_takeAt]; exact hs.1 j
    have hf := (hasNoCatEquivMeanderAt S n k ⟨w₀, hw₀⟩).2.2
    refine Fin.lastCases ?_ (fun r ↦ ?_) i
    · dsimp only; rw [CatMeander.step_snoc_last, hf, Int.toNat_natCast]
      exact (eq_cat_of_isCat_nextAlt? hs.2 hlast).symm
    · dsimp only
      rw [CatMeander.step_snoc_castSucc, step_symm_hasNoCatEquivMeanderAt,
        steps_hasNoCatEquivMeanderAt, reg_extractRegStep, CatMeander.step_takeAt]; rfl
  right_inv μ := by
    ext1; apply LatticeWalk.ext; funext i; dsimp only; rw [steps_hasNoCatEquivMeanderAt]
    suffices ∀ (st : CatStep S) (h : st.IsReg) (hst : st = .reg (μ.1.steps i).1 (μ.1.steps i).2),
        extractRegStep st h = μ.1.steps i from this _ _ (by
      rw [CatMeander.step_takeAt]
      exact (CatMeander.step_snoc_castSucc _ _ _ i).trans (step_symm_hasNoCatEquivMeanderAt _ i))
    rintro _ _ rfl; rfl

private def lastCatLength {S : Finset ℤ} : ∀ {n j l : ℕ}, CatMeander S n j l → Fin (n + 1)
  | 0, _, _, .nil _ => 0
  | _ + 1, _, _, .cons st _ tail =>
    let r := lastCatLength tail; if r.1 = 0 ∧ ¬ st.IsCat then 0 else r.succ

private theorem lastCatLength_spec {S : Finset ℤ} {n j l : ℕ} (w : CatMeander S n j l) :
    (∀ i : Fin n, (lastCatLength w).1 ≤ i.1 → (w.step i).IsReg) ∧
      (∀ i : Fin n, i.1 + 1 = (lastCatLength w).1 →
        (w.step i).IsCat ∧ w.altitude (lastCatLength w) = 0) := by
  induction w with
  | nil _ => simp [lastCatLength]
  | cons st hst tail ih =>
    rcases ih with ⟨hreg, hcat⟩; rw [lastCatLength]; split_ifs with h0
    · exact ⟨Fin.cases (fun _ ↦ (CatStep.not_isCat_iff_isReg st).mp h0.2)
        (fun i _ ↦ hreg i (by omega)), fun i hi ↦ by simp at hi⟩
    · refine ⟨Fin.cases (fun h ↦ by simp at h) fun i hi ↦ hreg i (by simp at hi; omega),
        Fin.cases (fun h1 ↦ ?_) (fun r hr ↦ hcat r (by simpa using hr))⟩
      have hr0 : (lastCatLength tail).1 = 0 := by
        simp only [Fin.val_zero, Fin.val_succ] at h1; omega
      obtain rfl : st = .cat _ := eq_cat_of_isCat_nextAlt? (by tauto) hst
      obtain ⟨_, rfl⟩ := CatStep.nextAlt?_cat_eq_some_iff.mp hst
      rw [CatMeander.step_cons_zero, CatMeander.altitude_cons_succ,
        Fin.ext (hr0.trans (Fin.val_zero _).symm)]
      exact ⟨CatStep.isCat_cat _, tail.altitude_zero⟩

private theorem endsWithCatOrNil_of_last_step {S : Finset ℤ} {m : ℕ} (d : CatExcursion S m)
    (h : ∀ (r : ℕ) (hm : m = r + 1), (d.step ⟨r, by omega⟩).IsCat) : d.EndsWithCatOrNil := by
  cases m with
  | zero => exact CatMeander.endsWithCatOrNil_nil (S := S) 0
  | succ r => exact (CatMeander.endsWithCatOrNil_succ_iff d).mpr (h r rfl)

private theorem step_isCat_of_endsWithCatOrNil {S : Finset ℤ} {m : ℕ} (d : CatExcursion S m)
    (hd : d.EndsWithCatOrNil) {r : ℕ} (hm : m = r + 1) (hr : r < m) : (d.step ⟨r, hr⟩).IsCat := by
  subst hm; exact (CatMeander.endsWithCatOrNil_succ_iff d).mp hd

private def catMeanderDecompLastCatToFun {S : Finset ℤ} {n k : ℕ} (w : CatMeander S n 0 k) :
    Σ m : Fin (n + 1),
      { d : CatExcursion S m.1 // d.EndsWithCatOrNil } × MeanderAt S (n - m.1) k :=
  let m := lastCatLength w; have hm_def : m = lastCatLength w := rfl
  have hsp := lastCatLength_spec w
  have hm_alt : w.altitude m = 0 := by
    by_cases hm0 : m.1 = 0
    · rw [Fin.ext (hm0.trans (Fin.val_zero (n + 1)).symm), w.altitude_zero]
    · exact (hsp.2 ⟨m.1 - 1, by have := m.2; omega⟩ (by dsimp; omega)).2
  let d := w.takeAt m hm_alt
  have hd : d.EndsWithCatOrNil := endsWithCatOrNil_of_last_step d fun r hm ↦ by
    rw [CatMeander.step_takeAt]; exact (hsp.2 ⟨r, by have := m.2; omega⟩ (by dsimp; omega)).1
  let w₂ := w.dropAtCast m rfl hm_alt
  have hw₂ : w₂.HasNoCat := w₂.hasNoCat_iff.mpr fun i ↦ by
    rw [CatMeander.step_dropAtCast]
    exact hsp.1 ⟨m.1 + i.1, by have := i.2; have := m.2; omega⟩ (by simp [← hm_def])
  ⟨m, ⟨d, hd⟩, hasNoCatEquivMeanderAt S (n - m.1) k ⟨w₂, hw₂⟩⟩

/-- Last-catastrophe decomposition splitting `CatMeander S n 0 k` into a catastrophe-ending (or
empty) excursion prefix and a catastrophe-free meander suffix. -/
def catMeanderDecompLastCat (S : Finset ℤ) (n k : ℕ) :
    CatMeander S n 0 k ≃ Σ m : Fin (n + 1),
      { d : CatExcursion S m.1 // d.EndsWithCatOrNil } × MeanderAt S (n - m.1) k where
  toFun := catMeanderDecompLastCatToFun
  invFun := fun ⟨m, ⟨d, _⟩, μ⟩ ↦
    CatMeander.appendCast (Nat.add_sub_of_le (Nat.le_of_lt_succ m.2)) d
      ((hasNoCatEquivMeanderAt S (n - m.1) k).symm μ).1
  left_inv w := by
    dsimp only [catMeanderDecompLastCatToFun]; rw [Equiv.symm_apply_apply]
    exact appendCast_takeAt_dropAtCast w _ rfl _ _
  right_inv := fun ⟨m, ⟨d, hd⟩, μ⟩ ↦ by
    set w₂p := (hasNoCatEquivMeanderAt S (n - m.1) k).symm μ
    set w := CatMeander.appendCast (Nat.add_sub_of_le (Nat.le_of_lt_succ m.2)) d w₂p.1
    have hm_eq : m = lastCatLength w := (Fin.ext (le_antisymm
      (by by_contra hgt
          have hc := ((lastCatLength_spec w).2 ⟨(lastCatLength w).1 - 1,
            by have := (lastCatLength w).2; omega⟩ (by dsimp; omega)).1
          rw [CatMeander.step_appendCast] at hc
          have hnot : ¬ (lastCatLength w).1 - 1 < m.1 := by omega
          simp only [hnot, ↓reduceDIte] at hc
          exact (CatStep.not_isCat_iff_isReg _).mpr (w₂p.1.hasNoCat_iff.mp w₂p.2 _) hc)
      (by cases hm0 : m.1 with
          | zero => omega
          | succ r =>
            by_contra hlt
            have hr := (lastCatLength_spec w).1 ⟨r, by have := m.2; omega⟩ (by dsimp; omega)
            rw [CatMeander.step_appendCast] at hr; have hlt' : r < m.1 := by omega
            simp only [hlt', ↓reduceDIte] at hr
            exact (CatStep.not_isCat_iff_isReg _).mpr hr
              (step_isCat_of_endsWithCatOrNil d hd hm0 hlt')))).symm
    have hsplit : ∀ (m' : Fin (n + 1)) (hm' : m = m') (ha : w.altitude m' = 0)
        (hd' : (w.takeAt m' ha).EndsWithCatOrNil) (hw' : (w.dropAtCast m' rfl ha).HasNoCat),
        (⟨m', ⟨w.takeAt m' ha, hd'⟩,
          hasNoCatEquivMeanderAt S (n - m'.1) k ⟨w.dropAtCast m' rfl ha, hw'⟩⟩ :
          Σ x : Fin (n + 1), { d : CatExcursion S x.1 // d.EndsWithCatOrNil } ×
            MeanderAt S (n - x.1) k) = ⟨m, ⟨d, hd⟩, μ⟩ := by
      rintro _ rfl ha hd' hw'
      refine Sigma.ext rfl (heq_of_eq (Prod.ext
        (Subtype.ext <| CatMeander.step_injective <| funext fun i ↦ by simp [w, i.2]) ?_))
      suffices hsuff : (⟨w.dropAtCast m rfl ha, hw'⟩ :
          { u : CatMeander S (n - m.1) 0 k // u.HasNoCat }) = w₂p by
        rw [hsuff]; exact (hasNoCatEquivMeanderAt S (n - m.1) k).apply_symm_apply μ
      ext1; apply CatMeander.step_injective; ext i
      rw [CatMeander.step_dropAtCast, CatMeander.step_appendCast]
      have hnot : ¬ m.1 + i.1 < m.1 := by omega
      simp [hnot, Fin.eta]
    exact hsplit (lastCatLength w) hm_eq _ _ _

private def firstCatOpt {S : Finset ℤ} : ∀ {n j l : ℕ}, CatMeander S n j l → Option (Fin n)
  | 0, _, _, .nil _ => none
  | _ + 1, _, _, .cons st _ tail => if st.IsCat then some 0 else (firstCatOpt tail).map Fin.succ

private theorem firstCatOpt_spec {S : Finset ℤ} {n j l : ℕ} (w : CatMeander S n j l) :
    (firstCatOpt w = none ↔ w.HasNoCat) ∧
      ∀ k : Fin n, firstCatOpt w = some k →
        (∀ i : Fin n, i < k → (w.step i).IsReg) ∧ (w.step k).IsCat ∧ w.altitude k.succ = 0 := by
  induction w with
  | nil _ => simp [firstCatOpt]
  | cons st hst tail ih =>
    rcases ih with ⟨hnone, hsome⟩; rw [firstCatOpt]; split_ifs with hc
    · refine ⟨by simp [show ¬ st.IsReg by rwa [← CatStep.not_isCat_iff_isReg, not_not]],
          fun k hk ↦ ?_⟩
      obtain rfl : k = 0 := Option.some.inj hk.symm
      obtain rfl : st = .cat _ := eq_cat_of_isCat_nextAlt? hc hst
      obtain ⟨_, rfl⟩ := CatStep.nextAlt?_cat_eq_some_iff.mp hst
      exact ⟨fun i hi ↦ by simp at hi, CatStep.isCat_cat _, tail.altitude_zero⟩
    · have hreg : st.IsReg := (CatStep.not_isCat_iff_isReg st).mp hc
      refine ⟨by simp [hreg, hnone], fun k hk ↦ ?_⟩
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hk
      obtain ⟨hr_reg, hr_cat, hr_alt⟩ := hsome r hr
      exact ⟨Fin.cases (fun _ ↦ hreg) fun i hi ↦ hr_reg i (Fin.succ_lt_succ_iff.mp hi),
        hr_cat, hr_alt⟩

private def catEndFirstArchToFun {S : Finset ℤ} {n : ℕ}
    (x : { d : CatExcursion S (n + 1) // d.EndsWithCatOrNil }) :
    Σ k : Fin (n + 1), { q : CatExcursion S (k.1 + 1) // q.SingleCatAtEnd } ×
      { d' : CatExcursion S (n - k.1) // d'.EndsWithCatOrNil } :=
  let ⟨d, hd⟩ := x
  have hnot_none : firstCatOpt d ≠ none := fun hn ↦
    (CatStep.not_isCat_iff_isReg _).mpr
      (d.hasNoCat_iff.mp ((firstCatOpt_spec d).1.mp hn) (Fin.last n))
      ((CatMeander.endsWithCatOrNil_succ_iff d).mp hd)
  let k : Fin (n + 1) := (firstCatOpt d).get (Option.isSome_iff_ne_none.mpr hnot_none)
  have hk := (firstCatOpt_spec d).2 k (Option.some_get _).symm
  let q := d.takeAt k.succ hk.2.2
  have hq : q.SingleCatAtEnd := (CatMeander.singleCatAtEnd_succ_iff q).mpr
    ⟨fun i ↦ by
        rw [CatMeander.step_takeAt]
        exact hk.1 ⟨i.1, by have := i.2; have := k.2; omega⟩ i.2,
      by rw [CatMeander.step_takeAt]; exact hk.2.1⟩
  let d' := d.dropAtCast k.succ (Nat.succ_sub_succ_eq_sub n k.1) hk.2.2
  have hd' : d'.EndsWithCatOrNil := endsWithCatOrNil_of_last_step d' fun r hnk ↦ by
    rw [CatMeander.step_dropAtCast, show (⟨k.succ.1 + r, _⟩ : Fin (n + 1)) = Fin.last n from
      Fin.ext (by have := k.2; simp; omega)]
    exact (CatMeander.endsWithCatOrNil_succ_iff d).mp hd
  ⟨k, ⟨q, hq⟩, ⟨d', hd'⟩⟩

/-- First-catastrophe arch decomposition of a non-empty excursion ending with a catastrophe. -/
def catEndFirstArchEquiv (S : Finset ℤ) (n : ℕ) :
    { d : CatExcursion S (n + 1) // d.EndsWithCatOrNil } ≃
      Σ k : Fin (n + 1),
        { q : CatExcursion S (k.1 + 1) // q.SingleCatAtEnd } ×
          { d' : CatExcursion S (n - k.1) // d'.EndsWithCatOrNil } where
  toFun := catEndFirstArchToFun
  invFun := fun ⟨k, ⟨q, hq⟩, ⟨d', hd'⟩⟩ ↦
    ⟨CatMeander.appendCast (by have := k.2; omega) q d', by
      rw [CatMeander.endsWithCatOrNil_succ_iff, CatMeander.step_appendCast]
      split_ifs with hlt
      · have hkn : k.1 = n := by have := k.2; simp at hlt; omega
        rw [show (⟨(Fin.last n).1, hlt⟩ : Fin (k.1 + 1)) = Fin.last k.1 from
          Fin.ext (by simp [hkn])]
        exact ((CatMeander.singleCatAtEnd_succ_iff q).mp hq).2
      · have hpos : n - k.1 = (n - 1 - k.1) + 1 := by have := k.2; simp at hlt; omega
        have hlt' : n - 1 - k.1 < n - k.1 := by omega
        rw [show (⟨(Fin.last n).1 - (k.1 + 1), _⟩ : Fin (n - k.1)) = ⟨n - 1 - k.1, hlt'⟩ from
          Fin.ext (by simp; omega)]
        exact step_isCat_of_endsWithCatOrNil d' hd' hpos hlt'⟩
  left_inv := fun ⟨d, hd⟩ ↦ by
    dsimp only [catEndFirstArchToFun]
    have hnot_none : firstCatOpt d ≠ none := fun hn ↦
      (CatStep.not_isCat_iff_isReg _).mpr
        (d.hasNoCat_iff.mp ((firstCatOpt_spec d).1.mp hn) (Fin.last n))
        ((CatMeander.endsWithCatOrNil_succ_iff d).mp hd)
    let k : Fin (n + 1) := (firstCatOpt d).get (Option.isSome_iff_ne_none.mpr hnot_none)
    have hk := (firstCatOpt_spec d).2 k (Option.some_get _).symm
    exact Subtype.ext (appendCast_takeAt_dropAtCast d k.succ
      (Nat.succ_sub_succ_eq_sub n k.1) hk.2.2 (by have := k.2; simp; omega))
  right_inv := fun ⟨k, ⟨q, hq⟩, ⟨d', hd'⟩⟩ ↦ by
    set d : CatExcursion S (n + 1) := CatMeander.appendCast (by have := k.2; omega) q d'
    have hqs := (CatMeander.singleCatAtEnd_succ_iff q).mp hq
    have hk_eq : ∀ hsome, k = (firstCatOpt d).get hsome := fun hsome ↦ by
      set r := (firstCatOpt d).get hsome
      have hr := (firstCatOpt_spec d).2 r (Option.some_get hsome).symm
      refine (Fin.ext (le_antisymm ?_ ?_)).symm
      · by_contra hgt
        have hreg := hr.1 k (Fin.lt_def.mpr (by omega))
        rw [CatMeander.step_appendCast] at hreg; have hlt : k.1 < k.1 + 1 := Nat.lt_succ_self _
        simp only [hlt, ↓reduceDIte] at hreg
        exact (CatStep.not_isCat_iff_isReg _).mpr hreg hqs.2
      · by_contra hlt
        have hcat := hr.2.1; rw [CatMeander.step_appendCast] at hcat
        have hlt' : r.1 < k.1 + 1 := by omega
        simp only [hlt', ↓reduceDIte] at hcat
        exact (CatStep.not_isCat_iff_isReg _).mpr (hqs.1 ⟨r.1, by omega⟩)
          (by simpa [Fin.castSucc] using hcat)
    have hsplit : ∀ (r : Fin (n + 1)) (hr : k = r) (ha : d.altitude r.succ = 0)
        (hq' : (d.takeAt r.succ ha).SingleCatAtEnd)
        (hd'p : (d.dropAtCast r.succ (Nat.succ_sub_succ_eq_sub n r.1) ha).EndsWithCatOrNil),
        (⟨r, ⟨d.takeAt r.succ ha, hq'⟩,
          ⟨d.dropAtCast r.succ (Nat.succ_sub_succ_eq_sub n r.1) ha, hd'p⟩⟩ :
          Σ x : Fin (n + 1), { q : CatExcursion S (x.1 + 1) // q.SingleCatAtEnd } ×
            { d' : CatExcursion S (n - x.1) // d'.EndsWithCatOrNil }) =
        ⟨k, ⟨q, hq⟩, ⟨d', hd'⟩⟩ := by
      rintro _ rfl ha hq' hd'p
      refine Sigma.ext rfl (heq_of_eq (Prod.ext
        (Subtype.ext <| CatMeander.step_injective <| funext fun i ↦ by simp [d, i.2])
        (Subtype.ext <| CatMeander.step_injective <| funext fun i ↦ ?_)))
      rw [CatMeander.step_dropAtCast, CatMeander.step_appendCast]
      have hnot : ¬ k.succ.1 + i.1 < k.1 + 1 := by simp [Fin.val_succ]; omega
      simp only [hnot, ↓reduceDIte]; congr 1; exact Fin.ext (by simp)
    exact hsplit _ (hk_eq _) _ _ _

/-- Packaged single-catastrophe excursion arch of positive length `predLen + 1`. -/
@[ext]
structure SingleCatArch (S : Finset ℤ) : Type where
  /-- Number of regular steps preceding the terminal catastrophe. -/
  predLen : ℕ
  /-- Underlying excursion of length `predLen + 1`. -/
  path : CatExcursion S (predLen + 1)
  /-- Witness that the sole catastrophe occurs at the final step. -/
  single : path.SingleCatAtEnd

/-- Total step length `predLen + 1` of a single-catastrophe arch. -/
def SingleCatArch.length {S : Finset ℤ} (a : SingleCatArch S) : ℕ := a.predLen + 1
theorem SingleCatArch.length_def {S : Finset ℤ} (a : SingleCatArch S) :
    a.length = a.predLen + 1 := by rfl
@[simp] theorem SingleCatArch.length_mk {S : Finset ℤ} (n : ℕ) (p : CatExcursion S (n + 1))
    (hp : p.SingleCatAtEnd) : (SingleCatArch.mk n p hp).length = n + 1 := by rfl

/-- Unique decomposition of any catastrophe-ending (or empty) excursion of length `m` into a
list of single-catastrophe excursion arches of total length `m`. -/
def catEndArchListEquiv (S : Finset ℤ) : ∀ m : ℕ,
    { d : CatExcursion S m // d.EndsWithCatOrNil } ≃
      { L : List (SingleCatArch S) // (L.map SingleCatArch.length).sum = m }
  | 0 => ⟨fun _ ↦ ⟨[], rfl⟩, fun _ ↦ ⟨.nil 0, CatMeander.endsWithCatOrNil_nil 0⟩,
      fun ⟨d, _⟩ ↦ by cases d; rfl,
      fun ⟨L, hL⟩ ↦ by
        cases L with
        | nil => rfl
        | cons _ _ => simp [SingleCatArch.length_def] at hL⟩
  | n + 1 =>
    (catEndFirstArchEquiv S n).trans
      { toFun := fun ⟨k, ⟨q, hq⟩, d'⟩ ↦
          let tail := catEndArchListEquiv S (n - k.1) d'
          ⟨⟨k.1, q, hq⟩ :: tail.1, by
            rw [List.map_cons, List.sum_cons, SingleCatArch.length_mk, tail.2]
            have := k.2; omega⟩
        invFun := fun ⟨L, hL⟩ ↦
          match L, hL with
          | [], hL => by simp at hL
          | a :: tail, hL =>
            have hsum : a.predLen + 1 + (tail.map SingleCatArch.length).sum = n + 1 := by
              rwa [List.map_cons, List.sum_cons, SingleCatArch.length_def] at hL
            ⟨⟨a.predLen, by omega⟩, ⟨a.path, a.single⟩,
              (catEndArchListEquiv S (n - a.predLen)).symm ⟨tail, by omega⟩⟩
        left_inv := fun ⟨⟨k, hk⟩, ⟨q, hq⟩, d'⟩ ↦ by
          dsimp only; rw [Subtype.coe_eta, Equiv.symm_apply_apply]
        right_inv := fun ⟨L, hL⟩ ↦ by
          cases L with
          | nil => simp at hL
          | cons a tail => ext1; dsimp only; rw [Equiv.apply_symm_apply] }

/-! #### Generating polynomials and formal power series for catastrophe paths -/

/-- Final-altitude polynomial `∑_k c_{n,k} u^k` of length-`n` catastrophe meanders. -/
noncomputable def catMeanderPoly (R : Type*) [CommSemiring R] (S : Finset ℤ) (n : ℕ) :
    Polynomial R := ∑ k ∈ Finset.range (n * S.sup Int.toNat + 1),
      Polynomial.monomial k (Fintype.card (CatMeander S n 0 k) : R)
theorem catMeanderPoly_def (R : Type*) [CommSemiring R] (S : Finset ℤ) (n : ℕ) :
    catMeanderPoly R S n = ∑ k ∈ Finset.range (n * S.sup Int.toNat + 1),
      Polynomial.monomial k (Fintype.card (CatMeander S n 0 k) : R) := by rfl
@[simp] theorem coeff_catMeanderPoly (R : Type*) [CommSemiring R] (S : Finset ℤ) (n k : ℕ) :
    (catMeanderPoly R S n).coeff k = (Fintype.card (CatMeander S n 0 k) : R) := by
  rw [catMeanderPoly_def, coeff_finset_sum]
  by_cases hmem : k ∈ Finset.range (n * S.sup Int.toNat + 1)
  · rw [Finset.sum_eq_single k
      (fun x _ hxk ↦ by
        rw [Polynomial.coeff_monomial, Finsupp.single_apply]
        split_ifs with h
        · subst h; exact absurd rfl hxk
        · rfl)
      (fun hk ↦ absurd hmem hk)]
    rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun x hx ↦ by
      rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      split_ifs with h
      · subst h; exact absurd hx hmem
      · rfl]
    have h0 : Fintype.card (CatMeander S n 0 k) = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun w ↦ hmem (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (by simpa using w.altitude_last_le)))⟩
    simp [h0]

/-- Bivariate generating series `C(z, u) ∈ R[u]⟦z⟧` of meanders with catastrophes. -/
noncomputable def catMeanderBivarSeries (R : Type*) [CommSemiring R] (S : Finset ℤ) :
    PowerSeries (Polynomial R) := PowerSeries.mk (catMeanderPoly R S)
theorem catMeanderBivarSeries_def (R : Type*) [CommSemiring R] (S : Finset ℤ) :
    catMeanderBivarSeries R S = PowerSeries.mk (catMeanderPoly R S) := by rfl
@[simp] theorem coeff_catMeanderBivarSeries (R : Type*) [CommSemiring R] (S : Finset ℤ) (n : ℕ) :
    PowerSeries.coeff n (catMeanderBivarSeries R S) = catMeanderPoly R S n := by
  simp [catMeanderBivarSeries_def]

/-- Univariate generating series `E_cat(z) = C(z, 0) ∈ R⟦z⟧` of excursions with catastrophes. -/
noncomputable def catExcursionSeries (R : Type*) [CommSemiring R] (S : Finset ℤ) :
    PowerSeries R := PowerSeries.mk fun n ↦ (Fintype.card (CatExcursion S n) : R)
theorem catExcursionSeries_def (R : Type*) [CommSemiring R] (S : Finset ℤ) :
    catExcursionSeries R S = PowerSeries.mk fun n ↦ (Fintype.card (CatExcursion S n) : R) := by rfl
@[simp] theorem coeff_catExcursionSeries (R : Type*) [CommSemiring R] (S : Finset ℤ) (n : ℕ) :
    PowerSeries.coeff n (catExcursionSeries R S) = (Fintype.card (CatExcursion S n) : R) := by
  simp [catExcursionSeries_def]
theorem catExcursionSeries_eq_map_constantCoeff (R : Type*) [CommSemiring R] (S : Finset ℤ) :
    catExcursionSeries R S = (catMeanderBivarSeries R S).map Polynomial.constantCoeff := by
  ext n; simp [Polynomial.constantCoeff_apply]

/-- Generating series `D(z) ∈ R⟦z⟧` of empty or catastrophe-ending excursions. -/
noncomputable def catEndSeries (R : Type*) [CommSemiring R] (S : Finset ℤ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (Fintype.card { d : CatExcursion S n // d.EndsWithCatOrNil } : R)
theorem catEndSeries_def (R : Type*) [CommSemiring R] (S : Finset ℤ) : catEndSeries R S =
    PowerSeries.mk fun n ↦ (Fintype.card { d : CatExcursion S n // d.EndsWithCatOrNil } : R) := by
  rfl
@[simp] theorem coeff_catEndSeries (R : Type*) [CommSemiring R] (S : Finset ℤ) (n : ℕ) :
    PowerSeries.coeff n (catEndSeries R S) =
      (Fintype.card { d : CatExcursion S n // d.EndsWithCatOrNil } : R) := by
  simp [catEndSeries_def]

/-- Generating series `Q(z) ∈ R⟦z⟧` of excursions with a single catastrophe at the final step. -/
noncomputable def singleCatEndSeries (R : Type*) [CommSemiring R] (S : Finset ℤ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (Fintype.card { d : CatExcursion S n // d.SingleCatAtEnd } : R)
theorem singleCatEndSeries_def (R : Type*) [CommSemiring R] (S : Finset ℤ) :
    singleCatEndSeries R S =
      PowerSeries.mk fun n ↦ (Fintype.card { d : CatExcursion S n // d.SingleCatAtEnd } : R) := by
  rfl
@[simp] theorem coeff_singleCatEndSeries (R : Type*) [CommSemiring R] (S : Finset ℤ) (n : ℕ) :
    PowerSeries.coeff n (singleCatEndSeries R S) =
      (Fintype.card { d : CatExcursion S n // d.SingleCatAtEnd } : R) := by
  simp [singleCatEndSeries_def]

@[simp] theorem card_singleCatAtEnd_zero (S : Finset ℤ) :
    Fintype.card { d : CatExcursion S 0 // d.SingleCatAtEnd } = 0 :=
  Fintype.card_eq_zero_iff.mpr
    ⟨fun ⟨d, hd⟩ ↦ by cases d; exact CatMeander.singleCatAtEnd_nil 0 hd⟩

@[simp] theorem card_endsWithCatOrNil_zero (S : Finset ℤ) :
    Fintype.card { d : CatExcursion S 0 // d.EndsWithCatOrNil } = 1 :=
  Fintype.card_eq_one_iff.mpr
    ⟨⟨.nil 0, CatMeander.endsWithCatOrNil_nil 0⟩, fun ⟨d, _⟩ ↦ by cases d; rfl⟩

/-- Formal power series identity `Q(z) = z M(z, 1)`. -/
theorem singleCatEndSeries_eq (R : Type*) [CommSemiring R] (S : Finset ℤ) :
    singleCatEndSeries R S = PowerSeries.X * meanderTotalSeries R S := by
  ext n; cases n with
  | zero => simp
  | succ m =>
    rw [coeff_singleCatEndSeries, PowerSeries.coeff_succ_X_mul, coeff_meanderTotalSeries,
      Fintype.card_congr (singleCatAtEndEquivMeander S m)]

/-- Semiring arch identity `1 + Q(z) D(z) = D(z)`. -/
theorem one_add_singleCatEndSeries_mul_catEndSeries (R : Type*) [CommSemiring R] (S : Finset ℤ) :
    1 + singleCatEndSeries R S * catEndSeries R S = catEndSeries R S := by
  ext n; cases n with
  | zero => rw [map_add, PowerSeries.coeff_mul]; simp
  | succ m =>
    have h1 : PowerSeries.coeff (m + 1) (1 : PowerSeries R) = 0 := by simp [PowerSeries.coeff_one]
    rw [map_add, h1, zero_add, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
    simp only [coeff_singleCatEndSeries, card_singleCatAtEnd_zero, Nat.cast_zero, zero_mul,
      add_zero, coeff_catEndSeries]
    rw [Fintype.card_congr (catEndFirstArchEquiv S m), Fintype.card_sigma, Nat.cast_sum,
      Fin.sum_univ_eq_sum_range (fun i ↦ (Fintype.card ({ q : CatExcursion S (i + 1) //
        q.SingleCatAtEnd } × { d' : CatExcursion S (m - i) // d'.EndsWithCatOrNil }) : R))
        (m + 1)]
    exact Finset.sum_congr rfl fun x _ ↦ by
      simp only [Fintype.card_prod, Nat.cast_mul]
      congr 1
      exact congrArg (fun k ↦ (Fintype.card { d : CatExcursion S k // d.EndsWithCatOrNil } : R))
        (by omega)

/-- Ring arch identity `(1 - Q(z)) D(z) = 1`. -/
theorem one_sub_singleCatEndSeries_mul_catEndSeries (R : Type*) [CommRing R] (S : Finset ℤ) :
    (1 - singleCatEndSeries R S) * catEndSeries R S = 1 := by
  have h := one_add_singleCatEndSeries_mul_catEndSeries R S; linear_combination -h

/-- Bivariate generating series factorization `C(z, u) = D(z) M(z, u)`. -/
theorem catMeanderBivarSeries_eq (R : Type*) [CommSemiring R] (S : Finset ℤ) :
    catMeanderBivarSeries R S = (catEndSeries R S).map Polynomial.C * meanderBivarSeries R S := by
  ext n k
  rw [coeff_catMeanderBivarSeries, coeff_catMeanderPoly, PowerSeries.coeff_mul, coeff_finset_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fintype.card_congr (catMeanderDecompLastCat S n k), Fintype.card_sigma, Nat.cast_sum,
    Fin.sum_univ_eq_sum_range (fun i ↦ (Fintype.card ({ d : CatExcursion S i //
      d.EndsWithCatOrNil } × MeanderAt S (n - i) k) : R)) (n + 1)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Fintype.card_prod]

/-- Excursion generating series factorization `E_cat(z) = D(z) E(z)`. -/
theorem catExcursionSeries_eq (R : Type*) [CommSemiring R] (S : Finset ℤ) :
    catExcursionSeries R S = catEndSeries R S * excursionSeries R S := by
  rw [catExcursionSeries_eq_map_constantCoeff, catMeanderBivarSeries_eq, map_mul,
    ← excursionSeries_eq_map_constantCoeff]
  congr 1; ext n; simp

end Papers.arxiv_2406_16417
