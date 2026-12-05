module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein Behzadipour, Henk Koppelaar, Peyman
   Nasehpour, "Algebraic properties of Indigenous semirings", arXiv:2412.02118,
   https://arxiv.org/abs/2412.02118, DOI: https://doi.org/10.1142/S2811007225500051. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semimodule.Boolean
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Order.TypeTags
public import Papers.arxiv_2412_02118.IndigenousPresemirings

/-!
# Zero Adjunction and the Indigenous Semiring $S_k$

Formalization of the embedding of any commutative presemiring into a hemiring (and any unital
commutative presemiring into a semiring), together with the definition and basic arithmetic API
of the Indigenous semiring $S_k = I_k \cup \{0\}$ from Section 3 of Behzadipour, Koppelaar, and
Nasehpour, *Algebraic properties of Indigenous semirings* (`arXiv:2412.02118`).

## Main declarations

* `Papers.arxiv_2412_02118.AdjoinZero`: adjunction $E \cup \{0\}$ of an additive identity and
  multiplicatively absorbing element `0` to a presemiring $E$.
* `Papers.arxiv_2412_02118.AdjoinZero.instNonUnitalCommSemiring`,
  `Papers.arxiv_2412_02118.AdjoinZero.embed`, and
  `Papers.arxiv_2412_02118.AdjoinZero.embed_injective`: every commutative presemiring embeds
  into a hemiring.
* `Papers.arxiv_2412_02118.IndigenousSemiring`: the Indigenous semiring $S_k = I_k \cup \{0\}$.
* `Papers.arxiv_2412_02118.indigenousPresemiringEmbed` and
  `Papers.arxiv_2412_02118.indigenousPresemiringEmbed_injective`: canonical embedding
  $I_k \hookrightarrow S_k$.

## Source correspondence

* Section 3: `AdjoinZero`,
  `AdjoinZero.instNonUnitalCommSemiring`, `AdjoinZero.embed`, `AdjoinZero.embed_injective`.
* Section 3:
  `IndigenousSemiring`, `indigenousPresemiringEmbed`, `indigenousPresemiringEmbed_injective`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_02118

/-! ### Embedding a presemiring into a hemiring (and a unital presemiring into a semiring) -/

/-- Adjunction of an additive identity and multiplicatively absorbing element `0` to a
presemiring $E$, representing $E \cup \{0\}$. -/
inductive AdjoinZero (E : Type*) : Type _
  | zero : AdjoinZero E
  | of (a : E) : AdjoinZero E
  deriving DecidableEq, Repr

namespace AdjoinZero

variable {E : Type*}

/-- Zero element instance on `AdjoinZero E`. -/
instance instZero : Zero (AdjoinZero E) := ⟨.zero⟩

lemma zero_eq : (AdjoinZero.zero : AdjoinZero E) = 0 := (rfl)

@[simp]
lemma of_ne_zero (a : E) : (of a : AdjoinZero E) ≠ 0 := by
  intro h; cases h

@[simp]
lemma zero_ne_of (a : E) : (0 : AdjoinZero E) ≠ of a := by
  intro h; cases h

lemma of_injective : Function.Injective (of : E → AdjoinZero E) :=
  fun _ _ h ↦ by cases h; rfl

lemma of_inj {a b : E} : (of a : AdjoinZero E) = of b ↔ a = b :=
  of_injective.eq_iff

/-- Addition on $E \cup \{0\}$ extending addition on $E$ with neutral element `0`. -/
def add [Add E] : AdjoinZero E → AdjoinZero E → AdjoinZero E
  | .zero, y => y
  | x, .zero => x
  | .of a, .of b => .of (a + b)

/-- Multiplication on $E \cup \{0\}$ extending multiplication on $E$ with absorbing element `0`. -/
def mul [Mul E] : AdjoinZero E → AdjoinZero E → AdjoinZero E
  | .zero, _ => .zero
  | _, .zero => .zero
  | .of a, .of b => .of (a * b)

/-- Addition instance on `AdjoinZero E`. -/
instance instAdd [Add E] : Add (AdjoinZero E) := ⟨add⟩
/-- Multiplication instance on `AdjoinZero E`. -/
instance instMul [Mul E] : Mul (AdjoinZero E) := ⟨mul⟩
/-- Multiplicative identity instance on `AdjoinZero E`. -/
instance instOne [One E] : One (AdjoinZero E) := ⟨.of 1⟩

lemma zero_add' [Add E] (a : AdjoinZero E) : (0 : AdjoinZero E) + a = a := by
  cases a <;> rfl

lemma add_zero' [Add E] (a : AdjoinZero E) : a + (0 : AdjoinZero E) = a := by
  cases a <;> rfl

@[simp]
lemma of_add [Add E] (a b : E) : (of a : AdjoinZero E) + of b = of (a + b) := (rfl)

@[simp]
lemma zero_mul' [Mul E] (a : AdjoinZero E) : (0 : AdjoinZero E) * a = 0 := by
  cases a <;> rfl

@[simp]
lemma mul_zero' [Mul E] (a : AdjoinZero E) : a * (0 : AdjoinZero E) = 0 := by
  cases a <;> rfl

@[simp]
lemma of_mul [Mul E] (a b : E) : (of a : AdjoinZero E) * of b = of (a * b) := (rfl)

@[simp]
lemma of_one [One E] : (of (1 : E) : AdjoinZero E) = 1 := (rfl)

/-- Any commutative presemiring $E$ embeds into the commutative hemiring `AdjoinZero E`
(`NonUnitalCommSemiring`). -/
instance instNonUnitalCommSemiring [CommPresemiring E] :
    NonUnitalCommSemiring (AdjoinZero E) where
  add_assoc a b c := by
    cases a <;> cases b <;> cases c <;> simp [zero_eq, zero_add', add_zero', add_assoc]
  zero_add := zero_add'
  add_zero := add_zero'
  nsmul := nsmulRec
  add_comm a b := by
    cases a <;> cases b <;> simp [zero_eq, zero_add', add_zero', add_comm]
  mul_assoc a b c := by
    cases a <;> cases b <;> cases c <;> simp [zero_eq, zero_mul', mul_zero', mul_assoc]
  zero_mul := zero_mul'
  mul_zero := mul_zero'
  mul_comm a b := by
    cases a <;> cases b <;> simp [zero_eq, zero_mul', mul_zero', mul_comm]
  left_distrib a b c := by
    cases a <;> cases b <;> cases c <;>
      simp [zero_eq, zero_add', add_zero', zero_mul', mul_zero', left_distrib]
  right_distrib a b c := by
    cases a <;> cases b <;> cases c <;>
      simp [zero_eq, zero_add', add_zero', zero_mul', mul_zero', right_distrib]

/-- For a unital commutative presemiring $E$, `AdjoinZero E` is a commutative semiring. -/
instance instCommSemiring [UnitalCommPresemiring E] : CommSemiring (AdjoinZero E) where
  one_mul a := by cases a <;> simp [zero_eq, ← of_one]
  mul_one a := by cases a <;> simp [zero_eq, ← of_one]

/-- When `E` has a `1`, `AdjoinZero E` is nontrivial because `0 ≠ of 1`. -/
instance instNontrivial [One E] : Nontrivial (AdjoinZero E) where
  exists_pair_ne := ⟨0, 1, zero_ne_of 1⟩

/-- Adjoining an absorbing zero to any magma produces a zero-divisor-free structure. -/
instance instNoZeroDivisors [Mul E] : NoZeroDivisors (AdjoinZero E) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    cases a with
    | zero => exact Or.inl rfl
    | of x =>
      cases b with
      | zero => exact Or.inr rfl
      | of y => exact (of_ne_zero (x * y) h).elim

/-- Additive zero-class instance on `AdjoinZero E`. -/
instance instAddZeroClass [Add E] : AddZeroClass (AdjoinZero E) where
  zero_add := zero_add'
  add_zero := add_zero'

/-- Adjoining a neutral zero to any additive magma produces a zero-sum-free structure. -/
instance instIsZeroSumFree [Add E] : IsZeroSumFree (AdjoinZero E) where
  eq_zero_of_add_eq_zero_left {a b} h := by
    cases a with
    | zero => rfl
    | of x =>
      cases b with
      | zero => exact (of_ne_zero x h).elim
      | of y => exact (of_ne_zero (x + y) h).elim
  eq_zero_of_add_eq_zero_right {a b} h := by
    cases b with
    | zero => rfl
    | of y =>
      cases a with
      | zero => exact (of_ne_zero y h).elim
      | of x => exact (of_ne_zero (x + y) h).elim

/-- The canonical presemiring embedding $E \hookrightarrow E \cup \{0\}$. -/
def embed (E : Type*) [CommPresemiring E] : PresemiringHom E (AdjoinZero E) where
  toFun := of
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp]
lemma embed_apply [CommPresemiring E] (a : E) : embed E a = of a := (rfl)

/-- The canonical embedding of a presemiring into its zero-adjoined hemiring is injective. -/
theorem embed_injective (E : Type*) [CommPresemiring E] : Function.Injective (embed E) :=
  of_injective

/-- Equivalence between `AdjoinZero E` and `Option E`. -/
def equivOption (E : Type*) : AdjoinZero E ≃ Option E where
  toFun
    | .zero => none
    | .of a => some a
  invFun
    | none => .zero
    | some a => .of a
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Fintype instance on `AdjoinZero E` transferred from `Option E`. -/
instance instFintype [Fintype E] : Fintype (AdjoinZero E) :=
  Fintype.ofEquiv (Option E) (equivOption E).symm

/-- Canonical identification of `AdjoinZero E` with `WithBot E` (sending `0` to `⊥`). -/
def toWithBot : AdjoinZero E → WithBot E
  | .zero => ⊥
  | .of a => ↑a

@[simp]
lemma toWithBot_zero : toWithBot (0 : AdjoinZero E) = ⊥ := (rfl)

@[simp]
lemma toWithBot_of (a : E) : toWithBot (of a) = (a : WithBot E) := (rfl)

lemma toWithBot_injective : Function.Injective (toWithBot (E := E)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [toWithBot]

/-- Linear order on `AdjoinZero E` placing `0` strictly below all elements of `E`. -/
instance instLinearOrder [LinearOrder E] : LinearOrder (AdjoinZero E) :=
  LinearOrder.lift' toWithBot toWithBot_injective

lemma le_iff_toWithBot_le [LinearOrder E] {a b : AdjoinZero E} :
    a ≤ b ↔ toWithBot a ≤ toWithBot b :=
  Iff.rfl

lemma lt_iff_toWithBot_lt [LinearOrder E] {a b : AdjoinZero E} :
    a < b ↔ toWithBot a < toWithBot b :=
  Iff.rfl

/-- Bottom element instance on `AdjoinZero E`, given by `0`. -/
instance instOrderBot [LinearOrder E] : OrderBot (AdjoinZero E) where
  bot := 0
  bot_le a := by
    rw [le_iff_toWithBot_le, toWithBot_zero]
    exact bot_le

/-- Top element instance on `AdjoinZero E`, inherited from `OrderTop E`. -/
instance instOrderTop [LinearOrder E] [OrderTop E] : OrderTop (AdjoinZero E) where
  top := .of ⊤
  le_top a := by
    rw [le_iff_toWithBot_le, toWithBot_of]
    cases a with
    | zero => exact bot_le
    | of x => exact WithBot.coe_le_coe.mpr le_top

@[simp]
lemma zero_le [LinearOrder E] (a : AdjoinZero E) : (0 : AdjoinZero E) ≤ a :=
  bot_le

@[simp]
lemma of_le_of [LinearOrder E] {a b : E} : (of a : AdjoinZero E) ≤ of b ↔ a ≤ b := by
  rw [le_iff_toWithBot_le, toWithBot_of, toWithBot_of, WithBot.coe_le_coe]

@[simp]
lemma of_lt_of [LinearOrder E] {a b : E} : (of a : AdjoinZero E) < of b ↔ a < b := by
  rw [lt_iff_toWithBot_lt, toWithBot_of, toWithBot_of, WithBot.coe_lt_coe]

@[simp]
lemma zero_lt_of [LinearOrder E] (a : E) : (0 : AdjoinZero E) < of a := by
  rw [lt_iff_toWithBot_lt, toWithBot_zero, toWithBot_of]
  exact WithBot.bot_lt_coe a

lemma of_pow [UnitalCommPresemiring E] (a : E) :
    ∀ {n : ℕ}, 0 < n → (of a : AdjoinZero E) ^ n = of (a ^ n)
  | 0, h => (Nat.lt_irrefl 0 h).elim
  | 1, _ => by simp
  | n + 2, _ => by
    rw [pow_succ (of a) (n + 1), pow_succ a (n + 1), of_pow a (Nat.succ_pos n), of_mul]

end AdjoinZero

/-! ### The Indigenous semiring $S_k = I_k \cup \{0\}$ -/

/-- The Indigenous semiring $S_k = I_k \cup \{0\}$ obtained by adjoining an absorbing zero to the
Indigenous presemiring $I_k$. -/
abbrev IndigenousSemiring (k : ℕ+) : Type :=
  AdjoinZero (IndigenousPresemiring k)

/-- The Indigenous presemiring $I_k$ embeds into the Indigenous semiring $S_k = I_k \cup \{0\}$. -/
def indigenousPresemiringEmbed (k : ℕ+) :
    PresemiringHom (IndigenousPresemiring k) (IndigenousSemiring k) :=
  AdjoinZero.embed (IndigenousPresemiring k)

/-- The canonical embedding $I_k \hookrightarrow S_k$ is injective. -/
theorem indigenousPresemiringEmbed_injective (k : ℕ+) :
    Function.Injective (indigenousPresemiringEmbed k) :=
  AdjoinZero.embed_injective (IndigenousPresemiring k)

namespace IndigenousSemiring

variable {k : ℕ+}

/-- The absorbing symbol $m \in S_k$. -/
def many : IndigenousSemiring k :=
  AdjoinZero.of IndigenousPresemiring.many

/-- Embedding of a finite element `i : Fin k` (representing $i + 1 \in \{1, \dots, k\}$) into
$S_k$. -/
def ofFin (i : Fin (k : ℕ)) : IndigenousSemiring k :=
  AdjoinZero.of (IndigenousPresemiring.nat i)

lemma many_def : (many : IndigenousSemiring k) = AdjoinZero.of IndigenousPresemiring.many := (rfl)
lemma ofFin_def (i : Fin (k : ℕ)) : ofFin (k := k) i = AdjoinZero.of (.nat i) := (rfl)

@[simp] lemma many_ne_zero : (many : IndigenousSemiring k) ≠ 0 := AdjoinZero.of_ne_zero _
@[simp] lemma zero_ne_many : (0 : IndigenousSemiring k) ≠ many := AdjoinZero.zero_ne_of _
@[simp] lemma many_ne_one : (many : IndigenousSemiring k) ≠ 1 := by
  intro h
  exact IndigenousPresemiring.many_ne_one (AdjoinZero.of_injective h)
@[simp] lemma one_ne_many : (1 : IndigenousSemiring k) ≠ many := many_ne_one.symm
@[simp] lemma ofFin_ne_zero (i : Fin (k : ℕ)) : (ofFin i : IndigenousSemiring k) ≠ 0 :=
  AdjoinZero.of_ne_zero _
@[simp] lemma ofFin_ne_many (i : Fin (k : ℕ)) : (ofFin i : IndigenousSemiring k) ≠ many := by
  intro h
  have := AdjoinZero.of_injective h
  cases this
@[simp] lemma many_ne_ofFin (i : Fin (k : ℕ)) : (many : IndigenousSemiring k) ≠ ofFin i :=
  (ofFin_ne_many i).symm
@[simp] lemma ofFin_inj {i j : Fin (k : ℕ)} :
    (ofFin i : IndigenousSemiring k) = ofFin j ↔ i = j := by
  constructor
  · intro h
    have := AdjoinZero.of_injective h
    cases this
    rfl
  · rintro rfl; rfl

lemma one_eq_ofFin : (1 : IndigenousSemiring k) = ofFin ⟨0, k.pos⟩ := (rfl)
@[simp] lemma bot_eq_zero : (⊥ : IndigenousSemiring k) = 0 := (rfl)
@[simp] lemma top_eq_many : (⊤ : IndigenousSemiring k) = many := (rfl)

@[simp]
lemma many_add (x : IndigenousSemiring k) : many + x = many := by
  cases x with
  | zero => exact add_zero many
  | of a =>
    change AdjoinZero.of (IndigenousPresemiring.many + a) = many
    simp [many_def]

@[simp]
lemma add_many (x : IndigenousSemiring k) : x + many = many := by
  rw [add_comm, many_add]

lemma many_mul_of_ne_zero {x : IndigenousSemiring k} (hx : x ≠ 0) : many * x = many := by
  cases x with
  | zero => exact (hx rfl).elim
  | of a =>
    change AdjoinZero.of (IndigenousPresemiring.many * a) = many
    simp [many_def]

lemma mul_many_of_ne_zero {x : IndigenousSemiring k} (hx : x ≠ 0) : x * many = many := by
  rw [mul_comm, many_mul_of_ne_zero hx]

@[simp]
lemma many_mul_many : (many : IndigenousSemiring k) * many = many :=
  many_mul_of_ne_zero many_ne_zero

lemma ofFin_add_ofFin (i j : Fin (k : ℕ)) :
    (ofFin i : IndigenousSemiring k) + ofFin j =
      if h : (i.val + 1) + (j.val + 1) ≤ (k : ℕ) then
        ofFin ⟨(i.val + 1) + (j.val + 1) - 1, by omega⟩
      else
        many := by
  change AdjoinZero.of (IndigenousPresemiring.nat i + IndigenousPresemiring.nat j) = _
  rw [IndigenousPresemiring.nat_add_nat]
  split_ifs <;> rfl

lemma ofFin_mul_ofFin (i j : Fin (k : ℕ)) :
    (ofFin i : IndigenousSemiring k) * ofFin j =
      if h : (i.val + 1) * (j.val + 1) ≤ (k : ℕ) then
        ofFin ⟨(i.val + 1) * (j.val + 1) - 1, by
          have hpos : 0 < (i.val + 1) * (j.val + 1) :=
            Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          omega⟩
      else
        many := by
  change AdjoinZero.of (IndigenousPresemiring.nat i * IndigenousPresemiring.nat j) = _
  rw [IndigenousPresemiring.nat_mul_nat]
  split_ifs <;> rfl

/-- Exhaustive case split on elements of $S_k = \{0\} \cup \mathbb{N}_k \cup \{m\}$. -/
lemma eq_zero_or_ofFin_or_many (x : IndigenousSemiring k) :
    x = 0 ∨ (∃ i : Fin (k : ℕ), x = ofFin i) ∨ x = many := by
  cases x with
  | zero => exact Or.inl rfl
  | of a =>
    cases a with
    | nat i => exact Or.inr (Or.inl ⟨i, rfl⟩)
    | many => exact Or.inr (Or.inr rfl)

lemma mul_eq_one_iff {a b : IndigenousSemiring k} : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  cases a with
  | zero =>
    simp only [AdjoinZero.zero_eq, zero_mul, zero_ne_one, false_and]
  | of x =>
    cases b with
    | zero =>
      simp only [AdjoinZero.zero_eq, mul_zero, zero_ne_one, and_false]
    | of y =>
      simp only [← AdjoinZero.of_one, AdjoinZero.of_mul, AdjoinZero.of_inj]
      exact IndigenousPresemiring.mul_eq_one_iff

lemma add_eq_one_iff {a b : IndigenousSemiring k} :
    a + b = 1 ↔ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
  cases a with
  | zero =>
    simp only [AdjoinZero.zero_eq, zero_add, zero_ne_one, false_and, true_and, false_or]
  | of x =>
    cases b with
    | zero =>
      simp only [AdjoinZero.zero_eq, add_zero, and_true, AdjoinZero.of_ne_zero, false_and, or_false]
    | of y =>
      simp only [AdjoinZero.of_ne_zero, and_false, false_and, or_self, iff_false]
      intro h
      have hxy : x + y = 1 := AdjoinZero.of_injective h
      cases x with
      | many => simp at hxy
      | nat i =>
        cases y with
        | many => simp at hxy
        | nat j =>
          rw [IndigenousPresemiring.nat_add_nat] at hxy
          split_ifs at hxy with hle
          have hrank := congrArg IndigenousPresemiring.rank hxy
          simp only [IndigenousPresemiring.rank_nat, IndigenousPresemiring.rank_one] at hrank
          omega

lemma pow_eq_many_of_ne_zero_ne_one {a : IndigenousSemiring k} (h0 : a ≠ 0) (h1 : a ≠ 1) :
    ∃ n : ℕ, 0 < n ∧ a ^ n = many := by
  cases a with
  | zero => exact (h0 rfl).elim
  | of x =>
    have hx : x ≠ 1 := fun h ↦ h1 (congrArg AdjoinZero.of h)
    obtain ⟨n, hn, hpow⟩ := IndigenousPresemiring.pow_eq_many_of_ne_one hx
    exact ⟨n, hn, by rw [AdjoinZero.of_pow x hn, hpow]; rfl⟩

/-- The Indigenous semiring $S_k$ is a totally ordered commutative semiring (`IsOrderedRing`). -/
instance instIsOrderedRing : IsOrderedRing (IndigenousSemiring k) where
  add_le_add_left a b hab c := by
    cases c with
    | zero => simpa [AdjoinZero.zero_eq] using hab
    | of z =>
      cases a with
      | zero =>
        cases b with
        | zero => exact le_rfl
        | of y =>
          rw [AdjoinZero.zero_eq, zero_add, AdjoinZero.of_add, AdjoinZero.of_le_of]
          obtain ⟨u, rfl⟩ := IndigenousPresemiring.epimorphismFromPNat_surjective k z
          obtain ⟨v, rfl⟩ := IndigenousPresemiring.epimorphismFromPNat_surjective k y
          rw [← PresemiringHom.map_add, IndigenousPresemiring.epimorphismFromPNat_apply,
            IndigenousPresemiring.epimorphismFromPNat_apply]
          exact IndigenousPresemiring.ofPNat_monotone k (le_of_lt (PNat.lt_add_left u v))
      | of x =>
        cases b with
        | zero =>
          exfalso
          have hlt : (0 : IndigenousSemiring k) < AdjoinZero.of x := AdjoinZero.zero_lt_of x
          exact not_lt_of_ge hab hlt
        | of y =>
          rw [AdjoinZero.of_add, AdjoinZero.of_add, AdjoinZero.of_le_of, add_comm x z, add_comm y z]
          exact IndigenousPresemiring.add_le_add_left_mono (AdjoinZero.of_le_of.mp hab) z
  zero_le_one := AdjoinZero.zero_le 1
  mul_le_mul_of_nonneg_left c _ a b hab := by
    cases c with
    | zero => simp [AdjoinZero.zero_eq]
    | of z =>
      cases a with
      | zero => simp [AdjoinZero.zero_eq]
      | of x =>
        cases b with
        | zero =>
          exfalso
          have hlt : (0 : IndigenousSemiring k) < AdjoinZero.of x := AdjoinZero.zero_lt_of x
          exact not_lt_of_ge hab hlt
        | of y =>
          rw [AdjoinZero.of_mul, AdjoinZero.of_mul, AdjoinZero.of_le_of]
          exact IndigenousPresemiring.mul_le_mul_left_mono (AdjoinZero.of_le_of.mp hab) z
  mul_le_mul_of_nonneg_right c _ a b hab := by
    rw [mul_comm a c, mul_comm b c]
    cases c with
    | zero => simp [AdjoinZero.zero_eq]
    | of z =>
      cases a with
      | zero => simp [AdjoinZero.zero_eq]
      | of x =>
        cases b with
        | zero =>
          exfalso
          have hlt : (0 : IndigenousSemiring k) < AdjoinZero.of x := AdjoinZero.zero_lt_of x
          exact not_lt_of_ge hab hlt
        | of y =>
          rw [AdjoinZero.of_mul, AdjoinZero.of_mul, AdjoinZero.of_le_of]
          exact IndigenousPresemiring.mul_le_mul_left_mono (AdjoinZero.of_le_of.mp hab) z

end IndigenousSemiring

end Papers.arxiv_2412_02118
