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

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.PNat.Basic

/-!
# Presemirings and Indigenous Presemirings $I_k$

Formalization of commutative presemirings, the positive-integer presemiring $(\mathbb{N}_+, +,
\cdot)$, and the Indigenous presemiring $I_k = \mathbb{N}_k \cup \{m\}$ from Section 2 of
Behzadipour, Koppelaar, and Nasehpour, *Algebraic properties of Indigenous semirings*
(`arXiv:2412.02118`).

## Main declarations

* `Papers.arxiv_2412_02118.CommPresemiring` and
  `Papers.arxiv_2412_02118.UnitalCommPresemiring`: commutative and unital commutative
  presemirings.
* `Papers.arxiv_2412_02118.PresemiringHom`: homomorphisms preserving addition and
  multiplication.
* `Papers.arxiv_2412_02118.instUnitalCommPresemiringPNat`: $(\mathbb{N}_+, +, \cdot)$ is a
  unital commutative presemiring.
* `Papers.arxiv_2412_02118.IndigenousPresemiring`: the Indigenous presemiring
  $I_k = \mathbb{N}_k \cup \{m\}$ of order $k \in \mathbb{N}_+$.
* `Papers.arxiv_2412_02118.IndigenousPresemiring.epimorphismFromPNat` and
  `Papers.arxiv_2412_02118.IndigenousPresemiring.epimorphismFromPNat_surjective`: $I_k$ is a
  unital commutative presemiring and an epimorphic image of $(\mathbb{N}_+, +, \cdot)$.

## Source correspondence

* Section 2 (Definition of presemiring): `CommPresemiring`, `UnitalCommPresemiring`,
  `PresemiringHom`.
* Section 2 (Example $(\mathbb{N}, +, \cdot)$): `instUnitalCommPresemiringPNat`.
* Section 2: `IndigenousPresemiring`.
* Section 2: `IndigenousPresemiring.instUnitalCommPresemiring`,
  `IndigenousPresemiring.epimorphismFromPNat`,
  `IndigenousPresemiring.epimorphismFromPNat_surjective`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_02118

/-! ### Commutative presemirings and homomorphisms -/

/-- A *commutative presemiring* is a bimagma $(R, +, \cdot)$ in which $(R, +)$ and $(R, \cdot)$
are commutative semigroups and multiplication distributes over addition from both sides. -/
class CommPresemiring (R : Type*) extends AddCommSemigroup R, CommSemigroup R, Distrib R

/-- A *unital commutative presemiring* is a commutative presemiring with a multiplicative
identity `1`. -/
class UnitalCommPresemiring (R : Type*) extends AddCommSemigroup R, CommMonoid R, Distrib R

/-- Every unital commutative presemiring is in particular a commutative presemiring. -/
instance UnitalCommPresemiring.toCommPresemiring {R : Type*} [UnitalCommPresemiring R] :
    CommPresemiring R where

/-- A homomorphism of presemirings preserves both addition and multiplication. -/
structure PresemiringHom (R S : Type*) [Add R] [Mul R] [Add S] [Mul S] where
  /-- The underlying function. -/
  toFun : R → S
  /-- Preservation of addition. -/
  map_add' : ∀ a b : R, toFun (a + b) = toFun a + toFun b
  /-- Preservation of multiplication. -/
  map_mul' : ∀ a b : R, toFun (a * b) = toFun a * toFun b

/-- Function-like coercion for presemiring homomorphisms. -/
instance PresemiringHom.instFunLike {R S : Type*} [Add R] [Mul R] [Add S] [Mul S] :
    FunLike (PresemiringHom R S) R S where
  coe := PresemiringHom.toFun
  coe_injective f g h := by
    cases f; cases g; congr

@[ext]
lemma PresemiringHom.ext {R S : Type*} [Add R] [Mul R] [Add S] [Mul S]
    {f g : PresemiringHom R S} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
lemma PresemiringHom.map_add {R S : Type*} [Add R] [Mul R] [Add S] [Mul S]
    (f : PresemiringHom R S) (a b : R) : f (a + b) = f a + f b :=
  f.map_add' a b

@[simp]
lemma PresemiringHom.map_mul {R S : Type*} [Add R] [Mul R] [Add S] [Mul S]
    (f : PresemiringHom R S) (a b : R) : f (a * b) = f a * f b :=
  f.map_mul' a b

/-- The positive integers $(\mathbb{N}_+, +, \cdot)$ form a unital commutative presemiring. -/
instance instUnitalCommPresemiringPNat : UnitalCommPresemiring ℕ+ where
  add_assoc a b c := by apply PNat.eq; simp [PNat.add_coe, Nat.add_assoc]
  add_comm a b := by apply PNat.eq; simp [PNat.add_coe, Nat.add_comm]
  left_distrib a b c := by apply PNat.eq; simp [PNat.add_coe, PNat.mul_coe, Nat.mul_add]
  right_distrib a b c := by apply PNat.eq; simp [PNat.add_coe, PNat.mul_coe, Nat.add_mul]

/-! ### The Indigenous presemiring $I_k = \mathbb{N}_k \cup \{m\}$ -/

/-- The Indigenous presemiring $I_k = \mathbb{N}_k \cup \{m\}$ of order $k \in \mathbb{N}_+$,
where `.nat i` represents the positive integer $i + 1 \in \{1, \dots, k\}$ and `.many`
represents the absorbing symbol $m$. -/
inductive IndigenousPresemiring (k : ℕ+) : Type
  | nat (i : Fin (k : ℕ)) : IndigenousPresemiring k
  | many : IndigenousPresemiring k
  deriving DecidableEq, Repr

namespace IndigenousPresemiring

variable {k : ℕ+}

/-- Underlying natural number of a finite element of $I_k$ (sending `.nat i` to $i + 1$ and
`.many` to $k + 1$). -/
def rank (x : IndigenousPresemiring k) : ℕ :=
  match x with
  | .nat i => i.val + 1
  | .many => (k : ℕ) + 1

lemma rank_def (x : IndigenousPresemiring k) :
    x.rank = match x with | .nat i => i.val + 1 | .many => (k : ℕ) + 1 :=
  (rfl)

@[simp]
lemma rank_nat (i : Fin (k : ℕ)) : (nat i : IndigenousPresemiring k).rank = i.val + 1 :=
  (rfl)

@[simp]
lemma rank_many : (many : IndigenousPresemiring k).rank = (k : ℕ) + 1 :=
  (rfl)

lemma rank_injective : Function.Injective (rank (k := k)) := by
  intro a b hab
  cases a with
  | nat i =>
    cases b with
    | nat j =>
      have : i.val = j.val := by simpa using hab
      exact congrArg nat (Fin.ext this)
    | many =>
      simp only [rank_nat, rank_many] at hab
      omega
  | many =>
    cases b with
    | nat j =>
      simp only [rank_nat, rank_many] at hab
      omega
    | many => rfl

lemma rank_pos (x : IndigenousPresemiring k) : 0 < x.rank := by
  cases x with
  | nat i => simp
  | many => simp

lemma rank_le (x : IndigenousPresemiring k) : x.rank ≤ (k : ℕ) + 1 := by
  cases x with
  | nat i =>
    rw [rank_nat]
    exact Nat.succ_le_succ (Nat.le_of_lt i.isLt)
  | many => exact le_rfl

/-- Map a positive integer $n \in \mathbb{N}_+$ into $I_k$: returns $n$ if $n \le k$, and $m$
otherwise. -/
def ofPNat (k : ℕ+) (n : ℕ+) : IndigenousPresemiring k :=
  if h : (n : ℕ) ≤ (k : ℕ) then
    .nat ⟨(n : ℕ) - 1, by have := n.pos; omega⟩
  else
    .many

lemma ofPNat_def (k : ℕ+) (n : ℕ+) :
    ofPNat k n =
      if h : (n : ℕ) ≤ (k : ℕ) then
        .nat ⟨(n : ℕ) - 1, by have := n.pos; omega⟩
      else
        .many :=
  (rfl)

@[simp]
lemma ofPNat_of_le {n : ℕ+} (h : (n : ℕ) ≤ (k : ℕ)) :
    ofPNat k n = .nat ⟨(n : ℕ) - 1, by have := n.pos; omega⟩ := by
  rw [ofPNat_def]
  simp only [h, ↓reduceDIte]

@[simp]
lemma ofPNat_of_gt {n : ℕ+} (h : (k : ℕ) < (n : ℕ)) :
    ofPNat k n = .many := by
  rw [ofPNat_def]
  have hnot : ¬ ((n : ℕ) ≤ (k : ℕ)) := not_le_of_gt h
  simp only [hnot, ↓reduceDIte]

/-- Canonical lift of a natural number $n$ with $1 \le n \le k$ into $I_k$. -/
def ofNatBound (n : ℕ) (h1 : 1 ≤ n) (hk : n ≤ (k : ℕ)) : IndigenousPresemiring k :=
  .nat ⟨n - 1, by omega⟩

@[simp]
lemma rank_ofNatBound (n : ℕ) (h1 : 1 ≤ n) (hk : n ≤ (k : ℕ)) :
    (ofNatBound (k := k) n h1 hk).rank = n := by
  simp [ofNatBound]; omega

/-- Equivalence between `IndigenousPresemiring k` and `Option (Fin k)`. -/
def equivOptionFin (k : ℕ+) : IndigenousPresemiring k ≃ Option (Fin (k : ℕ)) where
  toFun
    | .nat i => some i
    | .many => none
  invFun
    | some i => .nat i
    | none => .many
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Fintype instance on $I_k$ transferred from `Option (Fin k)`. -/
instance instFintype (k : ℕ+) : Fintype (IndigenousPresemiring k) :=
  Fintype.ofEquiv (Option (Fin (k : ℕ))) (equivOptionFin k).symm

/-- The Indigenous presemiring $I_k = \mathbb{N}_k \cup \{m\}$ has cardinality $k + 1$. -/
theorem card_eq (k : ℕ+) : Fintype.card (IndigenousPresemiring k) = (k : ℕ) + 1 := by
  rw [Fintype.card_congr (equivOptionFin k), Fintype.card_option, Fintype.card_fin]

/-- Indigenous addition on $I_k$. -/
def add (a b : IndigenousPresemiring k) : IndigenousPresemiring k :=
  match a, b with
  | .nat i, .nat j =>
    if h : (i.val + 1) + (j.val + 1) ≤ (k : ℕ) then
      .nat ⟨(i.val + 1) + (j.val + 1) - 1, by omega⟩
    else
      .many
  | _, _ => .many

/-- Indigenous multiplication on $I_k$. -/
def mul (a b : IndigenousPresemiring k) : IndigenousPresemiring k :=
  match a, b with
  | .nat i, .nat j =>
    if h : (i.val + 1) * (j.val + 1) ≤ (k : ℕ) then
      .nat ⟨(i.val + 1) * (j.val + 1) - 1, by
        have hpos : 0 < (i.val + 1) * (j.val + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        omega⟩
    else
      .many
  | _, _ => .many

/-- Addition instance on $I_k$. -/
instance instAdd : Add (IndigenousPresemiring k) := ⟨add⟩
/-- Multiplication instance on $I_k$. -/
instance instMul : Mul (IndigenousPresemiring k) := ⟨mul⟩
/-- Multiplicative identity $1 \in I_k$. -/
instance instOne : One (IndigenousPresemiring k) := ⟨.nat ⟨0, k.pos⟩⟩

lemma one_eq : (1 : IndigenousPresemiring k) = .nat ⟨0, k.pos⟩ := (rfl)

@[simp]
lemma rank_one : (1 : IndigenousPresemiring k).rank = 1 := (rfl)

@[simp]
lemma many_ne_one : (many : IndigenousPresemiring k) ≠ 1 := by
  intro h; cases h

@[simp]
lemma one_ne_many : (1 : IndigenousPresemiring k) ≠ many :=
  many_ne_one.symm

@[simp]
lemma many_add (x : IndigenousPresemiring k) : many + x = many := by
  cases x <;> rfl

@[simp]
lemma add_many (x : IndigenousPresemiring k) : x + many = many := by
  cases x <;> rfl

@[simp]
lemma many_mul (x : IndigenousPresemiring k) : many * x = many := by
  cases x <;> rfl

@[simp]
lemma mul_many (x : IndigenousPresemiring k) : x * many = many := by
  cases x <;> rfl

lemma nat_add_nat (i j : Fin (k : ℕ)) :
    (nat i : IndigenousPresemiring k) + nat j =
      if h : (i.val + 1) + (j.val + 1) ≤ (k : ℕ) then
        .nat ⟨(i.val + 1) + (j.val + 1) - 1, by omega⟩
      else
        .many :=
  (rfl)

lemma nat_mul_nat (i j : Fin (k : ℕ)) :
    (nat i : IndigenousPresemiring k) * nat j =
      if h : (i.val + 1) * (j.val + 1) ≤ (k : ℕ) then
        .nat ⟨(i.val + 1) * (j.val + 1) - 1, by
          have hpos : 0 < (i.val + 1) * (j.val + 1) :=
            Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          omega⟩
      else
        .many :=
  (rfl)

@[simp]
lemma ofPNat_one (k : ℕ+) : ofPNat k 1 = 1 := by
  have hk : ((1 : ℕ+) : ℕ) ≤ (k : ℕ) := k.pos
  rw [ofPNat_of_le hk, one_eq]
  rfl

lemma ofPNat_add (k : ℕ+) (a b : ℕ+) :
    ofPNat k (a + b) = ofPNat k a + ofPNat k b := by
  have ha := a.pos
  have hb := b.pos
  by_cases hab : (a : ℕ) + (b : ℕ) ≤ (k : ℕ)
  · have hak : (a : ℕ) ≤ (k : ℕ) := by omega
    have hbk : (b : ℕ) ≤ (k : ℕ) := by omega
    have hsum : ((a + b : ℕ+) : ℕ) ≤ (k : ℕ) := by simpa [PNat.add_coe] using hab
    rw [ofPNat_of_le hsum, ofPNat_of_le hak, ofPNat_of_le hbk, nat_add_nat]
    have hcond : ((a : ℕ) - 1 + 1) + ((b : ℕ) - 1 + 1) ≤ (k : ℕ) := by omega
    simp only [hcond, ↓reduceDIte]
    congr 1; apply Fin.ext; simp [PNat.add_coe]; omega
  · have hsum : (k : ℕ) < ((a + b : ℕ+) : ℕ) := by simp [PNat.add_coe]; omega
    rw [ofPNat_of_gt hsum]
    by_cases hak : (a : ℕ) ≤ (k : ℕ)
    · by_cases hbk : (b : ℕ) ≤ (k : ℕ)
      · rw [ofPNat_of_le hak, ofPNat_of_le hbk, nat_add_nat]
        have hcond : ¬ (((a : ℕ) - 1 + 1) + ((b : ℕ) - 1 + 1) ≤ (k : ℕ)) := by omega
        simp only [hcond, ↓reduceDIte]
      · rw [ofPNat_of_gt (lt_of_not_ge hbk), add_many]
    · rw [ofPNat_of_gt (lt_of_not_ge hak), many_add]

lemma ofPNat_mul (k : ℕ+) (a b : ℕ+) :
    ofPNat k (a * b) = ofPNat k a * ofPNat k b := by
  have ha := a.pos
  have hb := b.pos
  by_cases hab : (a : ℕ) * (b : ℕ) ≤ (k : ℕ)
  · have hak : (a : ℕ) ≤ (k : ℕ) := le_trans (Nat.le_mul_of_pos_right _ hb) hab
    have hbk : (b : ℕ) ≤ (k : ℕ) := le_trans (Nat.le_mul_of_pos_left _ ha) hab
    have hprod : ((a * b : ℕ+) : ℕ) ≤ (k : ℕ) := by simpa [PNat.mul_coe] using hab
    rw [ofPNat_of_le hprod, ofPNat_of_le hak, ofPNat_of_le hbk, nat_mul_nat]
    have hcond : ((a : ℕ) - 1 + 1) * ((b : ℕ) - 1 + 1) ≤ (k : ℕ) := by
      rwa [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb]
    simp only [hcond, ↓reduceDIte]
    congr 1; apply Fin.ext
    simp only [PNat.mul_coe, Nat.sub_add_cancel ha, Nat.sub_add_cancel hb]
  · have hprod : (k : ℕ) < ((a * b : ℕ+) : ℕ) := by simp [PNat.mul_coe]; omega
    rw [ofPNat_of_gt hprod]
    by_cases hak : (a : ℕ) ≤ (k : ℕ)
    · by_cases hbk : (b : ℕ) ≤ (k : ℕ)
      · rw [ofPNat_of_le hak, ofPNat_of_le hbk, nat_mul_nat]
        have hcond : ¬ (((a : ℕ) - 1 + 1) * ((b : ℕ) - 1 + 1) ≤ (k : ℕ)) := by
          rwa [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb]
        simp only [hcond, ↓reduceDIte]
      · rw [ofPNat_of_gt (lt_of_not_ge hbk), mul_many]
    · rw [ofPNat_of_gt (lt_of_not_ge hak), many_mul]

/-- The canonical surjection $\mathbb{N}_+ \to I_k$ sending $n \le k$ to $n$ and $n > k$ to $m$. -/
def epimorphismFromPNat (k : ℕ+) : PresemiringHom ℕ+ (IndigenousPresemiring k) where
  toFun := ofPNat k
  map_add' := ofPNat_add k
  map_mul' := ofPNat_mul k

@[simp]
lemma epimorphismFromPNat_apply (k : ℕ+) (n : ℕ+) :
    epimorphismFromPNat k n = ofPNat k n :=
  (rfl)

lemma epimorphismFromPNat_one (k : ℕ+) : epimorphismFromPNat k 1 = 1 :=
  ofPNat_one k

/-- The presemiring homomorphism $\mathbb{N}_+ \to I_k$ is surjective. -/
theorem epimorphismFromPNat_surjective (k : ℕ+) :
    Function.Surjective (epimorphismFromPNat k) := by
  intro x
  cases x with
  | nat i =>
    let p : ℕ+ := ⟨i.val + 1, Nat.succ_pos _⟩
    refine ⟨p, ?_⟩
    rw [epimorphismFromPNat_apply, ofPNat_of_le (by exact i.isLt)]
    congr 1
  | many =>
    let p : ℕ+ := ⟨(k : ℕ) + 1, Nat.succ_pos _⟩
    refine ⟨p, ?_⟩
    rw [epimorphismFromPNat_apply]
    exact ofPNat_of_gt (Nat.lt_succ_self _)

/-- The Indigenous bimagma $(I_k, \oplus, \odot)$ is a unital commutative presemiring. -/
instance instUnitalCommPresemiring (k : ℕ+) :
    UnitalCommPresemiring (IndigenousPresemiring k) where
  add_assoc a b c := by
    obtain ⟨x, rfl⟩ := epimorphismFromPNat_surjective k a
    obtain ⟨y, rfl⟩ := epimorphismFromPNat_surjective k b
    obtain ⟨z, rfl⟩ := epimorphismFromPNat_surjective k c
    simp only [← PresemiringHom.map_add, add_assoc]
  add_comm a b := by
    obtain ⟨x, rfl⟩ := epimorphismFromPNat_surjective k a
    obtain ⟨y, rfl⟩ := epimorphismFromPNat_surjective k b
    simp only [← PresemiringHom.map_add, add_comm]
  mul_assoc a b c := by
    obtain ⟨x, rfl⟩ := epimorphismFromPNat_surjective k a
    obtain ⟨y, rfl⟩ := epimorphismFromPNat_surjective k b
    obtain ⟨z, rfl⟩ := epimorphismFromPNat_surjective k c
    simp only [← PresemiringHom.map_mul, mul_assoc]
  mul_comm a b := by
    obtain ⟨x, rfl⟩ := epimorphismFromPNat_surjective k a
    obtain ⟨y, rfl⟩ := epimorphismFromPNat_surjective k b
    simp only [← PresemiringHom.map_mul, mul_comm]
  one_mul a := by
    obtain ⟨x, rfl⟩ := epimorphismFromPNat_surjective k a
    rw [← epimorphismFromPNat_one k, ← PresemiringHom.map_mul, one_mul]
  mul_one a := by
    obtain ⟨x, rfl⟩ := epimorphismFromPNat_surjective k a
    rw [← epimorphismFromPNat_one k, ← PresemiringHom.map_mul, mul_one]
  left_distrib a b c := by
    obtain ⟨x, rfl⟩ := epimorphismFromPNat_surjective k a
    obtain ⟨y, rfl⟩ := epimorphismFromPNat_surjective k b
    obtain ⟨z, rfl⟩ := epimorphismFromPNat_surjective k c
    simp only [← PresemiringHom.map_add, ← PresemiringHom.map_mul, left_distrib]
  right_distrib a b c := by
    obtain ⟨x, rfl⟩ := epimorphismFromPNat_surjective k a
    obtain ⟨y, rfl⟩ := epimorphismFromPNat_surjective k b
    obtain ⟨z, rfl⟩ := epimorphismFromPNat_surjective k c
    simp only [← PresemiringHom.map_add, ← PresemiringHom.map_mul, right_distrib]

/-- Linear order $1 < 2 < \cdots < k < m$ on $I_k$ induced by `rank`. -/
instance instLinearOrder (k : ℕ+) : LinearOrder (IndigenousPresemiring k) :=
  LinearOrder.lift' rank rank_injective

@[simp]
lemma le_iff_rank_le {a b : IndigenousPresemiring k} : a ≤ b ↔ a.rank ≤ b.rank :=
  Iff.rfl

@[simp]
lemma lt_iff_rank_lt {a b : IndigenousPresemiring k} : a < b ↔ a.rank < b.rank :=
  Iff.rfl

/-- Bottom element instance on $I_k$, given by $1$. -/
instance instOrderBot (k : ℕ+) : OrderBot (IndigenousPresemiring k) where
  bot := 1
  bot_le x := by
    rw [le_iff_rank_le, rank_one]
    exact x.rank_pos

/-- Top element instance on $I_k$, given by $m$. -/
instance instOrderTop (k : ℕ+) : OrderTop (IndigenousPresemiring k) where
  top := many
  le_top x := by
    rw [le_iff_rank_le, rank_many]
    exact x.rank_le

lemma ofPNat_monotone (k : ℕ+) : Monotone (ofPNat k) := by
  intro a b hab
  have ha := a.pos
  have hb := b.pos
  rw [le_iff_rank_le]
  by_cases hbk : (b : ℕ) ≤ (k : ℕ)
  · have hak : (a : ℕ) ≤ (k : ℕ) := le_trans hab hbk
    rw [ofPNat_of_le hak, ofPNat_of_le hbk]
    simp only [rank_nat]
    have : (a : ℕ) ≤ (b : ℕ) := hab
    omega
  · rw [ofPNat_of_gt (lt_of_not_ge hbk), rank_many]
    exact (ofPNat k a).rank_le

lemma add_le_add_left_mono {a b : IndigenousPresemiring k} (h : a ≤ b)
    (c : IndigenousPresemiring k) : c + a ≤ c + b := by
  obtain ⟨x, rfl⟩ := epimorphismFromPNat_surjective k a
  obtain ⟨y, rfl⟩ := epimorphismFromPNat_surjective k b
  obtain ⟨z, rfl⟩ := epimorphismFromPNat_surjective k c
  by_cases hxy : x ≤ y
  · rw [← PresemiringHom.map_add, ← PresemiringHom.map_add]
    exact ofPNat_monotone k (by exact Nat.add_le_add_left hxy (z : ℕ))
  · have hyx : y ≤ x := le_of_not_ge hxy
    have heq : epimorphismFromPNat k x = epimorphismFromPNat k y :=
      le_antisymm h (ofPNat_monotone k hyx)
    rw [heq]

lemma mul_le_mul_left_mono {a b : IndigenousPresemiring k} (h : a ≤ b)
    (c : IndigenousPresemiring k) : c * a ≤ c * b := by
  obtain ⟨x, rfl⟩ := epimorphismFromPNat_surjective k a
  obtain ⟨y, rfl⟩ := epimorphismFromPNat_surjective k b
  obtain ⟨z, rfl⟩ := epimorphismFromPNat_surjective k c
  by_cases hxy : x ≤ y
  · rw [← PresemiringHom.map_mul, ← PresemiringHom.map_mul]
    exact ofPNat_monotone k (by exact Nat.mul_le_mul_left (z : ℕ) hxy)
  · have hyx : y ≤ x := le_of_not_ge hxy
    have heq : epimorphismFromPNat k x = epimorphismFromPNat k y :=
      le_antisymm h (ofPNat_monotone k hyx)
    rw [heq]

lemma rank_ofPNat_eq_min (k : ℕ+) (n : ℕ+) :
    (ofPNat k n).rank = min (n : ℕ) ((k : ℕ) + 1) := by
  have hn := n.pos
  by_cases h : (n : ℕ) ≤ (k : ℕ)
  · rw [ofPNat_of_le h, rank_nat]
    dsimp
    omega
  · rw [ofPNat_of_gt (lt_of_not_ge h), rank_many]
    omega

lemma mul_eq_one_iff {a b : IndigenousPresemiring k} : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  constructor
  · intro h
    cases a with
    | many => simp at h
    | nat i =>
      cases b with
      | many => simp at h
      | nat j =>
        rw [nat_mul_nat] at h
        split_ifs at h with hle
        have hrank := congrArg rank h
        simp only [rank_nat, rank_one] at hrank
        have hpos : 0 < (i.val + 1) * (j.val + 1) :=
          Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        have hprod : (i.val + 1) * (j.val + 1) = 1 := by omega
        obtain ⟨hi1, hj1⟩ := mul_eq_one.mp hprod
        have hi : i.val = 0 := by omega
        have hj : j.val = 0 := by omega
        exact ⟨congrArg nat (Fin.ext hi), congrArg nat (Fin.ext hj)⟩
  · rintro ⟨rfl, rfl⟩
    exact mul_one 1

lemma pow_eq_many_of_ne_one {a : IndigenousPresemiring k} (ha : a ≠ 1) :
    ∃ n : ℕ, 0 < n ∧ a ^ n = many := by
  cases a with
  | many =>
    exact ⟨1, Nat.one_pos, pow_one many⟩
  | nat i =>
    have hi : 1 ≤ i.val := by
      by_contra h0
      have : i.val = 0 := by omega
      exact ha (congrArg nat (Fin.ext this))
    refine ⟨(k : ℕ), k.pos, ?_⟩
    let p : ℕ+ := ⟨i.val + 1, Nat.succ_pos _⟩
    have hp : ofPNat k p = nat i := by
      rw [ofPNat_of_le (by exact i.isLt)]
      congr 1
    have hpow : ∀ n : ℕ, 0 < n → (ofPNat k p) ^ n = ofPNat k (p ^ n) := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simp
        | succ m' =>
          rw [pow_succ (ofPNat k p) (m' + 1), ih (Nat.succ_pos _), pow_succ p (m' + 1), ofPNat_mul]
    rw [← hp, hpow (k : ℕ) k.pos]
    apply ofPNat_of_gt
    rw [PNat.pow_coe]
    have h2 : 2 ≤ (p : ℕ) := by
      change 2 ≤ i.val + 1
      omega
    have hpow2 : (k : ℕ) < 2 ^ (k : ℕ) := Nat.lt_two_pow_self
    exact lt_of_lt_of_le hpow2 (Nat.pow_le_pow_left h2 (k : ℕ))

end IndigenousPresemiring

end Papers.arxiv_2412_02118
