module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefania Damato, Thorsten Altenkirch, Axel
   Ljungström, "Formalising Inductive and Coinductive Containers", arXiv:2409.02603 (ITP 2025
   camera-ready revision, July 2025), https://arxiv.org/abs/2409.02603. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.PFunctor.Univariate.M
public import Mathlib.Data.Stream.Init
public import Mathlib.Data.W.Basic

/-!
# Background: Streams, W-Types, M-Types, and M-Coinduction

This module formalizes Sections 2.1 and 2.2 of *Formalising Inductive and Coinductive Containers*
(`arXiv:2409.02603`) using canonical Mathlib carriers (`Stream'`, `WType`, `PFunctor.M`, and
`ENat`):

- Background illustrations from Section 2.1: two-step parity `natIsEven`, streams `streamFrom`,
  bisimilarity `StreamBisim`, and equivalence between stream equality and bisimilarity
  (`streamEq_iff_bisim`, `streamEqEquivBisim`).
- The dependent bisimulation relation `MRel` and coinduction principle `mCoind` on `PFunctor.M`,
  bridged to Mathlib's `PFunctor.M.bisim`.
- Encoding of `ℕ` as `WType natPFunctor.B` (`wNatZero`, `wNatOne`, `wNatEquivNat`) and of `ℕ∞` as
  `PFunctor.M natPFunctor` (`conatZero`, `conatOne`, `conatInfty`, `mNatEquivENat`).

## Main declarations

- `Papers.arxiv_2409_02603.streamEq_iff_bisim`: stream equality iff bisimilarity.
- `Papers.arxiv_2409_02603.MRel`, `Papers.arxiv_2409_02603.mCoind`: dependent bisimulation
  relation and coinduction principle on `PFunctor.M`.
- `Papers.arxiv_2409_02603.wNatEquivNat`: equivalence `WType natPFunctor.B ≃ ℕ`.
- `Papers.arxiv_2409_02603.mNatEquivENat`: equivalence `PFunctor.M natPFunctor ≃ ℕ∞`.

## Source correspondence

- `sections/background.tex`:
  - Section 2.1 (`stream`, `even`, `from`, `bisim`, `streamid`, `pathbisim`): `natIsEven`,
    `streamFrom`, `StreamBisim`, `streamEq_iff_bisim`, `streamEqEquivBisim`.
  - `\label{sec:w-m}`, `M-R`, `MCoind`: `MRel`, `mCoind`, `mRel_prop_iff_dest`.
  - `\label{example1}`, `\label{ex:conats}`: `natPFunctor`, `wNatZero`, `wNatOne`, `wNatEquivNat`,
    `enatPred`, `conatZero`, `conatOne`, `conatInfty`, `mNatEquivENat`.
-/

@[expose] public section

namespace Papers.arxiv_2409_02603

universe u w uA uB

section StreamsAndParity

/-- Evenness predicate on natural numbers defined by two-step recursion. -/
def natIsEven : ℕ → Prop
  | 0 => True
  | 1 => False
  | n + 2 => natIsEven n

/-- Adding two preserves `natIsEven`. -/
@[simp, grind =]
theorem natIsEven_add_two (n : ℕ) : natIsEven (n + 2) ↔ natIsEven n :=
  Iff.rfl

/-- Stream of consecutive natural numbers starting from `n`, matching `from n`. -/
def streamFrom (n : ℕ) : Stream' ℕ :=
  Stream'.iterate Nat.succ n

@[simp]
theorem head_streamFrom (n : ℕ) : (streamFrom n).head = n :=
  rfl

@[simp]
theorem tail_streamFrom (n : ℕ) : (streamFrom n).tail = streamFrom (n + 1) :=
  Stream'.tail_iterate Nat.succ n

/-- Greatest bisimulation relation on `Stream' α`: two streams are bisimilar iff they are related
by some `Stream'.IsBisimulation`. -/
def StreamBisim {α : Type u} (xs ys : Stream' α) : Prop :=
  ∃ R : Stream' α → Stream' α → Prop, Stream'.IsBisimulation R ∧ R xs ys

/-- Unfolding characterization of `StreamBisim`. -/
lemma streamBisim_def {α : Type u} (xs ys : Stream' α) :
    StreamBisim xs ys ↔ ∃ R : Stream' α → Stream' α → Prop, Stream'.IsBisimulation R ∧ R xs ys :=
  Iff.rfl

/-- Coinductive characterization of stream bisimilarity: two streams are bisimilar iff their heads
agree and their tails are bisimilar. -/
theorem streamBisim_iff {α : Type u} (xs ys : Stream' α) :
    StreamBisim xs ys ↔ xs.head = ys.head ∧ StreamBisim xs.tail ys.tail := by
  constructor
  · rintro ⟨R, hR, hxy⟩
    obtain ⟨hh, ht⟩ := hR hxy
    exact ⟨hh, R, hR, ht⟩
  · rintro ⟨hh, R, hR, ht⟩
    refine ⟨fun a b => (a.head = b.head ∧ R a.tail b.tail) ∨ R a b, ?_, Or.inl ⟨hh, ht⟩⟩
    intro a b hab
    rcases hab with ⟨ha, htb⟩ | hab
    · exact ⟨ha, Or.inr htb⟩
    · obtain ⟨ha, htb⟩ := hR hab
      exact ⟨ha, Or.inr htb⟩

/-- Stream equality is equivalent to bisimilarity, proved using Mathlib's `Stream'.eq_of_bisim`. -/
theorem streamEq_iff_bisim {α : Type u} (xs ys : Stream' α) :
    xs = ys ↔ StreamBisim xs ys := by
  constructor
  · rintro rfl
    exact ⟨Eq, fun _ _ h => by cases h; exact ⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨R, hR, hxy⟩
    exact Stream'.eq_of_bisim R hR hxy

/-- Equivalent `Equiv` version between `PLift (xs = ys)` and `PLift (StreamBisim xs ys)`. -/
def streamEqEquivBisim {α : Type u} (xs ys : Stream' α) :
    PLift (xs = ys) ≃ PLift (StreamBisim xs ys) where
  toFun h := PLift.up ((streamEq_iff_bisim xs ys).mp h.down)
  invFun h := PLift.up ((streamEq_iff_bisim xs ys).mpr h.down)
  left_inv _ := rfl
  right_inv _ := rfl

end StreamsAndParity

section MCoinduction

variable {F : PFunctor.{uA, uB}}

private lemma obj_mk_eq_cast {P : PFunctor.{uA, uB}} {α : Type w}
    {a₁ a₂ : P.A} (h : a₁ = a₂) (f : P.B a₂ → α) :
    PFunctor.Obj.mk a₂ f = PFunctor.Obj.mk a₁ (fun q => f (h ▸ q)) := by
  subst h
  rfl

private lemma obj_snd_eq_of_eq {P : PFunctor.{uA, uB}} {α : Type w}
    {x : PFunctor.Obj P α} {a : P.A} {f : P.B a → α}
    (h : x = PFunctor.Obj.mk a f) (q : P.B x.fst) :
    x.snd q = f (cast (congrArg P.B (congrArg PFunctor.Obj.fst h)) q) := by
  rcases x with ⟨a', g⟩
  cases h
  rfl

private lemma mHead_eq_of_dest {F : PFunctor.{uA, uB}} {m : PFunctor.M F} {a : F.A}
    {f : F.B a → PFunctor.M F} (h : PFunctor.M.dest m = PFunctor.Obj.mk a f) :
    PFunctor.M.head m = a :=
  congrArg PFunctor.Obj.fst h

private lemma mChildren_eq_of_dest {F : PFunctor.{uA, uB}} {m : PFunctor.M F} {a : F.A}
    {f : F.B a → PFunctor.M F} (h : PFunctor.M.dest m = PFunctor.Obj.mk a f)
    (q : F.B (PFunctor.M.head m)) :
    PFunctor.M.children m q = f (cast (congrArg F.B (mHead_eq_of_dest h)) q) :=
  obj_snd_eq_of_eq h q

private lemma cast_trans_eq {P : PFunctor.{uA, uB}} {a₀ a₁ a : P.A}
    (ha₀ : a₀ = a) (ha₁ : a₁ = a) (q₀ : P.B a₀) (q₁ : P.B a₁)
    (hq : (ha₀.trans ha₁.symm) ▸ q₀ = q₁) :
    cast (congrArg P.B ha₀) q₀ = cast (congrArg P.B ha₁) q₁ := by
  subst ha₀
  subst ha₁
  exact hq

/-- Dependent bisimulation relation structure `M-R` on `PFunctor.M F`: two trees `m₀, m₁` are
related when their root shapes are equal (`shapeEq`) and their child subtrees at dependent-equal
positions (`shapeEq ▸ q₀ = q₁`) are related by `R`. -/
structure MRel (R : F.M → F.M → Sort w) (m₀ m₁ : F.M) : Type (max uA uB w) where
  /-- Equality of root shapes `PFunctor.M.head m₀ = PFunctor.M.head m₁`. -/
  shapeEq : PFunctor.M.head m₀ = PFunctor.M.head m₁
  /-- Child subtrees at corresponding positions are related by `R`. -/
  posRel : ∀ (q₀ : F.B (PFunctor.M.head m₀)) (q₁ : F.B (PFunctor.M.head m₁)),
    shapeEq ▸ q₀ = q₁ → R (PFunctor.M.children m₀ q₀) (PFunctor.M.children m₁ q₁)

/-- Coinduction principle `MCoind` for `PFunctor.M F`: any relation `R` admitting a map into
`MRel R` implies equality of related trees, proved from Mathlib's `PFunctor.M.bisim`. -/
theorem mCoind (R : F.M → F.M → Sort w)
    (hBisim : ∀ {m₀ m₁ : F.M}, R m₀ m₁ → MRel R m₀ m₁)
    {m₀ m₁ : F.M} (r : R m₀ m₁) : m₀ = m₁ := by
  refine PFunctor.M.bisim (fun a b => Nonempty (R a b)) (fun a b hab => ?_) m₀ m₁ ⟨r⟩
  obtain ⟨r⟩ := hab
  obtain ⟨hshape, hpos⟩ := hBisim r
  refine ⟨PFunctor.M.head a, PFunctor.M.children a,
    fun q => PFunctor.M.children b (hshape ▸ q), rfl, ?_, ?_⟩
  · change PFunctor.Obj.mk (PFunctor.M.head b) (PFunctor.M.children b) =
      PFunctor.Obj.mk (PFunctor.M.head a) (fun q => PFunctor.M.children b (hshape ▸ q))
    exact obj_mk_eq_cast hshape (PFunctor.M.children b)
  · intro q
    exact ⟨hpos q (hshape ▸ q) rfl⟩

/-- Equivalence between `MRel R` (for `Prop`-valued `R`) and the `PFunctor.M.dest` bisimulation
condition used in Mathlib's `PFunctor.M.bisim`. -/
theorem mRel_prop_iff_dest (R : F.M → F.M → Prop) (m₀ m₁ : F.M) :
    Nonempty (MRel R m₀ m₁) ↔
      ∃ (a : F.A) (f₀ f₁ : F.B a → F.M),
        PFunctor.M.dest m₀ = PFunctor.Obj.mk a f₀ ∧
          PFunctor.M.dest m₁ = PFunctor.Obj.mk a f₁ ∧
          ∀ q : F.B a, R (f₀ q) (f₁ q) := by
  constructor
  · rintro ⟨⟨hshape, hpos⟩⟩
    refine ⟨PFunctor.M.head m₀, PFunctor.M.children m₀,
      fun q => PFunctor.M.children m₁ (hshape ▸ q), rfl, ?_, ?_⟩
    · change PFunctor.Obj.mk (PFunctor.M.head m₁) (PFunctor.M.children m₁) = _
      exact obj_mk_eq_cast hshape (PFunctor.M.children m₁)
    · intro q
      exact hpos q (hshape ▸ q) rfl
  · rintro ⟨a, f₀, f₁, hd₀, hd₁, hR⟩
    have ha₀ : PFunctor.M.head m₀ = a := mHead_eq_of_dest hd₀
    have ha₁ : PFunctor.M.head m₁ = a := mHead_eq_of_dest hd₁
    refine ⟨⟨ha₀.trans ha₁.symm, fun q₀ q₁ hq => ?_⟩⟩
    have hf₀ : PFunctor.M.children m₀ q₀ = f₀ (cast (congrArg F.B ha₀) q₀) :=
      mChildren_eq_of_dest hd₀ q₀
    have hf₁ : PFunctor.M.children m₁ q₁ = f₁ (cast (congrArg F.B ha₁) q₁) :=
      mChildren_eq_of_dest hd₁ q₁
    rw [hf₀, hf₁]
    have hq' : cast (congrArg F.B ha₀) q₀ = cast (congrArg F.B ha₁) q₁ :=
      cast_trans_eq ha₀ ha₁ q₀ q₁ hq
    rw [hq']
    exact hR (cast (congrArg F.B ha₁) q₁)

end MCoinduction

section NatAndConatEncodings

/-- Unary container (`PFunctor`) encoding the signature of natural numbers and conatural numbers:
`S = PUnit ⊕ PUnit`, with `PEmpty` positions at `inl ()` and `PUnit` positions at `inr ()`. -/
def natPFunctor : PFunctor.{0, 0} where
  A := PUnit ⊕ PUnit
  B := Sum.elim (fun _ => PEmpty) (fun _ => PUnit)

@[simp]
theorem natPFunctor_A : natPFunctor.A = (PUnit ⊕ PUnit) :=
  rfl

@[simp]
theorem natPFunctor_B_inl (u : PUnit) : natPFunctor.B (Sum.inl u) = PEmpty :=
  rfl

@[simp]
theorem natPFunctor_B_inr (u : PUnit) : natPFunctor.B (Sum.inr u) = PUnit :=
  rfl

/-- Well-founded tree encoding `0` in `WType natPFunctor.B`. -/
def wNatZero : WType natPFunctor.B :=
  WType.mk (Sum.inl PUnit.unit) PEmpty.elim

/-- Well-founded tree encoding `1 = succ 0` in `WType natPFunctor.B`. -/
def wNatOne : WType natPFunctor.B :=
  WType.mk (Sum.inr PUnit.unit) (fun _ => wNatZero)

/-- Convert a `WType natPFunctor.B` tree to a natural number. -/
def wNatToNat : WType natPFunctor.B → ℕ
  | ⟨Sum.inl _, _⟩ => 0
  | ⟨Sum.inr _, f⟩ => wNatToNat (f PUnit.unit) + 1

/-- Convert a natural number to its `WType natPFunctor.B` tree representation. -/
def natToWNat : ℕ → WType natPFunctor.B
  | 0 => wNatZero
  | n + 1 => WType.mk (Sum.inr PUnit.unit) (fun _ => natToWNat n)

@[simp]
theorem wNatToNat_natToWNat (n : ℕ) : wNatToNat (natToWNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [natToWNat, wNatToNat] using ih

@[simp]
theorem natToWNat_wNatToNat (w : WType natPFunctor.B) : natToWNat (wNatToNat w) = w := by
  induction w with
  | mk a f ih =>
    rcases a with ⟨⟩ | ⟨⟩
    · simp only [wNatToNat, natToWNat, wNatZero]
      congr 1
      funext x
      exact PEmpty.elim x
    · simp only [wNatToNat, natToWNat]
      congr 1
      funext u
      cases u
      exact ih PUnit.unit

/-- Equivalence between `WType natPFunctor.B` and `ℕ`. -/
def wNatEquivNat : WType natPFunctor.B ≃ ℕ where
  toFun := wNatToNat
  invFun := natToWNat
  left_inv := natToWNat_wNatToNat
  right_inv := wNatToNat_natToWNat

@[simp]
theorem wNatEquivNat_zero : wNatEquivNat wNatZero = 0 :=
  rfl

@[simp]
theorem wNatEquivNat_one : wNatEquivNat wNatOne = 1 :=
  rfl

/-- Predecessor coalgebra map `ℕ∞ → Option ℕ∞` matching `pred∞ : Maybe ℕ∞`. -/
def enatPred (x : ℕ∞) : Option ℕ∞ :=
  if x = 0 then none
  else if x = ⊤ then some ⊤
  else some (x - 1)

@[simp]
theorem enatPred_zero : enatPred 0 = none := by
  simp [enatPred]

@[simp]
theorem enatPred_top : enatPred ⊤ = some ⊤ := by
  simp [enatPred]

@[simp]
theorem enatPred_succ (n : ℕ) : enatPred ((n + 1 : ℕ) : ℕ∞) = some (n : ℕ∞) := by
  have h0 : ((n + 1 : ℕ) : ℕ∞) ≠ 0 := by
    intro h
    exact Nat.succ_ne_zero n (ENat.natCast_inj.mp (h : ((n + 1 : ℕ) : ℕ∞) = ((0 : ℕ) : ℕ∞)))
  have htop : ((n + 1 : ℕ) : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top (n + 1)
  simp [enatPred, h0, htop]
  norm_cast

/-- Construct a position in `natPFunctor.B a` given `a = Sum.inr ()`. -/
def natBInr {a : natPFunctor.A} (h : a = Sum.inr PUnit.unit) : natPFunctor.B a :=
  h.symm ▸ (PUnit.unit : natPFunctor.B (Sum.inr PUnit.unit))

local instance instSubsingletonNatPFunctorB (a : natPFunctor.A) :
    Subsingleton (natPFunctor.B a) := by
  rcases a with ⟨⟩ | ⟨⟩
  · change Subsingleton PEmpty
    infer_instance
  · change Subsingleton PUnit.{1}
    infer_instance

/-- Non-well-founded M-tree encoding `0` in `PFunctor.M natPFunctor`. -/
def conatZero : PFunctor.M natPFunctor :=
  PFunctor.M.mk (PFunctor.Obj.mk (Sum.inl PUnit.unit) PEmpty.elim)

/-- Non-well-founded M-tree encoding `1` in `PFunctor.M natPFunctor`. -/
def conatOne : PFunctor.M natPFunctor :=
  PFunctor.M.mk (PFunctor.Obj.mk (Sum.inr PUnit.unit) (fun _ => conatZero))

/-- Non-well-founded M-tree encoding `∞` in `PFunctor.M natPFunctor`, whose sole child is itself. -/
def conatInfty : PFunctor.M natPFunctor :=
  PFunctor.M.corec
    (fun _ : PUnit.{1} =>
      PFunctor.Obj.mk (P := natPFunctor) (Sum.inr PUnit.unit) (fun _ => PUnit.unit))
    PUnit.unit

@[simp]
theorem conatZero_head : PFunctor.M.head conatZero = Sum.inl PUnit.unit :=
  rfl

@[simp]
theorem conatOne_head : PFunctor.M.head conatOne = Sum.inr PUnit.unit :=
  rfl

@[simp]
theorem conatInfty_head : PFunctor.M.head conatInfty = Sum.inr PUnit.unit :=
  rfl

private theorem conatOne_dest :
    PFunctor.M.dest conatOne = PFunctor.Obj.mk (Sum.inr PUnit.unit) (fun _ => conatZero) :=
  PFunctor.M.dest_mk _

/-- Every position child of `conatOne` is `conatZero`. -/
theorem conatOne_children (u : natPFunctor.B (PFunctor.M.head conatOne)) :
    PFunctor.M.children conatOne u = conatZero :=
  mChildren_eq_of_dest conatOne_dest u

/-- Destructor expansion of `conatInfty`. -/
theorem conatInfty_dest :
    PFunctor.M.dest conatInfty = PFunctor.Obj.mk (Sum.inr PUnit.unit) (fun _ => conatInfty) := by
  change PFunctor.M.dest
    (PFunctor.M.corec
      (fun _ : PUnit.{1} =>
        PFunctor.Obj.mk (P := natPFunctor) (Sum.inr PUnit.unit) (fun _ => PUnit.unit))
      PUnit.unit) = _
  rw [PFunctor.M.dest_corec]
  rfl

/-- Every position child of `conatInfty` is `conatInfty` itself. -/
theorem conatInfty_children (u : natPFunctor.B (PFunctor.M.head conatInfty)) :
    PFunctor.M.children conatInfty u = conatInfty :=
  mChildren_eq_of_dest conatInfty_dest u

/-- Convert an extended natural number `x : ℕ∞` to `PFunctor.M natPFunctor` by corecursion. -/
def enatToMNat : ℕ∞ → PFunctor.M natPFunctor :=
  PFunctor.M.corec fun x =>
    match enatPred x with
    | none => PFunctor.Obj.mk (P := natPFunctor) (Sum.inl PUnit.unit) PEmpty.elim
    | some x' => PFunctor.Obj.mk (P := natPFunctor) (Sum.inr PUnit.unit) (fun _ => x')

/-- Destructor characterization of `enatToMNat`. -/
theorem enatToMNat_dest (x : ℕ∞) :
    PFunctor.M.dest (enatToMNat x) =
      match enatPred x with
      | none => PFunctor.Obj.mk (P := natPFunctor) (Sum.inl PUnit.unit) PEmpty.elim
      | some x' =>
        PFunctor.Obj.mk (P := natPFunctor) (Sum.inr PUnit.unit) (fun _ => enatToMNat x') := by
  change PFunctor.M.dest (PFunctor.M.corec _ x) = _
  rw [PFunctor.M.dest_corec]
  cases enatPred x with
  | none =>
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext p
    exact PEmpty.elim p
  | some x' => rfl

/-- Step-counting predicate for `m : PFunctor.M natPFunctor` reaching a leaf `Sum.inl ()` in
exactly `n` steps. -/
def mNatHasZeroAt : PFunctor.M natPFunctor → ℕ → Prop
  | m, 0 => PFunctor.M.head m = Sum.inl PUnit.unit
  | m, n + 1 =>
    ∃ hm : PFunctor.M.head m = Sum.inr PUnit.unit,
      mNatHasZeroAt (PFunctor.M.children m (natBInr hm)) n

private theorem mNatHasZeroAt_unique {m : PFunctor.M natPFunctor} {n₁ n₂ : ℕ}
    (h₁ : mNatHasZeroAt m n₁) (h₂ : mNatHasZeroAt m n₂) : n₁ = n₂ := by
  induction n₁ generalizing m n₂ with
  | zero =>
    cases n₂ with
    | zero => rfl
    | succ n₂ =>
      obtain ⟨hhead, _⟩ := h₂
      have h0 : PFunctor.M.head m = Sum.inl PUnit.unit := h₁
      rw [h0] at hhead
      cases hhead
  | succ n₁ ih =>
    cases n₂ with
    | zero =>
      obtain ⟨hhead, _⟩ := h₁
      have h0 : PFunctor.M.head m = Sum.inl PUnit.unit := h₂
      rw [h0] at hhead
      cases hhead
    | succ n₂ =>
      obtain ⟨hm₁, hr₁⟩ := h₁
      obtain ⟨hm₂, hr₂⟩ := h₂
      have hsub : natBInr hm₁ = natBInr hm₂ := Subsingleton.elim _ _
      rw [hsub] at hr₁
      exact congrArg Nat.succ (ih hr₁ hr₂)

/-- Convert an M-tree `m : PFunctor.M natPFunctor` to `ℕ∞`. -/
noncomputable def mNatToENat (m : PFunctor.M natPFunctor) : ℕ∞ := by
  classical
  exact if h : ∃ n : ℕ, mNatHasZeroAt m n then (Nat.find h : ℕ∞) else ⊤

/-- Characterization of `mNatToENat m = (n : ℕ∞)` in terms of `mNatHasZeroAt`. -/
theorem mNatToENat_eq_natCast_iff {m : PFunctor.M natPFunctor} {n : ℕ} :
    mNatToENat m = (n : ℕ∞) ↔ mNatHasZeroAt m n := by
  classical
  dsimp [mNatToENat]
  split_ifs with h
  · constructor
    · intro hEq
      have hn : Nat.find h = n := ENat.natCast_inj.mp hEq
      rw [← hn]
      exact Nat.find_spec h
    · intro hm
      have hn : Nat.find h = n := mNatHasZeroAt_unique (Nat.find_spec h) hm
      rw [hn]
  · constructor
    · intro hEq
      exact False.elim (ENat.top_ne_natCast n hEq)
    · intro hm
      exact False.elim (h ⟨n, hm⟩)

/-- Characterization of `mNatToENat m = ⊤`. -/
theorem mNatToENat_eq_top_iff {m : PFunctor.M natPFunctor} :
    mNatToENat m = ⊤ ↔ ∀ n : ℕ, ¬ mNatHasZeroAt m n := by
  classical
  dsimp [mNatToENat]
  split_ifs with h
  · constructor
    · intro hEq
      exact False.elim (ENat.natCast_ne_top _ hEq)
    · intro hnot
      obtain ⟨n, hn⟩ := h
      exact False.elim (hnot n hn)
  · simp only [true_iff]
    exact not_exists.mp h

private theorem enatPred_mNatToENat_inl {m : PFunctor.M natPFunctor}
    (hm : PFunctor.M.head m = Sum.inl PUnit.unit) : enatPred (mNatToENat m) = none := by
  have h0 : mNatToENat m = ((0 : ℕ) : ℕ∞) := mNatToENat_eq_natCast_iff.mpr hm
  rw [h0]
  change enatPred 0 = none
  exact enatPred_zero

private theorem enatPred_mNatToENat_inr {m : PFunctor.M natPFunctor}
    (hm : PFunctor.M.head m = Sum.inr PUnit.unit) :
    enatPred (mNatToENat m) = some (mNatToENat (PFunctor.M.children m (natBInr hm))) := by
  by_cases hex : ∃ n : ℕ, mNatHasZeroAt (PFunctor.M.children m (natBInr hm)) n
  · obtain ⟨n, hn⟩ := hex
    have hc : mNatToENat (PFunctor.M.children m (natBInr hm)) = (n : ℕ∞) :=
      mNatToENat_eq_natCast_iff.mpr hn
    have hm1 : mNatHasZeroAt m (n + 1) := ⟨hm, hn⟩
    have hsucc : mNatToENat m = ((n + 1 : ℕ) : ℕ∞) := mNatToENat_eq_natCast_iff.mpr hm1
    rw [hsucc, enatPred_succ, hc]
  · have hc : mNatToENat (PFunctor.M.children m (natBInr hm)) = ⊤ :=
      mNatToENat_eq_top_iff.mpr (not_exists.mp hex)
    have hnot : ∀ k : ℕ, ¬ mNatHasZeroAt m k := by
      intro k hk
      cases k with
      | zero =>
        have h0 : PFunctor.M.head m = Sum.inl PUnit.unit := hk
        rw [hm] at h0
        cases h0
      | succ k =>
        obtain ⟨hm', hk'⟩ := hk
        have hsub : natBInr hm' = natBInr hm := Subsingleton.elim _ _
        rw [hsub] at hk'
        exact hex ⟨k, hk'⟩
    have htop : mNatToENat m = ⊤ := mNatToENat_eq_top_iff.mpr hnot
    rw [htop, enatPred_top, hc]

/-- `enatToMNat` is a left inverse of `mNatToENat`. -/
theorem enatToMNat_mNatToENat (m : PFunctor.M natPFunctor) :
    enatToMNat (mNatToENat m) = m := by
  refine mCoind (fun a b => a = enatToMNat (mNatToENat b)) (fun {a b} hab => ?_) rfl
  subst hab
  have hdest := enatToMNat_dest (mNatToENat b)
  cases hy : PFunctor.M.head b with
  | inl u =>
    cases u
    rw [enatPred_mNatToENat_inl hy] at hdest
    have hhead : PFunctor.M.head (enatToMNat (mNatToENat b)) = Sum.inl PUnit.unit :=
      mHead_eq_of_dest hdest
    refine ⟨hhead.trans hy.symm, fun q₀ q₁ _ => ?_⟩
    rw [hy] at q₁
    exact PEmpty.elim q₁
  | inr u =>
    cases u
    rw [enatPred_mNatToENat_inr hy] at hdest
    have hhead : PFunctor.M.head (enatToMNat (mNatToENat b)) = Sum.inr PUnit.unit :=
      mHead_eq_of_dest hdest
    refine ⟨hhead.trans hy.symm, fun q₀ q₁ _ => ?_⟩
    have hc :
        PFunctor.M.children (enatToMNat (mNatToENat b)) q₀ =
          enatToMNat (mNatToENat (PFunctor.M.children b (natBInr hy))) :=
      mChildren_eq_of_dest hdest q₀
    have hq₁ : q₁ = natBInr hy := Subsingleton.elim _ _
    rw [hc, hq₁]

/-- `mNatToENat` is a left inverse of `enatToMNat`. -/
theorem mNatToENat_enatToMNat (x : ℕ∞) : mNatToENat (enatToMNat x) = x := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · apply mNatToENat_eq_top_iff.mpr
    intro n
    induction n with
    | zero =>
      change PFunctor.M.head (enatToMNat ⊤) = Sum.inl PUnit.unit → False
      have hdest := enatToMNat_dest ⊤
      rw [enatPred_top] at hdest
      have hhead : PFunctor.M.head (enatToMNat ⊤) = Sum.inr PUnit.unit :=
        mHead_eq_of_dest hdest
      intro h0
      rw [hhead] at h0
      cases h0
    | succ n ih =>
      rintro ⟨hm, hrec⟩
      have hdest := enatToMNat_dest ⊤
      rw [enatPred_top] at hdest
      have hch : PFunctor.M.children (enatToMNat ⊤) (natBInr hm) = enatToMNat ⊤ :=
        mChildren_eq_of_dest hdest (natBInr hm)
      rw [hch] at hrec
      exact ih hrec
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hx
    apply mNatToENat_eq_natCast_iff.mpr
    induction n with
    | zero =>
      have hdest := enatToMNat_dest 0
      rw [enatPred_zero] at hdest
      exact mHead_eq_of_dest hdest
    | succ n ih =>
      have hdest := enatToMNat_dest ((n + 1 : ℕ) : ℕ∞)
      rw [enatPred_succ] at hdest
      have hhead : PFunctor.M.head (enatToMNat ((n + 1 : ℕ) : ℕ∞)) = Sum.inr PUnit.unit :=
        mHead_eq_of_dest hdest
      have hch :
          PFunctor.M.children (enatToMNat ((n + 1 : ℕ) : ℕ∞)) (natBInr hhead) =
            enatToMNat (n : ℕ∞) :=
        mChildren_eq_of_dest hdest (natBInr hhead)
      exact ⟨hhead, by simpa [hch] using ih⟩

/-- Canonical equivalence between `PFunctor.M natPFunctor` and `ℕ∞` (`ENat`). -/
noncomputable def mNatEquivENat : PFunctor.M natPFunctor ≃ ℕ∞ where
  toFun := mNatToENat
  invFun := enatToMNat
  left_inv := enatToMNat_mNatToENat
  right_inv := mNatToENat_enatToMNat

@[simp]
theorem mNatEquivENat_zero : mNatEquivENat conatZero = 0 := by
  change mNatToENat conatZero = (0 : ℕ)
  exact mNatToENat_eq_natCast_iff.mpr rfl

@[simp]
theorem mNatEquivENat_one : mNatEquivENat conatOne = 1 := by
  change mNatToENat conatOne = ((1 : ℕ) : ℕ∞)
  refine mNatToENat_eq_natCast_iff.mpr ⟨conatOne_head, ?_⟩
  rw [conatOne_children]
  exact conatZero_head

@[simp]
theorem mNatEquivENat_infty : mNatEquivENat conatInfty = ⊤ := by
  change mNatToENat conatInfty = ⊤
  apply mNatToENat_eq_top_iff.mpr
  intro n
  induction n with
  | zero =>
    change PFunctor.M.head conatInfty = Sum.inl PUnit.unit → False
    rw [conatInfty_head]
    intro h
    cases h
  | succ n ih =>
    rintro ⟨hm, hrec⟩
    rw [conatInfty_children] at hrec
    exact ih hrec

end NatAndConatEncodings

end Papers.arxiv_2409_02603
