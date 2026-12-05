module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Fox, Chaitanya Karamchedu, "A
   Refinement of the McCreight-Meyer Union Theorem", arXiv:2406.08600,
   https://arxiv.org/abs/2406.08600, DOI: https://doi.org/10.1007/s00153-026-01036-0. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Computability.Partrec
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Size
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Ring
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.Primrec.List

/-!
# Standard Word Pairings and Acceptable Function Collections

Formalization of the word-pairing encodings and acceptable function collections from Section 2
(Preliminaries and Section 2.1) of Matthew Fox and Chaitanya Karamchedu, *A Refinement of the
McCreight-Meyer Union Theorem* (`arXiv:2406.08600`), under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2406_08600.WordPairing`, `WordPairing.encodeSingle`,
  `WordPairing.encodeNonemptyTuple`, `WordPairing.encodeTuple`: computable injective word-pairing
  interface on `List α` with logarithmic first-argument length overhead, unary encoding
  `⟨x⟩ := ⟨x, ε⟩`, and right-nested tuple encodings.
- `Papers.arxiv_2406_08600.stdSym0`, `stdSym1`, `stdWordPairing`, `decodeStdPair?`,
  `decodeStdTupleList?`: canonical doubled-bit binary length-prefix instantiation of `WordPairing α`
  over any finite non-unary alphabet `[Fintype α] [Primcodable α] [Nontrivial α]` together with
  primitive recursive inverse decoders.
- `Papers.arxiv_2406_08600.IsMonotoneFuncSeq`, `IsPreAcceptableCollection`,
  `IsAcceptableCollection`: Definition 2.1, splitting conditions (a)--(b),
  (a)--(d), and (a)--(e) of acceptable collections.
- `Papers.arxiv_2406_08600.logCollection`, `polylogCollection`, `polyCollection`,
  `quasipolyCollection`, `expCollection`: the five named example collections of Section 2.1.

## Main results

- `WordPairing.sum_length_le_encodeNonemptyTuple`, `WordPairing.length_encodeNonemptyTuple_le`,
  `WordPairing.length_add_sum_le_encodeTuple`, `WordPairing.exists_const_length_encodeTuple_le`:
  two-sided length bounds for Eq. (1).
- `infinite_compl_range_stdWordPairing_pair`, `infinite_compl_range_stdWordPairing_encodeTuple`:
  infinitude of words outside the range of `stdWordPairing`.
- `isAcceptableCollection_logCollection`, `isAcceptableCollection_polylogCollection`,
  `isAcceptableCollection_polyCollection`, `isAcceptableCollection_quasipolyCollection`,
  `isPreAcceptableCollection_expCollection`, `not_isAcceptableCollection_expCollection`:
  acceptability of `log`, `polylog`, `poly`, and `qpoly`, and pre-acceptability together with
  non-acceptability of `exp` (Section 2.1, line 215).
-/

public section

namespace Papers.arxiv_2406_08600

/-! ### Abstract standard word pairings and right-nested tuple encodings -/

/-- A standard computable injective binary word-pairing structure on `List α` whose output length
lies between `|x₁| + |x₂|` and `|x₁| + |x₂| + C (⌊log₂ |x₁|⌋ + 1)` and is monotone in `|x₂|`. -/
@[ext]
structure WordPairing (α : Type*) [Primcodable α] where
  /-- Binary word-pairing map `⟨x₁, x₂⟩` on `List α`. -/
  pair : List α → List α → List α
  /-- Total computability of `pair` as a binary function on `List α`. -/
  computable_pair : Computable₂ pair
  /-- Joint injectivity of `pair` in both word arguments. -/
  injective_pair : Function.Injective2 pair
  /-- Superadditive length lower bound `|x₁| + |x₂| ≤ |⟨x₁, x₂⟩|`. -/
  length_add_le (x₁ x₂ : List α) : x₁.length + x₂.length ≤ (pair x₁ x₂).length
  /-- Additive logarithmic-overhead constant `C` for the first argument's length. -/
  logConst : ℕ
  /-- Logarithmic length upper bound `|⟨x₁, x₂⟩| ≤ |x₁| + |x₂| + C (⌊log₂ |x₁|⌋ + 1)`. -/
  length_le_add_log (x₁ x₂ : List α) :
    (pair x₁ x₂).length ≤ x₁.length + x₂.length + logConst * (Nat.log 2 x₁.length + 1)
  /-- Right length monotonicity: increasing `|y|` does not decrease `|⟨x₁, y⟩|`. -/
  length_mono_right (x₁ : List α) {y₁ y₂ : List α} :
    y₁.length ≤ y₂.length → (pair x₁ y₁).length ≤ (pair x₁ y₂).length

namespace WordPairing

section AbstractPairing

variable {α : Type*} [Primcodable α]

/-- Joint injectivity characterization of `P.pair`. -/
theorem pair_eq_pair_iff (P : WordPairing α) {x₁ x₂ y₁ y₂ : List α} :
    P.pair x₁ x₂ = P.pair y₁ y₂ ↔ x₁ = y₁ ∧ x₂ = y₂ :=
  P.injective_pair.eq_iff

/-- Composition of `P.pair` with two computable word-valued functions is computable. -/
theorem computable_pair_comp (P : WordPairing α) {β : Type*} [Primcodable β]
    {f g : β → List α} (hf : Computable f) (hg : Computable g) :
    Computable fun b ↦ P.pair (f b) (g b) :=
  P.computable_pair.comp hf hg

/-- Unary word encoding `⟨x⟩ := ⟨x, ε⟩` obtained by pairing `x` with the empty word `[]`. -/
def encodeSingle (P : WordPairing α) (x : List α) : List α := P.pair x []

/-- Unary word encoding `P.encodeSingle` is injective. -/
theorem injective_encodeSingle (P : WordPairing α) : Function.Injective P.encodeSingle :=
  fun _ _ h ↦ (P.injective_pair h).1

@[simp, grind =]
theorem encodeSingle_eq_encodeSingle_iff (P : WordPairing α) {x₁ x₂ : List α} :
    P.encodeSingle x₁ = P.encodeSingle x₂ ↔ x₁ = x₂ :=
  P.injective_encodeSingle.eq_iff

/-- Unary word encoding `P.encodeSingle` is total computable. -/
theorem computable_encodeSingle (P : WordPairing α) : Computable P.encodeSingle :=
  P.computable_pair.comp Computable.id (Computable.const [])

/-- Lower length bound `|x| ≤ |⟨x⟩|` for `WordPairing.encodeSingle`. -/
theorem length_le_encodeSingle (P : WordPairing α) (x : List α) :
    x.length ≤ (P.encodeSingle x).length := by
  simpa [encodeSingle] using P.length_add_le x []

/-- Upper length bound `|⟨x⟩| ≤ |x| + C (⌊log₂ |x|⌋ + 1)` for `WordPairing.encodeSingle`. -/
theorem length_encodeSingle_le (P : WordPairing α) (x : List α) :
    (P.encodeSingle x).length ≤ x.length + P.logConst * (Nat.log 2 x.length + 1) := by
  simpa [encodeSingle] using P.length_le_add_log x []

/-- Right-nested encoding of a nonempty `(m + 1)`-tuple of words: a `1`-tuple returns its sole
entry `v 0`, and an `(m + 2)`-tuple recursively pairs `v 0` with the encoding of its tail. -/
def encodeNonemptyTuple (P : WordPairing α) : {m : ℕ} → (Fin (m + 1) → List α) → List α
  | 0, v => v 0
  | _ + 1, v => P.pair (v 0) (P.encodeNonemptyTuple fun i ↦ v i.succ)

@[simp, grind =]
theorem encodeNonemptyTuple_zero (P : WordPairing α) (v : Fin 1 → List α) :
    P.encodeNonemptyTuple v = v 0 := by rfl

@[simp, grind =]
theorem encodeNonemptyTuple_succ (P : WordPairing α) {m : ℕ} (v : Fin (m + 2) → List α) :
    P.encodeNonemptyTuple v = P.pair (v 0) (P.encodeNonemptyTuple fun i ↦ v i.succ) := by rfl

/-- Right-nested nonempty tuple encoding `P.encodeNonemptyTuple` is injective for every arity
`m + 1`. -/
theorem injective_encodeNonemptyTuple (P : WordPairing α) :
    ∀ {m : ℕ}, Function.Injective (P.encodeNonemptyTuple (m := m))
  | 0, _, _, h => funext fun i ↦ Fin.eq_zero i ▸ h
  | m + 1, _, _, h => by
    rw [encodeNonemptyTuple_succ, encodeNonemptyTuple_succ, P.pair_eq_pair_iff] at h
    have hsucc := P.injective_encodeNonemptyTuple (m := m) h.2
    exact funext (Fin.cases h.1 fun j ↦ congrFun hsucc j)

@[simp, grind =]
theorem encodeNonemptyTuple_eq_iff (P : WordPairing α) {m : ℕ} {v₁ v₂ : Fin (m + 1) → List α} :
    P.encodeNonemptyTuple v₁ = P.encodeNonemptyTuple v₂ ↔ v₁ = v₂ :=
  (P.injective_encodeNonemptyTuple (m := m)).eq_iff

/-- Right-nested nonempty tuple encoding `P.encodeNonemptyTuple` is total computable. -/
theorem computable_encodeNonemptyTuple (P : WordPairing α) :
    ∀ {m : ℕ}, Computable (P.encodeNonemptyTuple (m := m))
  | 0 => (Primrec.fin_app.comp Primrec.id (Primrec.const 0)).to_comp
  | m + 1 => by
    have hhead : Computable fun v : Fin (m + 2) → List α ↦ v 0 :=
      (Primrec.fin_app.comp Primrec.id (Primrec.const 0)).to_comp
    have htail : Primrec fun v : Fin (m + 2) → List α ↦ fun i : Fin (m + 1) ↦ v i.succ :=
      Primrec.fin_curry.mpr (Primrec.fin_app.comp Primrec.fst (Primrec.fin_succ.comp Primrec.snd))
    exact P.computable_pair.comp hhead
      ((P.computable_encodeNonemptyTuple (m := m)).comp htail.to_comp)

/-- Lower length bound `∑ i, |v i| ≤ |⟨v₀, …, vₘ⟩|` for Eq. (1).
-/
theorem sum_length_le_encodeNonemptyTuple (P : WordPairing α) :
    ∀ {m : ℕ} (v : Fin (m + 1) → List α),
      (∑ i : Fin (m + 1), (v i).length) ≤ (P.encodeNonemptyTuple v).length
  | 0, _ => by simp
  | _ + 1, v => by
    rw [Fin.sum_univ_succ, encodeNonemptyTuple_succ]
    exact (Nat.add_le_add_left (P.sum_length_le_encodeNonemptyTuple _) _).trans
      (P.length_add_le _ _)

/-- Upper length bound for `WordPairing.encodeNonemptyTuple` (Eq. (1)), applying `Nat.log 2`
only to the first `m` entries. -/
theorem length_encodeNonemptyTuple_le (P : WordPairing α) :
    ∀ {m : ℕ} (v : Fin (m + 1) → List α),
      (P.encodeNonemptyTuple v).length ≤
        (∑ i : Fin (m + 1), (v i).length) +
          P.logConst *
            ((∑ i : Fin (m + 1), if i.1 + 1 < m + 1 then Nat.log 2 (v i).length else 0) + m)
  | 0, _ => by simp
  | m + 1, v => by
    have hsum1 := Fin.sum_univ_succ fun i : Fin (m + 2) ↦ (v i).length
    have hsum2 := Fin.sum_univ_succ fun i : Fin (m + 2) ↦
      if i.1 + 1 < m + 2 then Nat.log 2 (v i).length else 0
    have hcond0 : ((0 : Fin (m + 2)).1 + 1 < m + 2) = True := eq_true (by simp)
    have hconds : ∀ i : Fin (m + 1), (i.succ.1 + 1 < m + 2) = (i.1 + 1 < m + 1) :=
      fun i ↦ propext (by simp [Fin.val_succ])
    rw [encodeNonemptyTuple_succ, hsum1, hsum2]
    simp only [hcond0, ↓reduceIte, hconds]
    have hpair := P.length_le_add_log (v 0) (P.encodeNonemptyTuple fun i ↦ v i.succ)
    have hih := P.length_encodeNonemptyTuple_le (m := m) (fun i ↦ v i.succ)
    set S := ∑ i : Fin (m + 1), (v i.succ).length
    set L := ∑ i : Fin (m + 1), if i.1 + 1 < m + 1 then Nat.log 2 (v i.succ).length else 0
    calc
      (P.pair (v 0) (P.encodeNonemptyTuple fun i ↦ v i.succ)).length
        ≤ (v 0).length + (S + P.logConst * (L + m)) +
            P.logConst * (Nat.log 2 (v 0).length + 1) := by omega
      _ = ((v 0).length + S) + P.logConst * ((Nat.log 2 (v 0).length + L) + (m + 1)) := by ring

/-- Encoding of an input word `x` together with a `k`-tuple of witness words `y : Fin k → List α`:
returns `⟨x⟩ = ⟨x, ε⟩` when `k = 0` and `⟨x, ⟨y₀, …, y_{k-1}⟩⟩` when `k = m + 1`. -/
def encodeTuple (P : WordPairing α) (x : List α) : {k : ℕ} → (Fin k → List α) → List α
  | 0, _ => P.encodeSingle x
  | _ + 1, y => P.pair x (P.encodeNonemptyTuple y)

@[simp, grind =]
theorem encodeTuple_zero (P : WordPairing α) (x : List α) (y : Fin 0 → List α) :
    P.encodeTuple x y = P.encodeSingle x := by rfl

@[simp, grind =]
theorem encodeTuple_succ (P : WordPairing α) {m : ℕ} (x : List α) (y : Fin (m + 1) → List α) :
    P.encodeTuple x y = P.pair x (P.encodeNonemptyTuple y) := by rfl

/-- On a `1`-tuple `y : Fin 1 → List α`, `P.encodeTuple x y` is literally `P.pair x (y 0)`. -/
theorem encodeTuple_one (P : WordPairing α) (x : List α) (y : Fin 1 → List α) :
    P.encodeTuple x y = P.pair x (y 0) := by rfl

/-- Joint injectivity characterization for `WordPairing.encodeTuple` in `(x, y)`. -/
theorem encodeTuple_eq_iff (P : WordPairing α) {k : ℕ} {x₁ x₂ : List α}
    {y₁ y₂ : Fin k → List α} :
    P.encodeTuple x₁ y₁ = P.encodeTuple x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  cases k with
  | zero => simp [Subsingleton.elim y₁ y₂]
  | succ _ => simp [P.pair_eq_pair_iff]

/-- Uncurried `WordPairing.encodeTuple` is injective on `List α × (Fin k → List α)`. -/
theorem injective_uncurry_encodeTuple (P : WordPairing α) {k : ℕ} :
    Function.Injective (fun p : List α × (Fin k → List α) ↦ P.encodeTuple p.1 p.2) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  obtain ⟨rfl, rfl⟩ := P.encodeTuple_eq_iff.mp h
  rfl

/-- `WordPairing.encodeTuple` is total computable as a binary function of `(x, y)`. -/
theorem computable_encodeTuple (P : WordPairing α) {k : ℕ} :
    Computable₂ (P.encodeTuple (k := k)) := by
  cases k with
  | zero => exact P.computable_encodeSingle.comp Computable.fst
  | succ m =>
    exact P.computable_pair.comp Computable.fst
      ((P.computable_encodeNonemptyTuple (m := m)).comp Computable.snd)

/-- Composition of `P.encodeTuple` with computable word and witness-tuple maps is computable. -/
theorem computable_encodeTuple_comp (P : WordPairing α) {β : Type*} [Primcodable β] {k : ℕ}
    {fx : β → List α} {fy : β → Fin k → List α}
    (hfx : Computable fx) (hfy : Computable fy) :
    Computable fun b ↦ P.encodeTuple (fx b) (fy b) :=
  P.computable_encodeTuple.comp hfx hfy

/-- Encoding `(x, y)` always has length at least `|⟨x⟩|`. -/
theorem length_encodeSingle_le_encodeTuple (P : WordPairing α) {k : ℕ}
    (x : List α) (y : Fin k → List α) :
    (P.encodeSingle x).length ≤ (P.encodeTuple x y).length := by
  cases k with
  | zero => exact le_rfl
  | succ _ => exact P.length_mono_right x (Nat.zero_le _)

/-- Lower length bound `|x| + ∑ i, |y i| ≤ |⟨x, y₀, …, y_{k-1}⟩|` for `WordPairing.encodeTuple`. -/
theorem length_add_sum_le_encodeTuple (P : WordPairing α) {k : ℕ}
    (x : List α) (y : Fin k → List α) :
    x.length + (∑ i : Fin k, (y i).length) ≤ (P.encodeTuple x y).length := by
  cases k with
  | zero => simpa using P.length_le_encodeSingle x
  | succ _ =>
    rw [encodeTuple_succ]
    exact (Nat.add_le_add_left (P.sum_length_le_encodeNonemptyTuple y) x.length).trans
      (P.length_add_le x _)

/-- Sharp `P.logConst` upper length bound for `WordPairing.encodeTuple`, taking `Nat.log 2` of `|x|`
and of all witness lengths strictly before the final coordinate `k - 1`. -/
theorem length_encodeTuple_le (P : WordPairing α) {k : ℕ} (x : List α) (y : Fin k → List α) :
    (P.encodeTuple x y).length ≤
      x.length + (∑ i : Fin k, (y i).length) +
        P.logConst *
          (Nat.log 2 x.length +
            (∑ i : Fin k, if i.1 + 1 < k then Nat.log 2 (y i).length else 0) + max k 1) := by
  cases k with
  | zero => simpa using P.length_encodeSingle_le x
  | succ m =>
    rw [encodeTuple_succ, Nat.max_eq_left (Nat.succ_pos m)]
    have hpair := P.length_le_add_log x (P.encodeNonemptyTuple y)
    have hih := P.length_encodeNonemptyTuple_le y
    set S := ∑ i : Fin (m + 1), (y i).length
    set L := ∑ i : Fin (m + 1), if i.1 + 1 < m + 1 then Nat.log 2 (y i).length else 0
    calc
      (P.pair x (P.encodeNonemptyTuple y)).length
        ≤ x.length + (S + P.logConst * (L + m)) + P.logConst * (Nat.log 2 x.length + 1) := by omega
      _ = x.length + S + P.logConst * (Nat.log 2 x.length + L + (m + 1)) := by ring

/-- Uniform multiplicative-constant upper bound for `WordPairing.encodeTuple` matching the
`C * (⌊log₂ |x|⌋ + ∑_{i < k - 1} ⌊log₂ |yᵢ|⌋ + 1)` envelope with `C = P.logConst * max k 1`. -/
theorem length_encodeTuple_le_mul_add_one (P : WordPairing α) {k : ℕ}
    (x : List α) (y : Fin k → List α) :
    (P.encodeTuple x y).length ≤
      x.length + (∑ i : Fin k, (y i).length) +
        (P.logConst * max k 1) *
          (Nat.log 2 x.length +
            (∑ i : Fin k, if i.1 + 1 < k then Nat.log 2 (y i).length else 0) + 1) := by
  refine (P.length_encodeTuple_le x y).trans (Nat.add_le_add_left ?_ _)
  rw [Nat.mul_assoc]
  refine Nat.mul_le_mul_left P.logConst ?_
  have hk : 1 ≤ max k 1 := le_max_right k 1
  set L := Nat.log 2 x.length + ∑ i : Fin k, if i.1 + 1 < k then Nat.log 2 (y i).length else 0
  calc
    L + max k 1 = 1 * L + max k 1 * 1 := by ring
    _ ≤ max k 1 * L + max k 1 * 1 := Nat.add_le_add_right (Nat.mul_le_mul_right L hk) _
    _ = max k 1 * (L + 1) := by ring

/-- Arity-uniform `O(log |x| + ∑_{i < k - 1} log |yᵢ| + 1)` length upper bound for
`WordPairing.encodeTuple`, with constant `C` independent of `(x, y)`. -/
theorem exists_const_length_encodeTuple_le (P : WordPairing α) (k : ℕ) :
    ∃ C : ℕ, ∀ (x : List α) (y : Fin k → List α),
      (P.encodeTuple x y).length ≤
        x.length + (∑ i : Fin k, (y i).length) +
          C * (Nat.log 2 x.length +
            (∑ i : Fin k, if i.1 + 1 < k then Nat.log 2 (y i).length else 0) + 1) :=
  ⟨P.logConst * max k 1, fun x y ↦ P.length_encodeTuple_le_mul_add_one x y⟩

end AbstractPairing

end WordPairing

/-! ### Primitive recursiveness of binary digits and base-2 logarithm -/

private def natBitsStep (p : ℕ × List Bool) : ℕ × List Bool :=
  cond (p.1 == 0) p (p.1.div2, p.1.bodd :: p.2)

private lemma natBitsStep_zero_iterate (t : ℕ) (acc : List Bool) :
    natBitsStep^[t] (0, acc) = (0, acc) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, show natBitsStep (0, acc) = (0, acc) from rfl, ih]

private lemma natBits_succ_eq (m : ℕ) :
    (m + 1).bits = (m + 1).bodd :: (m + 1).div2.bits := by
  have hlen : 0 < (m + 1).bits.length := by rw [Nat.size_eq_bits_len, Nat.size_pos]; omega
  rcases hbits : (m + 1).bits with _ | ⟨b, bs⟩
  · simp [hbits] at hlen
  · have hb : (m + 1).bodd = b := by rw [Nat.bodd_eq_bits_head, hbits]; rfl
    have hbs : (m + 1).div2.bits = bs := by rw [Nat.div2_bits_eq_tail, hbits]; rfl
    rw [hb, hbs]

private lemma nat_bits_injective : Function.Injective Nat.bits := by
  intro m n h
  induction m using Nat.binaryRec' generalizing n with
  | zero =>
    have hlen : n.size = 0 := by rw [← Nat.size_eq_bits_len, ← h, Nat.zero_bits, List.length_nil]
    exact (Nat.size_eq_zero.mp hlen).symm
  | bit b m hm ih =>
    rw [Nat.bits_append_bit m b hm] at h
    have hn : n = Nat.bit n.bodd n.div2 := (Nat.bit_bodd_div2 n).symm
    have hb : n.bodd = b := by rw [Nat.bodd_eq_bits_head, ← h]; rfl
    have hdiv : m.bits = n.div2.bits := by rw [Nat.div2_bits_eq_tail, ← h]; rfl
    rw [hn, hb, ih hdiv]

private lemma natBitsStep_iterate :
    ∀ (t m : ℕ) (acc : List Bool), m ≤ t → (natBitsStep^[t] (m, acc)).2 = m.bits.reverse ++ acc
  | 0, m, acc, hm => by obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm; simp
  | _ + 1, 0, acc, _ => by simp [natBitsStep_zero_iterate]
  | t + 1, m + 1, acc, hm => by
    rw [Function.iterate_succ_apply,
      show natBitsStep (m + 1, acc) = ((m + 1).div2, (m + 1).bodd :: acc) from rfl]
    have hdiv : (m + 1).div2 ≤ t := by rw [Nat.div2_val]; omega
    rw [natBitsStep_iterate t (m + 1).div2 ((m + 1).bodd :: acc) hdiv, natBits_succ_eq]; simp

private lemma primrec_nat_bits : Primrec Nat.bits := by
  have hstep : Primrec natBitsStep :=
    Primrec.cond (Primrec.beq.comp Primrec.fst (Primrec.const 0)) Primrec.id
      (Primrec.pair (Primrec.nat_div2.comp Primrec.fst)
        (Primrec.list_cons.comp (Primrec.nat_bodd.comp Primrec.fst) Primrec.snd))
  have hiter : Primrec fun n : ℕ ↦ (natBitsStep^[n] (n, [])).2.reverse :=
    Primrec.list_reverse.comp (Primrec.snd.comp
      (Primrec.nat_iterate Primrec.id (Primrec.pair Primrec.id (Primrec.const []))
        (hstep.comp Primrec.snd)))
  exact hiter.of_eq fun n ↦ by
    rw [natBitsStep_iterate n n [] le_rfl, List.append_nil, List.reverse_reverse]

private lemma nat_log_two_eq_bits_length_sub_one (n : ℕ) :
    Nat.log 2 n = (Nat.bits n).length - 1 := by
  rw [Nat.size_eq_bits_len]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hle := Nat.size_le.mpr (Nat.lt_pow_succ_log_self Nat.one_lt_two n)
    have hlt := Nat.lt_size.mpr (Nat.pow_log_le_self 2 hn)
    omega

private lemma primrec_nat_log_two : Primrec (Nat.log 2) :=
  (Primrec.pred.comp (Primrec.list_length.comp primrec_nat_bits)).of_eq fun n ↦ by
    simp [nat_log_two_eq_bits_length_sub_one]

/-! ### Canonical doubled-bit binary length-prefix word pairing and explicit decoders -/

section CanonicalWordPairing

variable (α : Type*) [Fintype α] [Primcodable α] [Nontrivial α]

private def stdCodeSet : Finset ℕ :=
  ((Finset.univ : Finset α).val.map (@Encodable.encode α _)).toFinset

omit [Nontrivial α] in
private lemma mem_stdCodeSet_iff {c : ℕ} :
    c ∈ stdCodeSet α ↔ ∃ a : α, Encodable.encode a = c := by simp [stdCodeSet]

private lemma stdCodeSet_nonempty : (stdCodeSet α).Nonempty :=
  let ⟨a⟩ := (inferInstance : Nonempty α)
  ⟨Encodable.encode a, (mem_stdCodeSet_iff α).mpr ⟨a, rfl⟩⟩

omit [Nontrivial α] in
private lemma isSome_decode_of_mem_stdCodeSet {c : ℕ} (hc : c ∈ stdCodeSet α) :
    (@Encodable.decode α _ c).isSome = true := by
  obtain ⟨a, rfl⟩ := (mem_stdCodeSet_iff α).mp hc; simp

/-- The `Encodable.encode`-minimal symbol of a finite non-unary alphabet `α`. -/
def stdSym0 : α :=
  (@Encodable.decode α _ ((stdCodeSet α).min' (stdCodeSet_nonempty α))).get
    (isSome_decode_of_mem_stdCodeSet α (Finset.min'_mem _ _))

private lemma encode_stdSym0_eq_min' :
    Encodable.encode (stdSym0 α) = (stdCodeSet α).min' (stdCodeSet_nonempty α) := by
  obtain ⟨a, ha⟩ :=
    (mem_stdCodeSet_iff α).mp (Finset.min'_mem (stdCodeSet α) (stdCodeSet_nonempty α))
  simp [stdSym0, ← ha]

/-- `stdSym0 α` has the smallest `Encodable.encode` value among all symbols of `α`. -/
theorem encode_stdSym0_le (a : α) : Encodable.encode (stdSym0 α) ≤ Encodable.encode a := by
  rw [encode_stdSym0_eq_min']; exact Finset.min'_le _ _ ((mem_stdCodeSet_iff α).mpr ⟨a, rfl⟩)

private lemma stdCodeSet_erase_nonempty :
    ((stdCodeSet α).erase (Encodable.encode (stdSym0 α))).Nonempty := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  by_cases ha : a = stdSym0 α
  · exact ⟨Encodable.encode b, Finset.mem_erase.mpr
      ⟨ha ▸ Encodable.encode_injective.ne hab.symm, (mem_stdCodeSet_iff α).mpr ⟨b, rfl⟩⟩⟩
  · exact ⟨Encodable.encode a, Finset.mem_erase.mpr
      ⟨Encodable.encode_injective.ne ha, (mem_stdCodeSet_iff α).mpr ⟨a, rfl⟩⟩⟩

/-- The `Encodable.encode`-minimal symbol of `α` distinct from `stdSym0 α`. -/
def stdSym1 : α :=
  let c₁ := ((stdCodeSet α).erase (Encodable.encode (stdSym0 α))).min' (stdCodeSet_erase_nonempty α)
  (@Encodable.decode α _ c₁).get
    (isSome_decode_of_mem_stdCodeSet α
      (Finset.mem_of_mem_erase (Finset.min'_mem _ (stdCodeSet_erase_nonempty α))))

private lemma encode_stdSym1_eq_min' :
    Encodable.encode (stdSym1 α) =
      ((stdCodeSet α).erase (Encodable.encode (stdSym0 α))).min'
        (stdCodeSet_erase_nonempty α) := by
  set c₁ := ((stdCodeSet α).erase (Encodable.encode (stdSym0 α))).min' (stdCodeSet_erase_nonempty α)
  obtain ⟨a, ha⟩ := (mem_stdCodeSet_iff α).mp
    (Finset.mem_of_mem_erase (Finset.min'_mem _ (stdCodeSet_erase_nonempty α)))
  simp [stdSym1, c₁, ← ha]

/-- `stdSym0 α` and `stdSym1 α` are distinct symbols of `α`. -/
theorem stdSym0_ne_stdSym1 : stdSym0 α ≠ stdSym1 α := fun h ↦ by
  have hmem := Finset.min'_mem ((stdCodeSet α).erase (Encodable.encode (stdSym0 α)))
    (stdCodeSet_erase_nonempty α)
  rw [← encode_stdSym1_eq_min', ← h] at hmem
  exact (Finset.mem_erase.mp hmem).1 rfl

/-- On `Bool`, `stdSym0 Bool = false`. -/
@[simp]
theorem stdSym0_bool : stdSym0 Bool = false := by
  have hle := encode_stdSym0_le Bool false
  cases h : stdSym0 Bool
  · rfl
  · rw [h] at hle
    have hf : Encodable.encode false = 0 := rfl
    have ht : Encodable.encode true = 1 := rfl
    omega

/-- On `Bool`, `stdSym1 Bool = true`. -/
@[simp]
theorem stdSym1_bool : stdSym1 Bool = true := by
  have hne := stdSym0_ne_stdSym1 Bool
  rw [stdSym0_bool] at hne
  cases h : stdSym1 Bool
  · exact absurd h.symm hne
  · rfl

/-- `stdSym1 α` has strictly larger `Encodable.encode` value than `stdSym0 α`. -/
theorem encode_stdSym0_lt_encode_stdSym1 :
    Encodable.encode (stdSym0 α) < Encodable.encode (stdSym1 α) :=
  lt_of_le_of_ne (encode_stdSym0_le α (stdSym1 α))
    (Encodable.encode_injective.ne (stdSym0_ne_stdSym1 α))

/-- `stdSym1 α` minimizes `Encodable.encode` over all symbols `a ≠ stdSym0 α`. -/
theorem encode_stdSym1_le_of_ne {a : α} (ha : a ≠ stdSym0 α) :
    Encodable.encode (stdSym1 α) ≤ Encodable.encode a := by
  rw [encode_stdSym1_eq_min']
  exact Finset.min'_le _ _ (Finset.mem_erase.mpr
    ⟨Encodable.encode_injective.ne ha, (mem_stdCodeSet_iff α).mpr ⟨a, rfl⟩⟩)

private def encodeBitsHeader (bs : List Bool) : List α :=
  bs.foldr (fun b acc ↦ cond b (stdSym1 α :: stdSym1 α :: acc) (stdSym0 α :: stdSym0 α :: acc))
    [stdSym0 α, stdSym1 α]

@[simp] private lemma encodeBitsHeader_nil : encodeBitsHeader α [] = [stdSym0 α, stdSym1 α] := rfl
@[simp] private lemma encodeBitsHeader_cons_false (bs : List Bool) :
    encodeBitsHeader α (false :: bs) = stdSym0 α :: stdSym0 α :: encodeBitsHeader α bs := rfl
@[simp] private lemma encodeBitsHeader_cons_true (bs : List Bool) :
    encodeBitsHeader α (true :: bs) = stdSym1 α :: stdSym1 α :: encodeBitsHeader α bs := rfl

private lemma length_encodeBitsHeader (bs : List Bool) :
    (encodeBitsHeader α bs).length = 2 * bs.length + 2 := by
  induction bs with
  | nil => rfl
  | cons b _ _ =>
    cases b <;>
      simp only [encodeBitsHeader_cons_false, encodeBitsHeader_cons_true, List.length_cons] <;>
      omega

private lemma encodeBitsHeader_append_inj :
    ∀ {bs₁ bs₂ : List Bool} {u₁ u₂ : List α},
      encodeBitsHeader α bs₁ ++ u₁ = encodeBitsHeader α bs₂ ++ u₂ → bs₁ = bs₂ ∧ u₁ = u₂
  | [], [], _, _, h => by
    simp only [encodeBitsHeader_nil, List.cons_append, List.nil_append, List.cons.injEq] at h
    exact ⟨rfl, h.2.2⟩
  | [], b₂ :: _, _, _, h => by
    cases b₂ <;>
      simp only [encodeBitsHeader_nil, encodeBitsHeader_cons_false, encodeBitsHeader_cons_true,
        List.cons_append, List.nil_append, List.cons.injEq] at h
    · exact absurd h.2.1.symm (stdSym0_ne_stdSym1 α)
    · exact absurd h.1 (stdSym0_ne_stdSym1 α)
  | b₁ :: _, [], _, _, h => by
    cases b₁ <;>
      simp only [encodeBitsHeader_nil, encodeBitsHeader_cons_false, encodeBitsHeader_cons_true,
        List.cons_append, List.nil_append, List.cons.injEq] at h
    · exact absurd h.2.1 (stdSym0_ne_stdSym1 α)
    · exact absurd h.1.symm (stdSym0_ne_stdSym1 α)
  | b₁ :: _, b₂ :: _, _, _, h => by
    cases b₁ <;> cases b₂ <;>
      simp only [encodeBitsHeader_cons_false, encodeBitsHeader_cons_true,
        List.cons_append, List.cons.injEq] at h
    · obtain ⟨rfl, rfl⟩ := encodeBitsHeader_append_inj h.2.2; exact ⟨rfl, rfl⟩
    · exact absurd h.1 (stdSym0_ne_stdSym1 α)
    · exact absurd h.1.symm (stdSym0_ne_stdSym1 α)
    · obtain ⟨rfl, rfl⟩ := encodeBitsHeader_append_inj h.2.2; exact ⟨rfl, rfl⟩

private def stdHeader (n : ℕ) : List α := encodeBitsHeader α (Nat.bits n)

private lemma primrec_stdHeader : Primrec (stdHeader α) := by
  have hstep : Primrec₂ fun (_ : ℕ) (bs : Bool × List α) ↦
      cond bs.1 (stdSym1 α :: stdSym1 α :: bs.2) (stdSym0 α :: stdSym0 α :: bs.2) :=
    (Primrec.cond (Primrec.fst.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.const (stdSym1 α))
        (Primrec.list_cons.comp (Primrec.const (stdSym1 α)) (Primrec.snd.comp Primrec.snd)))
      (Primrec.list_cons.comp (Primrec.const (stdSym0 α))
        (Primrec.list_cons.comp (Primrec.const (stdSym0 α)) (Primrec.snd.comp Primrec.snd)))).to₂
  exact (Primrec.list_foldr primrec_nat_bits (Primrec.const [stdSym0 α, stdSym1 α]) hstep).of_eq
    fun _ ↦ rfl

private def stdPair (x₁ x₂ : List α) : List α := stdHeader α x₁.length ++ (x₁ ++ x₂)

private lemma primrec₂_stdPair : Primrec₂ (stdPair α) :=
  Primrec.list_append.comp ((primrec_stdHeader α).comp (Primrec.list_length.comp Primrec.fst))
    (Primrec.list_append.comp Primrec.fst Primrec.snd)

private lemma length_stdPair_eq (x₁ x₂ : List α) :
    (stdPair α x₁ x₂).length = x₁.length + x₂.length + 2 * (Nat.bits x₁.length).length + 2 := by
  simp only [stdPair, stdHeader, List.length_append, length_encodeBitsHeader]; omega

private lemma injective2_stdPair : Function.Injective2 (stdPair α) := fun _ _ _ _ h ↦
  let ⟨hbits, happ⟩ := encodeBitsHeader_append_inj α h
  List.append_inj happ (nat_bits_injective hbits)

/-- Canonical standard word pairing on `List α` over a finite non-unary alphabet `α`: encodes
`|x₁|` via `Nat.bits |x₁|` with doubled bits (`false ↦ [s₀, s₀]`, `true ↦ [s₁, s₁]`) and delimiter
`[s₀, s₁]` followed by `x₁ ++ x₂`, with logarithmic-overhead constant `logConst = 4`. -/
def stdWordPairing : WordPairing α where
  pair := stdPair α
  computable_pair := (primrec₂_stdPair α).to_comp
  injective_pair := injective2_stdPair α
  length_add_le x₁ x₂ := by rw [length_stdPair_eq]; omega
  logConst := 4
  length_le_add_log x₁ x₂ := by
    rw [length_stdPair_eq, Nat.size_eq_bits_len]
    have := Nat.size_le.mpr (Nat.lt_pow_succ_log_self Nat.one_lt_two x₁.length)
    omega
  length_mono_right x₁ _ _ hy := by rw [length_stdPair_eq, length_stdPair_eq]; omega

section Decoders

variable {α}

@[simp, grind =]
theorem stdWordPairing_logConst : (stdWordPairing α).logConst = 4 := by rfl

/-- Exact output-length formula `|⟨x₁, x₂⟩| = |x₁| + |x₂| + 2 |bits(|x₁|)| + 2` for
`stdWordPairing`. -/
@[simp, grind =]
theorem length_stdWordPairing_pair (x₁ x₂ : List α) :
    ((stdWordPairing α).pair x₁ x₂).length =
      x₁.length + x₂.length + 2 * (Nat.bits x₁.length).length + 2 :=
  length_stdPair_eq α x₁ x₂

/-- Exact output-length formula `|⟨x⟩| = |x| + 2 |bits(|x|)| + 2` for unary `encodeSingle` under
`stdWordPairing`. -/
@[simp]
theorem length_stdWordPairing_encodeSingle (x : List α) :
    ((stdWordPairing α).encodeSingle x).length =
      x.length + 2 * (Nat.bits x.length).length + 2 := by
  simp [WordPairing.encodeSingle]

/-- The unary encoding `⟨ε⟩` of the empty word under `stdWordPairing` has exact length `2`. -/
theorem length_stdWordPairing_encodeSingle_nil :
    ((stdWordPairing α).encodeSingle []).length = 2 := by
  simp

/-- `(stdWordPairing α).pair` is primitive recursive. -/
theorem primrec₂_stdWordPairing_pair : Primrec₂ (stdWordPairing α).pair := primrec₂_stdPair α

/-- `(stdWordPairing α).encodeSingle` is primitive recursive. -/
theorem primrec_stdWordPairing_encodeSingle : Primrec (stdWordPairing α).encodeSingle :=
  primrec₂_stdWordPairing_pair.comp Primrec.id (Primrec.const [])

/-- Explicit binary representation of `(stdWordPairing Bool).pair x₁ x₂`: each bit of `|x₁|` is
doubled, terminated by `[false, true]`, and followed by `x₁ ++ x₂`. -/
theorem stdWordPairing_pair_bool (x₁ x₂ : List Bool) :
    (stdWordPairing Bool).pair x₁ x₂ =
      (Nat.bits x₁.length).foldr
        (fun b acc ↦ cond b (true :: true :: acc) (false :: false :: acc))
        [false, true] ++ (x₁ ++ x₂) := by
  simp only [stdWordPairing, stdPair, stdHeader, encodeBitsHeader, stdSym0_bool, stdSym1_bool]

private def stdPairCand (z : List α) (n : ℕ) : List α × List α :=
  let rest := z.drop (stdHeader α n).length
  (rest.take n, rest.drop n)

private def stdPairCandOk (z : List α) (n : ℕ) : Bool :=
  (Encodable.encode ((stdWordPairing α).pair (stdPairCand z n).1 (stdPairCand z n).2) ==
    Encodable.encode z) && ((stdPairCand z n).1.length == n)

/-- Explicit partial inverse decoder for `(stdWordPairing α).pair`: returns `some (x₁, x₂)` when
`z` is the canonical doubled-bit pairing of `x₁` and `x₂`, and `none` otherwise. -/
def decodeStdPair? (z : List α) : Option (List α × List α) :=
  ((List.range (z.length + 1)).find? (stdPairCandOk z)).map (stdPairCand z)

private lemma primrec₂_stdPairCand : Primrec₂ (stdPairCand (α := α)) := by
  have hrest : Primrec fun p : List α × ℕ ↦ p.1.drop (stdHeader α p.2).length :=
    Primrec.list_drop.comp (Primrec.list_length.comp ((primrec_stdHeader α).comp Primrec.snd))
      Primrec.fst
  exact Primrec.pair (Primrec.list_take.comp Primrec.snd hrest)
    (Primrec.list_drop.comp Primrec.snd hrest)

private lemma primrec₂_stdPairCandOk : Primrec₂ (stdPairCandOk (α := α)) := by
  have hpair : Primrec fun p : List α × ℕ ↦
      (stdWordPairing α).pair (stdPairCand p.1 p.2).1 (stdPairCand p.1 p.2).2 :=
    primrec₂_stdWordPairing_pair.comp
      (Primrec.fst.comp primrec₂_stdPairCand) (Primrec.snd.comp primrec₂_stdPairCand)
  have heq1 : Primrec fun p : List α × ℕ ↦
      Encodable.encode ((stdWordPairing α).pair (stdPairCand p.1 p.2).1 (stdPairCand p.1 p.2).2) ==
        Encodable.encode p.1 :=
    Primrec.beq.comp (Primrec.encode.comp hpair) (Primrec.encode.comp Primrec.fst)
  have heq2 : Primrec fun p : List α × ℕ ↦ (stdPairCand p.1 p.2).1.length == p.2 :=
    Primrec.beq.comp (Primrec.list_length.comp (Primrec.fst.comp primrec₂_stdPairCand)) Primrec.snd
  exact (Primrec.dom_bool₂ (· && ·)).comp heq1 heq2

/-- `decodeStdPair?` is primitive recursive. -/
theorem primrec_decodeStdPair? : Primrec (decodeStdPair? (α := α)) :=
  Primrec.option_map
    (Primrec.list_find? (Primrec.list_range.comp (Primrec.succ.comp Primrec.list_length))
      primrec₂_stdPairCandOk)
    (primrec₂_stdPairCand.comp Primrec.fst Primrec.snd).to₂

/-- `decodeStdPair?` is total computable. -/
theorem computable_decodeStdPair? : Computable (decodeStdPair? (α := α)) :=
  primrec_decodeStdPair?.to_comp

private lemma stdPairCandOk_eq_true_iff {z : List α} {n : ℕ} :
    stdPairCandOk z n = true ↔
      (stdWordPairing α).pair (stdPairCand z n).1 (stdPairCand z n).2 = z ∧
        (stdPairCand z n).1.length = n := by
  simp [stdPairCandOk, Encodable.encode_inj]

private lemma stdPairCand_pair (x₁ x₂ : List α) :
    stdPairCand ((stdWordPairing α).pair x₁ x₂) x₁.length = (x₁, x₂) := by
  change (let rest := (stdHeader α x₁.length ++ (x₁ ++ x₂)).drop (stdHeader α x₁.length).length
    (rest.take x₁.length, rest.drop x₁.length)) = (x₁, x₂)
  simp

/-- Exact round-trip characterization for `decodeStdPair?`. -/
theorem decodeStdPair?_eq_some_iff {z : List α} {p : List α × List α} :
    decodeStdPair? z = some p ↔ (stdWordPairing α).pair p.1 p.2 = z := by
  rcases p with ⟨x₁, x₂⟩
  constructor
  · intro h
    simp only [decodeStdPair?, Option.map_eq_some_iff, List.find?_eq_some_iff_append] at h
    obtain ⟨n, ⟨⟨hokeq, _, _, _⟩, hcand⟩⟩ := h
    exact hcand ▸ (stdPairCandOk_eq_true_iff.mp hokeq).1
  · rintro rfl
    have hcand := stdPairCand_pair x₁ x₂
    have hok : stdPairCandOk ((stdWordPairing α).pair x₁ x₂) x₁.length = true := by
      rw [stdPairCandOk_eq_true_iff, hcand]; exact ⟨rfl, rfl⟩
    have hle : x₁.length ≤ ((stdWordPairing α).pair x₁ x₂).length := by
      have := (stdWordPairing α).length_add_le x₁ x₂; omega
    simp only [decodeStdPair?, Option.map_eq_some_iff, List.find?_range_eq_some,
      List.mem_range, Nat.lt_succ_iff, Bool.not_eq_true']
    refine ⟨x₁.length, ⟨hok, hle, fun j hj ↦ ?_⟩, hcand⟩
    by_contra hjtrue
    rw [Bool.not_eq_false] at hjtrue
    obtain ⟨hpm, hlm⟩ := stdPairCandOk_eq_true_iff.mp hjtrue
    rw [((stdWordPairing α).pair_eq_pair_iff.mp hpm).1] at hlm; omega

@[simp, grind =]
theorem decodeStdPair?_pair (x₁ x₂ : List α) :
    decodeStdPair? ((stdWordPairing α).pair x₁ x₂) = some (x₁, x₂) :=
  decodeStdPair?_eq_some_iff.mpr rfl

/-- Auxiliary decoder for `(stdWordPairing α).encodeNonemptyTuple (m := m)` producing a list of
`m + 1` words. -/
def decodeStdNonemptyTupleList? : ℕ → List α → Option (List (List α))
  | 0, w => some [w]
  | m + 1, w =>
    (decodeStdPair? w).bind fun p ↦ (decodeStdNonemptyTupleList? m p.2).map (p.1 :: ·)

@[simp, grind =]
theorem decodeStdNonemptyTupleList?_zero (w : List α) :
    decodeStdNonemptyTupleList? 0 w = some [w] := by rfl

@[simp, grind =]
theorem decodeStdNonemptyTupleList?_succ (m : ℕ) (w : List α) :
    decodeStdNonemptyTupleList? (m + 1) w =
      (decodeStdPair? w).bind fun p ↦ (decodeStdNonemptyTupleList? m p.2).map (p.1 :: ·) := by rfl

/-- Explicit `(k + 1)`-ary tuple-list decoder for `(stdWordPairing α).encodeTuple`: given arity
`k : ℕ` and word `z : List α`, returns `some (x, [y₀, …, y_{k-1}])` when `z` is the canonical
encoding of `(x, y)` and `none` otherwise. -/
def decodeStdTupleList? : ℕ → List α → Option (List α × List (List α))
  | 0, z => (decodeStdPair? z).bind fun p ↦ if p.2.length = 0 then some (p.1, []) else none
  | m + 1, z =>
    (decodeStdPair? z).bind fun p ↦ (decodeStdNonemptyTupleList? m p.2).map fun ys ↦ (p.1, ys)

@[simp, grind =]
theorem decodeStdTupleList?_zero (z : List α) :
    decodeStdTupleList? 0 z =
      (decodeStdPair? z).bind fun p ↦ if p.2.length = 0 then some (p.1, []) else none := by rfl

@[simp, grind =]
theorem decodeStdTupleList?_succ (m : ℕ) (z : List α) :
    decodeStdTupleList? (m + 1) z =
      (decodeStdPair? z).bind fun p ↦
        (decodeStdNonemptyTupleList? m p.2).map fun ys ↦ (p.1, ys) := by rfl

private def decodeTupleIterStep
    (st : Option (List (List α) × List α)) : Option (List (List α) × List α) :=
  st.bind fun q ↦ (decodeStdPair? q.2).map fun p ↦ (p.1 :: q.1, p.2)

private lemma decodeTupleIterStep_none :
    ∀ m : ℕ, (decodeTupleIterStep (α := α))^[m] none = none
  | 0 => rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply, show decodeTupleIterStep (α := α) none = none from rfl,
      decodeTupleIterStep_none m]

private lemma decodeTupleIterStep_some :
    ∀ (m : ℕ) (acc : List (List α)) (w : List α),
      ((decodeTupleIterStep (α := α))^[m] (some (acc, w))).map (fun q ↦ (q.2 :: q.1).reverse) =
        (decodeStdNonemptyTupleList? m w).map (acc.reverse ++ ·)
  | 0, _, _ => by simp
  | m + 1, acc, w => by
    rw [Function.iterate_succ_apply, decodeStdNonemptyTupleList?_succ]
    rcases hdec : decodeStdPair? w with _ | ⟨v₀, rest⟩
    · simp [decodeTupleIterStep, hdec, decodeTupleIterStep_none]
    · simp only [decodeTupleIterStep, Option.bind_some, hdec, Option.map_some]
      rw [decodeTupleIterStep_some m (v₀ :: acc) rest]
      rcases decodeStdNonemptyTupleList? m rest with _ | ys <;> simp

private lemma primrec₂_decodeStdNonemptyTupleList? :
    Primrec₂ (decodeStdNonemptyTupleList? (α := α)) := by
  have hstep : Primrec (decodeTupleIterStep (α := α)) :=
    Primrec.option_bind Primrec.id
      (Primrec.option_map (primrec_decodeStdPair?.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.pair
          (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.snd.comp Primrec.snd)).to₂).to₂
  have hinit : Primrec fun p : ℕ × List α ↦ (some ([], p.2) : Option (List (List α) × List α)) :=
    Primrec.option_some.comp (Primrec.pair (Primrec.const []) Primrec.snd)
  have hiter : Primrec fun p : ℕ × List α ↦
      (decodeTupleIterStep (α := α))^[p.1] (some ([], p.2)) :=
    Primrec.nat_iterate Primrec.fst hinit (hstep.comp Primrec.snd)
  have hfin : Primrec fun q : List (List α) × List α ↦ (q.2 :: q.1).reverse :=
    Primrec.list_reverse.comp (Primrec.list_cons.comp Primrec.snd Primrec.fst)
  exact (Primrec.option_map₁ hfin |>.comp hiter).of_eq fun ⟨m, w⟩ ↦ by
    simpa using decodeTupleIterStep_some m [] w

/-- `decodeStdTupleList?` is primitive recursive uniformly in `(k, z)`. -/
theorem primrec₂_decodeStdTupleList? : Primrec₂ (decodeStdTupleList? (α := α)) := by
  have hinner : Primrec fun p : List α × List α ↦
      if p.2.length = 0 then some (p.1, ([] : List (List α))) else none :=
    Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 0))
      (Primrec.option_some.comp (Primrec.pair Primrec.fst (Primrec.const ([] : List (List α)))))
      (Primrec.const (none : Option (List α × List (List α))))
  have hzero : Primrec fun z : List α ↦ decodeStdTupleList? 0 z :=
    Primrec.option_bind primrec_decodeStdPair? (hinner.comp Primrec.snd).to₂
  have hsucc : Primrec₂ fun (m : ℕ) (z : List α) ↦ decodeStdTupleList? (m + 1) z :=
    Primrec.option_bind (primrec_decodeStdPair?.comp Primrec.snd)
      (Primrec.option_map
        (primrec₂_decodeStdNonemptyTupleList?.comp
          (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂).to₂
  exact (Primrec.nat_casesOn Primrec.fst (hzero.comp Primrec.snd)
    (hsucc.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).of_eq fun ⟨k, _⟩ ↦ by
    cases k <;> rfl

/-- `decodeStdTupleList?` is total computable uniformly in `(k, z)`. -/
theorem computable₂_decodeStdTupleList? : Computable₂ (decodeStdTupleList? (α := α)) :=
  primrec₂_decodeStdTupleList?.to_comp

/-- For any fixed arity `k : ℕ`, `decodeStdTupleList? k` is primitive recursive. -/
theorem primrec_decodeStdTupleList? (k : ℕ) : Primrec (decodeStdTupleList? (α := α) k) :=
  primrec₂_decodeStdTupleList?.comp (Primrec.const k) Primrec.id

/-- For any fixed arity `k : ℕ`, `decodeStdTupleList? k` is total computable. -/
theorem computable_decodeStdTupleList? (k : ℕ) : Computable (decodeStdTupleList? (α := α) k) :=
  (primrec_decodeStdTupleList? k).to_comp

private lemma length_of_decodeStdNonemptyTupleList?_eq_some :
    ∀ {m : ℕ} {w : List α} {ys : List (List α)},
      decodeStdNonemptyTupleList? m w = some ys → ys.length = m + 1
  | 0, _, _, h => by
    simp only [decodeStdNonemptyTupleList?_zero, Option.some.injEq] at h; subst h; rfl
  | _ + 1, _, _, h => by
    simp only [decodeStdNonemptyTupleList?_succ, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at h
    obtain ⟨⟨_, _⟩, _, _, hrec, rfl⟩ := h
    simp [length_of_decodeStdNonemptyTupleList?_eq_some hrec]

/-- Any witness list produced by `decodeStdTupleList? k z = some (x, ys)` has length `k`. -/
theorem length_snd_of_decodeStdTupleList?_eq_some {k : ℕ} {z x : List α} {ys : List (List α)}
    (h : decodeStdTupleList? k z = some (x, ys)) : ys.length = k := by
  cases k with
  | zero =>
    simp only [decodeStdTupleList?_zero, Option.bind_eq_some_iff] at h
    obtain ⟨p, _, hp⟩ := h
    split_ifs at hp
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    rw [← hp.2]; rfl
  | succ _ =>
    simp only [decodeStdTupleList?_succ, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, _⟩, _, _, hrec, heq⟩ := h
    exact (Prod.mk.inj heq).2 ▸ length_of_decodeStdNonemptyTupleList?_eq_some hrec

private lemma decodeStdNonemptyTupleList?_eq_some_ofFn_iff :
    ∀ {m : ℕ} (y : Fin (m + 1) → List α) (w : List α),
      decodeStdNonemptyTupleList? m w = some (List.ofFn y) ↔
        (stdWordPairing α).encodeNonemptyTuple y = w
  | 0, _, _ => by simp [eq_comm]
  | _ + 1, y, w => by
    rw [List.ofFn_succ, decodeStdNonemptyTupleList?_succ, WordPairing.encodeNonemptyTuple_succ]
    constructor
    · intro h
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨⟨_, rest⟩, hw, _, hrec, hcons⟩ := h
      obtain ⟨rfl, rfl⟩ := List.cons.inj hcons
      rw [(decodeStdNonemptyTupleList?_eq_some_ofFn_iff (fun i ↦ y i.succ) rest).mp hrec]
      exact decodeStdPair?_eq_some_iff.mp hw
    · rintro rfl
      simp [decodeStdPair?_pair,
        (decodeStdNonemptyTupleList?_eq_some_ofFn_iff (fun i ↦ y i.succ) _).mpr rfl]

/-- Exact round-trip characterization between `decodeStdTupleList? k` and
`(stdWordPairing α).encodeTuple`. -/
theorem decodeStdTupleList?_eq_some_ofFn_iff {k : ℕ} {z x : List α} {y : Fin k → List α} :
    decodeStdTupleList? k z = some (x, List.ofFn y) ↔
      (stdWordPairing α).encodeTuple x y = z := by
  cases k with
  | zero =>
    constructor
    · intro h
      simp only [decodeStdTupleList?_zero, List.ofFn_zero, Option.bind_eq_some_iff] at h
      obtain ⟨⟨x', rest⟩, hz, hrest⟩ := h
      split_ifs at hrest with hlen
      simp only [Option.some.injEq, Prod.mk.injEq] at hrest
      obtain ⟨rfl, _⟩ := hrest
      dsimp only at hlen
      rw [List.length_eq_zero_iff.mp hlen] at hz
      exact decodeStdPair?_eq_some_iff.mp hz
    · rintro rfl; simp [WordPairing.encodeTuple_zero, WordPairing.encodeSingle]
  | succ _ =>
    constructor
    · intro h
      simp only [decodeStdTupleList?_succ, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨⟨_, rest⟩, hz, _, hrec, heq⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [WordPairing.encodeTuple_succ,
        (decodeStdNonemptyTupleList?_eq_some_ofFn_iff y rest).mp hrec]
      exact decodeStdPair?_eq_some_iff.mp hz
    · rintro rfl
      simp [WordPairing.encodeTuple_succ, decodeStdPair?_pair,
        (decodeStdNonemptyTupleList?_eq_some_ofFn_iff y _).mpr rfl]

@[simp, grind =]
theorem decodeStdTupleList?_encodeTuple {k : ℕ} (x : List α) (y : Fin k → List α) :
    decodeStdTupleList? k ((stdWordPairing α).encodeTuple x y) = some (x, List.ofFn y) :=
  decodeStdTupleList?_eq_some_ofFn_iff.mpr rfl

/-! ### Off-locus words outside the range of `stdWordPairing` -/

/-- No output of `(stdWordPairing α).pair` begins with the prefix `[stdSym1 α, stdSym0 α]`. -/
theorem stdWordPairing_pair_ne_cons_stdSym1_stdSym0 (x₁ x₂ rest : List α) :
    (stdWordPairing α).pair x₁ x₂ ≠ stdSym1 α :: stdSym0 α :: rest := by
  change encodeBitsHeader α (Nat.bits x₁.length) ++ (x₁ ++ x₂) ≠ stdSym1 α :: stdSym0 α :: rest
  rcases Nat.bits x₁.length with _ | ⟨b, _⟩
  · simp [stdSym0_ne_stdSym1 α]
  · cases b <;> simp [stdSym0_ne_stdSym1 α, (stdSym0_ne_stdSym1 α).symm]

/-- `decodeStdPair?` rejects every word beginning with `[stdSym1 α, stdSym0 α]`. -/
@[simp]
theorem decodeStdPair?_cons_stdSym1_stdSym0 (rest : List α) :
    decodeStdPair? (stdSym1 α :: stdSym0 α :: rest) = none := by
  cases h : decodeStdPair? (stdSym1 α :: stdSym0 α :: rest) with
  | none => rfl
  | some p =>
    exact absurd (decodeStdPair?_eq_some_iff.mp h)
      (stdWordPairing_pair_ne_cons_stdSym1_stdSym0 p.1 p.2 rest)

/-- Words starting with `[stdSym1 α, stdSym0 α]` never lie in the binary range of
`(stdWordPairing α).pair`, so the complement of its range is infinite. -/
theorem infinite_compl_range_stdWordPairing_pair :
    (Set.range (fun p : List α × List α ↦ (stdWordPairing α).pair p.1 p.2))ᶜ.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun m : ℕ ↦ stdSym1 α :: stdSym0 α :: List.replicate m (stdSym0 α)) ?_ ?_
  · intro m₁ m₂ h
    have hlen := congrArg List.length h
    simp only [List.length_cons, List.length_replicate] at hlen; omega
  · rintro _ ⟨⟨x₁, x₂⟩, hp⟩
    exact stdWordPairing_pair_ne_cons_stdSym1_stdSym0 x₁ x₂ _ hp

/-- For every witness arity `k : ℕ`, infinitely many words over `α` lie outside the range of
`(stdWordPairing α).encodeTuple`. -/
theorem infinite_compl_range_stdWordPairing_encodeTuple (k : ℕ) :
    (Set.range (fun p : List α × (Fin k → List α) ↦
      (stdWordPairing α).encodeTuple p.1 p.2))ᶜ.Infinite := by
  refine infinite_compl_range_stdWordPairing_pair.mono ?_
  rw [Set.compl_subset_compl]
  rintro _ ⟨⟨x, y⟩, rfl⟩
  cases k with
  | zero => exact ⟨(x, []), rfl⟩
  | succ _ => exact ⟨(x, (stdWordPairing α).encodeNonemptyTuple y), rfl⟩

end Decoders

end CanonicalWordPairing

/-! ### Acceptable collections of total computable functions (Definition 2.1) -/

/-- Conditions (a)--(b) of Definition 2.1: a countable indexed family `F : ℕ → ℕ → ℕ` that is
uniformly total computable (`Computable₂ F`) and almost-everywhere ordered in its index
(`i ≤ j → F i ≤ᶠ[Filter.atTop] F j`). -/
structure IsMonotoneFuncSeq (F : ℕ → ℕ → ℕ) : Prop where
  /-- Condition (a): uniform total computability of `(i, n) ↦ F i n`. -/
  computable : Computable₂ F
  /-- Condition (b): almost-everywhere ordering `F i ≤ᶠ[Filter.atTop] F j` for `i ≤ j`. -/
  eventually_le ⦃i j : ℕ⦄ : i ≤ j → F i ≤ᶠ[Filter.atTop] F j

/-- Equivalence characterization of `IsMonotoneFuncSeq`. -/
@[grind =]
theorem isMonotoneFuncSeq_iff {F : ℕ → ℕ → ℕ} :
    IsMonotoneFuncSeq F ↔ Computable₂ F ∧ ∀ ⦃i j : ℕ⦄, i ≤ j → F i ≤ᶠ[Filter.atTop] F j :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Each member `F i` of a monotone function sequence is total computable. -/
theorem IsMonotoneFuncSeq.computable_apply {F : ℕ → ℕ → ℕ} (hF : IsMonotoneFuncSeq F) (i : ℕ) :
    Computable (F i) :=
  hF.computable.comp (Computable.const i) Computable.id

/-- Conditions (a)--(d) of Definition 2.1: a monotone function sequence in which every `F i` is
pointwise non-decreasing (`Monotone (F i)`) and at least one `F i` is unbounded. -/
structure IsPreAcceptableCollection (F : ℕ → ℕ → ℕ) : Prop extends IsMonotoneFuncSeq F where
  /-- Condition (c): pointwise non-decreasingness of each `F i`. -/
  monotone (i : ℕ) : Monotone (F i)
  /-- Condition (d): existence of an unbounded member `F i`. -/
  exists_unbounded : ∃ i : ℕ, ∀ B : ℕ, ∃ n : ℕ, B ≤ F i n

/-- Equivalence characterization of `IsPreAcceptableCollection`. -/
@[grind =]
theorem isPreAcceptableCollection_iff {F : ℕ → ℕ → ℕ} :
    IsPreAcceptableCollection F ↔
      IsMonotoneFuncSeq F ∧ (∀ i : ℕ, Monotone (F i)) ∧ ∃ i : ℕ, ∀ B : ℕ, ∃ n : ℕ, B ≤ F i n :=
  ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Total computability of each member `F i` of a pre-acceptable collection. -/
theorem IsPreAcceptableCollection.computable_apply {F : ℕ → ℕ → ℕ}
    (hF : IsPreAcceptableCollection F) (i : ℕ) : Computable (F i) :=
  hF.toIsMonotoneFuncSeq.computable_apply i

/-- **Acceptable collection** (Definition 2.1): a countable family
`F : ℕ → ℕ → ℕ` satisfying conditions (a)--(d) (`IsPreAcceptableCollection`) together with
condition (e), almost-everywhere closure under composition with the word-pairing length envelope
`n + ∑_{m < ℓ} F (j m) n + C (⌊log₂ n⌋ + ∑_{m < ℓ - 1} ⌊log₂ (F (j m) n)⌋ + 1)`. -/
structure IsAcceptableCollection (F : ℕ → ℕ → ℕ) : Prop extends IsPreAcceptableCollection F where
  /-- Condition (e): closure under composition with the word-pairing
  length envelope. -/
  exists_comp_eventually_le (ℓ i : ℕ) (j : Fin ℓ → ℕ) (C : ℕ) :
    ∃ k : ℕ,
      (fun n ↦ F i (n + (∑ m : Fin ℓ, F (j m) n) +
        C * (Nat.log 2 n +
          (∑ m : Fin ℓ, if m.1 + 1 < ℓ then Nat.log 2 (F (j m) n) else 0) + 1)))
        ≤ᶠ[Filter.atTop] F k

/-- Equivalence characterization of `IsAcceptableCollection`. -/
@[grind =]
theorem isAcceptableCollection_iff {F : ℕ → ℕ → ℕ} :
    IsAcceptableCollection F ↔
      IsPreAcceptableCollection F ∧
        ∀ (ℓ i : ℕ) (j : Fin ℓ → ℕ) (C : ℕ), ∃ k : ℕ,
          (fun n ↦ F i (n + (∑ m : Fin ℓ, F (j m) n) +
            C * (Nat.log 2 n +
              (∑ m : Fin ℓ, if m.1 + 1 < ℓ then Nat.log 2 (F (j m) n) else 0) + 1)))
            ≤ᶠ[Filter.atTop] F k :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Total computability of each member `F i` of an acceptable collection. -/
theorem IsAcceptableCollection.computable_apply {F : ℕ → ℕ → ℕ}
    (hF : IsAcceptableCollection F) (i : ℕ) : Computable (F i) :=
  hF.toIsPreAcceptableCollection.computable_apply i

/-- If `r` is eventually bounded by the `(ℓ, j, C)` pairing-size envelope of an acceptable
collection `F`, then for every baseline index `k₀` there exists `k ≥ k₀` eventually dominating both
`fun n ↦ F i (r n)` and `F k₀`. -/
theorem IsAcceptableCollection.eventually_comp_le {F : ℕ → ℕ → ℕ}
    (hF : IsAcceptableCollection F) {ℓ : ℕ} (i : ℕ) (j : Fin ℓ → ℕ) (C : ℕ) {r : ℕ → ℕ}
    (hr : r ≤ᶠ[Filter.atTop] fun n ↦
      n + (∑ m : Fin ℓ, F (j m) n) +
        C * (Nat.log 2 n +
          (∑ m : Fin ℓ, if m.1 + 1 < ℓ then Nat.log 2 (F (j m) n) else 0) + 1))
    (k₀ : ℕ) :
    ∃ k ≥ k₀, (fun n ↦ F i (r n)) ≤ᶠ[Filter.atTop] F k ∧ F k₀ ≤ᶠ[Filter.atTop] F k := by
  obtain ⟨k₁, hk₁⟩ := hF.exists_comp_eventually_le ℓ i j C
  refine ⟨max k₀ k₁, le_max_left k₀ k₁, ?_, hF.eventually_le (le_max_left k₀ k₁)⟩
  have hcomp :
      (fun n ↦ F i (r n)) ≤ᶠ[Filter.atTop] fun n ↦
        F i (n + (∑ m : Fin ℓ, F (j m) n) +
          C * (Nat.log 2 n +
            (∑ m : Fin ℓ, if m.1 + 1 < ℓ then Nat.log 2 (F (j m) n) else 0) + 1)) :=
    hr.mono fun _ hn ↦ hF.monotone i hn
  exact hcomp.trans (hk₁.trans (hF.eventually_le (le_max_right k₀ k₁)))

/-! ### Concrete acceptable and non-acceptable function collections (Section 2.1) -/

private lemma pairingEnvelope_le_mul {F : ℕ → ℕ → ℕ} {ℓ : ℕ} {j : Fin ℓ → ℕ} {C n g : ℕ}
    (hg1 : 1 ≤ g) (hng : n ≤ 2 * g) (hF : ∀ m : Fin ℓ, F (j m) n ≤ g) :
    n + (∑ m : Fin ℓ, F (j m) n) +
      C * (Nat.log 2 n +
        (∑ m : Fin ℓ, if m.1 + 1 < ℓ then Nat.log 2 (F (j m) n) else 0) + 1) ≤
      (2 + ℓ + C * (3 + ℓ)) * g := by
  have hsumF : (∑ m : Fin ℓ, F (j m) n) ≤ ℓ * g := by
    simpa using Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ hF m
  have hlogn : Nat.log 2 n ≤ 2 * g := (Nat.log_le_self 2 n).trans hng
  have hsumLog :
      (∑ m : Fin ℓ, if m.1 + 1 < ℓ then Nat.log 2 (F (j m) n) else 0) ≤ ℓ * g := by
    refine (Finset.sum_le_sum fun m _ ↦ ?_).trans hsumF
    split_ifs
    · exact Nat.log_le_self 2 _
    · exact Nat.zero_le _
  calc
    n + (∑ m : Fin ℓ, F (j m) n) +
        C * (Nat.log 2 n +
          (∑ m : Fin ℓ, if m.1 + 1 < ℓ then Nat.log 2 (F (j m) n) else 0) + 1)
      ≤ 2 * g + ℓ * g + C * (2 * g + ℓ * g + g) := by gcongr
    _ = (2 + ℓ + C * (3 + ℓ)) * g := by ring

private lemma nat_log_two_le_add_of_le_two_pow_mul {a M n : ℕ} (ha : a ≤ 2 ^ M * n) :
    Nat.log 2 a ≤ M + Nat.log 2 n := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · have hlt : a < 2 ^ (M + Nat.log 2 n + 1) := by
      calc
        a ≤ 2 ^ M * n := ha
        _ < 2 ^ M * 2 ^ (Nat.log 2 n + 1) :=
            Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self Nat.one_lt_two n)
              (Nat.two_pow_pos M)
        _ = 2 ^ (M + Nat.log 2 n + 1) := by rw [← Nat.pow_add, add_assoc]
    exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow Nat.one_lt_two ha0).mpr hlt)

/-- The logarithmic function collection `logCollection i n = i * ⌊log₂ n⌋`. -/
def logCollection (i n : ℕ) : ℕ := i * Nat.log 2 n

/-- Evaluation of `logCollection`. -/
theorem logCollection_apply (i n : ℕ) : logCollection i n = i * Nat.log 2 n := by rfl

/-- The logarithmic collection `{i ⌊log₂ n⌋ ∣ i ∈ ℕ}` is an acceptable collection. -/
theorem isAcceptableCollection_logCollection : IsAcceptableCollection logCollection := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact (Primrec.nat_mul.comp Primrec.fst (primrec_nat_log_two.comp Primrec.snd)).to_comp
  · exact fun _ _ hij ↦ Filter.Eventually.of_forall fun _ ↦ Nat.mul_le_mul_right _ hij
  · exact fun i _ _ hmn ↦ Nat.mul_le_mul_left i (Nat.log_mono_right hmn)
  · exact ⟨1, fun B ↦ ⟨2 ^ B, by simp [logCollection, Nat.log_pow Nat.one_lt_two]⟩⟩
  · intro ℓ i j C
    let J := ∑ m : Fin ℓ, j m
    let K := (2 + ℓ + C * (3 + ℓ)) * (1 + J)
    refine ⟨2 * i, Filter.eventually_atTop.mpr ⟨max 2 (2 ^ K), fun n hn ↦ ?_⟩⟩
    have hn2 : 2 ≤ n := (le_max_left 2 (2 ^ K)).trans hn
    have hnK : 2 ^ K ≤ n := (le_max_right 2 (2 ^ K)).trans hn
    let R := n + (∑ m : Fin ℓ, logCollection (j m) n) +
      C * (Nat.log 2 n +
        (∑ m : Fin ℓ, if m.1 + 1 < ℓ then Nat.log 2 (logCollection (j m) n) else 0) + 1)
    have henv : R ≤ K * n := by
      have hmul : K * n = (2 + ℓ + C * (3 + ℓ)) * ((1 + J) * n) := by ring
      rw [hmul]
      have hg1 : 1 ≤ (1 + J) * n := Nat.mul_pos (by omega) (by omega)
      have hng : n ≤ 2 * ((1 + J) * n) := by
        calc
          n = 1 * n := (one_mul n).symm
          _ ≤ (2 * (1 + J)) * n := Nat.mul_le_mul_right n (by omega)
          _ = 2 * ((1 + J) * n) := by ring
      refine pairingEnvelope_le_mul hg1 hng fun m ↦ ?_
      have hjm : j m ≤ J := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m)
      exact (Nat.mul_le_mul hjm (Nat.log_le_self 2 n)).trans
        (Nat.mul_le_mul_right n (by omega))
    have hpow : K * n ≤ 2 ^ K * n := Nat.mul_le_mul_right n K.lt_two_pow_self.le
    have hlogR : Nat.log 2 R ≤ 2 * Nat.log 2 n := by
      have h1 := nat_log_two_le_add_of_le_two_pow_mul (henv.trans hpow)
      have h2 : K ≤ Nat.log 2 n := by
        simpa [Nat.log_pow Nat.one_lt_two] using Nat.log_mono_right (b := 2) hnK
      omega
    change logCollection i R ≤ logCollection (2 * i) n
    rw [logCollection_apply, logCollection_apply]
    calc
      i * Nat.log 2 R ≤ i * (2 * Nat.log 2 n) := Nat.mul_le_mul_left i hlogR
      _ = (2 * i) * Nat.log 2 n := by ring

/-- The polylogarithmic function collection `polylogCollection i n = (⌊log₂ n⌋) ^ i`. -/
def polylogCollection (i n : ℕ) : ℕ := (Nat.log 2 n) ^ i

/-- Evaluation of `polylogCollection`. -/
theorem polylogCollection_apply (i n : ℕ) : polylogCollection i n = (Nat.log 2 n) ^ i := by rfl

/-- At `n = 2`, every member of `polylogCollection` evaluates to `1`. -/
@[simp]
theorem polylogCollection_two (i : ℕ) : polylogCollection i 2 = 1 := by
  have hlog : Nat.log 2 2 = 1 := by simpa using Nat.log_pow Nat.one_lt_two 1
  simp [polylogCollection, hlog]

/-- The polylogarithmic collection `{(⌊log₂ n⌋) ^ i ∣ i ∈ ℕ}` is an acceptable collection. -/
theorem isAcceptableCollection_polylogCollection : IsAcceptableCollection polylogCollection := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact (Primrec.nat_pow.comp (primrec_nat_log_two.comp Primrec.snd) Primrec.fst).to_comp
  · exact fun _ _ hij ↦ Filter.eventually_atTop.mpr
      ⟨2, fun _ hn ↦ Nat.pow_le_pow_right (Nat.log_pos Nat.one_lt_two hn) hij⟩
  · exact fun i _ _ hmn ↦ Nat.pow_le_pow_left (Nat.log_mono_right hmn) i
  · exact ⟨1, fun B ↦ ⟨2 ^ B, by simp [polylogCollection, Nat.log_pow Nat.one_lt_two]⟩⟩
  · intro ℓ i j C
    let D := Finset.univ.sup j + 1
    let M := 2 + ℓ + C * (3 + ℓ)
    let N₀ := max (max 2 M) (2 ^ ((2 * (D + 1)) ^ i))
    refine ⟨i + 1, Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩⟩
    have hn2 : 2 ≤ n := ((le_max_left 2 M).trans (le_max_left _ _)).trans hn
    have hnM : M ≤ n := ((le_max_right 2 M).trans (le_max_left _ _)).trans hn
    have hnPow : 2 ^ ((2 * (D + 1)) ^ i) ≤ n := (le_max_right _ _).trans hn
    have hn1 : 1 ≤ n := by omega
    let R := n + (∑ m : Fin ℓ, polylogCollection (j m) n) +
      C * (Nat.log 2 n +
        (∑ m : Fin ℓ, if m.1 + 1 < ℓ then Nat.log 2 (polylogCollection (j m) n) else 0) + 1)
    have henv : R ≤ n ^ (D + 1) := by
      have hM : M * n ^ D ≤ n ^ (D + 1) := by
        rw [pow_succ' n D]; exact Nat.mul_le_mul_right (n ^ D) hnM
      refine (pairingEnvelope_le_mul (Nat.one_le_pow D n hn1) ?_ fun m ↦ ?_).trans hM
      · exact (Nat.le_self_pow (Nat.succ_ne_zero _) n).trans
          (Nat.le_mul_of_pos_left _ Nat.zero_lt_two)
      · exact (Nat.pow_le_pow_left (Nat.log_le_self 2 n) (j m)).trans
          (Nat.pow_le_pow_right hn1 ((Finset.le_sup (Finset.mem_univ m)).trans (Nat.le_succ _)))
    have hlogR : Nat.log 2 R ≤ 2 * (D + 1) * Nat.log 2 n := by
      have hlog1 : 1 ≤ Nat.log 2 n := Nat.log_pos Nat.one_lt_two hn2
      have hnlt : n < 2 ^ (2 * Nat.log 2 n) :=
        (Nat.lt_pow_succ_log_self Nat.one_lt_two n).trans_le
          (Nat.pow_le_pow_right (by omega) (by omega))
      have hpowlt : n ^ (D + 1) < 2 ^ (2 * (D + 1) * Nat.log 2 n) := by
        calc
          n ^ (D + 1) < (2 ^ (2 * Nat.log 2 n)) ^ (D + 1) :=
            Nat.pow_lt_pow_left hnlt (Nat.succ_ne_zero D)
          _ = 2 ^ (2 * (D + 1) * Nat.log 2 n) := by rw [← Nat.pow_mul]; ring_nf
      have hpos : n ^ (D + 1) ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pow_pos hn1)
      exact (Nat.log_mono_right henv).trans
        (Nat.le_of_lt ((Nat.log_lt_iff_lt_pow Nat.one_lt_two hpos).mpr hpowlt))
    have hbase : (2 * (D + 1)) ^ i ≤ Nat.log 2 n := by
      simpa [Nat.log_pow Nat.one_lt_two] using Nat.log_mono_right (b := 2) hnPow
    change polylogCollection i R ≤ polylogCollection (i + 1) n
    rw [polylogCollection_apply, polylogCollection_apply]
    calc
      (Nat.log 2 R) ^ i ≤ (2 * (D + 1) * Nat.log 2 n) ^ i := Nat.pow_le_pow_left hlogR i
      _ = (2 * (D + 1)) ^ i * (Nat.log 2 n) ^ i := mul_pow _ _ _
      _ ≤ Nat.log 2 n * (Nat.log 2 n) ^ i := Nat.mul_le_mul_right _ hbase
      _ = (Nat.log 2 n) ^ (i + 1) := (pow_succ' _ _).symm

/-- The polynomial function collection `polyCollection i n = n ^ i`. -/
def polyCollection (i n : ℕ) : ℕ := n ^ i

/-- Evaluation of `polyCollection`. -/
theorem polyCollection_apply (i n : ℕ) : polyCollection i n = n ^ i := by rfl

@[simp]
theorem polyCollection_zero (n : ℕ) : polyCollection 0 n = 1 := by rfl

@[simp]
theorem polyCollection_one (n : ℕ) : polyCollection 1 n = n := pow_one n

/-- Every affine-power bound `c₁ * n ^ d + c₂` is eventually dominated by `polyCollection (d + 1)`.
-/
theorem eventually_mul_pow_add_le_polyCollection (c₁ c₂ d : ℕ) :
    (fun n ↦ c₁ * n ^ d + c₂) ≤ᶠ[Filter.atTop] polyCollection (d + 1) := by
  refine Filter.eventually_atTop.mpr ⟨c₁ + c₂ + 1, fun n hn ↦ ?_⟩
  rw [polyCollection_apply, pow_succ' n d]
  have h1 : 1 ≤ n ^ d := Nat.one_le_pow d n (by omega)
  calc
    c₁ * n ^ d + c₂ ≤ c₁ * n ^ d + c₂ * n ^ d :=
      Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left c₂ h1) _
    _ = (c₁ + c₂) * n ^ d := (Nat.add_mul c₁ c₂ (n ^ d)).symm
    _ ≤ n * n ^ d := Nat.mul_le_mul_right (n ^ d) (by omega)

/-- The polynomial collection `{n ^ i ∣ i ∈ ℕ}` is an acceptable collection. -/
theorem isAcceptableCollection_polyCollection : IsAcceptableCollection polyCollection := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact (Primrec.nat_pow.comp Primrec.snd Primrec.fst).to_comp
  · exact fun _ _ hij ↦ Filter.eventually_atTop.mpr ⟨1, fun _ hn ↦ Nat.pow_le_pow_right hn hij⟩
  · exact fun i _ _ hmn ↦ Nat.pow_le_pow_left hmn i
  · exact ⟨1, fun B ↦ ⟨B, by simp⟩⟩
  · intro ℓ i j C
    let D := Finset.univ.sup j + 1
    let M := 2 + ℓ + C * (3 + ℓ)
    refine ⟨(D + 1) * i, Filter.eventually_atTop.mpr ⟨max 1 M, fun n hn ↦ ?_⟩⟩
    have hn1 : 1 ≤ n := (le_max_left 1 M).trans hn
    have hnM : M ≤ n := (le_max_right 1 M).trans hn
    let R := n + (∑ m : Fin ℓ, polyCollection (j m) n) +
      C * (Nat.log 2 n +
        (∑ m : Fin ℓ, if m.1 + 1 < ℓ then Nat.log 2 (polyCollection (j m) n) else 0) + 1)
    have henv : R ≤ n ^ (D + 1) := by
      have hM : M * n ^ D ≤ n ^ (D + 1) := by
        rw [pow_succ' n D]; exact Nat.mul_le_mul_right (n ^ D) hnM
      refine (pairingEnvelope_le_mul (Nat.one_le_pow D n hn1) ?_ fun m ↦ ?_).trans hM
      · exact (Nat.le_self_pow (Nat.succ_ne_zero _) n).trans
          (Nat.le_mul_of_pos_left _ Nat.zero_lt_two)
      · exact Nat.pow_le_pow_right hn1 ((Finset.le_sup (Finset.mem_univ m)).trans (Nat.le_succ _))
    change polyCollection i R ≤ polyCollection ((D + 1) * i) n
    rw [polyCollection_apply, polyCollection_apply, pow_mul]
    exact Nat.pow_le_pow_left henv i

/-- The quasi-polynomial function collection `quasipolyCollection i n = 2 ^ ((⌊log₂ n⌋) ^ i)`. -/
def quasipolyCollection (i n : ℕ) : ℕ := 2 ^ ((Nat.log 2 n) ^ i)

/-- Evaluation of `quasipolyCollection`. -/
theorem quasipolyCollection_apply (i n : ℕ) :
    quasipolyCollection i n = 2 ^ ((Nat.log 2 n) ^ i) := by rfl

/-- The quasi-polynomial collection `{2 ^ ((⌊log₂ n⌋) ^ i) ∣ i ∈ ℕ}` is an acceptable collection. -/
theorem isAcceptableCollection_quasipolyCollection :
    IsAcceptableCollection quasipolyCollection := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact (Primrec.nat_pow.comp (Primrec.const 2)
      (Primrec.nat_pow.comp (primrec_nat_log_two.comp Primrec.snd) Primrec.fst)).to_comp
  · exact fun _ _ hij ↦ Filter.eventually_atTop.mpr ⟨2, fun n hn ↦
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (Nat.log_pos Nat.one_lt_two hn) hij)⟩
  · exact fun i _ _ hmn ↦
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left (Nat.log_mono_right hmn) i)
  · exact ⟨1, fun B ↦ ⟨2 ^ B, by
      simp only [quasipolyCollection_apply, Nat.log_pow Nat.one_lt_two, pow_one]
      exact B.lt_two_pow_self.le⟩⟩
  · intro ℓ i j C
    let D := Finset.univ.sup j + 1
    let M := 2 + ℓ + C * (3 + ℓ)
    let N₀ := max (max 2 (2 ^ M)) (2 ^ (2 ^ i))
    refine ⟨D * i + 1, Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩⟩
    have hn2 : 2 ≤ n := ((le_max_left 2 (2 ^ M)).trans (le_max_left _ _)).trans hn
    have hnM : 2 ^ M ≤ n := ((le_max_right 2 (2 ^ M)).trans (le_max_left _ _)).trans hn
    have hnI : 2 ^ (2 ^ i) ≤ n := (le_max_right _ _).trans hn
    have hlog1 : 1 ≤ Nat.log 2 n := Nat.log_pos Nat.one_lt_two hn2
    have hD1 : 1 ≤ D := Nat.succ_pos _
    let R := n + (∑ m : Fin ℓ, quasipolyCollection (j m) n) +
      C * (Nat.log 2 n +
        (∑ m : Fin ℓ, if m.1 + 1 < ℓ then Nat.log 2 (quasipolyCollection (j m) n) else 0) + 1)
    have henv : R ≤ 2 ^ (M + (Nat.log 2 n) ^ D) := by
      have h1 : M * 2 ^ ((Nat.log 2 n) ^ D) ≤ 2 ^ (M + (Nat.log 2 n) ^ D) := by
        rw [Nat.pow_add 2 M ((Nat.log 2 n) ^ D)]
        exact Nat.mul_le_mul_right _ M.lt_two_pow_self.le
      refine (pairingEnvelope_le_mul Nat.one_le_two_pow ?_ fun m ↦ ?_).trans h1
      · have hlt := Nat.lt_pow_succ_log_self Nat.one_lt_two n
        rw [pow_succ'] at hlt
        exact hlt.le.trans (Nat.mul_le_mul_left 2
          (Nat.pow_le_pow_right (by omega) (by simpa using Nat.pow_le_pow_right hlog1 hD1)))
      · exact Nat.pow_le_pow_right (by omega)
          (Nat.pow_le_pow_right hlog1 ((Finset.le_sup (Finset.mem_univ m)).trans (Nat.le_succ _)))
    have hlogR : Nat.log 2 R ≤ 2 * (Nat.log 2 n) ^ D := by
      have h1 : Nat.log 2 R ≤ M + (Nat.log 2 n) ^ D := by
        simpa [Nat.log_pow Nat.one_lt_two] using Nat.log_mono_right (b := 2) henv
      have hMle : M ≤ (Nat.log 2 n) ^ D := by
        have hMlog : M ≤ Nat.log 2 n := by
          simpa [Nat.log_pow Nat.one_lt_two] using Nat.log_mono_right (b := 2) hnM
        exact hMlog.trans (by simpa using Nat.pow_le_pow_right hlog1 hD1)
      omega
    have hpowI : 2 ^ i ≤ Nat.log 2 n := by
      simpa [Nat.log_pow Nat.one_lt_two] using Nat.log_mono_right (b := 2) hnI
    have hexp : (Nat.log 2 R) ^ i ≤ (Nat.log 2 n) ^ (D * i + 1) := by
      calc
        (Nat.log 2 R) ^ i ≤ (2 * (Nat.log 2 n) ^ D) ^ i := Nat.pow_le_pow_left hlogR i
        _ = 2 ^ i * (Nat.log 2 n) ^ (D * i) := by rw [mul_pow, ← pow_mul]
        _ ≤ Nat.log 2 n * (Nat.log 2 n) ^ (D * i) := Nat.mul_le_mul_right _ hpowI
        _ = (Nat.log 2 n) ^ (D * i + 1) := (pow_succ' _ _).symm
    change quasipolyCollection i R ≤ quasipolyCollection (D * i + 1) n
    rw [quasipolyCollection_apply, quasipolyCollection_apply]
    exact Nat.pow_le_pow_right (by omega) hexp

/-- The exponential function collection `expCollection i n = 2 ^ (n ^ i)`. -/
def expCollection (i n : ℕ) : ℕ := 2 ^ (n ^ i)

/-- Evaluation of `expCollection`. -/
theorem expCollection_apply (i n : ℕ) : expCollection i n = 2 ^ (n ^ i) := by rfl

/-- The exponential collection `{2 ^ (n ^ i) ∣ i ∈ ℕ}` satisfies conditions (a)--(d) of an
acceptable collection (`IsPreAcceptableCollection`). -/
theorem isPreAcceptableCollection_expCollection : IsPreAcceptableCollection expCollection := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact (Primrec.nat_pow.comp (Primrec.const 2)
      (Primrec.nat_pow.comp Primrec.snd Primrec.fst)).to_comp
  · exact fun _ _ hij ↦ Filter.eventually_atTop.mpr
      ⟨1, fun _ hn ↦ Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right hn hij)⟩
  · exact fun i _ _ hmn ↦ Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left hmn i)
  · exact ⟨1, fun B ↦ ⟨B, by
      simp only [expCollection_apply, pow_one]; exact B.lt_two_pow_self.le⟩⟩

private lemma sq_lt_two_pow_of_five_le : ∀ {m : ℕ}, 5 ≤ m → m ^ 2 < 2 ^ m
  | 5, _ => by decide
  | m + 1, hm => by
    rcases eq_or_lt_of_le hm with h5 | hgt
    · rw [← h5]; decide
    · have ih := sq_lt_two_pow_of_five_le (Nat.le_of_lt_succ hgt)
      have hstep : 2 * m + 1 ≤ m ^ 2 := by
        calc
          2 * m + 1 ≤ 5 * m := by omega
          _ ≤ m * m := Nat.mul_le_mul_right m (by omega)
          _ = m ^ 2 := (sq m).symm
      calc
        (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
        _ ≤ m ^ 2 + m ^ 2 := Nat.add_le_add_left hstep _
        _ < 2 ^ m + 2 ^ m := Nat.add_lt_add ih ih
        _ = 2 ^ (m + 1) := by ring

/-- The exponential collection `{2 ^ (n ^ i) ∣ i ∈ ℕ}` is **not** an acceptable collection, as it
violates property (e): `2 ^ (n + 2 ^ n)` eventually exceeds `2 ^ (n ^ k)` for every `k : ℕ`. -/
theorem not_isAcceptableCollection_expCollection : ¬ IsAcceptableCollection expCollection := by
  intro hexp
  obtain ⟨k, hk⟩ := hexp.exists_comp_eventually_le 1 1 (fun _ ↦ 1) 0
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hk
  let m := max (max N 5) (k + 1)
  have hmN : N ≤ m := (le_max_left N 5).trans (le_max_left _ _)
  have hm5 : 5 ≤ m := (le_max_right N 5).trans (le_max_left _ _)
  have hkm : k < m := Nat.lt_of_succ_le (le_max_right _ _)
  have hbound := hN (2 ^ m) (hmN.trans m.lt_two_pow_self.le)
  simp only [expCollection_apply, pow_one, Fin.sum_univ_one, zero_mul, add_zero] at hbound
  have hexple : 2 ^ m + 2 ^ 2 ^ m ≤ (2 ^ m) ^ k :=
    (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp hbound
  have hlt : (2 ^ m) ^ k < 2 ^ 2 ^ m := by
    rw [← pow_mul]
    refine Nat.pow_lt_pow_right Nat.one_lt_two ?_
    calc
      m * k < m * m := Nat.mul_lt_mul_of_pos_left hkm (by omega)
      _ = m ^ 2 := (sq m).symm
      _ < 2 ^ m := sq_lt_two_pow_of_five_le hm5
  exact absurd (hexple.trans_lt hlt) (Nat.not_lt.mpr (Nat.le_add_left _ _))

end Papers.arxiv_2406_08600
