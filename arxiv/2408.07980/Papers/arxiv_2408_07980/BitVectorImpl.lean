module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Van Laer, Simon Vandevelde, Joost
   Vennekens, "Efficiently grounding FOL using bit vectors", arXiv:2408.07980,
   https://arxiv.org/abs/2408.07980. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.BitVec
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.PiLex
public import Papers.arxiv_2408_07980.SatisfyingSets

import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.BigOperators

/-!
# Bit Vector Representation and Operations for Satisfying Sets

Formalizes Section 4 (`Implementation using bit vectors`, `main.tex:360-673`) of Van Laer,
Vandevelde, and Vennekens, "Efficiently grounding FOL using bit vectors" (`arXiv:2408.07980`).

## Main definitions

- `Papers.arxiv_2408_07980.TypeOrdering`: fixed finite enumerations of each type interpretation
  $\tau_j^S$ (`main.tex:365-367`).
- `Papers.arxiv_2408_07980.lexPiEquiv`: heterogeneous lexicographical tuple indexing
  `(∀ i : Fin n, Fin (m i)) ≃ Fin (∏ i : Fin n, m i)` (`main.tex:367`).
- `Papers.arxiv_2408_07980.TypeOrdering.tupleDomainEquiv` and
  `Papers.arxiv_2408_07980.TypeOrdering.lexTupleDomainEquiv`:
  bijections between $\prod_{i=1}^n \tau_{x_i}^S$ and $\mathrm{Fin}\ (\prod_{i=1}^n m_i)$.
- `Papers.arxiv_2408_07980.RepresentsSatSet`, `Papers.arxiv_2408_07980.bvOfPred`,
  `Papers.arxiv_2408_07980.setOfBv`, `Papers.arxiv_2408_07980.bvOfSatSet`:
  bit vector representation of satisfying sets via `BitVec` and `Cslib.BitString.equivBitVec`.
- `Papers.arxiv_2408_07980.bvAddVar`, `Papers.arxiv_2408_07980.bvSwapVars`,
  `Papers.arxiv_2408_07980.bvAll`, `Papers.arxiv_2408_07980.bvEx`,
  `Papers.arxiv_2408_07980.bvAllSliceFold`, `Papers.arxiv_2408_07980.bvExSliceFold`:
  bit vector operations for variable addition, variable swapping, and quantifier elimination.
- `Papers.arxiv_2408_07980.termVec`, `Papers.arxiv_2408_07980.bvRel`,
  `Papers.arxiv_2408_07980.bvEqual`: value vectors for interpreted function terms
  (`main.tex:670-672`).

## Main results

- `Papers.arxiv_2408_07980.lexPiEquiv_lt_iff`: `lexPiEquiv` strictly preserves `Pi.Lex`
  (`main.tex:367`).
- `Papers.arxiv_2408_07980.RepresentsSatSet.and`, `RepresentsSatSet.or`,
  `RepresentsSatSet.not`: bitwise `&&&`, `|||`, `~~~` implement Proposition 1 (`main.tex:370`).
- `Papers.arxiv_2408_07980.representsSatSet_bvAddVar` and
  `Papers.arxiv_2408_07980.bvAddVar_last_eq_replicate`: variable addition and bit vector
  replication (`main.tex:405-450`).
- `Papers.arxiv_2408_07980.representsSatSet_bvSwapVars` and
  `Papers.arxiv_2408_07980.bvSwapVars_finTwo_transpose`: variable swap and 2D matrix transpose
  (`main.tex:452-505`).
- `Papers.arxiv_2408_07980.representsSatSet_bvAll`, `representsSatSet_bvEx`,
  `bvAll_last_eq_sliceFold`, and `bvEx_last_eq_sliceFold`: quantifier elimination and SIMD
  slicewise bitwise AND/OR folding (`main.tex:638-665`).
- `Papers.arxiv_2408_07980.termVec_func`, `representsSatSet_bvRel`,
  `representsSatSet_bvEqual`: vectorized term evaluation (`main.tex:670-672`).
-/

public section

namespace Papers.arxiv_2408_07980

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u v w u' u''

/-! ### Heterogeneous mixed-radix and lexicographical tuple indexing -/

section TupleIndexing

/-- Helper: dependent `Fin.val` congruence along an index equality. -/
private theorem fin_val_congr_idx {α : Type*} {f : α → ℕ}
    (c : ∀ a, Fin (f a)) {a b : α} (h : a = b) : (c a).val = (c b).val := by
  cases h
  rfl

/-- Mixed-radix index of `c : ∀ i : Fin (n + 1), Fin (m i)` splits at the last coordinate as
`idx(init c) + c(last) * ∏_{i < n} m i`. -/
theorem finPiFinEquiv_val_succ_last {n : ℕ} {m : Fin (n + 1) → ℕ}
    (c : ∀ i : Fin (n + 1), Fin (m i)) :
    (finPiFinEquiv c : ℕ) =
      (finPiFinEquiv (fun i : Fin n ↦ c i.castSucc) : ℕ) +
        (c (Fin.last n)).val * ∏ i : Fin n, m i.castSucc := by
  rw [finPiFinEquiv_apply, Fin.sum_univ_castSucc, finPiFinEquiv_apply]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rfl
  · rfl

/-- Modulo the prefix width `W = ∏_{i < n} m i`, `finPiFinEquiv c` recovers the prefix index. -/
theorem finPiFinEquiv_val_mod_prefix {n : ℕ} {m : Fin (n + 1) → ℕ}
    (c : ∀ i : Fin (n + 1), Fin (m i)) :
    (finPiFinEquiv c : ℕ) % (∏ i : Fin n, m i.castSucc) =
      (finPiFinEquiv (fun i : Fin n ↦ c i.castSucc) : ℕ) := by
  rw [finPiFinEquiv_val_succ_last, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (finPiFinEquiv (fun i : Fin n ↦ c i.castSucc)).isLt]

/-- Dividing by the prefix width `W = ∏_{i < n} m i` recovers the last coordinate. -/
theorem finPiFinEquiv_val_div_prefix {n : ℕ} {m : Fin (n + 1) → ℕ}
    (c : ∀ i : Fin (n + 1), Fin (m i)) :
    (finPiFinEquiv c : ℕ) / (∏ i : Fin n, m i.castSucc) = (c (Fin.last n)).val := by
  have hlt := (finPiFinEquiv (fun i : Fin n ↦ c i.castSucc)).isLt
  have hpos : 0 < ∏ i : Fin n, m i.castSucc := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  rw [finPiFinEquiv_val_succ_last, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]

/-- For `n = 2`, `finPiFinEquiv` gives the row-major 2D matrix index `c 0 + c 1 * m 0`
(`main.tex:430-505`). -/
theorem finPiFinEquiv_finTwo {m : Fin 2 → ℕ} (c : ∀ i : Fin 2, Fin (m i)) :
    (finPiFinEquiv c : ℕ) = (c 0).val + (c 1).val * m 0 := by
  rw [finPiFinEquiv_apply, Fin.sum_univ_two]
  simp

/-- Reverse-coordinate equivalence on dependent `Fin` tuples. -/
private def piRevEquiv {n : ℕ} (m : Fin n → ℕ) :
    (∀ i : Fin n, Fin (m i)) ≃ (∀ i : Fin n, Fin (m i.rev)) where
  toFun c i := c i.rev
  invFun c i := Fin.cast (by simp) (c i.rev)
  left_inv c := by
    funext i
    apply Fin.ext
    rw [Fin.val_cast]
    exact fin_val_congr_idx c (Fin.rev_rev i)
  right_inv c := by
    funext i
    apply Fin.ext
    rw [Fin.val_cast]
    exact fin_val_congr_idx c (Fin.rev_rev i)

/-- Product of `m i.rev` equals product of `m i`. -/
private theorem prod_rev {n : ℕ} (m : Fin n → ℕ) :
    ∏ i : Fin n, m i.rev = ∏ i : Fin n, m i :=
  Equiv.prod_comp Fin.revPerm m

/-- Heterogeneous lexicographical tuple equivalence
`(∀ i : Fin n, Fin (m i)) ≃ Fin (∏ i : Fin n, m i)` (`main.tex:367`). -/
def lexPiEquiv {n : ℕ} {m : Fin n → ℕ} :
    (∀ i : Fin n, Fin (m i)) ≃ Fin (∏ i : Fin n, m i) :=
  (piRevEquiv m).trans (finPiFinEquiv.trans (finCongr (prod_rev m)))

/-- Explicit mixed-radix value of `lexPiEquiv c`: coordinate `0` is most significant. -/
theorem lexPiEquiv_val {n : ℕ} {m : Fin n → ℕ} (c : ∀ i : Fin n, Fin (m i)) :
    (lexPiEquiv c : ℕ) =
      ∑ i : Fin n, (c i.rev).val * ∏ j : Fin i, m (Fin.castLE i.is_lt.le j).rev := by
  simp [lexPiEquiv, piRevEquiv, finPiFinEquiv_apply]

/-- Recursive split of `lexPiEquiv` at coordinate `0`:
`lex(c) = c 0 * (∏_{i} m i.succ) + lex(tail c)`. -/
theorem lexPiEquiv_val_cons {n : ℕ} {m : Fin (n + 1) → ℕ}
    (c : ∀ i : Fin (n + 1), Fin (m i)) :
    (lexPiEquiv c : ℕ) =
      (c 0).val * (∏ i : Fin n, m i.succ) +
        (lexPiEquiv (fun i : Fin n ↦ c i.succ) : ℕ) := by
  have hval : (lexPiEquiv c : ℕ) = (finPiFinEquiv (fun i : Fin (n + 1) ↦ c i.rev) : ℕ) := by
    simp [lexPiEquiv, piRevEquiv]
  rw [hval, finPiFinEquiv_val_succ_last, add_comm]
  congr 1
  · have hprod : (∏ i : Fin n, m i.castSucc.rev) = ∏ i : Fin n, m i.succ := by
      have h1 : ∀ i : Fin n, i.castSucc.rev = i.rev.succ := fun i ↦ Fin.rev_castSucc i
      simp_rw [h1]
      exact Equiv.prod_comp Fin.revPerm (fun i : Fin n ↦ m i.succ)
    rw [hprod]
    exact congrArg (· * _) (fin_val_congr_idx c (Fin.rev_last n))
  · have htail : (finPiFinEquiv (fun i : Fin n ↦ c i.castSucc.rev) : ℕ) =
        (finPiFinEquiv (fun i : Fin n ↦ c i.rev.succ) : ℕ) := by
      simp only [finPiFinEquiv_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [fin_val_congr_idx c (Fin.rev_castSucc i)]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Fin.rev_castSucc]
    rw [htail]
    simp [lexPiEquiv, piRevEquiv]

/-- `lexPiEquiv` strictly preserves the lexicographical order `Pi.Lex (· < ·) (· < ·)` on
heterogeneous finite products (`main.tex:367`). -/
theorem lexPiEquiv_lt_iff {n : ℕ} {m : Fin n → ℕ} (a b : ∀ i : Fin n, Fin (m i)) :
    lexPiEquiv a < lexPiEquiv b ↔ Pi.Lex (· < ·) (· < ·) a b := by
  induction n with
  | zero =>
    constructor
    · intro h
      have hab : a = b := funext finZeroElim
      subst hab
      exact (lt_irrefl _ h).elim
    · rintro ⟨i, _⟩
      exact Fin.elim0 i
  | succ n ih =>
    have hlt : lexPiEquiv a < lexPiEquiv b ↔ (lexPiEquiv a : ℕ) < (lexPiEquiv b : ℕ) := Iff.rfl
    rw [hlt, lexPiEquiv_val_cons a, lexPiEquiv_val_cons b]
    set P := ∏ i : Fin n, m i.succ
    set atail : ∀ i : Fin n, Fin (m i.succ) := fun i ↦ a i.succ
    set btail : ∀ i : Fin n, Fin (m i.succ) := fun i ↦ b i.succ
    have haP : (lexPiEquiv atail : ℕ) < P := (lexPiEquiv atail).isLt
    have hbP : (lexPiEquiv btail : ℕ) < P := (lexPiEquiv btail).isLt
    rcases lt_trichotomy (a 0) (b 0) with h0 | h0 | h0
    · constructor
      · intro _
        exact ⟨0, fun j hj ↦ (Nat.not_lt_zero _ hj).elim, h0⟩
      · intro _
        have hstep : (a 0).val + 1 ≤ (b 0).val := h0
        calc
          (a 0).val * P + (lexPiEquiv atail : ℕ) < (a 0).val * P + P := Nat.add_lt_add_left haP _
          _ = ((a 0).val + 1) * P := by rw [Nat.succ_mul]
          _ ≤ (b 0).val * P := Nat.mul_le_mul_right P hstep
          _ ≤ (b 0).val * P + (lexPiEquiv btail : ℕ) := Nat.le_add_right _ _
    · rw [h0, Nat.add_lt_add_iff_left]
      have hih := ih atail btail
      change (lexPiEquiv atail : ℕ) < (lexPiEquiv btail : ℕ) ↔ _
      rw [show ((lexPiEquiv atail : ℕ) < (lexPiEquiv btail : ℕ)) ↔
          lexPiEquiv atail < lexPiEquiv btail from Iff.rfl, hih]
      constructor
      · rintro ⟨i, hpre, hilt⟩
        refine ⟨i.succ, fun j hj ↦ ?_, hilt⟩
        exact Fin.cases (fun _ ↦ h0) (fun k hk ↦ hpre k (Fin.succ_lt_succ_iff.mp hk)) j hj
      · rintro ⟨i, hpre, hilt⟩
        refine Fin.cases ?_ (fun k hkpre hklt ↦ ?_) i hpre hilt
        · intro _ h0lt
          rw [h0] at h0lt
          exact (lt_irrefl _ h0lt).elim
        · exact ⟨k, fun j hj ↦ hkpre j.succ (Fin.succ_lt_succ_iff.mpr hj), hklt⟩
    · constructor
      · intro hlt'
        have hstep : (b 0).val + 1 ≤ (a 0).val := h0
        have hge : (b 0).val * P + (lexPiEquiv btail : ℕ) <
            (a 0).val * P + (lexPiEquiv atail : ℕ) := by
          calc
            (b 0).val * P + (lexPiEquiv btail : ℕ) < (b 0).val * P + P :=
              Nat.add_lt_add_left hbP _
            _ = ((b 0).val + 1) * P := by rw [Nat.succ_mul]
            _ ≤ (a 0).val * P := Nat.mul_le_mul_right P hstep
            _ ≤ (a 0).val * P + (lexPiEquiv atail : ℕ) := Nat.le_add_right _ _
        exact (lt_asymm hlt' hge).elim
      · rintro ⟨i, hpre, hilt⟩
        refine Fin.cases ?_ (fun k hkpre _ ↦ ?_) i hpre hilt
        · intro _ h0lt
          exact (lt_asymm h0 h0lt).elim
        · have heq0 : a 0 = b 0 := hkpre 0 (Fin.succ_pos k)
          rw [heq0] at h0
          exact (lt_irrefl _ h0).elim

end TupleIndexing

/-! ### Type orderings and tuple-domain bijections -/

/-- Fixed finite enumeration $d_1, \dots, d_{m_t}$ of each type interpretation $\tau_t^S$
(`main.tex:365-367`). -/
structure TypeOrdering {L : Language.{u, v}} {ι : Type u''}
    (T : TypeSignature L ι) (D : Type w) [L.Structure D] where
  /-- Cardinality $|\tau_t^S|$ of each type interpretation. -/
  size : ι → ℕ
  /-- Bijection between `Fin (size t)` and $\tau_t^S$. -/
  enum : ∀ t : ι, Fin (size t) ≃ T.typeInterp D t

namespace TypeOrdering

/-- Build a `TypeOrdering` from a `LinearOrder` on a finite domain `D` (`main.tex:365`). -/
def ofLinearOrder {L : Language.{u, v}} {ι : Type u''}
    (T : TypeSignature L ι) (D : Type w) [L.Structure D] [Fintype D] [LinearOrder D]
    [∀ t : ι, DecidablePred (fun d : D ↦ RelMap (T.typePred t) ![d])] :
    TypeOrdering T D where
  size t := (T.typeFinset D t).card
  enum t :=
    ((T.typeFinset D t).orderIsoOfFin rfl).toEquiv.trans
      (Equiv.subtypeEquivRight fun _ ↦ T.mem_typeFinset_iff)

variable {L : Language.{u, v}} {ι : Type u''} {T : TypeSignature L ι}
variable {D : Type w} [L.Structure D]

/-- The bit vector width $\prod_{i=1}^n |\tau_{x_i}^S|$ for a layout `xs` (`main.tex:367`). -/
@[expose]
def layoutWidth {V : Type u'} {n : ℕ} (ord : TypeOrdering T D)
    (varType : V → ι) (xs : Fin n ↪ V) : ℕ :=
  ∏ i : Fin n, ord.size (varType (xs i))

/-- Expansion of `layoutWidth` as the product of per-variable type sizes. -/
theorem layoutWidth_eq_prod {V : Type u'} {n : ℕ} (ord : TypeOrdering T D)
    (varType : V → ι) (xs : Fin n ↪ V) :
    ord.layoutWidth varType xs = ∏ i : Fin n, ord.size (varType (xs i)) :=
  rfl

/-- Equivalence between `tupleDomain T varType D xs` and the coordinate product
`∀ i : Fin n, Fin (ord.size (varType (xs i)))`. -/
def coordsEquiv {V : Type u'} {n : ℕ} (ord : TypeOrdering T D)
    (varType : V → ι) (xs : Fin n ↪ V) :
    tupleDomain T varType D xs ≃ ∀ i : Fin n, Fin (ord.size (varType (xs i))) where
  toFun d i := (ord.enum (varType (xs i))).symm ⟨d.1 i, (mem_tupleDomain_iff.mp d.2) i⟩
  invFun c := ⟨fun i ↦ (ord.enum (varType (xs i)) (c i)).1,
    mem_tupleDomain_iff.mpr fun i ↦ (ord.enum (varType (xs i)) (c i)).2⟩
  left_inv d := by
    apply Subtype.ext
    funext i
    simp
  right_inv c := by
    funext i
    simp

/-- Mixed-radix bijection $\prod_{i=1}^n \tau_{x_i}^S \simeq \mathrm{Fin}\ W$ (column-major /
row-copied matrix order of `main.tex:405-665`). -/
def tupleDomainEquiv {V : Type u'} {n : ℕ} (ord : TypeOrdering T D)
    (varType : V → ι) (xs : Fin n ↪ V) :
    tupleDomain T varType D xs ≃ Fin (ord.layoutWidth varType xs) :=
  (ord.coordsEquiv varType xs).trans finPiFinEquiv

/-- Lexicographical bijection $\prod_{i=1}^n \tau_{x_i}^S \simeq \mathrm{Fin}\ W$
(`main.tex:367`). -/
def lexTupleDomainEquiv {V : Type u'} {n : ℕ} (ord : TypeOrdering T D)
    (varType : V → ι) (xs : Fin n ↪ V) :
    tupleDomain T varType D xs ≃ Fin (ord.layoutWidth varType xs) :=
  (ord.coordsEquiv varType xs).trans lexPiEquiv

/-- Coordinate evaluation of `coordsEquiv.symm`. -/
@[simp]
theorem coordsEquiv_symm_apply {V : Type u'} {n : ℕ} (ord : TypeOrdering T D)
    (varType : V → ι) (xs : Fin n ↪ V)
    (c : ∀ i : Fin n, Fin (ord.size (varType (xs i)))) (i : Fin n) :
    ((ord.coordsEquiv varType xs).symm c).1 i = (ord.enum (varType (xs i)) (c i)).1 := by
  rfl

/-- Evaluation of `coordsEquiv`. -/
@[simp]
theorem coordsEquiv_apply {V : Type u'} {n : ℕ} (ord : TypeOrdering T D)
    (varType : V → ι) (xs : Fin n ↪ V) (d : tupleDomain T varType D xs) (i : Fin n) :
    ord.coordsEquiv varType xs d i =
      (ord.enum (varType (xs i))).symm ⟨d.1 i, (mem_tupleDomain_iff.mp d.2) i⟩ := by
  rfl

/-- `tupleDomainEquiv` factors through `finPiFinEquiv ∘ coordsEquiv`. -/
theorem tupleDomainEquiv_apply {V : Type u'} {n : ℕ} (ord : TypeOrdering T D)
    (varType : V → ι) (xs : Fin n ↪ V) (d : tupleDomain T varType D xs) :
    ord.tupleDomainEquiv varType xs d = finPiFinEquiv (ord.coordsEquiv varType xs d) := by
  rfl

/-- `tupleDomainEquiv.symm` factors through `coordsEquiv.symm ∘ finPiFinEquiv.symm`. -/
theorem tupleDomainEquiv_symm_apply {V : Type u'} {n : ℕ} (ord : TypeOrdering T D)
    (varType : V → ι) (xs : Fin n ↪ V) (k : Fin (ord.layoutWidth varType xs)) :
    (ord.tupleDomainEquiv varType xs).symm k =
      (ord.coordsEquiv varType xs).symm (finPiFinEquiv.symm k) := by
  rfl

end TypeOrdering

/-! ### Bit vector encoding and Boolean operations (`main.tex:365-403`) -/

section BitVecEncoding

variable {L : Language.{u, v}} {ι : Type u''} {V : Type u'}
variable {T : TypeSignature L ι} {varType : V → ι} {D : Type w} [L.Structure D]

/-- A bit vector `bv : BitVec W` *represents* a set `S : Set (Fin n → D)` under tuple enumeration
`enc : tupleDomain T varType D xs ≃ Fin W` iff `S ⊆ tupleDomain` and bit `k` is `true` iff
`(enc.symm k).1 ∈ S` (`main.tex:365-367`). -/
def RepresentsSatSet {n W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W) (S : Set (Fin n → D)) (bv : BitVec W) : Prop :=
  S ⊆ tupleDomain T varType D xs ∧ ∀ k : Fin W, bv[k.val] = true ↔ (enc.symm k).1 ∈ S

/-- Characterization of `RepresentsSatSet`. -/
theorem representsSatSet_iff {n W : ℕ} {xs : Fin n ↪ V}
    {enc : tupleDomain T varType D xs ≃ Fin W} {S : Set (Fin n → D)} {bv : BitVec W} :
    RepresentsSatSet enc S bv ↔
      S ⊆ tupleDomain T varType D xs ∧ ∀ k : Fin W, bv[k.val] = true ↔ (enc.symm k).1 ∈ S := by
  rfl

/-- Decode a bit vector `bv : BitVec W` into its subset of `tupleDomain`. -/
def setOfBv {n W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W) (bv : BitVec W) : Set (Fin n → D) :=
  { d : Fin n → D | ∃ hd : d ∈ tupleDomain T varType D xs, bv[(enc ⟨d, hd⟩).val] = true }

/-- Encode a decidable predicate on `tupleDomain` as a `BitVec W` via
`Cslib.BitString.equivBitVec`. -/
def bvOfPred {n W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W)
    (P : (Fin n → D) → Prop) [DecidablePred P] : BitVec W :=
  Cslib.BitString.equivBitVec fun k : Fin W ↦ decide (P (enc.symm k).1)

/-- Bitwise evaluation of `bvOfPred`. -/
@[simp]
theorem getElem_bvOfPred {n W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W)
    (P : (Fin n → D) → Prop) [DecidablePred P] (k : ℕ) (hk : k < W) :
    (bvOfPred enc P)[k] = decide (P (enc.symm ⟨k, hk⟩).1) := by
  simp [bvOfPred]

/-- `bvOfPred` represents `{ d ∈ tupleDomain | P d }`. -/
theorem representsSatSet_bvOfPred {n W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W)
    (P : (Fin n → D) → Prop) [DecidablePred P] :
    RepresentsSatSet enc { d ∈ tupleDomain T varType D xs | P d } (bvOfPred enc P) := by
  refine ⟨fun _ hd ↦ hd.1, fun k ↦ ?_⟩
  simp only [getElem_bvOfPred, Fin.eta, decide_eq_true_eq, Set.mem_ofPred_eq]
  exact (and_iff_right (enc.symm k).2).symm

/-- Construct the bit vector representing $[\phi :: \vec{x}]_S$ (`main.tex:365-367`). -/
def bvOfSatSet [DecidableEq V] {n W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W)
    (φ : L.Formula V) (hfree : LayoutCovers φ xs)
    [DecidablePred fun d : Fin n → D ↦ (restrictToLayout φ xs hfree).Realize (M := D) d] :
    BitVec W :=
  bvOfPred enc fun d ↦ (restrictToLayout φ xs hfree).Realize d

/-- `bvOfSatSet` represents `satSet T varType D φ xs hfree`. -/
theorem representsSatSet_bvOfSatSet [DecidableEq V] {n W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W)
    (φ : L.Formula V) (hfree : LayoutCovers φ xs)
    [DecidablePred fun d : Fin n → D ↦ (restrictToLayout φ xs hfree).Realize (M := D) d] :
    RepresentsSatSet enc (satSet T varType D φ xs hfree) (bvOfSatSet enc φ hfree) := by
  have heq : satSet T varType D φ xs hfree =
      { d ∈ tupleDomain T varType D xs | (restrictToLayout φ xs hfree).Realize d } := by
    ext d
    simp [mem_satSet_iff]
  rw [heq]
  exact representsSatSet_bvOfPred enc _

/-- `RepresentsSatSet` uniquely determines the representing bit vector. -/
theorem RepresentsSatSet.unique {n W : ℕ} {xs : Fin n ↪ V}
    {enc : tupleDomain T varType D xs ≃ Fin W} {S : Set (Fin n → D)} {bv₁ bv₂ : BitVec W}
    (h₁ : RepresentsSatSet enc S bv₁) (h₂ : RepresentsSatSet enc S bv₂) :
    bv₁ = bv₂ := by
  apply BitVec.eq_of_getElem_eq
  intro k hk
  have hb := (h₁.2 ⟨k, hk⟩).trans (h₂.2 ⟨k, hk⟩).symm
  cases h1k : bv₁[k] <;> cases h2k : bv₂[k] <;> simp_all

/-- Decoding a representing bit vector recovers the exact set `S`. -/
theorem RepresentsSatSet.setOfBv_eq {n W : ℕ} {xs : Fin n ↪ V}
    {enc : tupleDomain T varType D xs ≃ Fin W} {S : Set (Fin n → D)} {bv : BitVec W}
    (h : RepresentsSatSet enc S bv) :
    setOfBv enc bv = S := by
  ext d
  simp only [setOfBv, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hd, hb⟩
    have hmem := (h.2 (enc ⟨d, hd⟩)).mp hb
    simpa using hmem
  · intro hdS
    have hd : d ∈ tupleDomain T varType D xs := h.1 hdS
    refine ⟨hd, (h.2 (enc ⟨d, hd⟩)).mpr ?_⟩
    simpa using hdS

/-- `setOfBv enc bv` is always represented by `bv`. -/
theorem representsSatSet_setOfBv {n W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W) (bv : BitVec W) :
    RepresentsSatSet enc (setOfBv enc bv) bv := by
  refine ⟨fun _ ⟨hd, _⟩ ↦ hd, fun k ↦ ?_⟩
  simp only [setOfBv, Set.mem_ofPred_eq]
  constructor
  · intro hb
    exact ⟨(enc.symm k).2, by simpa using hb⟩
  · rintro ⟨_, hb⟩
    simpa using hb

/-- `0#W` represents the empty set `∅`. -/
theorem representsSatSet_zero {n W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W) :
    RepresentsSatSet enc (∅ : Set (Fin n → D)) (0#W) := by
  refine ⟨Set.empty_subset _, fun k ↦ ?_⟩
  simp

/-- `BitVec.allOnes W` represents the full tuple domain `tupleDomain T varType D xs`. -/
theorem representsSatSet_allOnes {n W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W) :
    RepresentsSatSet enc (tupleDomain T varType D xs) (BitVec.allOnes W) := by
  refine ⟨Set.Subset.rfl, fun k ↦ ?_⟩
  simp [(enc.symm k).2]

/-- Bitwise AND `&&&` represents set intersection (Section 4 / Proposition 1, `main.tex:370`). -/
theorem RepresentsSatSet.and {n W : ℕ} {xs : Fin n ↪ V}
    {enc : tupleDomain T varType D xs ≃ Fin W} {S₁ S₂ : Set (Fin n → D)} {bv₁ bv₂ : BitVec W}
    (h₁ : RepresentsSatSet enc S₁ bv₁) (h₂ : RepresentsSatSet enc S₂ bv₂) :
    RepresentsSatSet enc (S₁ ∩ S₂) (bv₁ &&& bv₂) := by
  refine ⟨Set.inter_subset_left.trans h₁.1, fun k ↦ ?_⟩
  simp [h₁.2 k, h₂.2 k]

/-- Bitwise OR `|||` represents set union (Section 4 / Proposition 1, `main.tex:370`). -/
theorem RepresentsSatSet.or {n W : ℕ} {xs : Fin n ↪ V}
    {enc : tupleDomain T varType D xs ≃ Fin W} {S₁ S₂ : Set (Fin n → D)} {bv₁ bv₂ : BitVec W}
    (h₁ : RepresentsSatSet enc S₁ bv₁) (h₂ : RepresentsSatSet enc S₂ bv₂) :
    RepresentsSatSet enc (S₁ ∪ S₂) (bv₁ ||| bv₂) := by
  refine ⟨Set.union_subset h₁.1 h₂.1, fun k ↦ ?_⟩
  simp [h₁.2 k, h₂.2 k]

/-- Bitwise NOT `~~~` represents complement in `tupleDomain` (Section 4 / Proposition 1,
`main.tex:370`). -/
theorem RepresentsSatSet.not {n W : ℕ} {xs : Fin n ↪ V}
    {enc : tupleDomain T varType D xs ≃ Fin W} {S : Set (Fin n → D)} {bv : BitVec W}
    (h : RepresentsSatSet enc S bv) :
    RepresentsSatSet enc (tupleDomain T varType D xs \ S) (~~~bv) := by
  refine ⟨Set.sdiff_subset, fun k ↦ ?_⟩
  simp only [BitVec.getElem_not, Bool.not_eq_true', Set.mem_sdiff, (enc.symm k).2, true_and,
    ← h.2 k]
  cases bv[k.val] <;> simp

/-- Conjunction formula bit vector equals bitwise AND (`main.tex:370`). -/
theorem bvOfSatSet_inf [DecidableEq V] {n W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W)
    (ψ₁ ψ₂ : L.Formula V) (h : LayoutCovers (ψ₁ ⊓ ψ₂) xs)
    [DecidablePred fun d : Fin n → D ↦
      (restrictToLayout (ψ₁ ⊓ ψ₂) xs h).Realize (M := D) d]
    [DecidablePred fun d : Fin n → D ↦
      (restrictToLayout ψ₁ xs (layoutCovers_inf_iff.mp h).1).Realize (M := D) d]
    [DecidablePred fun d : Fin n → D ↦
      (restrictToLayout ψ₂ xs (layoutCovers_inf_iff.mp h).2).Realize (M := D) d] :
    bvOfSatSet enc (ψ₁ ⊓ ψ₂) h =
      bvOfSatSet enc ψ₁ (layoutCovers_inf_iff.mp h).1 &&&
      bvOfSatSet enc ψ₂ (layoutCovers_inf_iff.mp h).2 := by
  have hrep := representsSatSet_bvOfSatSet enc (ψ₁ ⊓ ψ₂) h
  rw [satSet_inf T varType D ψ₁ ψ₂ xs h] at hrep
  exact hrep.unique ((representsSatSet_bvOfSatSet enc ψ₁ _).and
    (representsSatSet_bvOfSatSet enc ψ₂ _))

/-- Disjunction formula bit vector equals bitwise OR (`main.tex:370`). -/
theorem bvOfSatSet_sup [DecidableEq V] {n W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W)
    (ψ₁ ψ₂ : L.Formula V) (h : LayoutCovers (ψ₁ ⊔ ψ₂) xs)
    [DecidablePred fun d : Fin n → D ↦
      (restrictToLayout (ψ₁ ⊔ ψ₂) xs h).Realize (M := D) d]
    [DecidablePred fun d : Fin n → D ↦
      (restrictToLayout ψ₁ xs (layoutCovers_sup_iff.mp h).1).Realize (M := D) d]
    [DecidablePred fun d : Fin n → D ↦
      (restrictToLayout ψ₂ xs (layoutCovers_sup_iff.mp h).2).Realize (M := D) d] :
    bvOfSatSet enc (ψ₁ ⊔ ψ₂) h =
      bvOfSatSet enc ψ₁ (layoutCovers_sup_iff.mp h).1 |||
      bvOfSatSet enc ψ₂ (layoutCovers_sup_iff.mp h).2 := by
  have hrep := representsSatSet_bvOfSatSet enc (ψ₁ ⊔ ψ₂) h
  rw [satSet_sup T varType D ψ₁ ψ₂ xs h] at hrep
  exact hrep.unique ((representsSatSet_bvOfSatSet enc ψ₁ _).or
    (representsSatSet_bvOfSatSet enc ψ₂ _))

/-- Negation formula bit vector equals bitwise NOT (`main.tex:370`). -/
theorem bvOfSatSet_not [DecidableEq V] {n W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W)
    (ψ : L.Formula V) (h : LayoutCovers ψ.not xs)
    [DecidablePred fun d : Fin n → D ↦
      (restrictToLayout ψ.not xs h).Realize (M := D) d]
    [DecidablePred fun d : Fin n → D ↦
      (restrictToLayout ψ xs (layoutCovers_not_iff.mp h)).Realize (M := D) d] :
    bvOfSatSet enc ψ.not h = ~~~bvOfSatSet enc ψ (layoutCovers_not_iff.mp h) := by
  have hrep := representsSatSet_bvOfSatSet enc ψ.not h
  rw [satSet_not T varType D ψ xs h] at hrep
  exact hrep.unique (representsSatSet_bvOfSatSet enc ψ _).not

end BitVecEncoding

/-! ### Bit vector variable addition, swapping, and quantifier reduction -/

section BitVecOperations

variable {L : Language.{u, v}} {ι : Type u''} {V : Type u'}
variable {T : TypeSignature L ι} {varType : V → ι} {D : Type w} [L.Structure D]

/-- Helper: removing position `i` from a tuple in `tupleDomain (insertLayout xs i y hy)` yields a
tuple in `tupleDomain xs`. -/
private theorem removeNth_mem_tupleDomain_insert {n : ℕ} {xs : Fin n ↪ V}
    {i : Fin (n + 1)} {y : V} {hy : y ∉ Set.range xs}
    {d' : Fin (n + 1) → D} (hd' : d' ∈ tupleDomain T varType D (insertLayout xs i y hy)) :
    Fin.removeNth i d' ∈ tupleDomain T varType D xs := by
  rw [mem_tupleDomain_iff]
  intro k
  have hk := (mem_tupleDomain_iff.mp hd') (i.succAbove k)
  simpa [Fin.removeNth] using hk

/-- Helper: inserting `e ∈ τ_{x_i}^S` into a tuple in `tupleDomain (removeLayout xs i)` yields a
tuple in `tupleDomain xs`. -/
private theorem insertNth_mem_tupleDomain_remove {n : ℕ} {xs : Fin (n + 1) ↪ V}
    {i : Fin (n + 1)} {d : Fin n → D} (hd : d ∈ tupleDomain T varType D (removeLayout xs i))
    {e : D} (he : e ∈ T.typeInterp D (varType (xs i))) :
    Fin.insertNth i e d ∈ tupleDomain T varType D xs := by
  rw [mem_tupleDomain_iff]
  intro k
  by_cases hk : k = i
  · subst hk; simpa using he
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    simpa using (mem_tupleDomain_iff.mp hd) j

/-- Helper: precomposing a tuple in `tupleDomain (swapLayout xs i j)` by `Equiv.swap i j` yields
a tuple in `tupleDomain xs`. -/
private theorem comp_swap_mem_tupleDomain {n : ℕ} {xs : Fin n ↪ V} {i j : Fin n}
    {d' : Fin n → D} (hd' : d' ∈ tupleDomain T varType D (swapLayout xs i j)) :
    d' ∘ Equiv.swap i j ∈ tupleDomain T varType D xs := by
  rw [mem_tupleDomain_iff]
  intro k
  have hk := (mem_tupleDomain_iff.mp hd') (Equiv.swap i j k)
  simpa using hk

/-- Bit vector operation for adding a fresh variable `y ∉ xs` at position `i : Fin (n + 1)`
(Section 4 / Proposition 2, `main.tex:405-450`). -/
def bvAddVar {n W W' : ℕ} {xs : Fin n ↪ V} {i : Fin (n + 1)} {y : V} {hy : y ∉ Set.range xs}
    (enc : tupleDomain T varType D xs ≃ Fin W)
    (enc' : tupleDomain T varType D (insertLayout xs i y hy) ≃ Fin W')
    (bv : BitVec W) : BitVec W' :=
  Cslib.BitString.equivBitVec fun k : Fin W' ↦
    let d' := enc'.symm k
    bv[(enc ⟨Fin.removeNth i d'.1, removeNth_mem_tupleDomain_insert d'.2⟩).val]

/-- Soundness of `bvAddVar` against Proposition 2 (`prop:varadd`, `main.tex:405-450`). -/
theorem representsSatSet_bvAddVar [DecidableEq V] {n W W' : ℕ}
    {φ : L.Formula V} {xs : Fin n ↪ V} {hfree : LayoutCovers φ xs}
    {i : Fin (n + 1)} {y : V} {hy : y ∉ Set.range xs}
    (enc : tupleDomain T varType D xs ≃ Fin W)
    (enc' : tupleDomain T varType D (insertLayout xs i y hy) ≃ Fin W')
    {bv : BitVec W} (hbv : RepresentsSatSet enc (satSet T varType D φ xs hfree) bv) :
    RepresentsSatSet enc'
      (satSet T varType D φ (insertLayout xs i y hy) (hfree.insertLayout i y hy))
      (bvAddVar enc enc' bv) := by
  rw [satSet_insertLayout T varType D φ xs hfree i y hy]
  refine ⟨fun d' hd' ↦ ?_, fun k ↦ ?_⟩
  · rw [mem_tupleDomain_iff]
    intro m
    by_cases hm : m = i
    · subst hm; simpa using hd'.2
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm
      have hdom := satSet_subset_tupleDomain T varType D φ xs hfree hd'.1
      have hj := (mem_tupleDomain_iff.mp hdom) j
      simpa [Fin.removeNth] using hj
  · simp only [bvAddVar, Cslib.BitString.getElem_equivBitVec, Set.mem_ofPred_eq]
    have hmem := hbv.2 (enc ⟨Fin.removeNth i (enc'.symm k).1,
      removeNth_mem_tupleDomain_insert (enc'.symm k).2⟩)
    simp only [Equiv.symm_apply_apply] at hmem
    have hyk : (enc'.symm k).1 i ∈ T.typeInterp D (varType y) := by
      have := (mem_tupleDomain_iff.mp (enc'.symm k).2) i
      simpa using this
    exact hmem.trans (and_iff_left hyk).symm

/-- Helper: casting `ord.enum` along an equality of type indices preserves the underlying domain
element. -/
private theorem enum_val_cast
    (ord : TypeOrdering T D) {t₁ t₂ : ι} (ht : t₁ = t₂) (c : Fin (ord.size t₁)) :
    (ord.enum t₂ (Fin.cast (congrArg ord.size ht) c)).1 = (ord.enum t₁ c).1 := by
  subst ht
  rfl

/-- Appending a fresh variable at the last position under `tupleDomainEquiv` copies the original
bit vector $|\tau_y^S|$ times (`main.tex:405`: "copying the original bit vector $|\tau_y^S|$
times"). -/
theorem bvAddVar_last_eq_replicate {n : ℕ} (ord : TypeOrdering T D)
    (xs : Fin n ↪ V) (y : V) (hy : y ∉ Set.range xs)
    (bv : BitVec (ord.layoutWidth varType xs)) :
    let xs' := insertLayout xs (Fin.last n) y hy
    let W := ord.layoutWidth varType xs
    let M := ord.size (varType y)
    have hW : ord.layoutWidth varType xs' = W * M := by
      simp only [TypeOrdering.layoutWidth, xs', W, M, Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hsucc : (Fin.last n).succAbove k = k.castSucc := congrFun Fin.succAbove_last k
        rw [← hsucc, insertLayout_apply_succAbove]
      · simp
    bvAddVar (ord.tupleDomainEquiv varType xs) (ord.tupleDomainEquiv varType xs') bv =
      (BitVec.replicate M bv).cast hW.symm := by
  intro xs' W M hW
  apply BitVec.eq_of_getElem_eq
  intro k hk
  have hkWM : k < W * M := hW ▸ hk
  have hcast : ((BitVec.replicate M bv).cast hW.symm)[k] =
      (BitVec.replicate M bv)[k]'hkWM := by
    simp
  rw [hcast, bvAddVar, Cslib.BitString.getElem_equivBitVec]
  set d' := (ord.tupleDomainEquiv varType xs').symm ⟨k, hk⟩
  set c' := finPiFinEquiv.symm (⟨k, hk⟩ : Fin (ord.layoutWidth varType xs'))
  have hc'k : (finPiFinEquiv c' : ℕ) = k := by
    have h1 : finPiFinEquiv c' = ⟨k, hk⟩ := Equiv.apply_symm_apply finPiFinEquiv ⟨k, hk⟩
    exact congrArg Fin.val h1
  have hrem_idx :
      (ord.tupleDomainEquiv varType xs
        ⟨Fin.removeNth (Fin.last n) d'.1, removeNth_mem_tupleDomain_insert d'.2⟩).val =
      k % W := by
    rw [TypeOrdering.tupleDomainEquiv_apply]
    have hcoords : ord.coordsEquiv varType xs
        ⟨Fin.removeNth (Fin.last n) d'.1, removeNth_mem_tupleDomain_insert d'.2⟩ =
        fun j : Fin n ↦ Fin.cast (by
          have hs : (Fin.last n).succAbove j = j.castSucc := congrFun Fin.succAbove_last j
          rw [← hs, insertLayout_apply_succAbove]) (c' j.castSucc) := by
      funext j
      apply Fin.ext
      simp only [TypeOrdering.coordsEquiv_apply, Fin.val_cast]
      have hs : (Fin.last n).succAbove j = j.castSucc := congrFun Fin.succAbove_last j
      have hd'j : Fin.removeNth (Fin.last n) d'.1 j =
          (ord.enum (varType (xs' j.castSucc)) (c' j.castSucc)).1 := by
        simp only [Fin.removeNth, hs]
        exact TypeOrdering.coordsEquiv_symm_apply ord varType xs' c' j.castSucc
      have hty : varType (xs' j.castSucc) = varType (xs j) := by
        rw [← hs, insertLayout_apply_succAbove]
      have hsub : (⟨Fin.removeNth (Fin.last n) d'.1 j,
          (mem_tupleDomain_iff.mp (removeNth_mem_tupleDomain_insert d'.2)) j⟩ :
            T.typeInterp D (varType (xs j))) =
          ord.enum (varType (xs j)) (Fin.cast (congrArg ord.size hty) (c' j.castSucc)) := by
        apply Subtype.ext
        exact hd'j.trans (enum_val_cast ord hty (c' j.castSucc)).symm
      rw [hsub, Equiv.symm_apply_apply]
      rfl
    have hval1 : (finPiFinEquiv (ord.coordsEquiv varType xs
        ⟨Fin.removeNth (Fin.last n) d'.1, removeNth_mem_tupleDomain_insert d'.2⟩) : ℕ) =
        (finPiFinEquiv (fun j : Fin n ↦ c' j.castSucc) : ℕ) := by
      rw [hcoords]
      simp only [finPiFinEquiv_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_cast]
      congr 1
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      have hs : (Fin.last n).succAbove (Fin.castLE j.is_lt.le l) =
          (Fin.castLE j.is_lt.le l).castSucc := congrFun Fin.succAbove_last _
      rw [← hs, insertLayout_apply_succAbove]
    have hprodW : (∏ j : Fin n, ord.size (varType (xs' j.castSucc))) = W := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hs : (Fin.last n).succAbove j = j.castSucc := congrFun Fin.succAbove_last j
      rw [← hs, insertLayout_apply_succAbove]
    rw [hval1, ← hprodW, ← finPiFinEquiv_val_mod_prefix c', hc'k]
  have hWpos : 0 < W := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hkWM
    exact Nat.not_lt_zero k hkWM
  have hrep : (BitVec.replicate M bv)[k]'hkWM = bv[k % W]'(Nat.mod_lt k hWpos) := by
    rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_replicate,
      BitVec.getLsbD_eq_getElem (Nat.mod_lt k hWpos)]
    simp [hkWM, W]
  rw [hrep]
  dsimp only
  congr 1

/-- Bit vector operation for swapping variables at positions `i` and `j`
(Section 4 / Proposition 3, `main.tex:452-505`). -/
def bvSwapVars {n W W' : ℕ} {xs : Fin n ↪ V} {i j : Fin n}
    (enc : tupleDomain T varType D xs ≃ Fin W)
    (enc' : tupleDomain T varType D (swapLayout xs i j) ≃ Fin W')
    (bv : BitVec W) : BitVec W' :=
  Cslib.BitString.equivBitVec fun k : Fin W' ↦
    let d' := enc'.symm k
    bv[(enc ⟨d'.1 ∘ Equiv.swap i j, comp_swap_mem_tupleDomain d'.2⟩).val]

/-- Soundness of `bvSwapVars` against Proposition 3 (`prop:varswap`, `main.tex:452-505`). -/
theorem representsSatSet_bvSwapVars [DecidableEq V] {n W W' : ℕ}
    {φ : L.Formula V} {xs : Fin n ↪ V} {hfree : LayoutCovers φ xs} {i j : Fin n}
    (enc : tupleDomain T varType D xs ≃ Fin W)
    (enc' : tupleDomain T varType D (swapLayout xs i j) ≃ Fin W')
    {bv : BitVec W} (hbv : RepresentsSatSet enc (satSet T varType D φ xs hfree) bv) :
    RepresentsSatSet enc'
      (satSet T varType D φ (swapLayout xs i j) (hfree.swapLayout i j))
      (bvSwapVars enc enc' bv) := by
  refine ⟨satSet_subset_tupleDomain T varType D φ _ _, fun k ↦ ?_⟩
  simp only [bvSwapVars, Cslib.BitString.getElem_equivBitVec]
  rw [mem_satSet_swapLayout_iff T varType D φ xs hfree i j]
  have hmem := hbv.2 (enc ⟨(enc'.symm k).1 ∘ Equiv.swap i j,
    comp_swap_mem_tupleDomain (enc'.symm k).2⟩)
  simpa using hmem

/-- For `n = 2`, swapping variables `0` and `1` transposes the $m_0 \times m_1$ bit matrix:
entry at `(c 0, c 1)` in layout `(x, y)` moves to `(c 1, c 0)` in layout `(y, x)`
(`main.tex:452-505`). -/
theorem bvSwapVars_finTwo_transpose (ord : TypeOrdering T D)
    (xs : Fin 2 ↪ V) (bv : BitVec (ord.layoutWidth varType xs))
    (c₀ : Fin (ord.size (varType (xs 0)))) (c₁ : Fin (ord.size (varType (xs 1)))) :
    let xs' := swapLayout xs 0 1
    let idx₁ : ℕ := c₁.val + c₀.val * ord.size (varType (xs 1))
    let idx₀ : ℕ := c₀.val + c₁.val * ord.size (varType (xs 0))
    have h₁ : idx₁ < ord.layoutWidth varType xs' := by
      have hw : ord.layoutWidth varType xs' =
          ord.size (varType (xs 1)) * ord.size (varType (xs 0)) := by
        simp [TypeOrdering.layoutWidth, Fin.prod_univ_two, xs']
      rw [hw]
      calc
        c₁.val + c₀.val * ord.size (varType (xs 1)) <
            ord.size (varType (xs 1)) + c₀.val * ord.size (varType (xs 1)) :=
          Nat.add_lt_add_right c₁.isLt _
        _ = (c₀.val + 1) * ord.size (varType (xs 1)) := by
          rw [Nat.succ_mul, Nat.add_comm]
        _ ≤ ord.size (varType (xs 0)) * ord.size (varType (xs 1)) :=
          Nat.mul_le_mul_right _ c₀.isLt
        _ = ord.size (varType (xs 1)) * ord.size (varType (xs 0)) := Nat.mul_comm _ _
    have h₀ : idx₀ < ord.layoutWidth varType xs := by
      have hw : ord.layoutWidth varType xs =
          ord.size (varType (xs 0)) * ord.size (varType (xs 1)) := by
        simp [TypeOrdering.layoutWidth, Fin.prod_univ_two]
      rw [hw]
      calc
        c₀.val + c₁.val * ord.size (varType (xs 0)) <
            ord.size (varType (xs 0)) + c₁.val * ord.size (varType (xs 0)) :=
          Nat.add_lt_add_right c₀.isLt _
        _ = (c₁.val + 1) * ord.size (varType (xs 0)) := by
          rw [Nat.succ_mul, Nat.add_comm]
        _ ≤ ord.size (varType (xs 1)) * ord.size (varType (xs 0)) :=
          Nat.mul_le_mul_right _ c₁.isLt
        _ = ord.size (varType (xs 0)) * ord.size (varType (xs 1)) := Nat.mul_comm _ _
    (bvSwapVars (ord.tupleDomainEquiv varType xs) (ord.tupleDomainEquiv varType xs') bv)[idx₁]'h₁ =
      bv[idx₀]'h₀ := by
  intro xs' idx₁ idx₀ h₁ h₀
  rw [bvSwapVars, Cslib.BitString.getElem_equivBitVec]
  dsimp only
  congr 1
  have hty0 : varType (xs 1) = varType (xs' 0) := by simp [xs']
  have hty1 : varType (xs 0) = varType (xs' 1) := by simp [xs']
  let c' : ∀ k : Fin 2, Fin (ord.size (varType (xs' k))) :=
    Fin.cases (Fin.cast (congrArg ord.size hty0) c₁)
      (Fin.cases (Fin.cast (congrArg ord.size hty1) c₀) (fun i ↦ i.elim0))
  have hc'0 : c' 0 = Fin.cast (congrArg ord.size hty0) c₁ := rfl
  have hc'1 : c' 1 = Fin.cast (congrArg ord.size hty1) c₀ := rfl
  have hc'_idx : finPiFinEquiv c' = ⟨idx₁, h₁⟩ := by
    apply Fin.ext
    rw [finPiFinEquiv_finTwo, hc'0, hc'1]
    simp [idx₁, xs']
  let d' := (ord.coordsEquiv varType xs').symm c'
  have hidx_eq : ord.tupleDomainEquiv varType xs' d' = ⟨idx₁, h₁⟩ := by
    rw [TypeOrdering.tupleDomainEquiv_apply]
    change finPiFinEquiv (ord.coordsEquiv varType xs' ((ord.coordsEquiv varType xs').symm c')) =
      ⟨idx₁, h₁⟩
    rw [Equiv.apply_symm_apply]
    exact hc'_idx
  have hd'_eq : (ord.tupleDomainEquiv varType xs').symm ⟨idx₁, h₁⟩ = d' := by
    rw [← hidx_eq, Equiv.symm_apply_apply]
  have hsub_d' : (⟨((ord.tupleDomainEquiv varType xs').symm ⟨idx₁, h₁⟩).1 ∘ Equiv.swap 0 1,
      comp_swap_mem_tupleDomain ((ord.tupleDomainEquiv varType xs').symm ⟨idx₁, h₁⟩).2⟩ :
        tupleDomain T varType D xs) =
      ⟨d'.1 ∘ Equiv.swap 0 1, comp_swap_mem_tupleDomain d'.2⟩ :=
    Subtype.ext (by rw [hd'_eq])
  rw [hsub_d']
  let c : ∀ k : Fin 2, Fin (ord.size (varType (xs k))) :=
    Fin.cases c₀ (Fin.cases c₁ (fun i ↦ i.elim0))
  have hcoords : ord.coordsEquiv varType xs
      ⟨d'.1 ∘ Equiv.swap 0 1, comp_swap_mem_tupleDomain d'.2⟩ = c := by
    funext k
    refine Fin.cases ?_ (Fin.cases ?_ (fun i ↦ i.elim0)) k
    · apply Fin.ext
      simp only [TypeOrdering.coordsEquiv_apply, Function.comp_apply, Equiv.swap_apply_left, c,
        Fin.cases_zero]
      have hd1 : d'.1 1 = (ord.enum (varType (xs 0)) c₀).1 := by
        have h1 := TypeOrdering.coordsEquiv_symm_apply ord varType xs' c' 1
        change d'.1 1 = _ at h1
        rw [h1, hc'1]
        exact enum_val_cast ord hty1 c₀
      have hsub : (⟨d'.1 1, (mem_tupleDomain_iff.mp (comp_swap_mem_tupleDomain d'.2)) 0⟩ :
          T.typeInterp D (varType (xs 0))) = ord.enum (varType (xs 0)) c₀ :=
        Subtype.ext hd1
      rw [hsub, Equiv.symm_apply_apply]
    · apply Fin.ext
      simp only [TypeOrdering.coordsEquiv_apply, Function.comp_apply, Fin.succ_zero_eq_one,
        Equiv.swap_apply_right, c]
      have hd0 : d'.1 0 = (ord.enum (varType (xs 1)) c₁).1 := by
        have h0' := TypeOrdering.coordsEquiv_symm_apply ord varType xs' c' 0
        change d'.1 0 = _ at h0'
        rw [h0', hc'0]
        exact enum_val_cast ord hty0 c₁
      have hsub : (⟨d'.1 0, (mem_tupleDomain_iff.mp (comp_swap_mem_tupleDomain d'.2)) 1⟩ :
          T.typeInterp D (varType (xs 1))) = ord.enum (varType (xs 1)) c₁ :=
        Subtype.ext hd0
      rw [hsub, Equiv.symm_apply_apply]
      rfl
  rw [TypeOrdering.tupleDomainEquiv_apply, hcoords, finPiFinEquiv_finTwo]
  rfl

/-- Bit vector universal quantifier elimination collapsing axis `i : Fin (n + 1)`
(Section 4 / Proposition 4, `main.tex:638-665`). -/
def bvAll {n W W' : ℕ} (ord : TypeOrdering T D) {xs : Fin (n + 1) ↪ V} (i : Fin (n + 1))
    (enc : tupleDomain T varType D xs ≃ Fin W)
    (enc' : tupleDomain T varType D (removeLayout xs i) ≃ Fin W')
    (bv : BitVec W) : BitVec W' :=
  Cslib.BitString.equivBitVec fun k : Fin W' ↦
    let d := enc'.symm k
    (List.finRange (ord.size (varType (xs i)))).all fun r ↦
      let e := ord.enum (varType (xs i)) r
      bv[(enc ⟨Fin.insertNth i e.1 d.1, insertNth_mem_tupleDomain_remove d.2 e.2⟩).val]

/-- Bit vector existential quantifier elimination collapsing axis `i : Fin (n + 1)`
(Section 4 / Proposition 4, `main.tex:638-665`). -/
def bvEx {n W W' : ℕ} (ord : TypeOrdering T D) {xs : Fin (n + 1) ↪ V} (i : Fin (n + 1))
    (enc : tupleDomain T varType D xs ≃ Fin W)
    (enc' : tupleDomain T varType D (removeLayout xs i) ≃ Fin W')
    (bv : BitVec W) : BitVec W' :=
  Cslib.BitString.equivBitVec fun k : Fin W' ↦
    let d := enc'.symm k
    (List.finRange (ord.size (varType (xs i)))).any fun r ↦
      let e := ord.enum (varType (xs i)) r
      bv[(enc ⟨Fin.insertNth i e.1 d.1, insertNth_mem_tupleDomain_remove d.2 e.2⟩).val]

/-- Soundness of `bvAll` against Proposition 4, bullet 1 (`prop:quant`, `main.tex:638-665`). -/
theorem representsSatSet_bvAll [DecidableEq V] {n W W' : ℕ} (ord : TypeOrdering T D)
    {ψ : L.Formula V} {xs : Fin (n + 1) ↪ V} {hfree : LayoutCovers ψ xs} (i : Fin (n + 1))
    (enc : tupleDomain T varType D xs ≃ Fin W)
    (enc' : tupleDomain T varType D (removeLayout xs i) ≃ Fin W')
    {bv : BitVec W} (hbv : RepresentsSatSet enc (satSet T varType D ψ xs hfree) bv) :
    RepresentsSatSet enc'
      (satSet T varType D (typedAll T varType (xs i) ψ) (removeLayout xs i)
        (hfree.typedAll T varType i))
      (bvAll ord i enc enc' bv) := by
  rw [satSet_typedAll T varType D ψ xs hfree i]
  refine ⟨fun _ hd ↦ hd.1, fun k ↦ ?_⟩
  simp only [bvAll, Cslib.BitString.getElem_equivBitVec, Fin.eta, List.all_eq_true,
    List.mem_finRange, forall_true_left, Set.mem_ofPred_eq, (enc'.symm k).2, true_and]
  constructor
  · intro hall e he
    let r := (ord.enum (varType (xs i))).symm ⟨e, he⟩
    have hr := hall r
    have hmem := (hbv.2 (enc ⟨Fin.insertNth i (ord.enum (varType (xs i)) r).1 (enc'.symm k).1,
      insertNth_mem_tupleDomain_remove (enc'.symm k).2 (ord.enum (varType (xs i)) r).2⟩)).mp hr
    have her : (ord.enum (varType (xs i)) r).1 = e := by
      simp [r]
    simpa [her] using hmem
  · intro hall r
    have he := (ord.enum (varType (xs i)) r).2
    have hmem := hall (ord.enum (varType (xs i)) r).1 he
    exact (hbv.2 (enc ⟨Fin.insertNth i (ord.enum (varType (xs i)) r).1 (enc'.symm k).1,
      insertNth_mem_tupleDomain_remove (enc'.symm k).2 he⟩)).mpr (by simpa using hmem)

/-- Soundness of `bvEx` against Proposition 4, bullet 2 (`prop:quant`, `main.tex:638-665`). -/
theorem representsSatSet_bvEx [DecidableEq V] {n W W' : ℕ} (ord : TypeOrdering T D)
    {ψ : L.Formula V} {xs : Fin (n + 1) ↪ V} {hfree : LayoutCovers ψ xs} (i : Fin (n + 1))
    (enc : tupleDomain T varType D xs ≃ Fin W)
    (enc' : tupleDomain T varType D (removeLayout xs i) ≃ Fin W')
    {bv : BitVec W} (hbv : RepresentsSatSet enc (satSet T varType D ψ xs hfree) bv) :
    RepresentsSatSet enc'
      (satSet T varType D (typedEx T varType (xs i) ψ) (removeLayout xs i)
        (hfree.typedEx T varType i))
      (bvEx ord i enc enc' bv) := by
  rw [satSet_typedEx T varType D ψ xs hfree i]
  refine ⟨fun _ hd ↦ hd.1, fun k ↦ ?_⟩
  simp only [bvEx, Cslib.BitString.getElem_equivBitVec, Fin.eta, List.any_eq_true,
    List.mem_finRange, true_and, Set.mem_ofPred_eq, (enc'.symm k).2]
  constructor
  · rintro ⟨r, hr⟩
    have he := (ord.enum (varType (xs i)) r).2
    have hmem := (hbv.2 (enc ⟨Fin.insertNth i (ord.enum (varType (xs i)) r).1 (enc'.symm k).1,
      insertNth_mem_tupleDomain_remove (enc'.symm k).2 he⟩)).mp hr
    exact ⟨(ord.enum (varType (xs i)) r).1, he, by simpa using hmem⟩
  · rintro ⟨e, he, hmem⟩
    let r := (ord.enum (varType (xs i))).symm ⟨e, he⟩
    have her : (ord.enum (varType (xs i)) r).1 = e := by simp [r]
    refine ⟨r, (hbv.2 (enc ⟨Fin.insertNth i (ord.enum (varType (xs i)) r).1 (enc'.symm k).1,
      insertNth_mem_tupleDomain_remove (enc'.symm k).2
        (ord.enum (varType (xs i)) r).2⟩)).mpr ?_⟩
    simpa [her] using hmem

/-- SIMD slicewise bitwise AND reduction across `M` contiguous slices of width `W'`
(`main.tex:638`: "collapsing the corresponding dimension of our bit matrix using a conjunction
operation"). -/
def bvAllSliceFold {W W' : ℕ} (M : ℕ) (bv : BitVec W) : BitVec W' :=
  (List.finRange M).foldr (fun r acc ↦ bv.extractLsb' (r.val * W') W' &&& acc) (BitVec.allOnes W')

/-- SIMD slicewise bitwise OR reduction across `M` contiguous slices of width `W'`
(`main.tex:638`: "collapsing the corresponding dimension of our bit matrix using a ... disjunction
operation"). -/
def bvExSliceFold {W W' : ℕ} (M : ℕ) (bv : BitVec W) : BitVec W' :=
  (List.finRange M).foldr (fun r acc ↦ bv.extractLsb' (r.val * W') W' ||| acc) (0#W')

/-- Bitwise indexing of `bvAllSliceFold`. -/
private theorem getElem_foldr_and {W' : ℕ} {α : Type*} (l : List α) (f : α → BitVec W')
    (k : ℕ) (hk : k < W') :
    (l.foldr (fun a acc ↦ f a &&& acc) (BitVec.allOnes W'))[k] = l.all (fun a ↦ (f a)[k]) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp [ih]

/-- Bitwise indexing of `bvExSliceFold`. -/
private theorem getElem_foldr_or {W' : ℕ} {α : Type*} (l : List α) (f : α → BitVec W')
    (k : ℕ) (hk : k < W') :
    (l.foldr (fun a acc ↦ f a ||| acc) (0#W'))[k] = l.any (fun a ↦ (f a)[k]) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp [ih]

/-- Bitwise evaluation of `bvAllSliceFold`. -/
@[simp]
theorem getElem_bvAllSliceFold {W W' : ℕ} (M : ℕ) (bv : BitVec W) (k : ℕ) (hk : k < W') :
    (bvAllSliceFold (W' := W') M bv)[k] =
      (List.finRange M).all (fun r ↦ bv.getLsbD (r.val * W' + k)) := by
  rw [bvAllSliceFold, getElem_foldr_and]
  congr 1
  funext r
  rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb']
  simp [hk]

/-- Bitwise evaluation of `bvExSliceFold`. -/
@[simp]
theorem getElem_bvExSliceFold {W W' : ℕ} (M : ℕ) (bv : BitVec W) (k : ℕ) (hk : k < W') :
    (bvExSliceFold (W' := W') M bv)[k] =
      (List.finRange M).any (fun r ↦ bv.getLsbD (r.val * W' + k)) := by
  rw [bvExSliceFold, getElem_foldr_or]
  congr 1
  funext r
  rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb']
  simp [hk]

/-- Helper: index of `Fin.insertNth (Fin.last n) e d` under `tupleDomainEquiv` equals
`r * W' + k`. -/
private theorem tupleDomainEquiv_insertNth_last {n : ℕ} (ord : TypeOrdering T D)
    (xs : Fin (n + 1) ↪ V) (k : Fin (ord.layoutWidth varType (removeLayout xs (Fin.last n))))
    (r : Fin (ord.size (varType (xs (Fin.last n))))) :
    let d := (ord.tupleDomainEquiv varType (removeLayout xs (Fin.last n))).symm k
    let e := ord.enum (varType (xs (Fin.last n))) r
    (ord.tupleDomainEquiv varType xs
      ⟨Fin.insertNth (Fin.last n) e.1 d.1, insertNth_mem_tupleDomain_remove d.2 e.2⟩).val =
      r.val * ord.layoutWidth varType (removeLayout xs (Fin.last n)) + k.val := by
  intro d e
  rw [TypeOrdering.tupleDomainEquiv_apply, finPiFinEquiv_val_succ_last, add_comm]
  congr 1
  · congr 1
    · simp only [TypeOrdering.coordsEquiv_apply]
      have hsub : (⟨Fin.insertNth (α := fun _ ↦ D) (Fin.last n) e.1 d.1 (Fin.last n),
          (mem_tupleDomain_iff.mp (insertNth_mem_tupleDomain_remove d.2 e.2)) (Fin.last n)⟩ :
            T.typeInterp D (varType (xs (Fin.last n)))) = e := by
        apply Subtype.ext
        exact Fin.insertNth_apply_same (α := fun _ ↦ D) (Fin.last n) e.1 d.1
      rw [hsub]
      simp [e]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hs : (Fin.last n).succAbove j = j.castSucc := congrFun Fin.succAbove_last j
      simp [removeLayout_apply, hs]
  · set c := finPiFinEquiv.symm k
    have hck : (finPiFinEquiv c : ℕ) = k.val := by
      have h1 : finPiFinEquiv c = k := Equiv.apply_symm_apply finPiFinEquiv k
      exact congrArg Fin.val h1
    rw [← hck]
    simp only [finPiFinEquiv_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hs : (Fin.last n).succAbove j = j.castSucc := congrFun Fin.succAbove_last j
    have hcoord :
        (ord.coordsEquiv varType xs
          ⟨Fin.insertNth (Fin.last n) e.1 d.1, insertNth_mem_tupleDomain_remove d.2 e.2⟩
          j.castSucc).val = (c j).val := by
      simp only [TypeOrdering.coordsEquiv_apply]
      have hd : Fin.insertNth (α := fun _ ↦ D) (Fin.last n) e.1 d.1 j.castSucc =
          (ord.enum (varType (removeLayout xs (Fin.last n) j)) (c j)).1 := by
        rw [← hs, Fin.insertNth_apply_succAbove]
        exact TypeOrdering.coordsEquiv_symm_apply ord varType (removeLayout xs (Fin.last n)) c j
      have hty : varType (removeLayout xs (Fin.last n) j) = varType (xs j.castSucc) := by
        simp [removeLayout_apply, hs]
      have hsub : (⟨Fin.insertNth (α := fun _ ↦ D) (Fin.last n) e.1 d.1 j.castSucc,
          (mem_tupleDomain_iff.mp (insertNth_mem_tupleDomain_remove d.2 e.2)) j.castSucc⟩ :
          T.typeInterp D (varType (xs j.castSucc))) =
          ord.enum (varType (xs j.castSucc)) (Fin.cast (congrArg ord.size hty) (c j)) := by
        apply Subtype.ext
        exact hd.trans (enum_val_cast ord hty (c j)).symm
      rw [hsub, Equiv.symm_apply_apply]
      rfl
    rw [hcoord]
    congr 1
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hsl : (Fin.last n).succAbove (Fin.castLE j.is_lt.le l) =
        (Fin.castLE j.is_lt.le l).castSucc := congrFun Fin.succAbove_last _
    simp [removeLayout_apply, hsl]

/-- Eliminating the last variable under `tupleDomainEquiv` via `bvAll` equals SIMD slicewise
bitwise AND folding `bvAllSliceFold` (`main.tex:638-665`). -/
theorem bvAll_last_eq_sliceFold {n : ℕ} (ord : TypeOrdering T D) (xs : Fin (n + 1) ↪ V)
    (bv : BitVec (ord.layoutWidth varType xs)) :
    bvAll ord (Fin.last n) (ord.tupleDomainEquiv varType xs)
      (ord.tupleDomainEquiv varType (removeLayout xs (Fin.last n))) bv =
      bvAllSliceFold (ord.size (varType (xs (Fin.last n)))) bv := by
  apply BitVec.eq_of_getElem_eq
  intro k hk
  rw [bvAll, Cslib.BitString.getElem_equivBitVec, bvAllSliceFold, getElem_foldr_and]
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_finRange, forall_true_left]
  refine forall_congr' fun r ↦ ?_
  have hidx := tupleDomainEquiv_insertNth_last ord xs ⟨k, hk⟩ r
  have hlt : r.val * ord.layoutWidth varType (removeLayout xs (Fin.last n)) + k <
      ord.layoutWidth varType xs := by
    rw [← hidx]
    exact (ord.tupleDomainEquiv varType xs _).isLt
  rw [BitVec.getElem_extractLsb', BitVec.getLsbD_eq_getElem hlt]
  dsimp only at hidx ⊢
  simp only [hidx]

/-- Eliminating the last variable under `tupleDomainEquiv` via `bvEx` equals SIMD slicewise
bitwise OR folding `bvExSliceFold` (`main.tex:638-665`). -/
theorem bvEx_last_eq_sliceFold {n : ℕ} (ord : TypeOrdering T D) (xs : Fin (n + 1) ↪ V)
    (bv : BitVec (ord.layoutWidth varType xs)) :
    bvEx ord (Fin.last n) (ord.tupleDomainEquiv varType xs)
      (ord.tupleDomainEquiv varType (removeLayout xs (Fin.last n))) bv =
      bvExSliceFold (ord.size (varType (xs (Fin.last n)))) bv := by
  apply BitVec.eq_of_getElem_eq
  intro k hk
  rw [bvEx, Cslib.BitString.getElem_equivBitVec, bvExSliceFold, getElem_foldr_or]
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_finRange, true_and]
  refine exists_congr fun r ↦ ?_
  have hidx := tupleDomainEquiv_insertNth_last ord xs ⟨k, hk⟩ r
  have hlt : r.val * ord.layoutWidth varType (removeLayout xs (Fin.last n)) + k <
      ord.layoutWidth varType xs := by
    rw [← hidx]
    exact (ord.tupleDomainEquiv varType xs _).isLt
  rw [BitVec.getElem_extractLsb', BitVec.getLsbD_eq_getElem hlt]
  dsimp only at hidx ⊢
  simp only [hidx]

end BitVecOperations

/-! ### Value vectors for interpreted terms and atomic bit vectors (`main.tex:670-672`) -/

section TermVectors

variable {L : Language.{u, v}} {ι : Type u''} {V : Type u'} [DecidableEq V]
variable {T : TypeSignature L ι} {varType : V → ι} {D : Type w} [L.Structure D]

/-- Value vector representing an interpreted term `t` over a layout `xs` (`main.tex:670-672`):
entry `k` stores $t^{S[\vec{x}/\vec{d}_k]}$. -/
def termVec {n W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W)
    (t : L.Term V) (ht : TermLayoutCovers t xs) : Fin W → D :=
  fun k ↦ evalTerm t xs ht (enc.symm k).1

/-- Pointwise SIMD evaluation law for compound function terms (`main.tex:672`):
the value vector for $f(t_1, \dots, t_m)$ is obtained by applying $f^S$ pointwise to the value
vectors of $t_1, \dots, t_m$. -/
theorem termVec_func {n m W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W)
    (f : L.Functions m) (ts : Fin m → L.Term V)
    (hft : TermLayoutCovers (Term.func f ts) xs) (k : Fin W) :
    termVec enc (Term.func f ts) hft k =
      funMap f fun j ↦ termVec enc (ts j)
        (fun v hv ↦ hft v (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hv⟩)) k :=
  evalTerm_func f ts xs hft (enc.symm k).1

/-- Bit vector for a relational atom $P(t_1, \dots, t_m)$ computed pointwise from term value
vectors (`main.tex:206`, `main.tex:670-672`). -/
def bvRel {n m W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W)
    (R : L.Relations m) (ts : Fin m → L.Term V) (ht : ∀ j : Fin m, TermLayoutCovers (ts j) xs)
    [DecidablePred fun ds : Fin m → D ↦ RelMap R ds] : BitVec W :=
  Cslib.BitString.equivBitVec fun k : Fin W ↦
    decide (RelMap R fun j ↦ termVec enc (ts j) (ht j) k)

/-- Soundness of `bvRel` against Proposition 1, bullet 4 (`prop:satsetops`, `main.tex:206`). -/
theorem representsSatSet_bvRel {n m W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W)
    (R : L.Relations m) (ts : Fin m → L.Term V) (h : LayoutCovers (R.formula ts) xs)
    [DecidablePred fun ds : Fin m → D ↦ RelMap R ds] :
    RepresentsSatSet enc (satSet T varType D (R.formula ts) xs h)
      (bvRel enc R ts (layoutCovers_rel_iff.mp h)) := by
  rw [satSet_rel T varType D R ts xs h]
  refine ⟨fun _ hd ↦ hd.1, fun k ↦ ?_⟩
  simp only [bvRel, Cslib.BitString.getElem_equivBitVec, Fin.eta, Set.mem_ofPred_eq]
  rw [decide_eq_true_iff]
  exact (and_iff_right (enc.symm k).2).symm

/-- Bit vector for an equality atom $t_1 = t_2$ computed pointwise from term value vectors
(`main.tex:670-672`, e.g. $f(x) + g(x) = 5$). -/
def bvEqual [DecidableEq D] {n W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W)
    (t₁ t₂ : L.Term V) (ht₁ : TermLayoutCovers t₁ xs) (ht₂ : TermLayoutCovers t₂ xs) : BitVec W :=
  Cslib.BitString.equivBitVec fun k : Fin W ↦
    decide (termVec enc t₁ ht₁ k = termVec enc t₂ ht₂ k)

/-- Soundness of `bvEqual` against `satSet_equal` (`main.tex:670-672`). -/
theorem representsSatSet_bvEqual [DecidableEq D] {n W : ℕ} {xs : Fin n ↪ V}
    (enc : tupleDomain T varType D xs ≃ Fin W)
    (t₁ t₂ : L.Term V) (h : LayoutCovers (t₁.equal t₂) xs) :
    RepresentsSatSet enc (satSet T varType D (t₁.equal t₂) xs h)
      (bvEqual enc t₁ t₂ (layoutCovers_equal_iff.mp h).1 (layoutCovers_equal_iff.mp h).2) := by
  rw [satSet_equal T varType D t₁ t₂ xs h]
  refine ⟨fun _ hd ↦ hd.1, fun k ↦ ?_⟩
  simp only [bvEqual, Cslib.BitString.getElem_equivBitVec, Fin.eta, Set.mem_ofPred_eq]
  rw [decide_eq_true_iff]
  exact (and_iff_right (enc.symm k).2).symm

end TermVectors

end Papers.arxiv_2408_07980

end
