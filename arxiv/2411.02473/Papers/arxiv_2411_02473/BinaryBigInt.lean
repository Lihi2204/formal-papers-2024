module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, "Schmidt Decomposition of
   Multipartite States", arXiv:2411.02473 (v5), https://arxiv.org/abs/2411.02473. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02473.ComplexityVerifier
public import PaperLib.Computability.Complexity.ExactThreeCover.Defs

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Prime Enumeration, Binary Big-Int Arithmetic, and X3C Reduction

Develops polynomial-time prime enumeration (`primeOfIdx`), fixed-width `B`-bit LSB-first binary
arithmetic (`bbZero`..`bbEncodeToken`), and the Karp reduction `x3cToSchmidtPartition` inside
`Papers.«arxiv-2411.02473»` under standard Lean axioms.

## Main declarations

- `primeOfIdx`, `primeOfIdx_le`, `computableInPolyTime_primeOfIdx`: polynomial-time prime
  enumeration.
- `bbZero`, `bbAdd`, `bbSub`, `bbOfUnary`, `bbLe`, `bbMul`, `bbDivModState`, `bbDiv`, `bbDvd`,
  `bbEncodeToken`: polynomial-time fixed-width binary big-integer arithmetic and token encoding.
- `tripleWeight`, `x3cProdM`, `x3cProdP`, `x3cBitWidth`, `x3c_bounds`, `x3cToSchmidtPartition`,
  `computableInPolyTime_x3cToSchmidtPartition`: polynomial-time X3C-to-`SCHMIDT-PARTITION` map.

## Source correspondence

- `main.tex` (`arXiv:2411.02473v5`): lines 525–538 (Theorem 9, `\label{thm:Spart}`
  polynomial-time reduction construction).
- `main.tex:529–534` sketches a reduction to `SUBSET SUM` using real logarithms; we construct an
  exact polynomial-time integer prime-product reduction from `exactThreeCoverLanguage`
  (`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2411_02473

open Computability

section PolyTimeHelpers
private abbrev CIP := @ComputableInPolyTime
private abbrev U := unaryUnit
private abbrev EB := encodeBool
private abbrev idB : List Bool → List Bool := id
private abbrev EP {α β αΓ βΓ : Type} := @encodeProdList α β αΓ βΓ
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] : CIP (EP ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] : CIP (EP ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) : CIP ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : CIP ea U f) (hg : CIP ea U g) :
    CIP ea U (fun x ↦ f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub {f g : α → ℕ} (hf : CIP ea U f) (hg : CIP ea U g) :
    CIP ea U (fun x ↦ f x - g x) := (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul {f g : α → ℕ} (hf : CIP ea U f) (hg : CIP ea U g) :
    CIP ea U (fun x ↦ f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma peq {f g : α → ℕ} (hf : CIP ea U f) (hg : CIP ea U g) :
    CIP ea EB (fun x ↦ decide (f x = g x)) := (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma plt {f g : α → ℕ} (hf : CIP ea U f) (hg : CIP ea U g) :
    CIP ea EB (fun x ↦ decide (f x < g x)) := (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma ple {f g : α → ℕ} (hf : CIP ea U f) (hg : CIP ea U g) :
    CIP ea EB (fun x ↦ decide (f x ≤ g x)) := (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : CIP ea id f) (hg : CIP ea U g) :
    CIP ea EB (fun x ↦ (f x).getD (g x) false) := (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma pcons {b : α → Bool} {f : α → List Bool} (hb : CIP ea EB b) (hf : CIP ea id f) :
    CIP ea id (fun x ↦ b x :: f x) := (hb.prodMk hf).comp computableInPolyTime_list_cons
private lemma papp {f g : α → List Bool} (hf : CIP ea id f) (hg : CIP ea id g) :
    CIP ea id (fun x ↦ f x ++ g x) := (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pbool2 [Finite αΓ] (op : Bool → Bool → Bool) {f g : α → Bool}
    (hf : CIP ea EB f) (hg : CIP ea EB g) : CIP ea EB (fun x ↦ op (f x) (g x)) :=
  (hf.ite (hg.ite (pconst (op true true)) (pconst (op true false))) (hg.ite
    (pconst (op false true)) (pconst (op false false)))).of_eq fun x ↦ by
    cases f x <;> cases g x <;> rfl
private lemma cip_of_encode {f : α → β} (h : CIP ea id (fun x ↦ eb (f x))) : CIP ea eb f :=
  let ⟨M⟩ := computableInPolyTime_iff.mp h; computableInPolyTime_iff.mpr ⟨{ M with }⟩
end PolyTimeHelpers

private lemma getD_map_range {n j : ℕ} (f : ℕ → Bool) (hj : j < n) :
    ((List.range n).map f).getD j false = f j := by simp [List.getD_eq_getElem?_getD, hj]
private lemma getD_replicate_false (n j : ℕ) : (List.replicate n false).getD j false = false := by
  by_cases hj : j < n <;> simp [List.getD_eq_getElem?_getD, hj]
private lemma getD_append_left {a b : List Bool} {j : ℕ} (hj : j < a.length) :
    (a ++ b).getD j false = a.getD j false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
private lemma getD_append_right (a b : List Bool) (j : ℕ) :
    (a ++ b).getD (a.length + j) false = b.getD j false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
private lemma bitsVal_succ (k : ℕ) (f : ℕ → Bool) :
    bitsVal (k + 1) f = bitsVal k f + (if f k then 1 else 0) * 2 ^ k := by
  rw [bitsVal_def, Finset.sum_range_succ, ← bitsVal_def]; cases f k <;> simp
private lemma bitsVal_split (a b : ℕ) (f : ℕ → Bool) :
    bitsVal (a + b) f = bitsVal a f + 2 ^ a * bitsVal b (fun j ↦ f (a + j)) := by
  induction b with | zero => simp [bitsVal_def] | succ b ih =>
    rw [← Nat.add_assoc, bitsVal_succ, ih, bitsVal_succ, pow_add]; cases f (a + b) <;> simp; ring
private lemma bitsVal_eq_zero_of_all {B : ℕ} {f : ℕ → Bool} (h : ∀ j < B, f j = false) :
    bitsVal B f = 0 := (bitsVal_congr (g := fun _ ↦ false) h).trans (by simp [bitsVal_def])
private lemma bitsVal_cons (n : ℕ) (b : Bool) (f : ℕ → Bool) : bitsVal (n + 1)
    (fun j ↦ if decide (j = 0) then b else f (j - 1)) = 2 * bitsVal n f + if b then 1 else 0 := by
  rw [show n + 1 = 1 + n by omega, bitsVal_split 1 n,
    bitsVal_congr (B := n) (g := f) fun j _ ↦ by simp]; simp [bitsVal_def]; omega
private lemma mul_lt_two_pow {a b u v : ℕ} (ha : a < 2 ^ u) (hb : b < 2 ^ v) :
    a * b < 2 ^ (u + v) := by
  rw [pow_add]; cases b with | zero => simp | succ b =>
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha b.succ_pos) (Nat.mul_le_mul_left _ hb.le)
private lemma iterUnary_length_const {α : Type} (step : (α × ℕ) × List Bool → List Bool)
    (init : α → List Bool) (L : α → ℕ) (h0 : ∀ x, (init x).length = L x)
    (hs : ∀ x k acc, (step ((x, k), acc)).length = L x) (x : α) (k : ℕ) :
    (iterUnary step init x k).length = L x := by
  cases k <;> simp [iterUnary_zero, iterUnary_succ, h0, hs]

/-! ### 1. Polynomial-time prime enumeration -/

/-- The `j`-th prime number (0-indexed: `primeOfIdx 0 = 2`, `primeOfIdx 1 = 3`, ...). -/
noncomputable def primeOfIdx (j : ℕ) : ℕ := Nat.nth Nat.Prime j
/-- Definitional expansion of `primeOfIdx`. -/
theorem primeOfIdx_def (j : ℕ) : primeOfIdx j = Nat.nth Nat.Prime j := by rfl
/-- Every `primeOfIdx j` is prime. -/
theorem prime_primeOfIdx (j : ℕ) : Nat.Prime (primeOfIdx j) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
/-- `primeOfIdx` is strictly increasing. -/
theorem primeOfIdx_strictMono : StrictMono primeOfIdx :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime
/-- Quadratic upper bound `primeOfIdx j ≤ 16 * (j + 1) ^ 2`. -/
theorem primeOfIdx_le (j : ℕ) : primeOfIdx j ≤ 16 * (j + 1) ^ 2 := nth_prime_le j
/-- Positivity `0 < primeOfIdx j`. -/
theorem primeOfIdx_pos (j : ℕ) : 0 < primeOfIdx j := (prime_primeOfIdx j).pos
/-- Exponential bound `primeOfIdx j < 2 ^ (2 * n + 5)` for all `j ≤ n`. -/
theorem primeOfIdx_lt_two_pow {j n : ℕ} (hjn : j ≤ n) : primeOfIdx j < 2 ^ (2 * n + 5) := by
  have h16 k : 16 * (k + 1) ^ 2 < 2 ^ (2 * k + 5) := by
    induction k with | zero => decide | succ k ih =>
      rw [show 2 * (k + 1) + 5 = (2 * k + 5) + 2 by omega, pow_add]; simp only [sq] at ih ⊢
      nlinarith
  exact lt_of_le_of_lt ((primeOfIdx_strictMono.monotone hjn).trans (primeOfIdx_le n)) (h16 n)
private def isPrimeBool (d : ℕ) : Bool :=
  decide (2 ≤ d) && (List.range d).all (fun k ↦ !(decide (2 ≤ k)) || !(decide (d % k = 0)))
private def primeCount (p : ℕ) : ℕ := ((List.range p).filter isPrimeBool).length
private lemma isPrimeBool_eq_decide (d : ℕ) : isPrimeBool d = decide (Nat.Prime d) := by
  rw [Bool.eq_iff_iff]; simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_le, Nat.prime_def_lt']
  exact and_congr_right fun _ ↦ ⟨fun h m _ hmd ↦ (h m hmd).elim (by omega)
    Nat.dvd_iff_mod_eq_zero.not.mpr, fun h k hkd ↦ by_cases (fun hk : 2 ≤ k ↦
      Or.inr (Nat.dvd_iff_mod_eq_zero.not.mp (h k hk hkd))) fun hk ↦ Or.inl (by omega)⟩
private lemma count_range_le_eq (N k : ℕ) (hk : k < N) :
    ((List.range N).filter fun p ↦ decide (p ≤ k)).length = k + 1 := by
  induction N with | zero => omega | succ N ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with h | rfl
    · simp [ih h, show ¬ N ≤ k by omega]
    · simp [List.filter_eq_self.mpr fun p hp ↦ decide_eq_true (List.mem_range.mp hp).le]
/-- Unary prime enumeration `j ↦ primeOfIdx j` is computable in polynomial time. -/
theorem computableInPolyTime_primeOfIdx :
    ComputableInPolyTime unaryUnit unaryUnit primeOfIdx := by
  have hId := computableInPolyTime_id U
  have hCount : CIP U U primeCount := hId.count_lt (psnd.comp ((ple (pconst 2) hId).and
    (hId.forall_lt ((ple (pconst 2) psnd).not.or
      (peq ((pfst.prodMk psnd).comp computableInPolyTime_mod_unary) (pconst 0)).not))))
  have hB : CIP U U (fun j ↦ 16 * (j + 1) ^ 2 + 2) := (padd (pmul (pconst 16)
    (pmul (padd hId (pconst 1)) (padd hId (pconst 1)))) (pconst 2)).of_eq fun j ↦ by simp; ring
  refine (psub (hB.count_lt (ple (psnd.comp hCount) pfst)) (pconst 1)).of_eq fun j ↦ ?_
  have hcnt p : primeCount p = Nat.count Nat.Prime p := by induction p with
    | zero => simp [primeCount] | succ p ih =>
      simp only [primeCount, List.range_succ, List.filter_append, List.length_append,
        List.filter_cons, List.filter_nil, Nat.count_succ] at ih ⊢
      by_cases hp : Nat.Prime p <;> simp [isPrimeBool_eq_decide p, hp, ih]
  dsimp only [Function.comp_def]; rw [show (fun p ↦ decide (primeCount p ≤ j)) =
    (fun p ↦ decide (p ≤ primeOfIdx j)) from funext fun p ↦ decide_eq_decide.mpr
      ((hcnt p).symm ▸ Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime),
    count_range_le_eq _ _ (by have := primeOfIdx_le j; omega)]; omega

/-! ### 2. Fixed-width `B`-bit LSB-first binary arithmetic -/

/-- `B`-bit zero vector (`B` copies of `false`). -/
def bbZero (B : ℕ) : List Bool := List.replicate B false
/-- Definitional expansion of `bbZero`. -/
theorem bbZero_def (B : ℕ) : bbZero B = List.replicate B false := by rfl
/-- Length of `bbZero B`. -/
theorem bbZero_length (B : ℕ) : (bbZero B).length = B := List.length_replicate
/-- Value of `bbZero B`. -/
theorem bbZero_val (B : ℕ) : bitsVal B (fun j ↦ (bbZero B).getD j false) = 0 :=
  bitsVal_eq_zero_of_all fun j _ ↦ by rw [bbZero_def, getD_replicate_false]
/-- `bbZero` is computable in polynomial time. -/
theorem computableInPolyTime_bbZero :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) bbZero :=
  ((computableInPolyTime_id U).prodMk (pconst false)).comp computableInPolyTime_list_replicate

private def genPropCarry (g p : ℕ → Bool) (k : ℕ) : Bool :=
  (List.range k).any fun i ↦ g i && (List.range k).all fun m ↦ !(decide (i < m)) || p m
private lemma genPropCarry_succ (g p : ℕ → Bool) (k : ℕ) :
    genPropCarry g p (k + 1) = (g k || (genPropCarry g p k && p k)) := by
  rw [Bool.eq_iff_iff]; simp only [genPropCarry, Bool.or_eq_true, Bool.and_eq_true,
    List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt]
  refine ⟨fun ⟨i, hi, hgi, hm⟩ ↦ (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi)).elim
    (fun hik ↦ Or.inr ⟨⟨i, hik, hgi, fun m _ ↦ hm m (by omega)⟩,
      by simpa [show ¬ k ≤ i by omega] using hm k (by omega)⟩) (· ▸ Or.inl hgi),
    fun h ↦ h.elim (fun hgk ↦ ⟨k, by omega, hgk, fun _ _ ↦ Or.inl (by omega)⟩)
      fun ⟨⟨i, hik, hgi, hm⟩, hpk⟩ ↦ ⟨i, by omega, hgi, fun m hm0 ↦
        (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm0)).elim (hm m) (· ▸ Or.inr hpk)⟩⟩
private lemma genPropCarry_xor_inv (a b : ℕ → Bool) (s : Bool) (k : ℕ) :
    let c := genPropCarry (fun j ↦ (if s then !a j else a j) && b j)
      (fun j ↦ (if s then !a j else a j) || b j)
    let d j := xor (xor (a j) (b j)) (c j)
    (if s then bitsVal k a else bitsVal k d) + (if c k then 2 ^ k else 0) =
      (if s then bitsVal k d else bitsVal k a) + bitsVal k b := by
  have hbool (u v w : Bool) (t : ℕ) :
      (if s then (if u then 1 else 0) * t else (if xor (xor u v) w then 1 else 0) * t) +
        (if ((if s then !u else u) && v) || (w && ((if s then !u else u) || v))
          then 2 * t else 0) =
      (if s then (if xor (xor u v) w then 1 else 0) * t else (if u then 1 else 0) * t) +
        (if v then 1 else 0) * t + (if w then t else 0) := by
    cases s <;> cases u <;> cases v <;> cases w <;> simp <;> ring
  intro c d; induction k with | zero => simp [bitsVal_def, c, genPropCarry] | succ k ih =>
    rw [bitsVal_succ, bitsVal_succ, bitsVal_succ]
    have hc := genPropCarry_succ (fun j ↦ (if s then !a j else a j) && b j)
      (fun j ↦ (if s then !a j else a j) || b j) k
    have h1 := hbool (a k) (b k) (c k) (2 ^ k)
    dsimp only [c, d] at ih h1 hc ⊢; simp only [hc, show (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k by ring]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at ih h1 ⊢ <;> omega
private lemma cip_xor_genPropCarry (g0 p0 : Bool → Bool → Bool) :
    CIP (EP U (EP idB idB)) idB (fun arg ↦ (List.range arg.1).map fun j ↦
      xor (xor (arg.2.1.getD j false) (arg.2.2.getD j false))
        (genPropCarry (fun i ↦ g0 (arg.2.1.getD i false) (arg.2.2.getD i false))
          (fun i ↦ p0 (arg.2.1.getD i false) (arg.2.2.getD i false)) j)) :=
  let x1 := pfst.comp (psnd.comp pfst); let y1 := pfst.comp (psnd.comp psnd)
  let hall := (pfst.comp psnd).forall_lt ((plt (pfst.comp psnd) psnd).not.or
    (pbool2 p0 (pgetD (pfst.comp (pfst.comp x1)) psnd) (pgetD (pfst.comp (pfst.comp y1)) psnd)))
  pfst.build_bool_list (pbool2 xor (pbool2 xor (pgetD x1 psnd) (pgetD y1 psnd))
    (psnd.exists_lt ((pbool2 g0 (pgetD (pfst.comp x1) psnd) (pgetD (pfst.comp y1) psnd)).and
      hall)))

/-- Fixed-width `B`-bit addition modulo `2 ^ B`. -/
def bbAdd (B : ℕ) (x y : List Bool) : List Bool := (List.range B).map fun j ↦
  let c := (List.range j).any fun i ↦ (x.getD i false && y.getD i false) &&
    (List.range j).all fun m ↦ !(decide (i < m)) || (x.getD m false || y.getD m false)
  xor (xor (x.getD j false) (y.getD j false)) c
/-- Definitional expansion of `bbAdd`. -/
theorem bbAdd_def (B : ℕ) (x y : List Bool) : bbAdd B x y = (List.range B).map fun j ↦
    let c := (List.range j).any fun i ↦ (x.getD i false && y.getD i false) &&
      (List.range j).all fun m ↦ !(decide (i < m)) || (x.getD m false || y.getD m false)
    xor (xor (x.getD j false) (y.getD j false)) c := by rfl
private lemma bbAdd_getD {B j : ℕ} (x y : List Bool) (hj : j < B) : (bbAdd B x y).getD j false =
    xor (xor (x.getD j false) (y.getD j false)) (genPropCarry (fun i ↦ x.getD i false &&
      y.getD i false) (fun i ↦ x.getD i false || y.getD i false) j) := by
  rw [bbAdd_def, getD_map_range _ hj]; rfl
/-- Length of `bbAdd B x y`. -/
theorem bbAdd_length (B : ℕ) (x y : List Bool) : (bbAdd B x y).length = B := by simp [bbAdd_def]
/-- Value of `bbAdd B x y` modulo `2 ^ B`. -/
theorem bbAdd_val (B : ℕ) (x y : List Bool) :
    bitsVal B (fun j ↦ (bbAdd B x y).getD j false) =
      (bitsVal B (fun j ↦ x.getD j false) + bitsVal B (fun j ↦ y.getD j false)) % 2 ^ B := by
  have hinv := genPropCarry_xor_inv (fun j ↦ x.getD j false) (fun j ↦ y.getD j false) false B
  simp only [Bool.false_eq_true, ↓reduceIte] at hinv
  rw [bitsVal_congr fun j hj ↦ bbAdd_getD x y hj, ← hinv]
  cases genPropCarry (fun i ↦ x.getD i false && y.getD i false)
      (fun i ↦ x.getD i false || y.getD i false) B <;> simp [Nat.mod_eq_of_lt (bitsVal_lt B _)]
/-- Exact value of `bbAdd B x y` when no overflow occurs. -/
theorem bbAdd_val_of_lt {B : ℕ} {x y : List Bool}
    (hlt : bitsVal B (fun j ↦ x.getD j false) + bitsVal B (fun j ↦ y.getD j false) < 2 ^ B) :
    bitsVal B (fun j ↦ (bbAdd B x y).getD j false) =
      bitsVal B (fun j ↦ x.getD j false) + bitsVal B (fun j ↦ y.getD j false) :=
  (bbAdd_val B x y).trans (Nat.mod_eq_of_lt hlt)
/-- `bbAdd` is computable in polynomial time. -/
theorem computableInPolyTime_bbAdd :
    ComputableInPolyTime (encodeProdList unaryUnit (encodeProdList id id))
      (id : List Bool → List Bool) (fun p ↦ bbAdd p.1 p.2.1 p.2.2) :=
  (cip_xor_genPropCarry and or).of_eq fun _ ↦ rfl

/-- Fixed-width `B`-bit subtraction (exact when `bitsVal B y ≤ bitsVal B x`). -/
def bbSub (B : ℕ) (x y : List Bool) : List Bool := (List.range B).map fun j ↦
  let br := (List.range j).any fun i ↦ (!(x.getD i false) && y.getD i false) &&
    (List.range j).all fun m ↦ !(decide (i < m)) || (!(x.getD m false) || y.getD m false)
  xor (xor (x.getD j false) (y.getD j false)) br
/-- Definitional expansion of `bbSub`. -/
theorem bbSub_def (B : ℕ) (x y : List Bool) : bbSub B x y = (List.range B).map fun j ↦
    let br := (List.range j).any fun i ↦ (!(x.getD i false) && y.getD i false) &&
      (List.range j).all fun m ↦ !(decide (i < m)) || (!(x.getD m false) || y.getD m false)
    xor (xor (x.getD j false) (y.getD j false)) br := by rfl
private lemma bbSub_getD {B j : ℕ} (x y : List Bool) (hj : j < B) : (bbSub B x y).getD j false =
    xor (xor (x.getD j false) (y.getD j false)) (genPropCarry (fun i ↦ !x.getD i false &&
      y.getD i false) (fun i ↦ !x.getD i false || y.getD i false) j) := by
  rw [bbSub_def, getD_map_range _ hj]; rfl
/-- Length of `bbSub B x y`. -/
theorem bbSub_length (B : ℕ) (x y : List Bool) : (bbSub B x y).length = B := by simp [bbSub_def]
/-- Exact value of `bbSub B x y` when `bitsVal B y ≤ bitsVal B x`. -/
theorem bbSub_val_of_le {B : ℕ} {x y : List Bool}
    (hle : bitsVal B (fun j ↦ y.getD j false) ≤ bitsVal B (fun j ↦ x.getD j false)) :
    bitsVal B (fun j ↦ (bbSub B x y).getD j false) =
      bitsVal B (fun j ↦ x.getD j false) - bitsVal B (fun j ↦ y.getD j false) := by
  have hB := genPropCarry_xor_inv (fun j ↦ x.getD j false) (fun j ↦ y.getD j false) true B
  simp only [↓reduceIte] at hB; rw [bitsVal_congr fun j hj ↦ bbSub_getD x y hj]
  have hlt := bitsVal_lt B fun j ↦ xor (xor (x.getD j false) (y.getD j false))
    (genPropCarry (fun i ↦ !x.getD i false && y.getD i false)
      (fun i ↦ !x.getD i false || y.getD i false) j)
  cases hbr : genPropCarry (fun i ↦ !x.getD i false && y.getD i false)
      (fun i ↦ !x.getD i false || y.getD i false) B <;>
    simp only [hbr, Bool.false_eq_true, ↓reduceIte, add_zero] at hB <;> omega
/-- `bbSub` is computable in polynomial time. -/
theorem computableInPolyTime_bbSub :
    ComputableInPolyTime (encodeProdList unaryUnit (encodeProdList id id))
      (id : List Bool → List Bool) (fun p ↦ bbSub p.1 p.2.1 p.2.2) :=
  (cip_xor_genPropCarry (fun a b ↦ !a && b) (fun a b ↦ !a || b)).of_eq fun _ ↦ rfl

/-- Fixed-width `B`-bit representation of unary `n` (taken modulo `2 ^ B`). -/
def bbOfUnary (B n : ℕ) : List Bool :=
  iterUnary (fun q ↦ bbAdd q.1.1.1 q.2 [true]) (fun p ↦ bbZero p.1) (B, n) n
/-- Definitional expansion of `bbOfUnary`. -/
theorem bbOfUnary_def (B n : ℕ) : bbOfUnary B n =
    iterUnary (fun q ↦ bbAdd q.1.1.1 q.2 [true]) (fun p ↦ bbZero p.1) (B, n) n := by rfl
private lemma iterUnary_bbOfUnary_spec (B n k : ℕ) :
    (iterUnary (fun q ↦ bbAdd q.1.1.1 q.2 [true]) (fun p ↦ bbZero p.1) (B, n) k).length = B ∧
    bitsVal B (fun j ↦ (iterUnary (fun q ↦ bbAdd q.1.1.1 q.2 [true])
      (fun p ↦ bbZero p.1) (B, n) k).getD j false) = k % 2 ^ B := by
  have hone : bitsVal B (fun j ↦ ([true] : List Bool).getD j false) = 1 % 2 ^ B := by
    cases B with | zero => simp [bitsVal_def] | succ B =>
      rw [bitsVal_def, Finset.sum_range_succ']
      simp [Nat.mod_eq_of_lt (Nat.one_lt_two_pow B.succ_ne_zero)]
  induction k with
  | zero => rw [iterUnary_zero]; exact ⟨bbZero_length B, (bbZero_val B).trans (Nat.zero_mod _).symm⟩
  | succ k ih =>
    rw [iterUnary_succ]; refine ⟨bbAdd_length B _ _, ?_⟩
    rw [bbAdd_val, ih.2, hone, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
/-- Length of `bbOfUnary B n`. -/
theorem bbOfUnary_length (B n : ℕ) : (bbOfUnary B n).length = B :=
  (iterUnary_bbOfUnary_spec B n n).1
/-- Value of `bbOfUnary B n` modulo `2 ^ B`. -/
theorem bbOfUnary_val (B n : ℕ) :
    bitsVal B (fun j ↦ (bbOfUnary B n).getD j false) = n % 2 ^ B :=
  (iterUnary_bbOfUnary_spec B n n).2
/-- Exact value of `bbOfUnary B n` when `n < 2 ^ B`. -/
theorem bbOfUnary_val_of_lt {B n : ℕ} (hn : n < 2 ^ B) :
    bitsVal B (fun j ↦ (bbOfUnary B n).getD j false) = n :=
  (bbOfUnary_val B n).trans (Nat.mod_eq_of_lt hn)
/-- `bbOfUnary` is computable in polynomial time. -/
theorem computableInPolyTime_bbOfUnary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
      (fun p ↦ bbOfUnary p.1 p.2) :=
  psnd.iterate_unary (pfst.comp computableInPolyTime_bbZero)
    (((pfst.comp (pfst.comp pfst)).prodMk (psnd.prodMk (pconst [true]))).comp
      computableInPolyTime_bbAdd) Polynomial.X fun ⟨B, _⟩ _ _ ↦ by
    rw [iterUnary_length_const _ _ (fun p ↦ p.1) (fun p ↦ bbZero_length p.1)
      (fun _ _ _ ↦ bbAdd_length _ _ _)]; simp [length_unaryUnit]

/-- Fixed-width `B`-bit comparison `bitsVal B x ≤ bitsVal B y`. -/
def bbLe (B : ℕ) (x y : List Bool) : Bool :=
  spLeBits B (fun j ↦ x.getD j false) (fun j ↦ y.getD j false)
/-- Definitional expansion of `bbLe`. -/
theorem bbLe_def (B : ℕ) (x y : List Bool) :
    bbLe B x y = spLeBits B (fun j ↦ x.getD j false) (fun j ↦ y.getD j false) := by rfl
/-- Correctness equivalence for `bbLe`. -/
theorem bbLe_iff (B : ℕ) (x y : List Bool) : bbLe B x y = true ↔
    bitsVal B (fun j ↦ x.getD j false) ≤ bitsVal B (fun j ↦ y.getD j false) := spLeBits_iff B _ _
/-- `bbLe` is computable in polynomial time. -/
theorem computableInPolyTime_bbLe :
    ComputableInPolyTime (encodeProdList unaryUnit (encodeProdList id id)) encodeBool
      (fun p ↦ bbLe p.1 p.2.1 p.2.2) :=
  let x1 := pfst.comp (psnd.comp pfst); let y1 := pfst.comp (psnd.comp psnd)
  let hx1 := pgetD x1 psnd; let hy1 := pgetD y1 psnd
  (pfst.forall_lt (hx1.beq_bool hy1) |>.or (pfst.exists_lt ((hx1.not.and hy1).and
    ((pfst.comp pfst).forall_lt ((plt (pfst.comp psnd) psnd).not.or
      ((pgetD (pfst.comp x1) psnd).beq_bool (pgetD (pfst.comp y1) psnd))))))).of_eq
    fun _ ↦ by rw [bbLe_def, spLeBits_def]; rfl

/-- Fixed-width `B`-bit multiplication modulo `2 ^ B`. -/
def bbMul (B : ℕ) (x y : List Bool) : List Bool :=
  iterUnary (fun q ↦ if q.1.1.2.2.getD q.1.2 false then
    bbAdd q.1.1.1 q.2 (List.replicate q.1.2 false ++ q.1.1.2.1) else q.2)
    (fun p ↦ bbZero p.1) (B, (x, y)) B
/-- Definitional expansion of `bbMul`. -/
theorem bbMul_def (B : ℕ) (x y : List Bool) : bbMul B x y =
    iterUnary (fun q ↦ if q.1.1.2.2.getD q.1.2 false then
      bbAdd q.1.1.1 q.2 (List.replicate q.1.2 false ++ q.1.1.2.1) else q.2)
      (fun p ↦ bbZero p.1) (B, (x, y)) B := by rfl
private lemma iterUnary_bbMul_spec (B : ℕ) (x y : List Bool) (k : ℕ) (hk : k ≤ B) :
    let st := iterUnary (fun q ↦ if q.1.1.2.2.getD q.1.2 false then
      bbAdd q.1.1.1 q.2 (List.replicate q.1.2 false ++ q.1.1.2.1) else q.2)
      (fun p ↦ bbZero p.1) (B, (x, y)) k
    st.length = B ∧ bitsVal B (fun j ↦ st.getD j false) =
      (bitsVal B (fun j ↦ x.getD j false) * bitsVal k (fun j ↦ y.getD j false)) % 2 ^ B := by
  have hsh m (hm : m ≤ B) : bitsVal B (fun j ↦ (List.replicate m false ++ x).getD j false) %
      2 ^ B = (2 ^ m * bitsVal B (fun j ↦ x.getD j false)) % 2 ^ B := by
    conv_lhs => rw [show B = m + (B - m) by omega, bitsVal_split m]
    conv_rhs => rw [show B = (B - m) + m by omega, bitsVal_split (B - m)]
    rw [bitsVal_eq_zero_of_all (B := m) fun j hj ↦ by
        rw [getD_append_left (by simpa using hj), getD_replicate_false],
      bitsVal_congr (B := B - m) (g := fun j ↦ x.getD j false) fun j _ ↦ by
        simpa using getD_append_right (List.replicate m false) x j,
      zero_add, mul_add, ← mul_assoc, ← pow_add, show m + (B - m) = B by omega,
      show B - m + m = B by omega,
      show 2 ^ B * _ = bitsVal m (fun j ↦ x.getD (B - m + j) false) * 2 ^ B by ring,
      Nat.add_mul_mod_self_right]
  induction k with
  | zero => rw [iterUnary_zero]; exact ⟨bbZero_length B, by rw [bbZero_val]; simp [bitsVal_def]⟩
  | succ k ih =>
    obtain ⟨hlen, hval⟩ := ih (by omega); dsimp only; rw [iterUnary_succ]; dsimp only
    cases hy : y.getD k false
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hlen, by rw [hval, bitsVal_succ, hy]; simp⟩
    · simp only [↓reduceIte]; refine ⟨bbAdd_length _ _ _, ?_⟩
      rw [bbAdd_val, Nat.add_mod, hval, Nat.mod_mod, hsh k (by omega), ← Nat.add_mod,
        bitsVal_succ, hy]; simp only [↓reduceIte, one_mul]; ring_nf
/-- Length of `bbMul B x y`. -/
theorem bbMul_length (B : ℕ) (x y : List Bool) : (bbMul B x y).length = B :=
  (iterUnary_bbMul_spec B x y B le_rfl).1
/-- Value of `bbMul B x y` modulo `2 ^ B`. -/
theorem bbMul_val (B : ℕ) (x y : List Bool) :
    bitsVal B (fun j ↦ (bbMul B x y).getD j false) =
      (bitsVal B (fun j ↦ x.getD j false) * bitsVal B (fun j ↦ y.getD j false)) % 2 ^ B :=
  (iterUnary_bbMul_spec B x y B le_rfl).2
/-- Exact value of `bbMul B x y` when no overflow occurs. -/
theorem bbMul_val_of_lt {B : ℕ} {x y : List Bool}
    (hlt : bitsVal B (fun j ↦ x.getD j false) * bitsVal B (fun j ↦ y.getD j false) < 2 ^ B) :
    bitsVal B (fun j ↦ (bbMul B x y).getD j false) =
      bitsVal B (fun j ↦ x.getD j false) * bitsVal B (fun j ↦ y.getD j false) :=
  (bbMul_val B x y).trans (Nat.mod_eq_of_lt hlt)
/-- `bbMul` is computable in polynomial time. -/
theorem computableInPolyTime_bbMul :
    ComputableInPolyTime (encodeProdList unaryUnit (encodeProdList id id))
      (id : List Bool → List Bool) (fun p ↦ bbMul p.1 p.2.1 p.2.2) :=
  let hsh := papp (((pfst.comp psnd).prodMk (pconst false)).comp
    computableInPolyTime_list_replicate) ((pfst.comp pfst).comp (psnd.comp pfst))
  pfst.iterate_unary (pfst.comp computableInPolyTime_bbZero)
    ((pgetD ((pfst.comp pfst).comp (psnd.comp psnd)) (pfst.comp psnd)).ite
      ((((pfst.comp pfst).comp pfst).prodMk (psnd.prodMk hsh)).comp computableInPolyTime_bbAdd)
      psnd) Polynomial.X fun ⟨B, x, y⟩ j hj ↦ by
    rw [(iterUnary_bbMul_spec B x y j hj).1]; simp [length_unaryUnit]

private def bbDivStep (q : ((ℕ × (List Bool × List Bool)) × ℕ) × List Bool) : List Bool :=
  let n := q.1.1.1
  let r' := q.1.1.2.1.getD (n - 1 - q.1.2) false ::
    (List.range n).map fun j ↦ q.2.getD (n + j) false
  let yPad := (List.range (n + 1)).map fun j ↦ decide (j < n) && q.1.1.2.2.getD j false
  let bit := bbLe (n + 1) yPad r'
  ((List.range n).map fun j ↦ if decide (j = 0) then bit else q.2.getD (j - 1) false) ++
    (if bit then bbSub (n + 1) r' yPad else r')
/-- Internal `(2 * B + 1)`-bit division/remainder state `(q ++ r)`. -/
def bbDivModState (B : ℕ) (x y : List Bool) : List Bool :=
  iterUnary bbDivStep (fun p ↦ List.replicate (2 * p.1 + 1) false) (B, (x, y)) B
/-- Definitional expansion of `bbDivModState`. -/
theorem bbDivModState_def (B : ℕ) (x y : List Bool) : bbDivModState B x y = iterUnary (fun q ↦
    let n := q.1.1.1
    let r' := q.1.1.2.1.getD (n - 1 - q.1.2) false ::
      (List.range n).map fun j ↦ q.2.getD (n + j) false
    let yPad := (List.range (n + 1)).map fun j ↦ decide (j < n) && q.1.1.2.2.getD j false
    let bit := bbLe (n + 1) yPad r'
    ((List.range n).map fun j ↦ if decide (j = 0) then bit else q.2.getD (j - 1) false) ++
      (if bit then bbSub (n + 1) r' yPad else r'))
    (fun p ↦ List.replicate (2 * p.1 + 1) false) (B, (x, y)) B := by rfl
/-- Fixed-width `B`-bit quotient `x / y`. -/
def bbDiv (B : ℕ) (x y : List Bool) : List Bool :=
  (List.range B).map fun j ↦ (bbDivModState B x y).getD j false
/-- Definitional expansion of `bbDiv`. -/
theorem bbDiv_def (B : ℕ) (x y : List Bool) :
    bbDiv B x y = (List.range B).map fun j ↦ (bbDivModState B x y).getD j false := by rfl
/-- Divisibility test `y ∣ x` on `B`-bit operands (`1 ≤ bitsVal B y`). -/
def bbDvd (B : ℕ) (y x : List Bool) : Bool :=
  (List.range (B + 1)).all fun j ↦ !((bbDivModState B x y).getD (B + j) false)
/-- Definitional expansion of `bbDvd`. -/
theorem bbDvd_def (B : ℕ) (y x : List Bool) : bbDvd B y x =
    (List.range (B + 1)).all fun j ↦ !((bbDivModState B x y).getD (B + j) false) := by rfl
private lemma bitsVal_eq_pred_of_lt {n : ℕ} (f : ℕ → Bool) (hlt : bitsVal (n + 1) f < 2 ^ n) :
    bitsVal (n + 1) f = bitsVal n f := by
  have ht : f n = false := by_contra fun h ↦
    absurd (pow_le_bitsVal (by omega : n < n + 1) (Bool.eq_true_of_not_eq_false h)) (by omega)
  rw [bitsVal_succ, ht]; simp
private lemma bitsVal_div_pow (x : List Bool) {B m : ℕ} (hm : m < B) :
    bitsVal B (fun j ↦ x.getD j false) / 2 ^ m = 2 * (bitsVal B (fun j ↦ x.getD j false) /
      2 ^ (m + 1)) + if x.getD m false then 1 else 0 := by
  let f j := x.getD j false; let hi := bitsVal (B - (m + 1)) (fun j ↦ f (m + 1 + j))
  have h2 : bitsVal B f = bitsVal (m + 1) f + 2 ^ (m + 1) * hi := by
    rw [show B = (m + 1) + (B - (m + 1)) by omega, bitsVal_split (m + 1)]
  have h1 : bitsVal B f = bitsVal m f + 2 ^ m * ((if f m then 1 else 0) + 2 * hi) := by
    rw [h2, bitsVal_succ, pow_succ']; ring
  have hL : bitsVal B f / 2 ^ m = (if f m then 1 else 0) + 2 * hi := by
    rw [h1, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (bitsVal_lt m f)]; omega
  have hR : bitsVal B f / 2 ^ (m + 1) = hi := by
    rw [h2, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (bitsVal_lt _ f)]; omega
  dsimp [f] at hL hR; omega
private lemma iterUnary_bbDivMod_spec (B : ℕ) (x y : List Bool)
    (hy : 1 ≤ bitsVal B (fun j ↦ y.getD j false)) (k : ℕ) (hk : k ≤ B) :
    let st := iterUnary bbDivStep (fun p ↦ List.replicate (2 * p.1 + 1) false) (B, (x, y)) k
    bitsVal B (fun j ↦ st.getD j false) * bitsVal B (fun j ↦ y.getD j false) +
      bitsVal (B + 1) (fun j ↦ st.getD (B + j) false) =
      bitsVal B (fun j ↦ x.getD j false) / 2 ^ (B - k) ∧
    bitsVal (B + 1) (fun j ↦ st.getD (B + j) false) < bitsVal B (fun j ↦ y.getD j false) := by
  induction k with
  | zero =>
    simp only [iterUnary_zero, Nat.sub_zero, Nat.div_eq_of_lt (bitsVal_lt B _)]
    rw [bitsVal_eq_zero_of_all (B := B) fun _ _ ↦ getD_replicate_false _ _,
      bitsVal_eq_zero_of_all (B := B + 1) fun _ _ ↦ getD_replicate_false _ _]; exact ⟨by simp, hy⟩
  | succ k ih =>
    obtain ⟨ihSum, ihRLt⟩ := ih (by omega); dsimp only at ihSum ihRLt ⊢
    set X := bitsVal B (fun j ↦ x.getD j false); set Y := bitsVal B (fun j ↦ y.getD j false)
    set st0 := iterUnary bbDivStep (fun p ↦ List.replicate (2 * p.1 + 1) false) (B, (x, y)) k
    set Q0 := bitsVal B (fun j ↦ st0.getD j false)
    set R0 := bitsVal (B + 1) (fun j ↦ st0.getD (B + j) false)
    have hB1 : B = (B - 1) + 1 := by omega
    have hQ0 : Q0 = bitsVal (B - 1) (fun j ↦ st0.getD j false) := by
      have : X / 2 ^ (B - k) < 2 ^ (B - 1) := (Nat.div_lt_iff_lt_mul (by positivity)).mpr <|
        lt_of_lt_of_le (bitsVal_lt B _)
          (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
      have hq := bitsVal_eq_pred_of_lt (fun j ↦ st0.getD j false)
        (by rw [← hB1]; have := Nat.le_mul_of_pos_right Q0 hy; omega); rwa [← hB1] at hq
    set bk := x.getD (B - 1 - k) false
    set r' := bk :: (List.range B).map fun j ↦ st0.getD (B + j) false
    set yPad := (List.range (B + 1)).map fun j ↦ decide (j < B) && y.getD j false
    set bit := bbLe (B + 1) yPad r'
    set qNew := (List.range B).map fun j ↦ if decide (j = 0) then bit else st0.getD (j - 1) false
    set rNew := if bit then bbSub (B + 1) r' yPad else r'
    have hr' : bitsVal (B + 1) (fun j ↦ r'.getD j false) = 2 * R0 + if bk then 1 else 0 := by
      rw [bitsVal_congr (g := fun j ↦ if decide (j = 0) then bk else st0.getD (B + (j - 1)) false)
        fun j hj ↦ by cases j with | zero => simp [r'] | succ j =>
          dsimp only [r']; rw [List.getD_cons_succ, getD_map_range _ (by omega : j < B)]; rfl,
        bitsVal_cons B bk (fun t ↦ st0.getD (B + t) false),
        ← bitsVal_eq_pred_of_lt _ (lt_trans ihRLt (bitsVal_lt B _))]
    have hyV : bitsVal (B + 1) (fun j ↦ yPad.getD j false) = Y := by
      dsimp only [yPad]; rw [bitsVal_succ, getD_map_range _ (by omega : B < B + 1)]
      simp only [lt_self_iff_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        zero_mul, add_zero]; exact bitsVal_congr fun j hj ↦ by
        rw [getD_map_range _ (by omega : j < B + 1), decide_eq_true hj, Bool.true_and]
    have hQV : bitsVal B (fun j ↦ (qNew ++ rNew).getD j false) = 2 * Q0 + if bit then 1 else 0 := by
      rw [bitsVal_congr (g := fun j ↦ if decide (j = 0) then bit else st0.getD (j - 1) false)
        fun j hj ↦ by rw [getD_append_left (by simp [qNew]; omega)]; simp [qNew, hj]]
      have hq := bitsVal_cons (B - 1) bit (fun j ↦ st0.getD j false); rwa [← hB1, ← hQ0] at hq
    have hRV : bitsVal (B + 1) (fun j ↦ (qNew ++ rNew).getD (B + j) false) =
        bitsVal (B + 1) (fun j ↦ rNew.getD j false) :=
      bitsVal_congr fun j _ ↦ by simpa [qNew] using getD_append_right qNew rNew j
    have hdiv : X / 2 ^ (B - (k + 1)) = 2 * (X / 2 ^ (B - k)) + if bk then 1 else 0 := by
      simpa [X, bk, show B - (k + 1) = B - 1 - k by omega, show B - 1 - k + 1 = B - k by omega]
        using bitsVal_div_pow x (B := B) (m := B - 1 - k) (by omega)
    rw [show iterUnary bbDivStep _ (B, (x, y)) (k + 1) = qNew ++ rNew from iterUnary_succ ..,
      hQV, hRV]
    cases hb : bit
    · rw [show rNew = r' by simp [rNew, hb], hr', hdiv, ← ihSum]
      refine ⟨by simp; ring, by_contra fun hge ↦ absurd ((bbLe_iff (B + 1) yPad r').mpr
        (by rw [hyV, hr']; omega)) (by simpa [bit] using hb)⟩
    · have hle : Y ≤ 2 * R0 + if bk then 1 else 0 := by
        have h1 := (bbLe_iff (B + 1) yPad r').mp hb; rwa [hyV, hr'] at h1
      have hrs : bitsVal (B + 1) (fun j ↦ rNew.getD j false) =
          2 * R0 + (if bk then 1 else 0) - Y := by
        simp only [rNew, hb, ↓reduceIte]
        rw [bbSub_val_of_le (by rw [hyV, hr']; exact hle), hyV, hr']
      rw [hrs, hdiv, ← ihSum]; refine ⟨by simp only [↓reduceIte]; zify [hle]; ring, ?_⟩
      cases bk <;> simp at hle ⊢ <;> omega

/-- Length of `bbDiv B x y`. -/
theorem bbDiv_length (B : ℕ) (x y : List Bool) : (bbDiv B x y).length = B := by simp [bbDiv_def]
private lemma bbDivModState_spec {B : ℕ} {x y : List Bool}
    (hy : 1 ≤ bitsVal B (fun j ↦ y.getD j false)) :
    bitsVal B (fun j ↦ (bbDivModState B x y).getD j false) * bitsVal B (fun j ↦ y.getD j false) +
      bitsVal (B + 1) (fun j ↦ (bbDivModState B x y).getD (B + j) false) =
      bitsVal B (fun j ↦ x.getD j false) ∧ bitsVal (B + 1)
      (fun j ↦ (bbDivModState B x y).getD (B + j) false) < bitsVal B (fun j ↦ y.getD j false) := by
  simpa [bbDivModState] using iterUnary_bbDivMod_spec B x y hy B le_rfl
/-- Exact quotient value of `bbDiv B x y` when `1 ≤ bitsVal B y`. -/
theorem bbDiv_val {B : ℕ} {x y : List Bool} (hy : 1 ≤ bitsVal B (fun j ↦ y.getD j false)) :
    bitsVal B (fun j ↦ (bbDiv B x y).getD j false) =
      bitsVal B (fun j ↦ x.getD j false) / bitsVal B (fun j ↦ y.getD j false) := by
  obtain ⟨hsum, hlt⟩ := bbDivModState_spec hy
  rw [bitsVal_congr fun j hj ↦ by rw [bbDiv_def, getD_map_range _ hj]]
  conv_rhs => rw [← hsum, mul_comm, Nat.mul_add_div hy, Nat.div_eq_of_lt hlt, add_zero]
/-- Divisibility equivalence for `bbDvd B y x` when `1 ≤ bitsVal B y`. -/
theorem bbDvd_iff {B : ℕ} {y x : List Bool} (hy : 1 ≤ bitsVal B (fun j ↦ y.getD j false)) :
    bbDvd B y x = true ↔
      bitsVal B (fun j ↦ y.getD j false) ∣ bitsVal B (fun j ↦ x.getD j false) := by
  obtain ⟨hsum, hlt⟩ := bbDivModState_spec hy
  have hmod : bitsVal (B + 1) (fun j ↦ (bbDivModState B x y).getD (B + j) false) =
      bitsVal B (fun j ↦ x.getD j false) % bitsVal B (fun j ↦ y.getD j false) := by
    conv_rhs => rw [← hsum, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [bbDvd_def, Nat.dvd_iff_mod_eq_zero, ← hmod, List.all_eq_true]
  refine ⟨fun h ↦ bitsVal_eq_zero_of_all fun j hj ↦ by simpa using h j (List.mem_range.mpr hj),
    fun h0 j hj ↦ by_contra fun hbt ↦ by
      have := pow_le_bitsVal (f := fun j ↦ (bbDivModState B x y).getD (B + j) false)
        (List.mem_range.mp hj) (by simpa using hbt)
      have : 0 < 2 ^ j := Nat.two_pow_pos j
      omega⟩

/-- `bbDivModState` is computable in polynomial time. -/
theorem computableInPolyTime_bbDivModState :
    ComputableInPolyTime (encodeProdList unaryUnit (encodeProdList id id))
      (id : List Bool → List Bool) (fun p ↦ bbDivModState p.1 p.2.1 p.2.2) :=
  let enc0 := EP U (EP idB idB)
  let hB : CIP (EP (EP enc0 U) idB) U (fun q ↦ q.1.1.1) := pfst.comp (pfst.comp pfst)
  let hB1 := padd hB (pconst 1)
  let hr' := pcons (pgetD (pfst.comp (pfst.comp (psnd.comp pfst)))
    (psub (psub hB (pconst 1)) (pfst.comp psnd)))
    (hB.build_bool_list (pgetD (pfst.comp psnd) (padd (pfst.comp hB) psnd)))
  let hyPad := hB1.build_bool_list ((plt psnd (pfst.comp hB)).and
    (pgetD (pfst.comp (pfst.comp (pfst.comp (psnd.comp psnd)))) psnd))
  let hbit := (hB1.prodMk (hyPad.prodMk hr')).comp computableInPolyTime_bbLe
  let hqNew := hB.build_bool_list ((peq psnd (pconst 0)).ite (pfst.comp hbit)
    (pgetD (pfst.comp psnd) (psub psnd (pconst 1))))
  let hinit : CIP enc0 idB (fun p ↦ List.replicate (2 * p.1 + 1) false) :=
    ((padd (pmul (pconst 2) pfst) (pconst 1)).prodMk (pconst false)).comp
      computableInPolyTime_list_replicate
  (pfst.iterate_unary hinit (papp hqNew (hbit.ite ((hB1.prodMk (hr'.prodMk hyPad)).comp
    computableInPolyTime_bbSub) hr')) (Polynomial.C 2 * Polynomial.X + Polynomial.C 1)
    fun ⟨B, x, y⟩ j _ ↦ by
      rw [iterUnary_length_const _ _ (fun p ↦ 2 * p.1 + 1) (fun p ↦ by simp) fun q _ _ ↦ by
        dsimp only; rw [List.length_append, List.length_map, List.length_range]
        split_ifs <;> simp [bbSub_length] <;> omega]; simp [length_unaryUnit]).of_eq fun _ ↦ rfl
/-- `bbDiv` is computable in polynomial time. -/
theorem computableInPolyTime_bbDiv :
    ComputableInPolyTime (encodeProdList unaryUnit (encodeProdList id id))
      (id : List Bool → List Bool) (fun p ↦ bbDiv p.1 p.2.1 p.2.2) :=
  (pfst.build_bool_list (pgetD (pfst.comp computableInPolyTime_bbDivModState) psnd)).of_eq
    fun _ ↦ rfl
/-- `bbDvd` is computable in polynomial time. -/
theorem computableInPolyTime_bbDvd :
    ComputableInPolyTime (encodeProdList unaryUnit (encodeProdList id id)) encodeBool
      (fun p ↦ bbDvd p.1 p.2.1 p.2.2) :=
  ((padd pfst (pconst 1)).forall_lt (pgetD (pfst.comp ((pfst.prodMk ((psnd.comp psnd).prodMk
    (psnd.comp pfst))).comp computableInPolyTime_bbDivModState))
    (padd (pfst.comp pfst) psnd)).not).of_eq fun _ ↦ rfl

/-- Encode a `B`-bit LSB-first integer as a canonical trimmed `encodeBinaryNatList` token. -/
def bbEncodeToken (B : ℕ) (x : List Bool) : List Bool :=
  let L := ((List.range B).filter fun j ↦
    (List.range B).any fun k ↦ decide (j ≤ k) && x.getD k false).length
  (List.range L).flatMap (fun j ↦ [true, x.getD j false]) ++ [false, false]
/-- Definitional expansion of `bbEncodeToken`. -/
theorem bbEncodeToken_def (B : ℕ) (x : List Bool) : bbEncodeToken B x =
    (let L := ((List.range B).filter fun j ↦
      (List.range B).any fun k ↦ decide (j ≤ k) && x.getD k false).length
    (List.range L).flatMap (fun j ↦ [true, x.getD j false]) ++ [false, false]) := by rfl

/-- `bbEncodeToken B x` equals the canonical `encodeBinaryNatList` token of `bitsVal B x`. -/
theorem bbEncodeToken_eq (B : ℕ) (x : List Bool) : bbEncodeToken B x =
    (encodeBinaryNat (bitsVal B fun j ↦ x.getD j false)).flatMap (fun b ↦ [true, b]) ++
      [false, false] := by
  have henc m (f : ℕ → Bool) (hm : f m = true) :
      encodeBinaryNat (bitsVal (m + 1) f) = (List.range (m + 1)).map f := by
    induction m generalizing f with
    | zero => simp [bitsVal_def, hm, encodeBinaryNat_def, Nat.one_bits]
    | succ m ih =>
      have hsp : bitsVal (m + 2) f =
          2 * bitsVal (m + 1) (fun j ↦ f (j + 1)) + if f 0 then 1 else 0 :=
        (bitsVal_congr fun j _ ↦ by cases j <;> simp).trans (bitsVal_cons _ _ _)
      have hpos : 0 < bitsVal (m + 1) (fun j ↦ f (j + 1)) :=
        lt_of_lt_of_le (by positivity) (pow_le_bitsVal (by omega : m < m + 1) hm)
      have hb : encodeBinaryNat (bitsVal (m + 2) f) =
          f 0 :: encodeBinaryNat (bitsVal (m + 1) (fun j ↦ f (j + 1))) := by
        cases hf0 : f 0 <;> rw [hsp, hf0] <;>
          simp [encodeBinaryNat_def, Nat.bit0_bits _ hpos.ne', Nat.bit1_bits]
      rw [hb, ih _ hm]; conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp [Function.comp_def]
  dsimp only [bbEncodeToken]; set v := bitsVal B (fun j ↦ x.getD j false)
  let P j : Bool := (List.range B).any fun k ↦ decide (j ≤ k) && x.getD k false
  by_cases hv : v = 0
  · have hf k (hk : k < B) : x.getD k false = false := by_contra fun ht ↦
      absurd ((Nat.one_le_two_pow (n := k)).trans (pow_le_bitsVal (f := fun j ↦ x.getD j false) hk
        (Bool.eq_true_of_not_eq_false ht))) (by omega)
    have hL0 : ((List.range B).filter P).length = 0 := List.length_eq_zero_iff.mpr <|
      List.filter_eq_nil_iff.mpr fun _ _ ↦ by
        simp only [P, List.any_eq_true, Bool.and_eq_true, not_exists, not_and]
        intro k hk _; rw [hf k (List.mem_range.mp hk)]; decide
    rw [hL0, hv, encodeBinaryNat_zero]; rfl
  · let S := (Finset.range B).filter fun k ↦ x.getD k false = true
    have hSne : S.Nonempty := by_contra fun h ↦ hv <| bitsVal_eq_zero_of_all fun j hj ↦
      Bool.eq_false_iff.mpr fun ht ↦ h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, ht⟩⟩
    let m := S.max' hSne; have hmm := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    have hmB : m < B := Finset.mem_range.mp hmm.1; have hmt : x.getD m false = true := hmm.2
    have hleS {k} (hk : k < B) (ht : x.getD k false = true) : k ≤ m :=
      S.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, ht⟩)
    have hL : ((List.range B).filter P).length = m + 1 := by
      rw [List.filter_congr fun j _ ↦ show P j = decide (j ≤ m) from Bool.eq_iff_iff.mpr (by
        simp only [P, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨fun ⟨k, hk, hjk, ht⟩ ↦ hjk.trans (hleS hk ht), fun h ↦ ⟨m, hmB, h, hmt⟩⟩),
        count_range_le_eq B m hmB]
    have hv_eq : v = bitsVal (m + 1) (fun j ↦ x.getD j false) := by
      rw [show v = bitsVal B (fun j ↦ x.getD j false) from rfl, show B = (m + 1) + (B - (m + 1))
        by omega, bitsVal_split (m + 1), bitsVal_eq_zero_of_all (f := fun j ↦ x.getD (m + 1 + j)
        false) fun j hj ↦ Bool.eq_false_iff.mpr fun ht ↦ by have := hleS (by omega) ht; omega]
      simp
    rw [hL, hv_eq, henc m _ hmt, List.flatMap_map]

/-- `bbEncodeToken` is computable in polynomial time. -/
theorem computableInPolyTime_bbEncodeToken :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ bbEncodeToken p.1 p.2) :=
  let enc1 := EP (EP U idB) U
  let hL := pfst.count_lt ((pfst.comp pfst).exists_lt ((ple (pfst.comp psnd) psnd).and
    (pgetD (pfst.comp (pfst.comp psnd)) (psnd (ea := enc1) (eb := U)))))
  let hChunk : CIP enc1 idB (fun q ↦ [true, q.1.2.getD q.2 false]) :=
    pcons (pconst true) (pcons (pgetD (pfst.comp psnd) psnd) (pconst ([] : List Bool)))
  (papp (hL.build_flatMap_bool hChunk) (pconst [false, false])).of_eq fun _ ↦ rfl

/-! ### 3. X3C-to-`SCHMIDT-PARTITION` polynomial-time reduction -/

/-- Prime-product weight `p_{t.a₁} * p_{t.a₂} * p_{t.a₃}` associated to triple `t`. -/
noncomputable def tripleWeight (t : ExactThreeCoverTriple) : ℕ :=
  primeOfIdx t.a₁ * primeOfIdx t.a₂ * primeOfIdx t.a₃
/-- Definitional expansion of `tripleWeight`. -/
theorem tripleWeight_def (t : ExactThreeCoverTriple) :
    tripleWeight t = primeOfIdx t.a₁ * primeOfIdx t.a₂ * primeOfIdx t.a₃ := by rfl
/-- Positivity `0 < tripleWeight t`. -/
theorem tripleWeight_pos (t : ExactThreeCoverTriple) : 0 < tripleWeight t := by
  rw [tripleWeight_def]; positivity [primeOfIdx_pos t.a₁, primeOfIdx_pos t.a₂, primeOfIdx_pos t.a₃]
/-- Product `M` of all triple weights in an X3C instance `I`. -/
noncomputable def x3cProdM (I : ExactThreeCoverInstance) : ℕ := (I.triples.map tripleWeight).prod
/-- Definitional expansion of `x3cProdM`. -/
theorem x3cProdM_def (I : ExactThreeCoverInstance) :
    x3cProdM I = (I.triples.map tripleWeight).prod := by rfl
/-- Positivity `0 < x3cProdM I`. -/
theorem x3cProdM_pos (I : ExactThreeCoverInstance) : 0 < x3cProdM I := by
  rw [x3cProdM_def]; exact List.prod_pos fun _ h ↦
    let ⟨t, _, e⟩ := List.mem_map.mp h; e ▸ tripleWeight_pos t
/-- Product `P = ∏ j : Fin n, primeOfIdx j.1` of the first `n` primes. -/
noncomputable def x3cProdP (n : ℕ) : ℕ := ∏ j : Fin n, primeOfIdx j.1
/-- Definitional expansion of `x3cProdP`. -/
theorem x3cProdP_def (n : ℕ) : x3cProdP n = ∏ j : Fin n, primeOfIdx j.1 := by rfl
/-- Base case `x3cProdP 0 = 1`. -/
@[simp] theorem x3cProdP_zero : x3cProdP 0 = 1 := by simp [x3cProdP_def]
/-- Recurrence `x3cProdP (n + 1) = x3cProdP n * primeOfIdx n`. -/
@[simp] theorem x3cProdP_succ (n : ℕ) : x3cProdP (n + 1) = x3cProdP n * primeOfIdx n := by
  simp [x3cProdP_def, Fin.prod_univ_castSucc]
/-- Positivity `0 < x3cProdP n`. -/
theorem x3cProdP_pos (n : ℕ) : 0 < x3cProdP n := by
  rw [x3cProdP_def]; exact Finset.prod_pos fun j _ ↦ primeOfIdx_pos j.1
/-- Fixed bit-width `(3 * m + n + 1) * (2 * n + 5)` for reducing `I`. -/
def x3cBitWidth (I : ExactThreeCoverInstance) : ℕ :=
  (3 * I.triples.length + I.numElts + 1) * (2 * I.numElts + 5)
/-- Definitional expansion of `x3cBitWidth`. -/
theorem x3cBitWidth_def (I : ExactThreeCoverInstance) :
    x3cBitWidth I = (3 * I.triples.length + I.numElts + 1) * (2 * I.numElts + 5) := by rfl
/-- Positivity `0 < x3cBitWidth I`. -/
theorem x3cBitWidth_pos (I : ExactThreeCoverInstance) : 0 < x3cBitWidth I := by
  rw [x3cBitWidth_def]; positivity
private lemma x3cProdP_eq_range (k : ℕ) : x3cProdP k = ((List.range k).map primeOfIdx).prod := by
  induction k with | zero => simp | succ k ih => simp [List.range_succ, ih]

/-- All prime-product weights, partial products, and target fit strictly below
`2 ^ x3cBitWidth I` for well-formed `I`. -/
theorem x3c_bounds {I : ExactThreeCoverInstance} (hI : I.IsWellFormed) :
    x3cProdM I < 2 ^ x3cBitWidth I ∧ x3cProdP I.numElts < 2 ^ x3cBitWidth I ∧
    primeOfIdx I.numElts * x3cProdM I < 2 ^ x3cBitWidth I ∧
    primeOfIdx I.numElts * x3cProdP I.numElts < 2 ^ x3cBitWidth I ∧
    primeOfIdx I.numElts * (x3cProdM I / x3cProdP I.numElts) < 2 ^ x3cBitWidth I ∧
    ∀ t ∈ I.triples, tripleWeight t < 2 ^ x3cBitWidth I := by
  set n := I.numElts; set m := I.triples.length; set K := 2 * n + 5
  have hB : x3cBitWidth I = (3 * m + n + 1) * K := rfl
  have hpow {u v} (h : u ≤ v) : (2 : ℕ) ^ u ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) h
  have hmul (l : List ℕ) C (hl : ∀ a ∈ l, a < 2 ^ C) :
      primeOfIdx n * l.prod < 2 ^ (K + l.length * C) := by
    induction l with | nil => simpa using primeOfIdx_lt_two_pow le_rfl | cons a l ih =>
      rw [List.prod_cons, List.length_cons, mul_left_comm,
        show K + (l.length + 1) * C = C + (K + l.length * C) by ring]
      exact mul_lt_two_pow (hl a (by simp)) (ih fun x hx ↦ hl x (by simp [hx]))
  have hwt t (ht : t ∈ I.triples) : tripleWeight t < 2 ^ (3 * K) := by
    have h := hI.2 _ ht; rw [tripleWeight_def, show 3 * K = K + K + K by omega]
    exact mul_lt_two_pow (mul_lt_two_pow (primeOfIdx_lt_two_pow h.a₁_lt.le)
      (primeOfIdx_lt_two_pow h.a₂_lt.le)) (primeOfIdx_lt_two_pow h.a₃_lt.le)
  have hpM : primeOfIdx n * x3cProdM I < 2 ^ x3cBitWidth I := lt_of_lt_of_le (hmul _ (3 * K)
    fun _ ha ↦ let ⟨t, ht, e⟩ := List.mem_map.mp ha; e ▸ hwt t ht)
    (hpow <| by rw [List.length_map, hB]; nlinarith)
  have hpP : primeOfIdx n * x3cProdP n < 2 ^ x3cBitWidth I := lt_of_lt_of_le (by
      simpa [x3cProdP_eq_range] using hmul ((List.range n).map primeOfIdx) K fun _ ha ↦
        let ⟨j, hj, e⟩ := List.mem_map.mp ha; e ▸ primeOfIdx_lt_two_pow (List.mem_range.mp hj).le)
    (hpow <| by rw [hB]; nlinarith)
  exact ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (primeOfIdx_pos n)) hpM,
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (primeOfIdx_pos n)) hpP, hpM, hpP,
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)) hpM, fun t ht ↦
    lt_of_lt_of_le (hwt _ ht) (hpow <| by
      have := List.length_pos_of_ne_nil (List.ne_nil_of_mem ht); rw [hB]; nlinarith)⟩

/-- Karp reduction mapping an `ExactThreeCoverInstance` to a `SchmidtPartitionInstance`. -/
noncomputable def x3cToSchmidtPartition (I : ExactThreeCoverInstance) :
    SchmidtPartitionInstance :=
  if I.IsWellFormed ∧ x3cProdP I.numElts ∣ x3cProdM I then
    ⟨I.triples.map tripleWeight ++ [primeOfIdx I.numElts * (x3cProdM I / x3cProdP I.numElts),
      primeOfIdx I.numElts * x3cProdP I.numElts], primeOfIdx I.numElts * x3cProdM I⟩
  else noWitnessSchmidtPartition
/-- Definitional expansion of `x3cToSchmidtPartition`. -/
theorem x3cToSchmidtPartition_def (I : ExactThreeCoverInstance) : x3cToSchmidtPartition I =
    (if I.IsWellFormed ∧ x3cProdP I.numElts ∣ x3cProdM I then
      ⟨I.triples.map tripleWeight ++ [primeOfIdx I.numElts * (x3cProdM I / x3cProdP I.numElts),
        primeOfIdx I.numElts * x3cProdP I.numElts], primeOfIdx I.numElts * x3cProdM I⟩
    else noWitnessSchmidtPartition) := by rfl
/-- Evaluation of `x3cToSchmidtPartition` when well-formed and `P ∣ M`. -/
theorem x3cToSchmidtPartition_of_pos {I : ExactThreeCoverInstance}
    (hwf : I.IsWellFormed) (hdvd : x3cProdP I.numElts ∣ x3cProdM I) : x3cToSchmidtPartition I =
    ⟨I.triples.map tripleWeight ++ [primeOfIdx I.numElts * (x3cProdM I / x3cProdP I.numElts),
      primeOfIdx I.numElts * x3cProdP I.numElts], primeOfIdx I.numElts * x3cProdM I⟩ := by
  rw [x3cToSchmidtPartition_def]; simp only [hwf, hdvd, and_self, ↓reduceIte]
/-- Evaluation of `x3cToSchmidtPartition` when well-formedness or divisibility fails. -/
theorem x3cToSchmidtPartition_of_neg {I : ExactThreeCoverInstance}
    (h : ¬ (I.IsWellFormed ∧ x3cProdP I.numElts ∣ x3cProdM I)) :
    x3cToSchmidtPartition I = noWitnessSchmidtPartition := by
  rw [x3cToSchmidtPartition_def]; simp only [h, ↓reduceIte]

private noncomputable def bbWeight (I : ExactThreeCoverInstance) (j : ℕ) : List Bool :=
  let B := x3cBitWidth I
  bbMul B (bbMul B (bbOfUnary B (primeOfIdx (tripleA1 I j)))
    (bbOfUnary B (primeOfIdx (tripleA2 I j)))) (bbOfUnary B (primeOfIdx (tripleA3 I j)))
private lemma bbOfUnary_prime_val (I : ExactThreeCoverInstance) {j : ℕ} (hj : j ≤ I.numElts) :
    bitsVal (x3cBitWidth I)
      (fun r ↦ (bbOfUnary (x3cBitWidth I) (primeOfIdx j)).getD r false) = primeOfIdx j :=
  bbOfUnary_val_of_lt (lt_of_lt_of_le (primeOfIdx_lt_two_pow hj) (Nat.pow_le_pow_right (by decide)
    (by rw [x3cBitWidth_def]; exact Nat.le_mul_of_pos_left _ (by omega))))
private lemma bbMul_val_of_pow {B u v a b : ℕ} {x y : List Bool}
    (hx : bitsVal B (fun r ↦ x.getD r false) = a) (ha : a < 2 ^ u)
    (hy : bitsVal B (fun r ↦ y.getD r false) = b) (hb : b < 2 ^ v) (huv : u + v ≤ B) :
    bitsVal B (fun r ↦ (bbMul B x y).getD r false) = a * b :=
  (bbMul_val_of_lt (lt_of_lt_of_le (hx.symm ▸ hy.symm ▸ mul_lt_two_pow ha hb)
    (Nat.pow_le_pow_right (by decide) huv))).trans (by rw [hx, hy])
private lemma bbWeight_val {I : ExactThreeCoverInstance} (hI : I.IsWellFormed) {j : ℕ}
    (hj : j < I.triples.length) : bitsVal (x3cBitWidth I)
      (fun r ↦ (bbWeight I j).getD r false) = tripleWeight (I.triples[j]'hj) := by
  set B := x3cBitWidth I; set K := 2 * I.numElts + 5; have ht := hI.2 _ (List.getElem_mem hj)
  have hKB : 3 * K ≤ B := Nat.mul_le_mul_right K (by omega)
  have h1 := primeOfIdx_lt_two_pow (tripleA1_of_lt hj ▸ ht.a₁_lt.le)
  have h2 := primeOfIdx_lt_two_pow (tripleA2_of_lt hj ▸ ht.a₂_lt.le)
  have h3 := primeOfIdx_lt_two_pow (tripleA3_of_lt hj ▸ ht.a₃_lt.le)
  have h12 := bbMul_val_of_pow (bbOfUnary_prime_val I (tripleA1_of_lt hj ▸ ht.a₁_lt.le)) h1
    (bbOfUnary_prime_val I (tripleA2_of_lt hj ▸ ht.a₂_lt.le)) h2 (by omega : K + K ≤ B)
  rw [bbWeight, bbMul_val_of_pow h12 (mul_lt_two_pow h1 h2)
    (bbOfUnary_prime_val I (tripleA3_of_lt hj ▸ ht.a₃_lt.le)) h3 (by omega : K + K + K ≤ B),
    tripleA1_of_lt hj, tripleA2_of_lt hj, tripleA3_of_lt hj, tripleWeight_def]
private noncomputable def bbProdSeq (g : ExactThreeCoverInstance × ℕ → List Bool)
    (I : ExactThreeCoverInstance) (k : ℕ) : List Bool :=
  iterUnary (fun q ↦ bbMul (x3cBitWidth q.1.1) q.2 (g q.1))
    (fun I ↦ bbOfUnary (x3cBitWidth I) 1) I k
private lemma bbProdSeq_val (I : ExactThreeCoverInstance)
    (g : ExactThreeCoverInstance × ℕ → List Bool) (v : ℕ → ℕ) (k : ℕ)
    (hg : ∀ j < k, bitsVal (x3cBitWidth I) (fun r ↦ (g (I, j)).getD r false) = v j)
    (hv : ∀ j < k, 1 ≤ v j) (hlt : ((List.range k).map v).prod < 2 ^ x3cBitWidth I) :
    bitsVal (x3cBitWidth I) (fun r ↦ (bbProdSeq g I k).getD r false) =
      ((List.range k).map v).prod := by induction k with
  | zero => rw [bbProdSeq, iterUnary_zero]; simpa using bbOfUnary_val_of_lt (by simpa using hlt)
  | succ k ih =>
    simp only [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton] at hlt ⊢
    have ihk := ih (fun j hj ↦ hg j (by omega)) (fun j hj ↦ hv j (by omega))
      (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (hv k (by omega))) hlt)
    rw [bbProdSeq] at ihk ⊢; rw [iterUnary_succ]; dsimp only
    rw [bbMul_val_of_lt (by rw [ihk, hg k (by omega)]; exact hlt), ihk, hg k (by omega)]

/-- The reduction `x3cToSchmidtPartition` is computable in polynomial time. -/
theorem computableInPolyTime_x3cToSchmidtPartition :
    ComputableInPolyTime encodeExactThreeCover encodeSchmidtPartition x3cToSchmidtPartition := by
  let encX := encodeExactThreeCover; let encP := EP encX U
  have hN := computableInPolyTime_numElts_exactThreeCover
  have hM := computableInPolyTime_numTriples_exactThreeCover
  have hB : CIP encX U x3cBitWidth := (pmul (padd (padd (pmul (pconst 3) hM) hN) (pconst 1))
    (padd (pmul (pconst 2) hN) (pconst 5))).of_eq fun _ ↦ rfl
  rcases hB.exists_output_length_poly with ⟨SB, hSB⟩
  let hBf : CIP encP U (fun p ↦ x3cBitWidth p.1) := pfst.comp hB
  let mkP {g : ExactThreeCoverInstance × ℕ → ℕ} (hg : CIP encP U g) :=
    (hBf.prodMk (hg.comp computableInPolyTime_primeOfIdx)).comp computableInPolyTime_bbOfUnary
  let hWeight : CIP encP id (fun p ↦ bbWeight p.1 p.2) := (hBf.prodMk (((hBf.prodMk ((mkP
    computableInPolyTime_tripleA1).prodMk (mkP computableInPolyTime_tripleA2))).comp
    computableInPolyTime_bbMul).prodMk (mkP computableInPolyTime_tripleA3))).comp
    computableInPolyTime_bbMul
  let prodM I := bbProdSeq (fun p ↦ bbWeight p.1 p.2) I I.triples.length
  let prodP I := bbProdSeq (fun p ↦ bbOfUnary (x3cBitWidth p.1) (primeOfIdx p.2)) I I.numElts
  have mkIter g (hg : CIP encP id g) {k} (hk : CIP encX U k) :
      CIP encX id (fun I ↦ bbProdSeq g I (k I)) := hk.iterate_unary ((hB.prodMk (pconst 1)).comp
    computableInPolyTime_bbOfUnary) (((pfst.comp (pfst.comp hB)).prodMk (psnd.prodMk
      (pfst.comp hg))).comp computableInPolyTime_bbMul) SB fun I _ _ ↦ by
    rw [iterUnary_length_const _ _ x3cBitWidth (fun I ↦ bbOfUnary_length _ _)
      (fun _ _ _ ↦ bbMul_length _ _ _)]; simpa [length_unaryUnit] using hSB I
  have hProdM : CIP encX id prodM := mkIter _ hWeight hM
  have hProdP : CIP encX id prodP := mkIter _ (mkP psnd) hN
  let hPn := ((computableInPolyTime_id encX).prodMk hN).comp (mkP psnd)
  let mkM {a b} (ha : CIP encX id a) (hb : CIP encX id b) :=
    (hB.prodMk (ha.prodMk hb)).comp computableInPolyTime_bbMul
  let hTok {f : ExactThreeCoverInstance → List Bool} (hf : CIP encX id f) :=
    (hB.prodMk hf).comp computableInPolyTime_bbEncodeToken
  refine cip_of_encode ((ComputableInPolyTime.ite
    (computableInPolyTime_isWellFormed_exactThreeCover.and
      ((hB.prodMk (hProdP.prodMk hProdM)).comp computableInPolyTime_bbDvd))
    (papp (hTok (mkM hPn hProdM)) (papp (hM.build_flatMap_bool
      ((hBf.prodMk hWeight).comp computableInPolyTime_bbEncodeToken))
      (papp (hTok (mkM hPn ((hB.prodMk (hProdM.prodMk hProdP)).comp computableInPolyTime_bbDiv)))
        (hTok (mkM hPn hProdP)))))
    (pconst (encodeSchmidtPartition noWitnessSchmidtPartition))).of_eq fun I ↦ ?_)
  dsimp only [Function.comp_def, id_eq]; by_cases hwf : I.IsWellFormed
  · obtain ⟨_, _, hpM, hpP, hpDiv, _⟩ := x3c_bounds hwf
    have hP_val : bitsVal (x3cBitWidth I) (fun r ↦ (prodP I).getD r false) = x3cProdP I.numElts :=
      (bbProdSeq_val I _ primeOfIdx I.numElts (fun _ hj ↦ bbOfUnary_prime_val I hj.le)
        (fun _ _ ↦ primeOfIdx_pos _) (by rwa [← x3cProdP_eq_range])).trans
        (x3cProdP_eq_range _).symm
    have hmap : ((List.range I.triples.length).map fun j ↦ tripleWeight
        (I.triples[j]?.getD ⟨0, 0, 0⟩)) = I.triples.map tripleWeight := List.ext_getElem
      (by simp) fun j hj _ ↦ by simp [List.getElem?_eq_getElem (by simpa using hj)]
    have hM_val : bitsVal (x3cBitWidth I) (fun r ↦ (prodM I).getD r false) = x3cProdM I :=
      (bbProdSeq_val I _ _ I.triples.length (fun j hj ↦ by rw [bbWeight_val hwf hj]; simp [hj])
        (fun _ _ ↦ tripleWeight_pos _) (by rwa [hmap, ← x3cProdM_def])).trans
        ((congrArg List.prod hmap).trans (x3cProdM_def I).symm)
    have hdvd_eq : bbDvd (x3cBitWidth I) (prodP I) (prodM I) = decide (x3cProdP I.numElts ∣
        x3cProdM I) := Bool.eq_iff_iff.mpr <| by
      rw [bbDvd_iff (by rw [hP_val]; exact x3cProdP_pos _), hP_val, hM_val, decide_eq_true_eq]
    by_cases hdvd : x3cProdP I.numElts ∣ x3cProdM I
    · have hpn {z : List Bool} {vz} (hz : bitsVal (x3cBitWidth I) (fun r ↦ z.getD r false) = vz)
          (hlt : primeOfIdx I.numElts * vz < 2 ^ x3cBitWidth I) : bitsVal (x3cBitWidth I)
            (fun r ↦ (bbMul (x3cBitWidth I) (bbOfUnary (x3cBitWidth I)
              (primeOfIdx I.numElts)) z).getD r false) = primeOfIdx I.numElts * vz := by
        rw [bbMul_val_of_lt (by rw [bbOfUnary_prime_val I le_rfl, hz]; exact hlt),
          bbOfUnary_prime_val I le_rfl, hz]
      have hdims : ((List.range I.triples.length).flatMap fun j ↦ bbEncodeToken (x3cBitWidth I)
          (bbWeight I j)) = (I.triples.map tripleWeight).flatMap fun d ↦
          (encodeBinaryNat d).flatMap (fun b ↦ [true, b]) ++ [false, false] := by
        rw [← hmap, List.flatMap_map]; exact List.flatMap_congr fun j hj ↦ by
          have h := List.mem_range.mp hj; rw [bbEncodeToken_eq, bbWeight_val hwf h]; simp [h]
      simp only [decide_eq_true hwf, hdvd_eq, decide_eq_true hdvd, Bool.and_self, ↓reduceIte,
        x3cToSchmidtPartition_of_pos hwf hdvd, encodeSchmidtPartition_def]
      rw [bbEncodeToken_eq, bbEncodeToken_eq, bbEncodeToken_eq, hpn hM_val hpM, hpn (by
          rw [bbDiv_val (by rw [hP_val]; exact x3cProdP_pos _), hM_val, hP_val]) hpDiv,
        hpn hP_val hpP, hdims, encodeBinaryNatList_cons, encodeBinaryNatList_def]
      simp [List.flatMap_append]
    · simp [hdvd_eq, hdvd, x3cToSchmidtPartition_of_neg (fun h ↦ hdvd h.2)]
  · simp only [decide_eq_false hwf, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      x3cToSchmidtPartition_of_neg (fun h ↦ hwf h.1)]

end Papers.arxiv_2411_02473
