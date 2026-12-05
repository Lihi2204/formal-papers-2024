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

public import Papers.lipics_mfcs_2024_34.Strings
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# String Separation Quantifier Bounds (Theorems 16, 17, and 18)

This module formalizes:
- Order-permutation pebble embeddings and small-`n` exact separation helpers,
- The pebbled One-vs-All string separation theorem (`pebbled_one_vs_all_win`) and **Theorem 16**,
- Permutation-partition parallel play (`perm_partition_parallel_win`),
- **Theorem 17** (Polynomially many vs. All),
- **Theorem 18** (Arbitrary vs. Arbitrary upper bound).
-/

public section

open FirstOrder Language Structure

universe u v w

namespace Papers.lipics_mfcs_2024_34

/-! ### Arithmetic, permutation-order, and small-`n` helpers -/

theorem nat_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ']
    omega

theorem two_mul_add_two_le_two_pow : ∀ r : ℕ, 5 ≤ r → (r + 1) * r ≤ 2 ^ r
  | 0, h | 1, h | 2, h | 3, h | 4, h => by omega
  | 5, _ => by norm_num
  | r + 6, _ => by
    have ih := two_mul_add_two_le_two_pow (r + 5) (by omega)
    rw [pow_succ']
    nlinarith

theorem exists_pow_le_two_pow (d : ℕ) : ∃ N : ℕ, ∀ n ≥ N, n ^ d ≤ 2 ^ n := by
  refine ⟨2 ^ max 5 (2 * d), fun n hn => ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.one_le_two_pow hn
  let r := Nat.log 2 n
  have hr_lb : max 5 (2 * d) ≤ r :=
    (Nat.le_log_iff_pow_le (by norm_num) hn_pos.ne').2 hn
  have hn_lt : n < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hr_pow : (r + 1) * r ≤ 2 ^ r := two_mul_add_two_le_two_pow r (by omega)
  have hdr : (r + 1) * d ≤ 2 ^ r :=
    (Nat.mul_le_mul_left (r + 1) (by omega : d ≤ r)).trans hr_pow
  have h2rn : 2 ^ r ≤ n := Nat.pow_log_le_self 2 hn_pos.ne'
  calc
    n ^ d ≤ (2 ^ (r + 1)) ^ d := Nat.pow_le_pow_left hn_lt.le d
    _ = 2 ^ ((r + 1) * d) := (pow_mul 2 (r + 1) d).symm
    _ ≤ 2 ^ (2 ^ r) := Nat.pow_le_pow_right (by norm_num) hdr
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h2rn

private theorem clog_le_self {t : ℕ} (ht : 2 ≤ t) (n : ℕ) : Nat.clog t n ≤ n := by
  refine Nat.clog_le_of_le_pow ?_
  calc
    n ≤ 2 ^ n := (nat_lt_two_pow n).le
    _ ≤ t ^ n := Nat.pow_le_pow_left ht n

private theorem fact_mul_pow_le_fact_add (a b : ℕ) :
    a.factorial * a ^ b ≤ (a + b).factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, Nat.factorial_succ, pow_succ, ← mul_assoc]
    calc
      (a.factorial * a ^ b) * a ≤ (a + b).factorial * a := Nat.mul_le_mul_right _ ih
      _ ≤ (a + b).factorial * (a + b + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (a + b + 1) * (a + b).factorial := mul_comm _ _

private theorem nat_pred_mul_le (L m p : ℕ) (hL : 1 ≤ L) (hLp : L * p ≤ m) (hpm : p ≤ m) :
    (L - 1) * m ≤ L * (m - p) := by
  zify [hL, hpm]
  nlinarith

private theorem nat_L3_le (L : ℕ) (hL : 8 ≤ L) : L ^ 3 ≤ (L - 1) ^ 2 * (L + 3) := by
  zify [show 1 ≤ L by omega]
  nlinarith

theorem nat_log_le_real_logb {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
  have h2log : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2log
  rwa [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    mul_one] at hle

theorem real_logb_lt_nat_log_add_one {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 n < (Nat.log 2 n : ℝ) + 1 := by
  have hlt : (n : ℝ) < ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hn) hlt
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    mul_one, Nat.cast_add, Nat.cast_one] at hlog
  exact hlog

private theorem strictMono_fin_eq_id {n : ℕ} (g : Fin n → Fin n)
    (hmono : ∀ i j : Fin n, i < j → g i < g j) : g = id := by
  have hge : ∀ k : ℕ, ∀ i : Fin n, k ≤ i.val → k ≤ (g i).val := by
    intro k
    induction k with
    | zero => intro _ _; exact Nat.zero_le _
    | succ k ih =>
      intro i hi
      let i' : Fin n := ⟨i.val - 1, by omega⟩
      have hlt : i' < i := by change i.val - 1 < i.val; omega
      have h1 := ih i' (by change k ≤ i.val - 1; omega)
      have h2 : (g i').val < (g i).val := hmono i' i hlt
      omega
  have hle : ∀ d : ℕ, ∀ i : Fin n, n - 1 - i.val = d → (g i).val ≤ n - 1 - d := by
    intro d
    induction d with
    | zero => intro i _; have := (g i).isLt; omega
    | succ d ih =>
      intro i hd
      let i' : Fin n := ⟨i.val + 1, by omega⟩
      have hlt : i < i' := by change i.val < i.val + 1; omega
      have hd' : n - 1 - i'.val = d := by change n - 1 - (i.val + 1) = d; omega
      have h1 := ih i' hd'
      have h2 : (g i).val < (g i').val := hmono i i' hlt
      omega
  funext i
  have h1 := hge i.val i le_rfl
  have h2 := hle (n - 1 - i.val) i rfl
  rw [Nat.sub_sub_self (Nat.le_sub_one_of_lt i.isLt)] at h2
  apply Fin.ext
  change (g i).val = i.val
  omega

private theorem perm_ne_exists_inversion {m : ℕ} {π₁ π₂ : Equiv.Perm (Fin m)} (hne : π₁ ≠ π₂) :
    ∃ j₁ j₂ : Fin m, ((π₁ j₁).val < (π₁ j₂).val) ≠ ((π₂ j₁).val < (π₂ j₂).val) := by
  by_contra hall
  push Not at hall
  let σ : Equiv.Perm (Fin m) := π₂ * π₁⁻¹
  have hmono : ∀ i j : Fin m, i < j → σ i < σ j := by
    intro i j hij
    have h := hall (π₁⁻¹ i) (π₁⁻¹ j)
    have h1 : π₁ (π₁⁻¹ i) = i := by simp
    have h2 : π₁ (π₁⁻¹ j) = j := by simp
    rw [h1, h2] at h
    change (σ i).val < (σ j).val
    change (π₂ (π₁⁻¹ i)).val < (π₂ (π₁⁻¹ j)).val
    rw [← h]
    exact hij
  have hσ_fun : (σ : Fin m → Fin m) = id := strictMono_fin_eq_id σ hmono
  apply hne
  ext j
  have := congrArg Fin.val (congrFun hσ_fun (π₁ j))
  simpa [σ, Equiv.Perm.mul_apply] using this.symm

/-- Construct a `k`-pebbled binary string structure directly from `w : Fin n → Bool` and
pebble tuple `gs : Fin k → Fin n`. -/
@[expose] def B_str_peb {n k : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool)
    (gs : Fin k → Fin n) : PebbledStructure.{0, 0, 0} tauString k where
  Carrier := Fin n
  str := stringStruct hn w
  nonempty := ⟨⟨0, hn⟩⟩
  pebbles := gs

/-- Concatenate two pebble vectors of lengths `k` and `m`. -/
@[expose] def appendPebbles {n k m : ℕ} (gs : Fin k → Fin n) (ps : Fin m → Fin n) :
    Fin (k + m) → Fin n :=
  fun i => if h : i.val < k then gs ⟨i.val, h⟩ else ps ⟨i.val - k, by omega⟩

theorem B_str_peb_addPebble {n k : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) (gs : Fin k → Fin n)
    (c : Fin n) :
    (B_str_peb hn w gs).addPebble c = B_str_peb hn w (Fin.snoc gs c) := rfl

private theorem B_str_peb_addPebble_eq {n k : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool)
    (gs : Fin k → Fin n) (c : (B_str_peb hn w gs).Carrier) :
    (B_str_peb hn w gs).addPebble c = B_str_peb hn w (Fin.snoc gs c) := rfl

theorem B_str_peb_addPebbleSeq {n k m : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) (gs : Fin k → Fin n)
    (ps : Fin m → Fin n) :
    (B_str_peb hn w gs).addPebbleSeq ps = B_str_peb hn w (appendPebbles gs ps) := rfl

theorem B_str_peb_zero {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) :
    B_str_peb hn w Fin.elim0 = B_str hn w := rfl

private theorem eval_B_str_peb_addPebbleSeq_lift {n k₀ m : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool)
    (gs : Fin k₀ → Fin n) (ps : Fin m → Fin n) (x : tauString.Constants ⊕ Fin k₀) :
    ((B_str_peb hn w gs).addPebbleSeq ps).eval (liftIdxAdd m x) = (B_str_peb hn w gs).eval x :=
  eval_addPebbleSeq_lift _ _ x

private theorem eval_B_str_peb_addPebbleSeq_new {n k₀ m : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool)
    (gs : Fin k₀ → Fin n) (ps : Fin m → Fin n) (j : Fin m) :
    ((B_str_peb hn w gs).addPebbleSeq ps).eval (newPebbleIdx k₀ m j) = ps j :=
  eval_addPebbleSeq_new _ _ j

private theorem eval_B_str_peb_last {n k₀ : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool)
    (gs : Fin k₀ → Fin n) (c : Fin n) :
    (B_str_peb hn w (Fin.snoc gs c)).eval (.inr (Fin.last k₀)) = c := by
  simp [B_str_peb, PebbledStructure.eval_inr]

private theorem eval_B_str_peb_min {n k₀ : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool)
    (gs : Fin k₀ → Fin n) :
    (B_str_peb hn w gs).eval (.inl .min) = ⟨0, hn⟩ := rfl

/-- Predicate asserting that `cs : Fin m → Fin n` realizes the relative order of permutation `π`. -/
@[expose] def IsOrderPerm {n m : ℕ} (cs : Fin m → Fin n) (π : Equiv.Perm (Fin m)) : Prop :=
  ∀ j₁ j₂ : Fin m, (cs j₁).val < (cs j₂).val ↔ (π j₁).val < (π j₂).val

/-- Embed permutation `π : Equiv.Perm (Fin m)` into `Fin n` when `m ≤ n`. -/
@[expose] def permPebbles {n m : ℕ} (hm : m ≤ n) (π : Equiv.Perm (Fin m)) : Fin m → Fin n :=
  fun j => ⟨(π j).val, (π j).isLt.trans_le hm⟩

theorem isOrderPerm_permPebbles {n m : ℕ} (hm : m ≤ n) (π : Equiv.Perm (Fin m)) :
    IsOrderPerm (permPebbles hm π) π :=
  fun _ _ => Iff.rfl

theorem isOrderPerm_unique {n m : ℕ} {cs : Fin m → Fin n} {π₁ π₂ : Equiv.Perm (Fin m)}
    (h₁ : IsOrderPerm cs π₁) (h₂ : IsOrderPerm cs π₂) : π₁ = π₂ := by
  by_contra hne
  obtain ⟨j₁, j₂, hdiff⟩ := perm_ne_exists_inversion hne
  exact hdiff (by simp only [← h₁ j₁ j₂, ← h₂ j₁ j₂])

theorem isOrderPerm_of_match {n k₀ m : ℕ} (hn : 1 ≤ n)
    {w₁ w₂ : Fin n → Bool} {gs bs : Fin k₀ → Fin n}
    (hm : m ≤ n) (π : Equiv.Perm (Fin m)) (cs : Fin m → Fin n)
    (hmatch : ((B_str_peb hn w₁ gs).addPebbleSeq (permPebbles hm π)).IsMatchingPair
      ((B_str_peb hn w₂ bs).addPebbleSeq cs)) :
    IsOrderPerm cs π := by
  intro j₁ j₂
  let fidx : Fin 2 → tauString.Constants ⊕ Fin (k₀ + m) :=
    ![newPebbleIdx k₀ m j₁, newPebbleIdx k₀ m j₂]
  have hrel := hmatch.relMap_iff stringLtSymb fidx
  have hL : ((B_str_peb hn w₁ gs).addPebbleSeq (permPebbles hm π)).eval ∘ fidx =
      ![permPebbles hm π j₁, permPebbles hm π j₂] := by
    funext idx
    fin_cases idx <;> dsimp [fidx] <;> exact eval_addPebbleSeq_new _ _ _
  have hR : ((B_str_peb hn w₂ bs).addPebbleSeq cs).eval ∘ fidx = ![cs j₁, cs j₂] := by
    funext idx
    fin_cases idx <;> dsimp [fidx] <;> exact eval_addPebbleSeq_new _ _ _
  rw [hL, hR] at hrel
  change (permPebbles hm π j₁ < permPebbles hm π j₂) ↔ (cs j₁ < cs j₂) at hrel
  exact hrel.symm

private theorem isFinOrdBoard_B_str_peb {n k : ℕ} (hn : 1 ≤ n)
    (w : Fin n → Bool) (gs : Fin k → Fin n) :
    IsFinOrdBoard stringLtSymb (B_str_peb hn w gs).Carrier :=
  isFinOrdBoard_B_str hn w

private theorem boardPos_B_str_peb {n k : ℕ} (hn : 1 ≤ n)
    (w : Fin n → Bool) (gs : Fin k → Fin n) (x : Fin n) :
    @boardPos tauString stringLtSymb (B_str_peb hn w gs).Carrier
      (B_str_peb hn w gs).str x = x.val :=
  boardPos_B_str_eq hn w x

private theorem boardPos_B_str_peb_add {n k m : ℕ} (hn : 1 ≤ n)
    (w : Fin n → Bool) (gs : Fin k → Fin n) (ps : Fin m → Fin n) (x : Fin n) :
    @boardPos tauString stringLtSymb ((B_str_peb hn w gs).addPebbleSeq ps).Carrier
      ((B_str_peb hn w gs).addPebbleSeq ps).str x = x.val :=
  boardPos_B_str_eq hn w x

private theorem boardAt_B_str_peb {n k : ℕ} (hn : 1 ≤ n)
    (w : Fin n → Bool) (gs : Fin k → Fin n)
    (hord : IsFinOrdBoard stringLtSymb (B_str_peb hn w gs).Carrier)
    (m : ℕ) (hm : m < boardSize stringLtSymb (B_str_peb hn w gs).Carrier)
    (hmn : m < n) :
    boardAt stringLtSymb hord m hm = (⟨m, hmn⟩ : Fin n) := by
  have heq : @boardPos tauString stringLtSymb (B_str_peb hn w gs).Carrier
      (B_str_peb hn w gs).str (boardAt stringLtSymb hord m hm) =
      @boardPos tauString stringLtSymb (B_str_peb hn w gs).Carrier
        (B_str_peb hn w gs).str (⟨m, hmn⟩ : Fin n) := by
    rw [boardPos_boardAt, boardPos_B_str_peb hn w gs]
  exact (boardPos_eq_iff stringLtSymb hord _ _).1 heq

private theorem B_str_peb_inj {n k : ℕ} (hn : 1 ≤ n)
    {w₁ w₂ : Fin n → Bool} {gs₁ gs₂ : Fin k → Fin n}
    (h : B_str_peb hn w₁ gs₁ = B_str_peb hn w₂ gs₂) : w₁ = w₂ ∧ gs₁ = gs₂ := by
  have hw : w₁ = w₂ := by
    funext i
    have hrel : ∀ {A B : PebbledStructure tauString k}, A = B →
        (∀ (x : A.Carrier) (y : B.Carrier), HEq x y →
          (A.str.RelMap (n := 1) stringSSymb ![x] ↔ B.str.RelMap (n := 1) stringSSymb ![y])) := by
      rintro A _ rfl x _ rfl; exact Iff.rfl
    have hiff := hrel h i i HEq.rfl
    change (w₁ i = true) ↔ (w₂ i = true) at hiff
    cases hw1 : w₁ i <;> cases hw2 : w₂ i <;> simp_all
  subst hw
  refine ⟨rfl, ?_⟩
  cases h
  rfl

private theorem B_str_peb_addPebbleSeq_inj {n k₀ m : ℕ} (hn : 1 ≤ n)
    {w₁ w₂ : Fin n → Bool} {gs₁ gs₂ : Fin k₀ → Fin n} {cs₁ cs₂ : Fin m → Fin n}
    (h : (B_str_peb hn w₁ gs₁).addPebbleSeq cs₁ =
      (B_str_peb hn w₂ gs₂).addPebbleSeq cs₂) :
    w₁ = w₂ ∧ gs₁ = gs₂ ∧ cs₁ = cs₂ := by
  rw [B_str_peb_addPebbleSeq, B_str_peb_addPebbleSeq] at h
  obtain ⟨rfl, happ⟩ := B_str_peb_inj hn h
  refine ⟨rfl, funext fun i => ?_, funext fun j => ?_⟩
  · have hi := congrFun happ ⟨i.val, by omega⟩
    simpa [appendPebbles, i.isLt] using hi
  · have hj := congrFun happ ⟨k₀ + j.val, by omega⟩
    have hnot : ¬ k₀ + j.val < k₀ := by omega
    simpa [appendPebbles, hnot] using hj

private theorem small_n_sep_arbitrary {n k : ℕ} (hn : 1 ≤ n)
    (𝒜 ℬ : Set (PebbledStructure tauString k))
    (h𝒜 : ∀ A ∈ 𝒜, ∃ (w : Fin n → Bool) (gs : Fin k → Fin n), A = B_str_peb hn w gs)
    (hℬ : ∀ B ∈ ℬ, ∃ (w' : Fin n → Bool) (bs : Fin k → Fin n),
      B = B_str_peb hn w' bs ∧
      (∀ A ∈ 𝒜, ∀ w gs, A = B_str_peb hn w gs → w' ≠ w)) :
    SpoilerWinsPattern (List.replicate n .ex) 𝒜 ℬ := by
  have hordA : ∀ A ∈ 𝒜, IsFinOrdBoard stringLtSymb A.Carrier := by
    intro A hA
    obtain ⟨w, gs, rfl⟩ := h𝒜 A hA
    exact isFinOrdBoard_B_str_peb hn w gs
  have hszA : ∀ A ∈ 𝒜, boardSize stringLtSymb A.Carrier = n := by
    intro A hA
    obtain ⟨w, gs, rfl⟩ := h𝒜 A hA
    exact boardSize_B_str hn w
  let move : ∀ A ∈ 𝒜, Fin n → A.Carrier := fun A hA i =>
    boardAt stringLtSymb (hordA A hA) i.val (by rw [hszA A hA]; exact i.isLt)
  simpa using spoilerWinsPattern_ex_seq move (SpoilerWinsPattern.of_no_matching [] (by
    rintro _ ⟨A, hA, rfl⟩ Z hZ hmatch
    obtain ⟨Y, hY, cs, rfl⟩ := mem_duplicatorSeq_iff.1 hZ
    obtain ⟨w, gs, hAeq⟩ := h𝒜 A hA
    obtain ⟨w', bs, hYeq, hne⟩ := hℬ Y hY
    have hne' : w' ≠ w := hne A hA w gs hAeq
    have hmove_eq : ∀ (A' : PebbledStructure tauString k) (hA' : A' ∈ 𝒜)
        (w₀ : Fin n → Bool) (gs₀ : Fin k → Fin n) (heq : A' = B_str_peb hn w₀ gs₀),
        A'.addPebbleSeq (move A' hA') = (B_str_peb hn w₀ gs₀).addPebbleSeq id := by
      intro A' hA' w₀ gs₀ heq
      subst heq
      congr 1
      funext j
      exact boardAt_B_str_peb hn w₀ gs₀ _ j.val _ j.isLt
    subst hYeq
    let cs' : Fin n → Fin n := cs
    have hmatch' : ((B_str_peb hn w gs).addPebbleSeq (id : Fin n → Fin n)).IsMatchingPair
        ((B_str_peb hn w' bs).addPebbleSeq cs') := by
      rwa [← hmove_eq A hA w gs hAeq]
    have hmono : ∀ i j : Fin n, i < j → cs' i < cs' j := by
      intro i j hij
      let fidx : Fin 2 → tauString.Constants ⊕ Fin (k + n) :=
        ![newPebbleIdx k n i, newPebbleIdx k n j]
      have hrel := hmatch'.relMap_iff stringLtSymb fidx
      have hL : ((B_str_peb hn w gs).addPebbleSeq (id : Fin n → Fin n)).eval ∘ fidx =
          ![i, j] := by
        funext idx
        fin_cases idx <;> dsimp [fidx] <;> exact eval_B_str_peb_addPebbleSeq_new hn w gs id _
      have hR : ((B_str_peb hn w' bs).addPebbleSeq cs').eval ∘ fidx = ![cs' i, cs' j] := by
        funext idx
        fin_cases idx <;> dsimp [fidx] <;> exact eval_B_str_peb_addPebbleSeq_new hn w' bs cs' _
      rw [hL, hR] at hrel
      change (i < j) ↔ (cs' i < cs' j) at hrel
      exact hrel.1 hij
    have hcs : cs' = id := strictMono_fin_eq_id cs' hmono
    have hw_eq : w = w' := by
      funext i
      have hrel := hmatch'.relMap_iff stringSSymb (fun _ => newPebbleIdx k n i)
      simp only [Function.comp_def] at hrel
      rw [eval_B_str_peb_addPebbleSeq_new, eval_B_str_peb_addPebbleSeq_new] at hrel
      change (w i = true) ↔ (w' (cs' i) = true) at hrel
      rw [hcs] at hrel
      cases hwi : w i <;> cases hw'i : w' i <;> simp_all
    exact hne' hw_eq.symm))

/-! ### Pebbled One-vs-All and Theorem 16 -/

private theorem match_S_new {n k₀ m : ℕ} (hn : 1 ≤ n)
    {w w' : Fin n → Bool} {gs bs : Fin k₀ → Fin n} {p₁ p₂ : Fin m → Fin n}
    (hmatch : ((B_str_peb hn w gs).addPebbleSeq p₁).IsMatchingPair
      ((B_str_peb hn w' bs).addPebbleSeq p₂))
    (x : tauString.Constants ⊕ Fin (k₀ + m)) :
    w (((B_str_peb hn w gs).addPebbleSeq p₁).eval x) =
    w' (((B_str_peb hn w' bs).addPebbleSeq p₂).eval x) := by
  have hrel := hmatch.relMap_iff stringSSymb (fun _ => x)
  change (w (((B_str_peb hn w gs).addPebbleSeq p₁).eval x) = true) ↔
    (w' (((B_str_peb hn w' bs).addPebbleSeq p₂).eval x) = true) at hrel
  cases h1 : w (((B_str_peb hn w gs).addPebbleSeq p₁).eval x) <;>
    cases h2 : w' (((B_str_peb hn w' bs).addPebbleSeq p₂).eval x) <;> simp_all

private theorem pebbled_one_vs_all_round1_helper {n k₀ : ℕ} (hn : 1 ≤ n)
    (w : Fin n → Bool) (B : PebbledStructure tauString k₀)
    (hB : ∃ w' : Fin n → Bool, w' ≠ w ∧ ∃ bs : Fin k₀ → Fin n, B = B_str_peb hn w' bs) :
    ∃ jB : B.Carrier,
      let p := @boardPos tauString stringLtSymb B.Carrier B.str jB
      p < n ∧ ∀ (w' : Fin n → Bool) (bs : Fin k₀ → Fin n),
        B = B_str_peb hn w' bs → ∀ hlt : p < n, w' ⟨p, hlt⟩ ≠ w ⟨p, hlt⟩ := by
  obtain ⟨w', hne, bs, rfl⟩ := hB
  have hex : ∃ j : Fin n, w' j ≠ w j := by
    by_contra hall
    apply hne
    funext j
    by_contra hj
    exact hall ⟨j, hj⟩
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, ?_, fun w'' bs'' heq hlt => ?_⟩
  · rw [boardPos_B_str_peb hn w' bs j]
    exact j.isLt
  · obtain ⟨rfl, _⟩ := B_str_peb_inj hn heq
    have hp : (⟨@boardPos tauString stringLtSymb (B_str_peb hn w' bs).Carrier
        (B_str_peb hn w' bs).str j, hlt⟩ : Fin n) = j := by
      apply Fin.ext
      exact boardPos_B_str_peb hn w' bs j
    rwa [hp]

/-- Pattern used in `pebbled_one_vs_all_win` (depends only on `t`, threshold `N_eps`, and `n`). -/
@[expose] def oneVsAllPat (t N_eps n : ℕ) : List Quantifier :=
  if n < N_eps then
    .all :: altPat (2 * N_eps + 2)
  else
    .all :: (List.replicate (Nat.clog t n) .ex ++ altPat (Nat.log 2 n + 4))

/-- Key reusable pebbled One-vs-All winning lemma: starting from `k₀` arbitrary pebbles, Spoiler
separates a single `n`-bit string `B_str_peb hn w gs` from any family of boards whose
underlying strings `w'` differ from `w`, using pattern `oneVsAllPat t N_eps n`. -/
theorem pebbled_one_vs_all_win {ε : ℝ} (hε : 0 < ε) :
    ∃ t N_eps C_eps : ℕ, 2 ≤ t ∧
      ∀ {n : ℕ} (hn : 1 ≤ n) {k₀ : ℕ} (w : Fin n → Bool)
        (gs : Fin k₀ → Fin n) (ℬ : Set (PebbledStructure tauString k₀)),
        (∀ B ∈ ℬ, ∃ w' : Fin n → Bool, w' ≠ w ∧
          ∃ bs : Fin k₀ → Fin n, B = B_str_peb hn w' bs) →
        SpoilerWinsPattern (oneVsAllPat t N_eps n) {B_str_peb hn w gs} ℬ ∧
        (∃ m : ℕ, ∃ Q : List Quantifier,
          oneVsAllPat t N_eps n = .all :: (List.replicate m .ex ++ Q) ∧
          IsAlternatingEndingAll Q ∧
          (m : ℝ) ≤ ε * Real.logb 2 n + 1 ∧
          Q.length ≤ Nat.log 2 n + C_eps) ∧
        ((oneVsAllPat t N_eps n).length : ℝ) ≤ (1 + ε) * Real.logb 2 n + C_eps := by
  let t : ℕ := max 4 (Nat.ceil ((2 : ℝ) ^ (1 / ε)))
  have ht2 : 2 ≤ t := by omega
  obtain ⟨N₀, hN₀⟩ := lemma15_clog_factorial id (fun M => ⟨M, fun n hn => hn⟩) ht2
  let N_eps : ℕ := max 2 N₀
  let C_eps : ℕ := max 7 (2 * N_eps + 3)
  refine ⟨t, N_eps, C_eps, ht2, fun {n} hn {k₀} w gs ℬ hℬ => ?_⟩
  have hlog_real : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := nat_log_le_real_logb hn
  have hlog_nonneg : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  classical
  let move1 : ∀ B ∈ ℬ, B.Carrier := fun B hB =>
    (pebbled_one_vs_all_round1_helper hn w B (hℬ B hB)).choose
  let ℬ₁ : Set (PebbledStructure tauString (k₀ + 1)) := stepSpoiler ℬ move1
  have hℬ₁_spec : ∀ Y ∈ ℬ₁, ∃ (w' : Fin n → Bool) (bs : Fin k₀ → Fin n) (j : Fin n),
      w' ≠ w ∧ w' j ≠ w j ∧ Y = B_str_peb hn w' (Fin.snoc bs j) := by
    rintro _ ⟨B, hB, rfl⟩
    obtain ⟨w', hne, bs, hBeq⟩ := hℬ B hB
    have hspec := (pebbled_one_vs_all_round1_helper hn w B (hℬ B hB)).choose_spec
    have hp_lt : @boardPos tauString stringLtSymb B.Carrier B.str (move1 B hB) < n := hspec.1
    let j : Fin n := ⟨@boardPos tauString stringLtSymb B.Carrier B.str (move1 B hB), hp_lt⟩
    have hj_ne : w' j ≠ w j := hspec.2 w' bs hBeq hp_lt
    refine ⟨w', bs, j, hne, hj_ne, ?_⟩
    have hcast : ∀ (B₀ : PebbledStructure tauString k₀) (x₀ : B₀.Carrier)
        (heq : B₀ = B_str_peb hn w' bs)
        (hx : @boardPos tauString stringLtSymb B₀.Carrier B₀.str x₀ = j.val),
        B₀.addPebble x₀ = B_str_peb hn w' (Fin.snoc bs j) := by
      intro B₀ x₀ heq hx
      subst heq
      let x₀' : Fin n := x₀
      change (B_str_peb hn w' bs).addPebble x₀' = B_str_peb hn w' (Fin.snoc bs j)
      rw [B_str_peb_addPebble]
      have hord := isFinOrdBoard_B_str_peb hn w' bs
      have hx_eq : x₀' = j :=
        (boardPos_eq_iff stringLtSymb hord x₀ j).1 (hx.trans (boardPos_B_str_peb hn w' bs j).symm)
      rw [hx_eq]
    exact hcast B (move1 B hB) hBeq rfl
  let 𝒜₁ : Set (PebbledStructure tauString (k₀ + 1)) :=
    stepDuplicator {B_str_peb hn w gs}
  have h𝒜₁_spec : ∀ X ∈ 𝒜₁, ∃ c : Fin n, X = B_str_peb hn w (Fin.snoc gs c) := by
    rintro _ ⟨A, hA, c, rfl⟩
    rcases Set.mem_singleton_iff.1 hA with rfl
    exact ⟨c, rfl⟩
  by_cases hn_small : n < N_eps
  · let Q := altPat (2 * N_eps + 2)
    have hsmall : SpoilerWinsPattern (List.replicate n .ex) 𝒜₁ ℬ₁ := by
      refine small_n_sep_arbitrary hn 𝒜₁ ℬ₁ ?_ ?_
      · intro X hX
        obtain ⟨c, rfl⟩ := h𝒜₁_spec X hX
        exact ⟨w, Fin.snoc gs c, rfl⟩
      · intro Y hY
        obtain ⟨w', bs, j, hne, _, rfl⟩ := hℬ₁_spec Y hY
        refine ⟨w', Fin.snoc bs j, rfl, ?_⟩
        intro A hA w₀ gs₀ heq
        obtain ⟨c, rfl⟩ := h𝒜₁_spec A hA
        obtain ⟨rfl, _⟩ := B_str_peb_inj hn heq
        exact hne
    have hsub : (List.replicate n .ex).Sublist Q := by
      refine (List.replicate_sublist_replicate _ |>.2 hn_small.le).trans ?_
      exact (replicate_ex_sublist_altPat_two_mul N_eps).trans (altPat_sublist_of_le (by omega))
    have hpat : oneVsAllPat t N_eps n = .all :: Q := by simp [oneVsAllPat, hn_small, Q]
    refine ⟨?_, ⟨0, Q, ?_, isAlternatingEndingAll_altPat (by omega), ?_, ?_⟩, ?_⟩
    · rw [hpat]
      exact spoilerWinsPattern_all_cons move1 (hsmall.of_sublist hsub)
    · rw [hpat]; simp
    · simp only [Nat.cast_zero]; positivity
    · simp only [Q, altPat_length, C_eps]; omega
    · rw [hpat, List.length_cons, altPat_length]
      have hC : 2 * N_eps + 2 + 1 ≤ C_eps := by dsimp [C_eps]; omega
      have hCr : ((2 * N_eps + 2 + 1 : ℕ) : ℝ) ≤ (C_eps : ℝ) := by exact_mod_cast hC
      have hlog_prod : 0 ≤ (1 + ε) * Real.logb 2 n := mul_nonneg (by linarith) hlog_nonneg
      linarith
  · push Not at hn_small
    let m : ℕ := Nat.clog t n
    have hm_le_n : m ≤ n := clog_le_self ht2 n
    have hfact : n ≤ m.factorial := hN₀ n (le_trans (le_max_right 2 N₀) hn_small)
    obtain ⟨inj⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := Equiv.Perm (Fin m))
      (by simpa [Fintype.card_perm, Fintype.card_fin] using hfact)
    let π_of : Fin n → Equiv.Perm (Fin m) := fun c => inj c
    have hπ_inj : Function.Injective π_of := inj.injective
    have hm_real : (m : ℝ) ≤ ε * Real.logb 2 n + 1 := by
      have hn2 : 2 ≤ n := le_trans (le_max_left 2 N₀) hn_small
      have hm_pos : 1 ≤ m := Nat.clog_pos (b := t) (by omega) (by omega)
      have hpow_lt : t ^ (m - 1) < n := by
        by_contra hle
        have hclog : Nat.clog t n ≤ m - 1 := Nat.clog_le_of_le_pow (Nat.not_lt.1 hle)
        change m ≤ m - 1 at hclog
        omega
      have hpow_lt_real : ((t : ℝ) ^ (m - 1)) < (n : ℝ) := by exact_mod_cast hpow_lt
      have hlog_lt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
        (by positivity : (0 : ℝ) < (t : ℝ) ^ (m - 1)) hpow_lt_real
      rw [Real.logb_pow] at hlog_lt
      have ht_ge : (2 : ℝ) ^ (1 / ε) ≤ (t : ℝ) := by
        have h1 : (2 : ℝ) ^ (1 / ε) ≤ ↑(Nat.ceil ((2 : ℝ) ^ (1 / ε))) := Nat.le_ceil _
        have h2 : (Nat.ceil ((2 : ℝ) ^ (1 / ε)) : ℝ) ≤ (t : ℝ) := by
          dsimp [t]; exact_mod_cast le_max_right 4 (Nat.ceil ((2 : ℝ) ^ (1 / ε)))
        exact h1.trans h2
      have hlog_t : 1 / ε ≤ Real.logb 2 (t : ℝ) := by
        have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) ht_ge
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
      have hm1_mul : ((m - 1 : ℕ) : ℝ) * (1 / ε) ≤ ((m - 1 : ℕ) : ℝ) * Real.logb 2 t :=
        mul_le_mul_of_nonneg_left hlog_t (Nat.cast_nonneg _)
      have hm1_lt : ((m - 1 : ℕ) : ℝ) * (1 / ε) < Real.logb 2 n := hm1_mul.trans_lt hlog_lt
      have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm_pos, Nat.cast_one]
      rw [hm1_cast] at hm1_lt
      have hmul := mul_lt_mul_of_pos_left hm1_lt hε
      have hε_ne : ε ≠ 0 := hε.ne'
      field_simp [hε_ne] at hmul
      linarith
    have h𝒜₁_ord : ∀ X ∈ 𝒜₁, IsFinOrdBoard stringLtSymb X.Carrier := by
      intro X hX; obtain ⟨c, rfl⟩ := h𝒜₁_spec X hX
      exact isFinOrdBoard_B_str_peb hn w (Fin.snoc gs c)
    let moveSeq : ∀ X ∈ 𝒜₁, Fin m → X.Carrier := fun X hX j =>
      let c_pos := @boardPos tauString stringLtSymb X.Carrier X.str (X.pebbles ⟨k₀, by omega⟩)
      if hc : c_pos < n then
        boardAt stringLtSymb (h𝒜₁_ord X hX) ((π_of ⟨c_pos, hc⟩ j).val) (by
          have hlt := (π_of ⟨c_pos, hc⟩ j).isLt.trans_le hm_le_n
          have hsz : boardSize stringLtSymb X.Carrier = n := by
            obtain ⟨c, rfl⟩ := h𝒜₁_spec X hX; exact boardSize_B_str hn w
          rw [hsz]; exact hlt)
      else X.pebbles ⟨k₀, by omega⟩
    let 𝒜₂ : Set (PebbledStructure tauString ((k₀ + 1) + m)) :=
      { X₂ | ∃ (X : PebbledStructure tauString (k₀ + 1)) (hX : X ∈ 𝒜₁),
        X₂ = X.addPebbleSeq (moveSeq X hX) }
    let ℬ₂ : Set (PebbledStructure tauString ((k₀ + 1) + m)) := duplicatorSeq m ℬ₁
    let Q := altPat (Nat.log 2 n + 4)
    have h𝒜₂_iff : ∀ X₂ : PebbledStructure tauString ((k₀ + 1) + m),
        X₂ ∈ 𝒜₂ ↔ ∃ c : Fin n, X₂ =
          (B_str_peb hn w (Fin.snoc gs c)).addPebbleSeq (permPebbles hm_le_n (π_of c)) := by
      have hmove_c : ∀ c : Fin n,
          (B_str_peb hn w (Fin.snoc gs c)).addPebbleSeq
              (moveSeq (B_str_peb hn w (Fin.snoc gs c))
                ⟨B_str_peb hn w gs, rfl, c, rfl⟩) =
            (B_str_peb hn w (Fin.snoc gs c)).addPebbleSeq
              (permPebbles hm_le_n (π_of c)) := by
        intro c
        let X : PebbledStructure tauString (k₀ + 1) := B_str_peb hn w (Fin.snoc gs c)
        have hX : X ∈ 𝒜₁ := ⟨B_str_peb hn w gs, rfl, c, rfl⟩
        have hpeb : X.pebbles ⟨k₀, by omega⟩ = c := by
          change Fin.snoc (α := fun _ => Fin n) gs c (Fin.last k₀) = c
          simp only [Fin.snoc_last]
        have hcpos : @boardPos tauString stringLtSymb X.Carrier X.str
            (X.pebbles ⟨k₀, by omega⟩) = c.val := by
          rw [hpeb]
          exact boardPos_B_str_peb hn w (Fin.snoc gs c) c
        congr 1
        funext j
        dsimp only [moveSeq]
        split_ifs with hlt
        · have hceq : (⟨@boardPos tauString stringLtSymb X.Carrier X.str
              (X.pebbles ⟨k₀, by omega⟩), hlt⟩ : Fin n) = c := Fin.ext hcpos
          apply (boardPos_eq_iff stringLtSymb (h𝒜₁_ord X hX) _ _).1
          rw [boardPos_boardAt, boardPos_B_str_peb hn w (Fin.snoc gs c), hceq]
          rfl
        · exfalso; exact hlt (hcpos ▸ c.isLt)
      intro X₂
      constructor
      · rintro ⟨X, hX, rfl⟩
        obtain ⟨c, hXeq⟩ := h𝒜₁_spec X hX
        subst hXeq
        exact ⟨c, hmove_c c⟩
      · rintro ⟨c, rfl⟩
        exact ⟨B_str_peb hn w (Fin.snoc gs c),
          ⟨B_str_peb hn w gs, rfl, c, rfl⟩, (hmove_c c).symm⟩
    let 𝒜_p : Fin n → Set (PebbledStructure tauString ((k₀ + 1) + m)) := fun c =>
      { (B_str_peb hn w (Fin.snoc gs c)).addPebbleSeq (permPebbles hm_le_n (π_of c)) }
    let ℬ_p : Fin n → Set (PebbledStructure tauString ((k₀ + 1) + m)) := fun c =>
      { Z | Z ∈ ℬ₂ ∧ ∃ (w' : Fin n → Bool) (bs : Fin k₀ → Fin n) (j : Fin n) (cs : Fin m → Fin n),
        w' ≠ w ∧ w' j ≠ w j ∧ j ≠ c ∧ (1 ≤ c.val → 1 ≤ j.val) ∧
        IsOrderPerm cs (π_of c) ∧
        Z = (B_str_peb hn w' (Fin.snoc bs j)).addPebbleSeq cs }
    have h𝒜_eq : 𝒜₂ = ⋃ c : Fin n, 𝒜_p c := by
      ext X₂; simp only [Set.mem_iUnion, 𝒜_p, Set.mem_singleton_iff, h𝒜₂_iff]
    have hℬ_sub : (⋃ c : Fin n, ℬ_p c) ⊆ ℬ₂ := fun _ hZ => (Set.mem_iUnion.1 hZ).choose_spec.1
    have hdiscard : SpoilerWinsPattern Q 𝒜₂ ℬ₂ ↔ SpoilerWinsPattern Q (⋃ c : Fin n, 𝒜_p c)
        (⋃ c : Fin n, ℬ_p c) := by
      rw [h𝒜_eq]
      refine observation2_discard_right hℬ_sub ?_
      rintro X₂ hX₂ Z ⟨hZ₂, hnot⟩ hmatch
      obtain ⟨c, rfl⟩ := Set.mem_iUnion.1 hX₂
      obtain ⟨Y, hY, cs, rfl⟩ := mem_duplicatorSeq_iff.1 hZ₂
      obtain ⟨w', bs, j, hne, hjne, rfl⟩ := hℬ₁_spec Y hY
      let cs' : Fin m → Fin n := cs
      have hperm : IsOrderPerm cs' (π_of c) := isOrderPerm_of_match hn hm_le_n (π_of c) cs' hmatch
      have hjc : j ≠ c := by
        intro heq
        subst heq
        have hS := match_S_new hn hmatch (liftIdxAdd m (.inr (Fin.last k₀)))
        have hL_eval : ((B_str_peb hn w (Fin.snoc gs j)).addPebbleSeq
            (permPebbles hm_le_n (π_of j))).eval (liftIdxAdd m (.inr (Fin.last k₀))) = j := by
          rw [eval_B_str_peb_addPebbleSeq_lift]
          exact eval_B_str_peb_last hn w gs j
        have hR_eval : ((B_str_peb hn w' (Fin.snoc bs j)).addPebbleSeq cs').eval
            (liftIdxAdd m (.inr (Fin.last k₀))) = j :=
          (eval_B_str_peb_addPebbleSeq_lift hn w' (Fin.snoc bs j) cs'
            (.inr (Fin.last k₀))).trans (eval_B_str_peb_last hn w' bs j)
        rw [hL_eval, hR_eval] at hS
        exact hjne hS.symm
      have hjpos : 1 ≤ c.val → 1 ≤ j.val := by
        intro hc1
        by_contra hj0
        have hj0' : j = ⟨0, hn⟩ := Fin.ext (Nat.lt_one_iff.1 (Nat.not_le.1 hj0))
        have hR1 : ((B_str_peb hn w' (Fin.snoc bs j)).addPebbleSeq cs').eval
            (liftIdxAdd m (.inr (Fin.last k₀))) = j :=
          (eval_B_str_peb_addPebbleSeq_lift hn w' (Fin.snoc bs j) cs'
            (.inr (Fin.last k₀))).trans (eval_B_str_peb_last hn w' bs j)
        have hR2 : ((B_str_peb hn w' (Fin.snoc bs j)).addPebbleSeq cs').eval
            (liftIdxAdd m (.inl .min)) = ⟨0, hn⟩ :=
          (eval_B_str_peb_addPebbleSeq_lift hn w' (Fin.snoc bs j) cs' (.inl .min)).trans
            (eval_B_str_peb_min hn w' (Fin.snoc bs j))
        have hR_eq : ((B_str_peb hn w' (Fin.snoc bs j)).addPebbleSeq cs').eval
            (liftIdxAdd m (.inr (Fin.last k₀))) =
            ((B_str_peb hn w' (Fin.snoc bs j)).addPebbleSeq cs').eval
              (liftIdxAdd m (.inl .min)) :=
          hR1.trans (hj0'.trans hR2.symm)
        have hL_eq := (hmatch.eq_iff _ _).2 hR_eq
        have hL1 : ((B_str_peb hn w (Fin.snoc gs c)).addPebbleSeq
            (permPebbles hm_le_n (π_of c))).eval (liftIdxAdd m (.inr (Fin.last k₀))) = c :=
          (eval_B_str_peb_addPebbleSeq_lift hn w (Fin.snoc gs c) (permPebbles hm_le_n (π_of c))
            (.inr (Fin.last k₀))).trans (eval_B_str_peb_last hn w gs c)
        have hL2 : ((B_str_peb hn w (Fin.snoc gs c)).addPebbleSeq
            (permPebbles hm_le_n (π_of c))).eval (liftIdxAdd m (.inl .min)) = ⟨0, hn⟩ := rfl
        rw [hL1, hL2] at hL_eq
        have hcv := congrArg Fin.val hL_eq
        change c.val = 0 at hcv
        omega
      exact hnot (Set.mem_iUnion.2 ⟨c, hZ₂, w', bs, j, cs', hne, hjne, hjc, hjpos, hperm, rfl⟩)
    have h𝒜_pw : Pairwise (fun c₁ c₂ => Disjoint (𝒜_p c₁) (𝒜_p c₂)) := by
      intro c₁ c₂ hne
      rw [Set.disjoint_left]
      rintro _ rfl heq
      obtain ⟨_, hgs, _⟩ := B_str_peb_addPebbleSeq_inj hn (Set.mem_singleton_iff.1 heq)
      have hc := congrFun hgs (Fin.last k₀)
      simp only [Fin.snoc_last] at hc
      exact hne hc
    have hℬ_pw : Pairwise (fun c₁ c₂ => Disjoint (ℬ_p c₁) (ℬ_p c₂)) := by
      intro c₁ c₂ hne
      rw [Set.disjoint_left]
      rintro Z ⟨_, w₁', bs₁, j₁, cs₁, _, _, _, _, hperm₁, rfl⟩
        ⟨_, w₂', bs₂, j₂, cs₂, _, _, _, _, hperm₂, heq⟩
      obtain ⟨_, _, rfl⟩ := B_str_peb_addPebbleSeq_inj hn heq
      exact hne (hπ_inj (isOrderPerm_unique hperm₁ hperm₂))
    let jIdx : tauString.Constants ⊕ Fin ((k₀ + 1) + m) := liftIdxAdd m (.inr (Fin.last k₀))
    let loIdx : tauString.Constants ⊕ Fin ((k₀ + 1) + m) := .inl .min
    have hsub_pat : ∀ c : Fin n, (if c.val =
      0 then [] else altPat (qStar c.val + 2)).Sublist Q := by
      intro c
      split_ifs with hc0
      · exact List.nil_sublist _
      · refine altPat_sublist_of_le ?_
        have hc1 : 1 ≤ c.val := by omega
        have hbd := (min_le_left (qForallStar c.val) (qExistsStar c.val)).trans
          (qStar_le_rOrd_add_one hc1).1
        rw [theorem7_quantifier_rank hc1] at hbd
        have hlogc : Nat.log 2 c.val ≤ Nat.log 2 n := Nat.log_mono_right c.isLt.le
        change qStar c.val ≤ 1 + Nat.log 2 c.val + 1 at hbd
        omega
    have hsub_win : ∀ c : Fin n,
        SpoilerWinsPattern (if c.val = 0 then [] else altPat (qStar c.val + 2))
          (𝒜_p c) (ℬ_p c) := by
      intro c
      split_ifs with hc0
      · refine SpoilerWinsPattern.of_no_matching [] ?_
        rintro _ rfl Z ⟨_, w', bs, j, cs, _, _, hjc, _, _, rfl⟩ hmatch
        have hc0' : c = ⟨0, hn⟩ := Fin.ext hc0
        subst hc0'
        have hL_eq : ((B_str_peb hn w (Fin.snoc gs ⟨0, hn⟩)).addPebbleSeq
            (permPebbles hm_le_n (π_of ⟨0, hn⟩))).eval jIdx =
            ((B_str_peb hn w (Fin.snoc gs ⟨0, hn⟩)).addPebbleSeq
              (permPebbles hm_le_n (π_of ⟨0, hn⟩))).eval loIdx := by
          dsimp only [jIdx, loIdx]
          rw [show (Sum.inl OrdConst.min : tauString.Constants ⊕ Fin ((k₀ + 1) + m)) =
              liftIdxAdd m (Sum.inl OrdConst.min) from rfl,
            eval_B_str_peb_addPebbleSeq_lift, eval_B_str_peb_addPebbleSeq_lift,
            eval_B_str_peb_last, eval_B_str_peb_min]
        have hR_eq := (hmatch.eq_iff jIdx loIdx).1 hL_eq
        have hR_j : ((B_str_peb hn w' (Fin.snoc bs j)).addPebbleSeq cs).eval jIdx = j := by
          dsimp only [jIdx]
          rw [eval_B_str_peb_addPebbleSeq_lift]
          exact eval_B_str_peb_last hn w' bs j
        have hR_0 : ((B_str_peb hn w' (Fin.snoc bs j)).addPebbleSeq cs).eval loIdx = ⟨0, hn⟩ := rfl
        rw [hR_j, hR_0] at hR_eq
        exact hjc hR_eq
      · have hc1 : 1 ≤ c.val := by omega
        have hinst : IsExactIntervalInstance stringLtSymb c.val loIdx jIdx (𝒜_p c) (ℬ_p c) := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · rintro _ rfl; exact isFinOrdBoard_B_str_peb hn w (Fin.snoc gs c)
          · rintro _ ⟨_, w', _, _, _, _, _, _, _, _, rfl⟩
            exact isFinOrdBoard_B_str_peb hn w' _
          · rintro _ rfl
            have hlo : ((B_str_peb hn w (Fin.snoc gs c)).addPebbleSeq
                (permPebbles hm_le_n (π_of c))).eval loIdx = ⟨0, hn⟩ := rfl
            have hj : ((B_str_peb hn w (Fin.snoc gs c)).addPebbleSeq
                (permPebbles hm_le_n (π_of c))).eval jIdx = c := by
              dsimp only [jIdx]
              rw [eval_B_str_peb_addPebbleSeq_lift]
              exact eval_B_str_peb_last hn w gs c
            change @boardPos tauString stringLtSymb
                ((B_str_peb hn w (Fin.snoc gs c)).addPebbleSeq
                  (permPebbles hm_le_n (π_of c))).Carrier
                ((B_str_peb hn w (Fin.snoc gs c)).addPebbleSeq
                  (permPebbles hm_le_n (π_of c))).str _ <
                @boardPos tauString stringLtSymb
                ((B_str_peb hn w (Fin.snoc gs c)).addPebbleSeq
                  (permPebbles hm_le_n (π_of c))).Carrier
                ((B_str_peb hn w (Fin.snoc gs c)).addPebbleSeq
                  (permPebbles hm_le_n (π_of c))).str _ ∧
              @boardPos tauString stringLtSymb
                ((B_str_peb hn w (Fin.snoc gs c)).addPebbleSeq
                  (permPebbles hm_le_n (π_of c))).Carrier
                ((B_str_peb hn w (Fin.snoc gs c)).addPebbleSeq
                  (permPebbles hm_le_n (π_of c))).str _ -
                @boardPos tauString stringLtSymb
                ((B_str_peb hn w (Fin.snoc gs c)).addPebbleSeq
                  (permPebbles hm_le_n (π_of c))).Carrier
                ((B_str_peb hn w (Fin.snoc gs c)).addPebbleSeq
                  (permPebbles hm_le_n (π_of c))).str _ = c.val
            rw [hlo, hj, boardPos_B_str_peb_add hn w _ _ ⟨0, hn⟩,
              boardPos_B_str_peb_add hn w _ _ c]
            exact ⟨hc1, Nat.sub_zero _⟩
          · rintro _ ⟨_, w', bs, j, cs, _, _, hjc, hjpos, _, rfl⟩
            have hlo : ((B_str_peb hn w' (Fin.snoc bs j)).addPebbleSeq cs).eval loIdx =
                ⟨0, hn⟩ := rfl
            have hj : ((B_str_peb hn w' (Fin.snoc bs j)).addPebbleSeq cs).eval jIdx = j := by
              dsimp only [jIdx]
              rw [eval_B_str_peb_addPebbleSeq_lift]
              exact eval_B_str_peb_last hn w' bs j
            change @boardPos tauString stringLtSymb
                ((B_str_peb hn w' (Fin.snoc bs j)).addPebbleSeq cs).Carrier
                ((B_str_peb hn w' (Fin.snoc bs j)).addPebbleSeq cs).str _ <
                @boardPos tauString stringLtSymb
                ((B_str_peb hn w' (Fin.snoc bs j)).addPebbleSeq cs).Carrier
                ((B_str_peb hn w' (Fin.snoc bs j)).addPebbleSeq cs).str _ ∧
              @boardPos tauString stringLtSymb
                ((B_str_peb hn w' (Fin.snoc bs j)).addPebbleSeq cs).Carrier
                ((B_str_peb hn w' (Fin.snoc bs j)).addPebbleSeq cs).str _ -
                @boardPos tauString stringLtSymb
                ((B_str_peb hn w' (Fin.snoc bs j)).addPebbleSeq cs).Carrier
                ((B_str_peb hn w' (Fin.snoc bs j)).addPebbleSeq cs).str _ ≠ c.val
            rw [hlo, hj, boardPos_B_str_peb_add hn w' _ _ ⟨0, hn⟩,
              boardPos_B_str_peb_add hn w' _ _ j]
            have hj1 := hjpos hc1
            exact ⟨hj1, fun heq => hjc (Fin.ext (by omega))⟩
        exact interval_one_vs_all_alt stringLtSymb hc1 hinst
    have hwin_Q : SpoilerWinsPattern Q (⋃ c : Fin n, 𝒜_p c) (⋃ c : Fin n, ℬ_p c) := by
      refine generalized_parallel_play_of_disjoint_classes h𝒜_pw hℬ_pw hsub_pat hsub_win ?_
      rintro c₁ c₂ hne _ rfl Z ⟨_, w', bs, j, cs, _, _, _, _, hperm₂, rfl⟩ hmatch
      exact hne (hπ_inj (isOrderPerm_unique (isOrderPerm_of_match hn hm_le_n (π_of c₁) cs hmatch)
        hperm₂))
    have hwin_seq : SpoilerWinsPattern (List.replicate m .ex ++ Q) 𝒜₁ ℬ₁ :=
      spoilerWinsPattern_ex_seq moveSeq (hdiscard.2 hwin_Q)
    have hpat : oneVsAllPat t N_eps n = .all :: (List.replicate m .ex ++ Q) := by
      simp [oneVsAllPat, not_lt.2 hn_small, m, Q]
    refine ⟨?_, ⟨m, Q, hpat, isAlternatingEndingAll_altPat (by omega), hm_real, ?_⟩, ?_⟩
    · rw [hpat]; exact spoilerWinsPattern_all_cons move1 hwin_seq
    · simp only [Q, altPat_length, C_eps]; omega
    · rw [hpat, List.length_cons, List.length_append, List.length_replicate, altPat_length]
      have hC7 : (7 : ℝ) ≤ (C_eps : ℝ) := by exact_mod_cast le_max_left 7 (2 * N_eps + 3)
      push_cast
      linarith

/-- Reusable permutation-partition parallel-play lemma used in both **Theorem 17** and
**Theorem 18**. -/
private theorem perm_partition_parallel_win {n m₀ t N_eps : ℕ} (hn : 1 ≤ n)
    (𝒜_sets ℬ_sets : Finset (Fin n → Bool)) (hdisj : Disjoint 𝒜_sets ℬ_sets)
    (hm₀ : m₀ ≤ n) (hcard : 𝒜_sets.card ≤ m₀.factorial)
    (hwin_one : ∀ (w : Fin n → Bool) (gs : Fin (0 + m₀) → Fin n)
        (ℬ : Set (PebbledStructure tauString (0 + m₀))),
      (∀ B ∈ ℬ, ∃ w' : Fin n → Bool, w' ≠ w ∧
        ∃ bs : Fin (0 + m₀) → Fin n, B = B_str_peb hn w' bs) →
      SpoilerWinsPattern (oneVsAllPat t N_eps n) {B_str_peb hn w gs} ℬ) :
    SpoilerWinsPattern (List.replicate m₀ .ex ++ oneVsAllPat t N_eps n)
      { A | ∃ w ∈ 𝒜_sets, A = B_str hn w } { B | ∃ w ∈ ℬ_sets, B = B_str hn w } := by
  obtain ⟨f, hf⟩ := perm_partition_strategy 𝒜_sets hcard
  let 𝒜₀ : Set (PebbledStructure tauString 0) := { A | ∃ w ∈ 𝒜_sets, A = B_str hn w }
  let ℬ₀ : Set (PebbledStructure tauString 0) := { B | ∃ w ∈ ℬ_sets, B = B_str hn w }
  classical
  have h𝒜₀_ord : ∀ A ∈ 𝒜₀, IsFinOrdBoard stringLtSymb A.Carrier := by
    rintro _ ⟨w, _, rfl⟩; exact isFinOrdBoard_B_str hn w
  have h𝒜₀_sz : ∀ A ∈ 𝒜₀, boardSize stringLtSymb A.Carrier = n := by
    rintro _ ⟨w, _, rfl⟩; exact boardSize_B_str hn w
  let moveSeq : ∀ A ∈ 𝒜₀, Fin m₀ → A.Carrier := fun A hA j =>
    let p := (f hA.choose j).val
    boardAt stringLtSymb (h𝒜₀_ord A hA) p (by
      have hlt : p < n := (f hA.choose j).isLt.trans_le hm₀
      rw [h𝒜₀_sz A hA]
      exact hlt)
  refine spoilerWinsPattern_ex_seq moveSeq ?_
  let 𝒜₁ : Set (PebbledStructure tauString (0 + m₀)) :=
    { X | ∃ (A : PebbledStructure tauString 0) (hA : A ∈ 𝒜₀), X = A.addPebbleSeq (moveSeq A hA) }
  let ℬ₁ : Set (PebbledStructure tauString (0 + m₀)) := duplicatorSeq m₀ ℬ₀
  have h𝒜₁_iff : ∀ X : PebbledStructure tauString (0 + m₀),
      X ∈ 𝒜₁ ↔ ∃ w ∈ 𝒜_sets,
        X = (B_str_peb hn w Fin.elim0).addPebbleSeq (permPebbles hm₀ (f w)) := by
    have hmove_w : ∀ (w : Fin n → Bool) (hw : w ∈ 𝒜_sets),
        (B_str hn w).addPebbleSeq (moveSeq (B_str hn w) ⟨w, hw, rfl⟩) =
          (B_str_peb hn w Fin.elim0).addPebbleSeq (permPebbles hm₀ (f w)) := by
      intro w hw
      have hch_eq : (⟨w, hw, rfl⟩ : B_str hn w ∈ 𝒜₀).choose = w :=
        (B_str_inj hn (⟨w, hw, rfl⟩ : B_str hn w ∈ 𝒜₀).choose_spec.2).symm
      change (B_str_peb hn w Fin.elim0).addPebbleSeq (moveSeq (B_str hn w) ⟨w, hw, rfl⟩) =
        (B_str_peb hn w Fin.elim0).addPebbleSeq (permPebbles hm₀ (f w))
      congr 1
      funext j
      have hpos_eq : @boardPos tauString stringLtSymb (B_str hn w).Carrier (B_str hn w).str
          (moveSeq (B_str hn w) ⟨w, hw, rfl⟩ j) =
          @boardPos tauString stringLtSymb (B_str hn w).Carrier (B_str hn w).str
            (permPebbles hm₀ (f w) j) := by
        have hpos2 : @boardPos tauString stringLtSymb (B_str hn w).Carrier (B_str hn w).str
            (permPebbles hm₀ (f w) j) = (permPebbles hm₀ (f w) j).val :=
          boardPos_B_str_eq hn w (permPebbles hm₀ (f w) j)
        dsimp only [moveSeq]
        rw [boardPos_boardAt, hpos2]
        simp [hch_eq, permPebbles]
      exact (boardPos_eq_iff stringLtSymb (isFinOrdBoard_B_str hn w) _ _).1 hpos_eq
    intro X
    constructor
    · rintro ⟨A, hA, rfl⟩
      obtain ⟨w, hw, hAeq⟩ := hA
      subst hAeq
      exact ⟨w, hw, hmove_w w hw⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨B_str hn w, ⟨w, hw, rfl⟩, (hmove_w w hw).symm⟩
  let 𝒜_p : 𝒜_sets → Set (PebbledStructure tauString (0 + m₀)) := fun w =>
    { (B_str_peb hn w.1 Fin.elim0).addPebbleSeq (permPebbles hm₀ (f w.1)) }
  let ℬ_p : 𝒜_sets → Set (PebbledStructure tauString (0 + m₀)) := fun w =>
    { Y | Y ∈ ℬ₁ ∧ ∃ w' ∈ ℬ_sets, ∃ cs : Fin m₀ → Fin n,
      IsOrderPerm cs (f w.1) ∧ Y = (B_str_peb hn w' Fin.elim0).addPebbleSeq cs }
  have h𝒜_eq : 𝒜₁ = ⋃ w : 𝒜_sets, 𝒜_p w := by
    ext X
    simp only [h𝒜₁_iff, Set.mem_iUnion, Subtype.exists, 𝒜_p, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
  have hℬ_sub : (⋃ w : 𝒜_sets, ℬ_p w) ⊆ ℬ₁ := fun _ hY => (Set.mem_iUnion.1 hY).choose_spec.1
  have hdiscard : SpoilerWinsPattern (oneVsAllPat t N_eps n) 𝒜₁ ℬ₁ ↔
      SpoilerWinsPattern (oneVsAllPat t N_eps n) (⋃ w : 𝒜_sets, 𝒜_p w)
        (⋃ w : 𝒜_sets, ℬ_p w) := by
    rw [h𝒜_eq]
    refine observation2_discard_right hℬ_sub ?_
    rintro X hX Y ⟨hY₁, hnot⟩ hmatch
    obtain ⟨w, hw, rfl⟩ := by
      simpa only [Set.mem_iUnion, Subtype.exists, 𝒜_p, Set.mem_singleton_iff] using hX
    obtain ⟨B, ⟨w', hw', rfl⟩, cs, rfl⟩ := mem_duplicatorSeq_iff.1 hY₁
    have hperm : IsOrderPerm cs (f w) := isOrderPerm_of_match hn hm₀ (f w) cs hmatch
    exact hnot (Set.mem_iUnion.2 ⟨⟨w, hw⟩, hY₁, w', hw', cs, hperm, rfl⟩)
  rw [hdiscard]
  have h𝒜_pw : Pairwise (fun w₁ w₂ : 𝒜_sets => Disjoint (𝒜_p w₁) (𝒜_p w₂)) := by
    intro w₁ w₂ hne
    rw [Set.disjoint_left]
    rintro _ rfl heq
    obtain ⟨hw, _, _⟩ := B_str_peb_addPebbleSeq_inj hn (Set.mem_singleton_iff.1 heq)
    exact hne (Subtype.ext hw)
  have hℬ_pw : Pairwise (fun w₁ w₂ : 𝒜_sets => Disjoint (ℬ_p w₁) (ℬ_p w₂)) := by
    intro w₁ w₂ hne
    rw [Set.disjoint_left]
    rintro Y ⟨_, w₁', hw₁', cs₁, hperm₁, rfl⟩ ⟨_, w₂', hw₂', cs₂, hperm₂, heq⟩
    obtain ⟨_, _, rfl⟩ := B_str_peb_addPebbleSeq_inj hn heq
    have hfeq := isOrderPerm_unique hperm₁ hperm₂
    exact hne (Subtype.ext (by_contra fun hwne => hf w₁.1 w₁.2 w₂.1 w₂.2 hwne hfeq))
  have hwin_sub : ∀ w : 𝒜_sets,
      SpoilerWinsPattern (oneVsAllPat t N_eps n) (𝒜_p w) (ℬ_p w) := by
    intro w
    refine hwin_one w.1 (appendPebbles Fin.elim0 (permPebbles hm₀ (f w.1))) (ℬ_p w) ?_
    rintro _ ⟨_, w', hw', cs, _, rfl⟩
    refine ⟨w', ?_, appendPebbles Fin.elim0 cs, rfl⟩
    intro heq; subst heq
    exact Finset.disjoint_left.1 hdisj w.2 hw'
  refine generalized_parallel_play_of_disjoint_classes h𝒜_pw hℬ_pw
    (P_i := fun _ => oneVsAllPat t N_eps n) (fun _ => List.Sublist.refl _) hwin_sub ?_
  rintro w₁ w₂ hne _ rfl Y ⟨_, w', _, cs, hperm₂, rfl⟩ hmatch
  have hfeq := isOrderPerm_unique (isOrderPerm_of_match hn hm₀ (f w₁.1) cs hmatch) hperm₂
  exact hne (Subtype.ext (by_contra fun hwne => hf w₁.1 w₁.2 w₂.1 w₂.2 hwne hfeq))

/-- **Theorem 16 (One vs. All)** (`paper.md:311`): For every `ε > 0`, there is a constant `C`
(depending only on `ε`) such that for all `n ≥ 1` and every `n`-bit string `w`, `{B_str hn w}`
is separated from `OtherStrings hn w` by a prenex sentence starting with `∀`, followed by `m ≤
ε log₂ n + 1` existential quantifiers, and ending with an alternating prefix of length
`≤ log₂ n + C`, with total quantifier number `≤ (1 + ε) log₂ n + C`. -/
theorem theorem16_one_vs_all {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool),
      ∃ (φ : tauString.Sentence) (m : ℕ) (Q : List Quantifier),
        HasPrefix (.all :: (List.replicate m .ex ++ Q)) φ ∧
        IsAlternatingEndingAll Q ∧
        (m : ℝ) ≤ ε * Real.logb 2 n + 1 ∧
        Q.length ≤ Nat.log 2 n + C ∧
        (quantifierNumber φ : ℝ) ≤ (1 + ε) * Real.logb 2 n + C ∧
        Separates φ {B_str hn w} (OtherStrings hn w) := by
  obtain ⟨t, N_eps, C_eps, _, hwin⟩ := pebbled_one_vs_all_win hε
  refine ⟨C_eps, fun {n} hn w => ?_⟩
  have hℬ : ∀ B ∈ OtherStrings hn w, ∃ w' : Fin n → Bool, w' ≠ w ∧
      ∃ bs : Fin 0 → Fin n, B = B_str_peb hn w' bs := by
    intro B hB
    obtain ⟨w', hne, rfl⟩ := (mem_OtherStrings hn w).1 hB
    exact ⟨w', hne, Fin.elim0, rfl⟩
  obtain ⟨hw, ⟨m, Q, hpat, halt, hm_bd, hQ_bd⟩, htot_bd⟩ :=
    hwin hn w Fin.elim0 (OtherStrings hn w) hℬ
  have hw0 : SpoilerWinsPattern (oneVsAllPat t N_eps n) {B_str hn w} (OtherStrings hn w) := hw
  rw [hpat] at hw0
  obtain ⟨φ, hpref, hsep⟩ := (lemma4_pattern_iff_prefix hasNoPositiveArityFunctions_tauString).1 hw0
  refine ⟨φ, m, Q, hpref, halt, hm_bd, hQ_bd, ?_, hsep⟩
  rw [hpref.quantifierNumber, ← hpat]
  exact htot_bd

/-- **Theorem 17 (Polynomially Many vs. All)** (`paper.md:329`): If `f : ℕ → ℕ` satisfies
`lim_{n → ∞} f n = ∞` and `f n = O(n ^ k)`, then for every `ε > 0` there is a constant `C`
(depending only on `f, k, ε`) such that for every `n ≥ 1` and every `𝒜_sets : Finset (Fin n → Bool)`
of size `≤ f n`, `{B_str hn w | w ∈ 𝒜_sets}` is separated from `{B_str hn w | w ∉ 𝒜_sets}` by a
sentence with at most `(1 + ε) log₂ n + C` quantifiers. -/
theorem theorem17_poly_vs_all (f : ℕ → ℕ)
    (hf_inf : ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M ≤ f n)
    {k : ℕ} (hf_poly : ∃ C_p N_p : ℕ, ∀ n ≥ N_p, f n ≤ C_p * n ^ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ {n : ℕ} (hn : 1 ≤ n) (𝒜_sets : Finset (Fin n → Bool)),
      𝒜_sets.card ≤ f n →
      ∃ φ : tauString.Sentence,
        (quantifierNumber φ : ℝ) ≤ (1 + ε) * Real.logb 2 n + C ∧
        Separates φ { A | ∃ w ∈ 𝒜_sets, A = B_str hn w }
          { B | ∃ w ∉ 𝒜_sets, B = B_str hn w } := by
  obtain ⟨C_p, N_p, hpoly⟩ := hf_poly
  let d : ℕ := max 1 k + 1
  let t : ℕ := max 4 (Nat.ceil ((2 : ℝ) ^ (2 * (d : ℝ) / ε)))
  have ht2 : 2 ≤ t := by omega
  obtain ⟨N_fact, hfact_f⟩ := lemma15_clog_factorial f hf_inf ht2
  obtain ⟨N_pow, hpow2⟩ := exists_pow_le_two_pow d
  obtain ⟨t₁, N₁, C₁, _, hwin₁⟩ := pebbled_one_vs_all_win (ε := ε / 2) (by linarith)
  let N_big : ℕ := max (max N_p (max C_p 2)) (max N_fact N_pow)
  let C_total : ℕ := max (C₁ + 1) N_big
  refine ⟨C_total, fun {n} hn 𝒜_sets hcard => ?_⟩
  have hlog_nonneg : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  by_cases hn_small : n < N_big
  · have hsmall : SpoilerWinsPattern (List.replicate n .ex)
        { A | ∃ w ∈ 𝒜_sets, A = B_str hn w }
        { B | ∃ w ∉ 𝒜_sets, B = B_str hn w } := by
      refine small_n_sep_arbitrary hn _ _ ?_ ?_
      · rintro _ ⟨w, _, rfl⟩
        exact ⟨w, Fin.elim0, rfl⟩
      · rintro _ ⟨w', hw', rfl⟩
        refine ⟨w', Fin.elim0, rfl, ?_⟩
        rintro _ ⟨w, hw, rfl⟩ _ _ heq
        obtain ⟨rfl, _⟩ := B_str_peb_inj hn heq
        intro hweq; subst hweq; exact hw' hw
    obtain ⟨φ, hpref, hsep⟩ :=
      (lemma4_pattern_iff_prefix hasNoPositiveArityFunctions_tauString).1 hsmall
    refine ⟨φ, ?_, hsep⟩
    rw [hpref.quantifierNumber, List.length_replicate]
    have hn_le : (n : ℝ) ≤ (C_total : ℝ) := by exact_mod_cast hn_small.le.trans (le_max_right _ _)
    have hlog_prod : 0 ≤ (1 + ε) * Real.logb 2 n := mul_nonneg (by linarith) hlog_nonneg
    linarith
  · push Not at hn_small
    let m₀ : ℕ := Nat.clog t (f n)
    have hn_Np : N_p ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_small
    have hn_Cp : C_p ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hn_small
    have hn_fact : N_fact ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_small
    have hn_pow : N_pow ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_small
    have hfn_poly : f n ≤ n ^ d := by
      have h1 := hpoly n hn_Np
      have h2 : C_p * n ^ k ≤ n * n ^ max 1 k :=
        Nat.mul_le_mul hn_Cp (Nat.pow_le_pow_right hn (le_max_right 1 k))
      simpa [d, pow_succ'] using h1.trans h2
    have hfn_2pow : f n ≤ 2 ^ n := hfn_poly.trans (hpow2 n hn_pow)
    have hm₀_le_n : m₀ ≤ n := Nat.clog_le_of_le_pow (hfn_2pow.trans (Nat.pow_le_pow_left ht2 n))
    have hm₀_fact : f n ≤ m₀.factorial := hfact_f n hn_fact
    have hcard_fact : 𝒜_sets.card ≤ m₀.factorial := hcard.trans hm₀_fact
    have hdisj : Disjoint 𝒜_sets (Finset.univ \ 𝒜_sets) := disjoint_sdiff_self_right
    have hB_eq : { B | ∃ w ∈ Finset.univ \ 𝒜_sets, B = B_str hn w } =
        { B | ∃ w ∉ 𝒜_sets, B = B_str hn w } := by
      ext B; simp
    have hwin_pat : SpoilerWinsPattern (List.replicate m₀ .ex ++ oneVsAllPat t₁ N₁ n)
        { A | ∃ w ∈ 𝒜_sets, A = B_str hn w } { B | ∃ w ∉ 𝒜_sets, B = B_str hn w } := by
      rw [← hB_eq]
      exact perm_partition_parallel_win hn 𝒜_sets (Finset.univ \ 𝒜_sets) hdisj hm₀_le_n hcard_fact
        (fun w gs ℬ hℬ => (hwin₁ hn w gs ℬ hℬ).1)
    obtain ⟨φ, hpref, hsep⟩ :=
      (lemma4_pattern_iff_prefix hasNoPositiveArityFunctions_tauString).1 hwin_pat
    have ⟨_, _, htot_one⟩ := hwin₁ hn (k₀ := 0) (fun _ => true) Fin.elim0 ∅ (fun _ h => h.elim)
    have hm₀_real : (m₀ : ℝ) ≤ (ε / 2) * Real.logb 2 n + 1 := by
      by_cases hm₀_0 : m₀ = 0
      · simp only [hm₀_0, Nat.cast_zero]
        have : 0 ≤ (ε / 2) * Real.logb 2 n := mul_nonneg (by linarith) hlog_nonneg
        linarith
      · have hm₀_pos : 1 ≤ m₀ := Nat.pos_of_ne_zero hm₀_0
        have hpow_lt : t ^ (m₀ - 1) < f n := by
          by_contra hle
          have hclog : Nat.clog t (f n) ≤ m₀ - 1 := Nat.clog_le_of_le_pow (Nat.not_lt.1 hle)
          change m₀ ≤ m₀ - 1 at hclog
          omega
        have hpow_lt_nd : ((t : ℝ) ^ (m₀ - 1)) < ((n ^ d : ℕ) : ℝ) := by
          exact_mod_cast hpow_lt.trans_le hfn_poly
        have hlog_lt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
          (by positivity : (0 : ℝ) < (t : ℝ) ^ (m₀ - 1)) hpow_lt_nd
        rw [Real.logb_pow, Nat.cast_pow, Real.logb_pow] at hlog_lt
        have ht_ge : (2 : ℝ) ^ (2 * (d : ℝ) / ε) ≤ (t : ℝ) := by
          have h1 := Nat.le_ceil ((2 : ℝ) ^ (2 * (d : ℝ) / ε))
          have h2 : (Nat.ceil ((2 : ℝ) ^ (2 * (d : ℝ) / ε)) : ℝ) ≤ (t : ℝ) := by
            dsimp [t]; exact_mod_cast le_max_right 4 (Nat.ceil ((2 : ℝ) ^ (2 * (d : ℝ) / ε)))
          exact h1.trans h2
        have hlog_t : 2 * (d : ℝ) / ε ≤ Real.logb 2 (t : ℝ) := by
          have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) ht_ge
          rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
        have hm1_mul : ((m₀ - 1 : ℕ) : ℝ) * (2 * (d : ℝ) / ε) ≤
            ((m₀ - 1 : ℕ) : ℝ) * Real.logb 2 (t : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_t (Nat.cast_nonneg _)
        have hm1_lt : ((m₀ - 1 : ℕ) : ℝ) * (2 * (d : ℝ) / ε) < (d : ℝ) * Real.logb 2 n :=
          hm1_mul.trans_lt hlog_lt
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast show 0 < d by dsimp [d]; omega
        have hm1_cast : ((m₀ - 1 : ℕ) : ℝ) = (m₀ : ℝ) - 1 := by
          rw [Nat.cast_sub hm₀_pos, Nat.cast_one]
        rw [hm1_cast] at hm1_lt
        have hε_ne : ε ≠ 0 := hε.ne'
        have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
        have hmul := mul_lt_mul_of_pos_left hm1_lt (by positivity : 0 < ε / (2 * (d : ℝ)))
        field_simp [hε_ne, hd_ne] at hmul ⊢
        linarith
    refine ⟨φ, ?_, hsep⟩
    rw [hpref.quantifierNumber, List.length_append, List.length_replicate, Nat.cast_add]
    have hC1_le : ((C₁ + 1 : ℕ) : ℝ) ≤ (C_total : ℝ) := by exact_mod_cast le_max_left _ _
    push_cast at hC1_le
    linarith

/-! ### Theorem 18 (Arbitrary vs. Arbitrary - Upper Bound) -/

/-- **Theorem 18 (Arbitrary vs. Arbitrary - Upper Bound)** (`paper.md:344`): For every `ε > 0`,
there is a constant `C` (depending only on `ε`) such that for all `n ≥ 1` and all disjoint subsets
`𝒜_sets, ℬ_sets ⊆ Fin n → Bool`, `{B_str hn w | w ∈ 𝒜_sets}` and `{B_str hn w | w ∈ ℬ_sets}`
are separable by a sentence with at most `(1 + ε) * n / log₂ n + C` quantifiers. -/
theorem theorem18_arbitrary_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ {n : ℕ} (hn : 1 ≤ n) (𝒜_sets ℬ_sets : Finset (Fin n → Bool)),
      Disjoint 𝒜_sets ℬ_sets →
      ∃ φ : tauString.Sentence,
        (quantifierNumber φ : ℝ) ≤ (1 + ε) * (n : ℝ) / Real.logb 2 n + C ∧
        Separates φ { A | ∃ w ∈ 𝒜_sets, A = B_str hn w }
          { B | ∃ w ∈ ℬ_sets, B = B_str hn w } := by
  let ε' : ℝ := min ε 1
  have hε' : 0 < ε' := lt_min hε one_pos
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_1 : ε' ≤ 1 := min_le_right _ _
  let L : ℕ := max 8 (Nat.ceil (8 / ε'))
  have hL8 : 8 ≤ L := le_max_left _ _
  obtain ⟨Q₀, hQ₀⟩ := exists_pow_le_two_pow 4
  obtain ⟨U_tail, hU_tail⟩ := exists_pow_le_two_pow 3
  obtain ⟨t₁, N₁, C₁, _, hwin₁⟩ := pebbled_one_vs_all_win (ε := 1) one_pos
  let q_min : ℕ := max Q₀ (max (4 * L) 6)
  let N_tail : ℕ := max (max (2 ^ (L * q_min)) (2 ^ U_tail)) (max (2 ^ (Nat.ceil (8 / ε')))
    (max (2 ^ (C₁ + 8)) (2 ^ (Nat.ceil (32 / ε')))))
  let C_total : ℕ := N_tail + 1
  refine ⟨C_total, fun {n} hn 𝒜_sets ℬ_sets hdisj => ?_⟩
  by_cases hA_emp : 𝒜_sets = ∅
  · refine ⟨⊥, ?_, fun _ hA => ?_, fun _ _ => by simp⟩
    · simp only [quantifierNumber_bot, Nat.cast_zero]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hlog0 : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
      positivity
    · rcases hA with ⟨w, hw, _⟩; simp [hA_emp] at hw
  by_cases hB_emp : ℬ_sets = ∅
  · refine ⟨⊤, ?_, fun _ _ => by simp, fun _ hB => ?_⟩
    · simp only [quantifierNumber_top, Nat.cast_zero]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hlog0 : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
      positivity
    · rcases hB with ⟨w, hw, _⟩; simp [hB_emp] at hw
  by_cases hn_small : n < N_tail
  · have hsmall : SpoilerWinsPattern (List.replicate n .ex)
        { A | ∃ w ∈ 𝒜_sets, A = B_str hn w }
        { B | ∃ w ∈ ℬ_sets, B = B_str hn w } := by
      refine small_n_sep_arbitrary hn _ _ ?_ ?_
      · rintro _ ⟨w, _, rfl⟩
        exact ⟨w, Fin.elim0, rfl⟩
      · rintro _ ⟨w', hw', rfl⟩
        refine ⟨w', Fin.elim0, rfl, ?_⟩
        rintro _ ⟨w, hw, rfl⟩ _ _ heq
        obtain ⟨rfl, _⟩ := B_str_peb_inj hn heq
        exact fun hweq => Finset.disjoint_left.1 hdisj (hweq ▸ hw) hw'
    obtain ⟨φ, hpref, hsep⟩ :=
      (lemma4_pattern_iff_prefix hasNoPositiveArityFunctions_tauString).1 hsmall
    refine ⟨φ, ?_, hsep⟩
    rw [hpref.quantifierNumber, List.length_replicate]
    have hn_le : (n : ℝ) ≤ (C_total : ℝ) := by exact_mod_cast hn_small.le.trans (Nat.le_succ _)
    have hlog0 : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
    have hq_nonneg : 0 ≤ (1 + ε) * (n : ℝ) / Real.logb 2 n := by positivity
    linarith
  · push Not at hn_small
    let u : ℕ := Nat.log 2 n
    have hn_pos : 0 < n := by omega
    have hu_ge_Lq : L * q_min ≤ u :=
      (Nat.le_log_iff_pow_le (by norm_num) hn_pos.ne').2
        (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_small)
    have hu_ge_Utail : U_tail ≤ u :=
      (Nat.le_log_iff_pow_le (by norm_num) hn_pos.ne').2
        (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_small)
    have hu_ge_eps : Nat.ceil (8 / ε') ≤ u :=
      (Nat.le_log_iff_pow_le (by norm_num) hn_pos.ne').2
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn_small))
    have hu_ge_C1 : C₁ + 8 ≤ u :=
      (Nat.le_log_iff_pow_le (by norm_num) hn_pos.ne').2
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) hn_small)))
    have hu_ge_32 : Nat.ceil (32 / ε') ≤ u :=
      (Nat.le_log_iff_pow_le (by norm_num) hn_pos.ne').2
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) hn_small)))
    let q : ℕ := u / L
    have hq_ge_qmin : q_min ≤ q := (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
    have hq_ge_Q0 : Q₀ ≤ q := le_trans (le_max_left _ _) hq_ge_qmin
    have hq_ge_4L : 4 * L ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hq_ge_qmin
    have hq_ge_6 : 6 ≤ q := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hq_ge_qmin
    have hu_pos : 1 ≤ u := by
      have : 1 ≤ L * q_min := Nat.mul_pos (by omega) (by dsimp [q_min]; omega)
      omega
    have hLq_le_u : L * q ≤ u := Nat.mul_div_le u L
    have hu_lt_Lq1 : u < L * (q + 1) := by
      simpa [q, mul_comm L] using Nat.lt_mul_div_succ u (by omega : 0 < L)
    have hL2u_le_2q : L ^ 2 * u ≤ 2 ^ q := by
      have hq4 : q ^ 4 ≤ 2 ^ q := hQ₀ q hq_ge_Q0
      have h1 : L ^ 2 * u < L ^ 3 * (q + 1) := by
        calc
          L ^ 2 * u < L ^ 2 * (L * (q + 1)) := Nat.mul_lt_mul_of_pos_left hu_lt_Lq1 (by positivity)
          _ = L ^ 3 * (q + 1) := by ring
      have h2 : L ^ 3 * (q + 1) ≤ L ^ 3 * (2 * q) :=
        Nat.mul_le_mul_left _ (by omega)
      have h3 : L ^ 3 * (2 * q) ≤ (4 * L) ^ 3 * q := by
        have hcoef : 2 * L ^ 3 ≤ (4 * L) ^ 3 := by nlinarith
        nlinarith
      have h4 : (4 * L) ^ 3 * q ≤ q ^ 3 * q :=
        Nat.mul_le_mul_right q (Nat.pow_le_pow_left hq_ge_4L 3)
      have h5 : q ^ 3 * q = q ^ 4 := by ring
      omega
    let m₀ : ℕ := (L + 3) * n / (L * u) + 1
    have hm₀_le_n : m₀ ≤ n := by
      have hLu_pos : 0 < L * u := Nat.mul_pos (by omega) hu_pos
      have h4L_le_u : 4 * L ≤ u :=
        (Nat.le_mul_of_pos_left (4 * L) (by omega : 0 < L)).trans
          ((Nat.mul_le_mul_left L hq_ge_4L).trans hLq_le_u)
      have hdiv_lt : (L + 3) * n / (L * u) < n := by
        rw [Nat.div_lt_iff_lt_mul hLu_pos, mul_comm n (L * u)]
        have hLt : L + 3 < L * u := by
          have h1 : L + 3 < 4 * L := by omega
          have h2 : u ≤ L * u := Nat.le_mul_of_pos_left u (by omega : 0 < L)
          exact lt_of_lt_of_le (lt_of_lt_of_le h1 h4L_le_u) h2
        exact Nat.mul_lt_mul_of_pos_right hLt hn_pos
      omega
    let p : ℕ := m₀ / L
    have hp_le_m₀ : p ≤ m₀ := Nat.div_le_self m₀ L
    have h2u_le_n : 2 ^ u ≤ n := Nat.pow_log_le_self 2 (by omega)
    have h2n_le_fact : 2 ^ n ≤ m₀.factorial := by
      have h2uq_le_p : 2 ^ (u - q) ≤ p := by
        have hLu_pos : 0 < L * u := Nat.mul_pos (by omega) hu_pos
        have hmul : (L * 2 ^ (u - q)) * (L * u) ≤ (L + 3) * n := by
          have h1 : (L * 2 ^ (u - q)) * (L * u) = (L ^ 2 * u) * 2 ^ (u - q) := by ring
          have h2 : (L ^ 2 * u) * 2 ^ (u - q) ≤ 2 ^ q * 2 ^ (u - q) :=
            Nat.mul_le_mul_right _ hL2u_le_2q
          have h3 : 2 ^ q * 2 ^ (u - q) = 2 ^ u := by
            rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self u L)]
          have h4 : n ≤ (L + 3) * n := Nat.le_mul_of_pos_left n (by omega)
          exact (h1.trans_le (h2.trans_eq h3)).trans (h2u_le_n.trans h4)
        have hdiv1 : L * 2 ^ (u - q) ≤ (L + 3) * n / (L * u) :=
          (Nat.le_div_iff_mul_le hLu_pos).2 hmul
        have hdiv2 : L * 2 ^ (u - q) ≤ m₀ := hdiv1.trans (Nat.le_succ _)
        exact (Nat.le_div_iff_mul_le (by omega : 0 < L)).2 (by rw [mul_comm]; exact hdiv2)
      have hexp_le : n ≤ (u - q) * (m₀ - p) := by
        have hL_mp : (L - 1) * m₀ ≤ L * (m₀ - p) :=
          nat_pred_mul_le L m₀ p (by omega) (Nat.mul_div_le m₀ L) hp_le_m₀
        have hL_uq : (L - 1) * u ≤ L * (u - q) :=
          nat_pred_mul_le L u q (by omega) hLq_le_u (Nat.div_le_self u L)
        have hLum : (L + 3) * n < L * u * m₀ := by
          have hLu_pos : 0 < L * u := Nat.mul_pos (by omega) hu_pos
          have := Nat.lt_mul_div_succ ((L + 3) * n) hLu_pos
          simpa [m₀, mul_comm (L * u)] using this
        have hL3 : L ^ 3 * n ≤ L ^ 3 * ((u - q) * (m₀ - p)) := by
          have hcoef : L ^ 3 ≤ (L - 1) ^ 2 * (L + 3) := nat_L3_le L hL8
          calc
            L ^ 3 * n ≤ (L - 1) ^ 2 * (L + 3) * n := Nat.mul_le_mul_right n hcoef
            _ = (L - 1) ^ 2 * ((L + 3) * n) := by ring
            _ ≤ (L - 1) ^ 2 * (L * u * m₀) := Nat.mul_le_mul_left _ hLum.le
            _ = L * ((L - 1) * u) * ((L - 1) * m₀) := by ring
            _ ≤ L * (L * (u - q)) * (L * (m₀ - p)) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left L hL_uq) hL_mp
            _ = L ^ 3 * ((u - q) * (m₀ - p)) := by ring
        exact Nat.le_of_mul_le_mul_left hL3 (by positivity)
      calc
        2 ^ n ≤ 2 ^ ((u - q) * (m₀ - p)) := Nat.pow_le_pow_right (by norm_num) hexp_le
        _ = (2 ^ (u - q)) ^ (m₀ - p) := pow_mul 2 (u - q) (m₀ - p)
        _ ≤ p ^ (m₀ - p) := Nat.pow_le_pow_left h2uq_le_p (m₀ - p)
        _ ≤ p.factorial * p ^ (m₀ - p) := Nat.le_mul_of_pos_left _ (Nat.factorial_pos p)
        _ ≤ (p + (m₀ - p)).factorial := fact_mul_pow_le_fact_add p (m₀ - p)
        _ = m₀.factorial := by rw [Nat.add_sub_of_le hp_le_m₀]
    have hcard_fact : 𝒜_sets.card ≤ m₀.factorial := by
      calc
        𝒜_sets.card ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ 𝒜_sets
        _ = 2 ^ n := by simp
        _ ≤ m₀.factorial := h2n_le_fact
    have hwin_pat : SpoilerWinsPattern (List.replicate m₀ .ex ++ oneVsAllPat t₁ N₁ n)
        { A | ∃ w ∈ 𝒜_sets, A = B_str hn w } { B | ∃ w ∈ ℬ_sets, B = B_str hn w } :=
      perm_partition_parallel_win hn 𝒜_sets ℬ_sets hdisj hm₀_le_n hcard_fact
        (fun w gs ℬ hℬ => (hwin₁ hn w gs ℬ hℬ).1)
    obtain ⟨φ, hpref, hsep⟩ :=
      (lemma4_pattern_iff_prefix hasNoPositiveArityFunctions_tauString).1 hwin_pat
    refine ⟨φ, ?_, hsep⟩
    rw [hpref.quantifierNumber, List.length_append, List.length_replicate, Nat.cast_add]
    have ⟨_, _, htot_one⟩ := hwin₁ hn (k₀ := 0) (fun _ => true) Fin.elim0 ∅ (fun _ h => h.elim)
    have hlog_pos : 0 < Real.logb 2 n := by
      have hn2 : 2 ≤ n := le_trans (by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hu_pos
        simpa using this) h2u_le_n
      exact Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
    have hlog_ub : Real.logb 2 n < (u : ℝ) + 1 := real_logb_lt_nat_log_add_one hn
    have hu_rpos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_pos
    have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hm₀_main : ((m₀ - 1 : ℕ) : ℝ) ≤
        ((L : ℝ) + 3) / (L : ℝ) * ((n : ℝ) / (u : ℝ)) := by
      have hdiv_real : (((L + 3) * n / (L * u) : ℕ) : ℝ) ≤
          ((L + 3 : ℕ) : ℝ) * (n : ℝ) / ((L : ℝ) * (u : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self ((L + 3) * n) (L * u)
      have hm1_eq : ((m₀ - 1 : ℕ) : ℝ) = (((L + 3) * n / (L * u) : ℕ) : ℝ) := rfl
      rw [hm1_eq]
      refine hdiv_real.trans_eq ?_
      push_cast
      ring
    have hinv_u : 1 / (u : ℝ) ≤ (1 + ε' / 8) / Real.logb 2 n := by
      have h8u : 8 / ε' ≤ (u : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hu_ge_eps)
      have h1u : 1 / (u : ℝ) ≤ ε' / 8 := by
        rw [div_le_iff₀ hu_rpos]
        have := mul_le_mul_of_nonneg_left h8u hε'.le
        rw [mul_div_cancel₀ _ hε'.ne'] at this
        linarith
      have hu1_le : (u : ℝ) + 1 ≤ (u : ℝ) * (1 + ε' / 8) := by
        nlinarith [mul_le_mul_of_nonneg_left h1u hu_rpos.le,
          show (1 / (u : ℝ)) * (u : ℝ) = 1 by field_simp]
      rw [div_le_div_iff₀ hu_rpos hlog_pos]
      simpa [mul_comm] using hlog_ub.le.trans hu1_le
    have hcoef_L : ((L : ℝ) + 3) / (L : ℝ) ≤ 1 + 3 * ε' / 8 := by
      have h8L : 8 / ε' ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 8 _)
      have h1L : 1 / (L : ℝ) ≤ ε' / 8 := by
        rw [div_le_iff₀ hL_rpos]
        have := mul_le_mul_of_nonneg_left h8L hε'.le
        rw [mul_div_cancel₀ _ hε'.ne'] at this
        linarith
      rw [add_div, div_self hL_rpos.ne', show (3 : ℝ) / (L : ℝ) = 3 * (1 / (L : ℝ)) by ring]
      linarith [mul_le_mul_of_nonneg_left h1L (by norm_num : (0 : ℝ) ≤ 3)]
    have hprod_coef : ((L : ℝ) + 3) / (L : ℝ) * (1 + ε' / 8) ≤ 1 + 5 * ε' / 8 := by
      have hmul := mul_le_mul hcoef_L (le_refl (1 + ε' / 8)) (by positivity) (by positivity)
      nlinarith [hε'_1, hε'.le]
    have hm₀_bound : ((m₀ - 1 : ℕ) : ℝ) ≤ (1 + 5 * ε' / 8) * (n : ℝ) / Real.logb 2 n := by
      have hnu : (n : ℝ) / (u : ℝ) ≤ (1 + ε' / 8) * (n : ℝ) / Real.logb 2 n := by
        have := mul_le_mul_of_nonneg_left hinv_u (Nat.cast_nonneg n)
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
      calc
        ((m₀ - 1 : ℕ) : ℝ) ≤ ((L : ℝ) + 3) / (L : ℝ) * ((n : ℝ) / (u : ℝ)) := hm₀_main
        _ ≤ ((L : ℝ) + 3) / (L : ℝ) * ((1 + ε' / 8) * (n : ℝ) / Real.logb 2 n) :=
          mul_le_mul_of_nonneg_left hnu (by positivity)
        _ = (((L : ℝ) + 3) / (L : ℝ) * (1 + ε' / 8)) * (n : ℝ) / Real.logb 2 n := by ring
        _ ≤ (1 + 5 * ε' / 8) * (n : ℝ) / Real.logb 2 n := by
          refine div_le_div_of_nonneg_right ?_ hlog_pos.le
          exact mul_le_mul_of_nonneg_right hprod_coef (Nat.cast_nonneg n)
    have htail_bound : ((oneVsAllPat t₁ N₁ n).length : ℝ) + 1 ≤
        (ε' / 4) * (n : ℝ) / Real.logb 2 n := by
      have hu3 : u ^ 3 ≤ 2 ^ u := hU_tail u hu_ge_Utail
      have hu3_real : ((u : ℝ) ^ 3) ≤ (n : ℝ) := by exact_mod_cast hu3.trans h2u_le_n
      have h32u : 32 / ε' ≤ (u : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hu_ge_32)
      have h8u2 : 8 * (u : ℝ) ^ 2 ≤ (ε' / 4) * (n : ℝ) := by
        have h32' : 32 ≤ ε' * (u : ℝ) := by
          rw [mul_comm]; exact (div_le_iff₀ hε').1 h32u
        nlinarith [sq_nonneg (u : ℝ), hu3_real]
      have hC1_le_u : ((C₁ : ℝ) + 8) ≤ (u : ℝ) := by exact_mod_cast hu_ge_C1
      have hleft_le : ((oneVsAllPat t₁ N₁ n).length : ℝ) + 1 ≤ 4 * (u : ℝ) := by
        have htot_one' : ((oneVsAllPat t₁ N₁ n).length : ℝ) ≤ (1 + 1) * Real.logb 2 n + C₁ :=
          htot_one
        linarith
      have hright_le : Real.logb 2 n ≤ 2 * (u : ℝ) := by linarith
      have hprod_le : (((oneVsAllPat t₁ N₁ n).length : ℝ) + 1) * Real.logb 2 n ≤
          8 * (u : ℝ) ^ 2 := by
        nlinarith [mul_le_mul hleft_le hright_le hlog_pos.le (by positivity)]
      rw [le_div_iff₀ hlog_pos]
      exact hprod_le.trans h8u2
    have hm₀_cast : (m₀ : ℝ) = ((m₀ - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (Nat.le_add_left 1 _ : 1 ≤ m₀), Nat.cast_one]
      ring
    have hC0 : (0 : ℝ) ≤ (C_total : ℝ) := Nat.cast_nonneg _
    have htot_eps : (1 + ε') * (n : ℝ) / Real.logb 2 n ≤ (1 + ε) * (n : ℝ) / Real.logb 2 n := by
      refine div_le_div_of_nonneg_right ?_ hlog_pos.le
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
    calc
      (m₀ : ℝ) + ((oneVsAllPat t₁ N₁ n).length : ℝ)
          = ((m₀ - 1 : ℕ) : ℝ) + (((oneVsAllPat t₁ N₁ n).length : ℝ) + 1) := by
            rw [hm₀_cast]; ring
      _ ≤ (1 + 5 * ε' / 8) * (n : ℝ) / Real.logb 2 n + (ε' / 4) * (n : ℝ) / Real.logb 2 n :=
            add_le_add hm₀_bound htail_bound
      _ ≤ (1 + ε') * (n : ℝ) / Real.logb 2 n := by
            have hsum_eq : (1 + 5 * ε' / 8) * (n : ℝ) / Real.logb 2 n +
                (ε' / 4) * (n : ℝ) / Real.logb 2 n + (ε' / 8) * (n : ℝ) / Real.logb 2 n =
                (1 + ε') * (n : ℝ) / Real.logb 2 n := by ring
            have hnn : 0 ≤ (ε' / 8) * (n : ℝ) / Real.logb 2 n := by positivity
            linarith
      _ ≤ (1 + ε) * (n : ℝ) / Real.logb 2 n + (C_total : ℝ) := by linarith

end Papers.lipics_mfcs_2024_34
