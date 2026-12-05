module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Yirka, "Even quantum advice is
   unlikely to solve PP", arXiv:2403.09994 (v2), https://arxiv.org/abs/2403.09994, DOI:
   https://doi.org/10.4086/toc.2025.v021a007. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09994.TestOneTrace

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic, Stage-2 Lipton–CRT Decoding, and Density-Ratio Helpers for `PP ⊆ YQP*`

Provides the self-contained helper lemmas supporting `Papers.arxiv_2403_09994.PPInYQPStar`
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Permanent and parameter bounds** (`zeroOnePermanent_lt_two_pow_sq_add_one`,
   `natPermanent_lt_two_pow`, `stage1_honest_eta_bound`, `computableInPolyTime_two_pow_size`).
2. **Stage-2 matrix shift, Lipton–CRT decoder, and polytime certificates** (`decMatOnly`,
   `stage2Mat`, `stage2DecodePerm`, `stage2DecodePerm_eq`).
3. **Stage-2 / Stage-1 sampling density-ratio inequality** (`stage2_avg_le_eight_mul_stage1_avg`):
   proving that for every prime `p ∈ ps` and Lipton step `1 ≤ t < p`, the uniform Stage-2
   average over `A_x + t • R (mod p)` is at most `8 * ps.length` times the Stage-1 average over
   `(p, M)`.
4. **Mixed-state YQP* soundness lifting** (`condOutProbAt_ge_nine_tenths_of_pure_bounds`).
-/

public section

namespace Papers.arxiv_2403_09994

open Cslib Cslib.Complexity Cslib.Quantum Finset
open PaperLib PaperLib.Computability PaperLib.Computability.Complexity
  PaperLib.Computability.Quantum
open _root_.Turing.MultiTapeTM
  (ComputableInPolyTime encBits encBool encList encNat encPair encUnary ofBits ofBits_lowBits)

/-! ### 1. Permanent upper bounds, honest-completeness arithmetic, and unary powers of two -/

private lemma factorial_le_pow_self (k : ℕ) : k.factorial ≤ k ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k))

theorem zeroOnePermanent_lt_two_pow_sq_add_one (A : List (List Bool)) :
    ZeroOnePermanent A < 2 ^ (A.length * A.length + 1) := by
  rw [zeroOnePermanent_eq_card]
  have h1 : (univ.filter fun σ : Equiv.Perm (Fin A.length) ↦
      ∀ i : Fin A.length, A[i].getD (σ i) false = true).card ≤ A.length.factorial := by
    calc
      _ ≤ (univ : Finset (Equiv.Perm (Fin A.length))).card := Finset.card_le_card (subset_univ _)
      _ = A.length.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have h2 : A.length.factorial ≤ 2 ^ (A.length * A.length) := by
    calc
      A.length.factorial ≤ A.length ^ A.length := factorial_le_pow_self A.length
      _ ≤ (2 ^ A.length) ^ A.length := Nat.pow_le_pow_left Nat.lt_two_pow_self.le A.length
      _ = 2 ^ (A.length * A.length) := (Nat.pow_mul 2 A.length A.length).symm
  exact lt_of_le_of_lt (h1.trans h2) (Nat.pow_lt_pow_right (by norm_num) (by omega))

theorem natPermanent_lt_two_pow {N bP : ℕ} {A : List (List ℕ)} (hA : A.length = N)
    (hB : ∀ i < N, ∀ j < N, (A.getD i []).getD j 0 < 2 ^ bP) :
    NatPermanent A < 2 ^ (N * N + N * bP + 1) := by
  unfold NatPermanent Matrix.permanent
  have hterm (σ : Equiv.Perm (Fin A.length)) :
      ∏ i : Fin A.length, tableMatrix A (σ i) i ≤ 2 ^ (N * bP) := by
    have hle : ∀ i : Fin A.length, tableMatrix A (σ i) i ≤ 2 ^ bP := fun i ↦ by
      rw [tableMatrix_apply]
      have hbi := hB (σ i).val (by omega) i.val (by omega)
      simpa [List.getD_eq_getElem?_getD, (σ i).2] using hbi.le
    calc
      ∏ i : Fin A.length, tableMatrix A (σ i) i
        ≤ ∏ _i : Fin A.length, 2 ^ bP := Finset.prod_le_prod fun i _ ↦ hle i
      _ = (2 ^ bP) ^ A.length := by simp
      _ = 2 ^ (N * bP) := by rw [hA, ← Nat.pow_mul, mul_comm]
  have hsum :
      ∑ σ : Equiv.Perm (Fin A.length), ∏ i : Fin A.length, tableMatrix A (σ i) i ≤
        2 ^ (N * N + N * bP) := by
    calc
      _ ≤ ∑ _σ : Equiv.Perm (Fin A.length), 2 ^ (N * bP) :=
          Finset.sum_le_sum fun σ _ ↦ hterm σ
      _ = N.factorial * 2 ^ (N * bP) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, hA,
            smul_eq_mul]
      _ ≤ 2 ^ (N * N) * 2 ^ (N * bP) := by
          refine Nat.mul_le_mul_right _ ?_
          calc
            N.factorial ≤ N ^ N := factorial_le_pow_self N
            _ ≤ (2 ^ N) ^ N := Nat.pow_le_pow_left Nat.lt_two_pow_self.le N
            _ = 2 ^ (N * N) := (Nat.pow_mul 2 N N).symm
      _ = 2 ^ (N * N + N * bP) := (Nat.pow_add 2 _ _).symm
  exact lt_of_le_of_lt hsum (Nat.pow_lt_pow_right (by norm_num) (by omega))

theorem stage1_honest_eta_bound {N bT L_T eAmp M_test : ℕ} (hM : M_test ≤ N ^ 3)
    (heAmp : 8 * L_T + 12 * (N + 1).size + 2 * (bT + 1).size + 48 ≤ eAmp) :
    let δ := Real.sqrt (2 * (bT : ℝ) * Real.sqrt (((2 : ℝ) ^ eAmp)⁻¹))
    (M_test : ℝ) * δ ≤ 1 ∧
      2 * ((2 ^ L_T : ℕ) : ℝ) * Real.sqrt (3 * (M_test : ℝ) * δ) ≤ 1 / 10 := by
  intro δ
  have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg _
  set T : ℝ := ((2 ^ L_T : ℕ) : ℝ)
  have hT_ge1 : (1 : ℝ) ≤ T := by
    have : 1 ≤ 2 ^ L_T := Nat.one_le_two_pow
    dsimp only [T]
    exact_mod_cast this
  have hT_eq : T = (2 : ℝ) ^ L_T := by simp [T]
  -- Core natural-number bound `(2880000 * T^4 * M_test^2 * bT)^2 ≤ 2^eAmp`.
  have hnat_le : (2880000 * (2 ^ L_T) ^ 4 * M_test ^ 2 * bT) ^ 2 ≤ 2 ^ eAmp := by
    have hconst : 2880000 ^ 2 ≤ 2 ^ 48 := by norm_num
    have hN_lt : N ≤ 2 ^ (N + 1).size :=
      le_of_lt (lt_of_le_of_lt (Nat.le_succ N) (Nat.lt_size_self _))
    have hbT_lt : bT ≤ 2 ^ (bT + 1).size :=
      le_of_lt (lt_of_le_of_lt (Nat.le_succ bT) (Nat.lt_size_self _))
    have hM4 : M_test ^ 4 ≤ 2 ^ (12 * (N + 1).size) := by
      calc
        M_test ^ 4 ≤ (N ^ 3) ^ 4 := Nat.pow_le_pow_left hM 4
        _ = N ^ 12 := by rw [← pow_mul]
        _ ≤ (2 ^ (N + 1).size) ^ 12 := Nat.pow_le_pow_left hN_lt 12
        _ = 2 ^ (12 * (N + 1).size) := by rw [← pow_mul, mul_comm]
    have hbT2 : bT ^ 2 ≤ 2 ^ (2 * (bT + 1).size) := by
      calc
        bT ^ 2 ≤ (2 ^ (bT + 1).size) ^ 2 := Nat.pow_le_pow_left hbT_lt 2
        _ = 2 ^ (2 * (bT + 1).size) := by rw [← pow_mul, mul_comm]
    have hT8 : ((2 ^ L_T) ^ 4) ^ 2 = 2 ^ (8 * L_T) := by
      rw [← pow_mul, ← pow_mul, mul_comm L_T]
    have hpow_add :
        2 ^ 48 * 2 ^ (8 * L_T) * 2 ^ (12 * (N + 1).size) * 2 ^ (2 * (bT + 1).size) =
          2 ^ (8 * L_T + 12 * (N + 1).size + 2 * (bT + 1).size + 48) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    calc
      (2880000 * (2 ^ L_T) ^ 4 * M_test ^ 2 * bT) ^ 2
        = 2880000 ^ 2 * ((2 ^ L_T) ^ 4) ^ 2 * M_test ^ 4 * bT ^ 2 := by ring
      _ ≤ 2 ^ 48 * 2 ^ (8 * L_T) * 2 ^ (12 * (N + 1).size) * 2 ^ (2 * (bT + 1).size) := by
          rw [hT8]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hconst le_rfl) hM4) hbT2
      _ = 2 ^ (8 * L_T + 12 * (N + 1).size + 2 * (bT + 1).size + 48) := hpow_add
      _ ≤ 2 ^ eAmp := Nat.pow_le_pow_right (by norm_num) heAmp
  have hreal_le : (2880000 * T ^ 4 * (M_test : ℝ) ^ 2 * (bT : ℝ)) ^ 2 ≤ (2 : ℝ) ^ eAmp := by
    have hcast : ((2880000 * (2 ^ L_T) ^ 4 * M_test ^ 2 * bT) ^ 2 : ℝ) ≤ ((2 ^ eAmp : ℕ) : ℝ) := by
      exact_mod_cast hnat_le
    simpa [T] using hcast
  have hinv_le :
      2880000 * T ^ 4 * (M_test : ℝ) ^ 2 * (bT : ℝ) * Real.sqrt (((2 : ℝ) ^ eAmp)⁻¹) ≤ 1 := by
    have h1 : (2880000 * T ^ 4 * (M_test : ℝ) ^ 2 * (bT : ℝ)) ^ 2 * ((2 : ℝ) ^ eAmp)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (by positivity), one_mul]; exact hreal_le
    have hsq : (2880000 * T ^ 4 * (M_test : ℝ) ^ 2 * (bT : ℝ) *
        Real.sqrt (((2 : ℝ) ^ eAmp)⁻¹)) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]; exact h1
    exact (sq_le_sq₀ (by positivity) zero_le_one).mp hsq
  have hcore : 1200 * T ^ 2 * (M_test : ℝ) * δ ≤ 1 := by
    have hsq : (1200 * T ^ 2 * (M_test : ℝ) * δ) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]
      linarith
    exact (sq_le_sq₀ (by positivity) zero_le_one).mp hsq
  refine ⟨?_, ?_⟩
  · have hge : (1 : ℝ) ≤ 1200 * T ^ 2 := by nlinarith
    have h1 : (M_test : ℝ) * δ ≤ (1200 * T ^ 2) * ((M_test : ℝ) * δ) :=
      le_mul_of_one_le_left (by positivity) hge
    linarith
  · have hsq : (2 * T * Real.sqrt (3 * (M_test : ℝ) * δ)) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

/-- `2 ^ (f n).size` is polynomial-time computable in unary whenever `f` is. -/
theorem computableInPolyTime_two_pow_size {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary) :
    ComputableInPolyTime (fun n ↦ 2 ^ (f n).size) encUnary encUnary := by
  have hsz : ComputableInPolyTime (fun n ↦ (f n).size) encUnary encUnary :=
    ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hf)
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encUnary) (encA := encUnary) (encL := encList encUnary) (encB := encUnary)
    (par := id) (list := fun n ↦ List.range (f n).size) (init := fun _ ↦ 1)
    (step := fun n acc _ ↦ if acc ≤ f n then 2 * acc else acc)
    .id' (ComputableInPolyTime.range.comp hsz) (.const 1)
    (by
      let encR := encPair (encPair encUnary encUnary) encUnary
      have hn : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ ↦ r.1.1) encR encUnary :=
        (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).fst'
      have hacc : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ ↦ r.1.2) encR encUnary :=
        (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).snd'
      have hcond := ComputableInPolyTime.unary_le.comp (hacc.prod (hf.comp hn))
      have hmul := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hacc)
      convert hcond.ite' hmul hacc using 1
      funext r; simp only [Function.comp_apply, decide_eq_true_eq])
    (growth := fun n ↦ f n + f n + 2)
    (by
      have h1 := hf.polyBounded
      exact (h1.add h1).add (.const 2))
    (fun n s _ _ ↦ by
      simp only [id_eq, Turing.MultiTapeTM.encUnary_apply, List.length_replicate]
      split_ifs <;> omega)
  convert hfold using 1
  funext n
  have hgen : ∀ k ≤ (f n).size,
      (List.range k).foldl (fun acc _ ↦ if acc ≤ f n then 2 * acc else acc) 1 = 2 ^ k := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hpow_le : 2 ^ k ≤ f n := by
        by_contra hlt; push Not at hlt
        have hsz_le : (f n).size ≤ k := Nat.size_le.mpr hlt
        omega
      rw [ite_eq_left hpow_le, pow_succ']
  exact (hgen (f n).size le_rfl).symm

/-! ### 2. Stage-2 random matrix decoding, affine shift, and Lipton–CRT reconstruction -/

/-- Decode an `N × N` matrix modulo `p` directly from `N * N * s_mat` coin bits. -/
@[expose] def decMatOnly (N p s_mat : ℕ) (rBits : List Bool) : List (List ℕ) :=
  (List.range N).map fun i ↦
    (List.range N).map fun j ↦
      ofBits ((rBits.drop ((i * N + j) * s_mat)).take s_mat) % p

theorem length_decMatOnly (N p s_mat : ℕ) (rBits : List Bool) :
    (decMatOnly N p s_mat rBits).length = N := by simp [decMatOnly]

theorem row_length_decMatOnly (N p s_mat : ℕ) (rBits : List Bool) {i : ℕ} (hi : i < N) :
    ((decMatOnly N p s_mat rBits).getD i []).length = N := by
  simp [decMatOnly, List.getD_eq_getElem?_getD, hi]

theorem entry_lt_decMatOnly {N p s_mat : ℕ} (hp : 0 < p) (rBits : List Bool)
    {i j : ℕ} (hi : i < N) (hj : j < N) :
    ((decMatOnly N p s_mat rBits).getD i []).getD j 0 < p := by
  simp only [decMatOnly, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, List.getElem?_range hj, Option.map_some, Option.getD_some]
  exact Nat.mod_lt _ hp

theorem decCoinMat_append_eq_decMatOnly (N p s_p s_mat : ℕ) {u_p u_mat : List Bool}
    (hu : u_p.length = s_p) :
    decCoinMat N p s_p s_mat (u_p ++ u_mat) = decMatOnly N p s_mat u_mat := by
  rw [decCoinMat_append_left N p s_p s_mat hu]; rfl

theorem computableInPolyTime_decMatOnly {γ : Type} {enc : γ ↪ List Bool}
    {N p s_mat : γ → ℕ} {rBits : γ → List Bool}
    (hN : ComputableInPolyTime N enc encUnary)
    (hp : ComputableInPolyTime p enc encUnary)
    (hsmat : ComputableInPolyTime s_mat enc encUnary)
    (hr : ComputableInPolyTime rBits enc encBits) :
    ComputableInPolyTime (fun c ↦ decMatOnly (N c) (p c) (s_mat c) (rBits c)) enc encNatTable := by
  unfold decMatOnly
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hN) ?_
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp (hN.comp (.fst enc encUnary))) ?_
  let encS := encPair (encPair enc encUnary) encUnary
  have hc : ComputableInPolyTime (fun s : (γ × ℕ) × ℕ ↦ s.1.1) encS enc :=
    (ComputableInPolyTime.fst (encPair enc encUnary) encUnary).fst'
  have hi : ComputableInPolyTime (fun s : (γ × ℕ) × ℕ ↦ s.1.2) encS encUnary :=
    (ComputableInPolyTime.fst (encPair enc encUnary) encUnary).snd'
  have hj : ComputableInPolyTime (fun s : (γ × ℕ) × ℕ ↦ s.2) encS encUnary :=
    ComputableInPolyTime.snd (encPair enc encUnary) encUnary
  have hN' := hN.comp hc; have hs' := hsmat.comp hc; have hr' := hr.comp hc
  have hhp := ComputableInPolyTime.unary_to_binary.comp (hp.comp hc)
  have hslice : ComputableInPolyTime
      (fun s : (γ × ℕ) × ℕ ↦
        ((rBits s.1.1).drop ((s.1.2 * N s.1.1 + s.2) * s_mat s.1.1)).take (s_mat s.1.1))
      encS encBits := by fun_prop
  exact ComputableInPolyTime.binary_mod.comp
    ((ComputableInPolyTime.bitsToNat.comp hslice).prod hhp)

/-- Stage-2 Lipton-shifted matrix `A_x + t • R (mod p)`. -/
@[expose] def stage2Mat (N p : ℕ) (A_x : List (List Bool)) (t : ℕ) (R : List (List ℕ)) :
    List (List ℕ) :=
  (List.range N).map fun i ↦
    (List.range N).map fun j ↦
      (((A_x.getD i []).getD j false).toNat + t * ((R.getD i []).getD j 0)) % p

theorem length_stage2Mat (N p : ℕ) (A_x : List (List Bool)) (t : ℕ) (R : List (List ℕ)) :
    (stage2Mat N p A_x t R).length = N := by simp [stage2Mat]

theorem row_length_stage2Mat (N p : ℕ) (A_x : List (List Bool)) (t : ℕ) (R : List (List ℕ))
    {i : ℕ} (hi : i < N) :
    ((stage2Mat N p A_x t R).getD i []).length = N := by
  simp [stage2Mat, List.getD_eq_getElem?_getD, hi]

theorem entry_lt_stage2Mat {N p : ℕ} (hp : 0 < p) (A_x : List (List Bool)) (t : ℕ)
    (R : List (List ℕ)) {i j : ℕ} (hi : i < N) (hj : j < N) :
    ((stage2Mat N p A_x t R).getD i []).getD j 0 < p := by
  simp only [stage2Mat, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, List.getElem?_range hj, Option.map_some, Option.getD_some]
  exact Nat.mod_lt _ hp

theorem tableMatrixMod_stage2Mat (N p : ℕ) (A_x : List (List Bool)) (t : ℕ) (R : List (List ℕ)) :
    tableMatrixMod p N (stage2Mat N p A_x t R) =
      Matrix.of (fun i j : Fin N ↦ (((A_x.getD i.val []).getD j.val false).toNat : ZMod p)) +
        (t : ZMod p) • tableMatrixMod p N R := by
  ext i j
  simp only [tableMatrixMod_apply, stage2Mat, Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2,
    List.getElem?_range j.2, Option.map_some, Option.getD_some, ZMod.natCast_mod, Nat.cast_add,
    Nat.cast_mul]

theorem computableInPolyTime_stage2Mat {γ : Type} {enc : γ ↪ List Bool}
    {N p t : γ → ℕ} {A_x : γ → List (List Bool)} {R : γ → List (List ℕ)}
    (hN : ComputableInPolyTime N enc encUnary)
    (hp : ComputableInPolyTime p enc encUnary)
    (hAx : ComputableInPolyTime A_x enc encBoolTable)
    (ht : ComputableInPolyTime t enc encUnary)
    (hR : ComputableInPolyTime R enc encNatTable) :
    ComputableInPolyTime (fun c ↦ stage2Mat (N c) (p c) (A_x c) (t c) (R c)) enc encNatTable := by
  unfold stage2Mat
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hN) ?_
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp (hN.comp (.fst enc encUnary))) ?_
  let encS := encPair (encPair enc encUnary) encUnary
  have hc : ComputableInPolyTime (fun s : (γ × ℕ) × ℕ ↦ s.1.1) encS enc :=
    (ComputableInPolyTime.fst (encPair enc encUnary) encUnary).fst'
  have hi : ComputableInPolyTime (fun s : (γ × ℕ) × ℕ ↦ s.1.2) encS encUnary :=
    (ComputableInPolyTime.fst (encPair enc encUnary) encUnary).snd'
  have hj : ComputableInPolyTime (fun s : (γ × ℕ) × ℕ ↦ s.2) encS encUnary :=
    ComputableInPolyTime.snd (encPair enc encUnary) encUnary
  have hAx' : ComputableInPolyTime (fun s : (γ × ℕ) × ℕ ↦ A_x s.1.1) encS encBoolTable :=
    hAx.comp hc
  have hR' : ComputableInPolyTime (fun s : (γ × ℕ) × ℕ ↦ R s.1.1) encS encNatTable :=
    hR.comp hc
  have hbit : ComputableInPolyTime
      (fun s : (γ × ℕ) × ℕ ↦ ((A_x s.1.1).getD s.1.2 []).getD s.2 false) encS encBool := by
    fun_prop
  have ha : ComputableInPolyTime
      (fun s : (γ × ℕ) × ℕ ↦ (((A_x s.1.1).getD s.1.2 []).getD s.2 false).toNat) encS encNat := by
    convert hbit.ite' (.const 1) (.const 0) using 1
    funext s; cases ((A_x s.1.1).getD s.1.2 []).getD s.2 false <;> rfl
  have hr : ComputableInPolyTime
      (fun s : (γ × ℕ) × ℕ ↦ ((R s.1.1).getD s.1.2 []).getD s.2 0) encS encNat := by fun_prop
  have ht_b := ComputableInPolyTime.unary_to_binary.comp (ht.comp hc)
  have hp_b := ComputableInPolyTime.unary_to_binary.comp (hp.comp hc)
  exact ComputableInPolyTime.binary_mod.comp
    ((ComputableInPolyTime.binary_add.comp
      (ha.prod (ComputableInPolyTime.binary_mul.comp (ht_b.prod hr)))).prod hp_b)

/-- Stage-2 Lipton + CRT decoder reconstructing `ZeroOnePermanent A_x` from `ps.length * (N + 1)`
recorded `bP`-bit modular permanent values. -/
def stage2DecodePerm (N bP : ℕ) (ps : List ℕ) (recBits : List Bool) : ℕ :=
  let rems := (List.range ps.length).map fun pIdx ↦
    let p := ps.getD pIdx 2
    let ys := (List.range (N + 1)).map fun t ↦
      decRecVal bP (pIdx * (N + 1) + t) recBits
    liptonDecodeNat p N ys
  crtReconstruct ps rems

theorem stage2DecodePerm_eq {N bP : ℕ} {ps : List ℕ} {A_x : List (List Bool)}
    (hnodup : ps.Nodup) (hprimes : ∀ p ∈ ps, p.Prime ∧ N + 1 < p)
    (hAx_len : A_x.length = N) (hperm_lt : ZeroOnePermanent A_x < ps.prod)
    (R : Fin ps.length → List (List ℕ)) (recBits : List Bool)
    (hrec : ∀ (pIdx : Fin ps.length) (t : Fin (N + 1)),
      let p := ps[pIdx.val]'pIdx.2
      decRecVal bP (pIdx.val * (N + 1) + t.val) recBits =
        NatPermanent (stage2Mat N p A_x (t.val + 1) (R pIdx)) % p) :
    stage2DecodePerm N bP ps recBits = ZeroOnePermanent A_x := by
  have hrems_eq :
      ((List.range ps.length).map fun pIdx ↦
        liptonDecodeNat (ps.getD pIdx 2) N
          ((List.range (N + 1)).map fun t ↦ decRecVal bP (pIdx * (N + 1) + t) recBits)) =
      ps.map (ZeroOnePermanent A_x % ·) := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    have hi : i < ps.length := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range]
    set p := ps[i]'hi
    have hp_getD : ps.getD i 2 = p := by simp [p, List.getD_eq_getElem?_getD, hi]
    rw [hp_getD]
    obtain ⟨hp_pr, hNp⟩ := hprimes p (List.getElem_mem hi)
    have : Fact p.Prime := ⟨hp_pr⟩
    let A_mod : Matrix (Fin N) (Fin N) (ZMod p) :=
      Matrix.of fun r c ↦ (((A_x.getD r.val []).getD c.val false).toNat : ZMod p)
    have hA_perm : A_mod.permanent = (ZeroOnePermanent A_x : ZMod p) := by
      let e : Fin A_x.length ≃ Fin N := finCongr hAx_len
      rw [ZeroOnePermanent, ← Matrix.permanent_submatrix_equiv e.symm (boolTableMatrix A_x)]
      simp only [Matrix.permanent, Nat.cast_sum, Nat.cast_prod]
      refine Finset.sum_congr rfl fun σ _ ↦ Finset.prod_congr rfl fun r _ ↦ ?_
      simp only [A_mod, Matrix.submatrix_apply, Matrix.of_apply, boolTableMatrix_apply,
        e, finCongr_symm, finCongr_apply, Fin.val_cast]
      simp [List.getD_eq_getElem?_getD, show (σ r).val < A_x.length by omega]
    have hys : ∀ t : Fin (N + 1),
        ((((List.range (N + 1)).map fun s ↦
          decRecVal bP (i * (N + 1) + s) recBits).getD t.val 0 : ℕ) : ZMod p) =
          (A_mod + ((t.val + 1 : ℕ) : ZMod p) • tableMatrixMod p N (R ⟨i, hi⟩)).permanent := by
      intro t
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range t.2,
        Option.map_some, Option.getD_some]
      rw [hrec ⟨i, hi⟩ t, ZMod.natCast_mod, NatPermanent, ← tableMatrixMod_stage2Mat]
      let e : Fin (stage2Mat N p A_x (t.val + 1) (R ⟨i, hi⟩)).length ≃ Fin N :=
        finCongr (length_stage2Mat N p A_x (t.val + 1) (R ⟨i, hi⟩))
      rw [← Matrix.permanent_submatrix_equiv e.symm]
      simp only [Matrix.permanent, Nat.cast_sum, Nat.cast_prod]
      refine Finset.sum_congr rfl fun σ _ ↦ Finset.prod_congr rfl fun r _ ↦ ?_
      simp only [Matrix.submatrix_apply, tableMatrix_apply, tableMatrixMod_apply,
        e, finCongr_symm, finCongr_apply, Fin.val_cast]
      simp [List.getD_eq_getElem?_getD, length_stage2Mat, (σ r).2, p]
    have hcast := liptonDecodeNat_eq_permanent hp_pr hNp A_mod (tableMatrixMod p N (R ⟨i,
      hi⟩)) _ hys
    rw [hA_perm] at hcast
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (liptonDecodeNat_lt hp_pr.pos _)] at hval
    exact hval
  unfold stage2DecodePerm
  rw [hrems_eq]
  exact crtReconstruct_eq (fun p hp ↦ (hprimes p hp).1) hnodup hperm_lt

theorem computableInPolyTime_stage2DecodePerm {γ : Type} {enc : γ ↪ List Bool}
    {N bP : γ → ℕ} {ps : γ → List ℕ} {recBits : γ → List Bool}
    (hN : ComputableInPolyTime N enc encUnary)
    (hbP : ComputableInPolyTime bP enc encUnary)
    (hps : ComputableInPolyTime ps enc (encList encUnary))
    (hrec : ComputableInPolyTime recBits enc encBits) :
    ComputableInPolyTime (fun c ↦ stage2DecodePerm (N c) (bP c) (ps c) (recBits c)) enc encNat := by
  have hrem : ComputableInPolyTime
      (fun q : γ × ℕ ↦
        let p := (ps q.1).getD q.2 2
        let ys := (List.range (N q.1 + 1)).map fun t ↦
          decRecVal (bP q.1) (q.2 * (N q.1 + 1) + t) (recBits q.1)
        liptonDecodeNat p (N q.1) ys)
      (encPair enc encUnary) encNat := by
    let encQ := encPair enc encUnary
    have hp : ComputableInPolyTime (fun q : γ × ℕ ↦ (ps q.1).getD q.2 2) encQ encUnary := by
      fun_prop
    have hys : ComputableInPolyTime
        (fun q : γ × ℕ ↦
          (List.range (N q.1 + 1)).map fun t ↦
            decRecVal (bP q.1) (q.2 * (N q.1 + 1) + t) (recBits q.1))
        encQ (encList encNat) := by
      have hterm : ComputableInPolyTime
          (fun s : (γ × ℕ) × ℕ ↦
            decRecVal (bP s.1.1) (s.1.2 * (N s.1.1 + 1) + s.2) (recBits s.1.1))
          (encPair encQ encUnary) encNat := by
        let encS := encPair encQ encUnary
        have hc : ComputableInPolyTime (fun s : (γ × ℕ) × ℕ ↦ s.1.1) encS enc :=
          (ComputableInPolyTime.fst encQ encUnary).fst'
        have hidx : ComputableInPolyTime (fun s : (γ × ℕ) × ℕ ↦ s.1.2 * (N s.1.1 + 1) + s.2)
            encS encUnary := by
          have hN' := hN.comp hc
          have h1 : ComputableInPolyTime (fun s : (γ × ℕ) × ℕ ↦ s.1.2) encS encUnary :=
            (ComputableInPolyTime.fst encQ encUnary).snd'
          have h2 : ComputableInPolyTime (fun s : (γ × ℕ) × ℕ ↦ s.2) encS encUnary :=
            ComputableInPolyTime.snd encQ encUnary
          fun_prop
        exact computableInPolyTime_decRecVal (hbP.comp hc) hidx (hrec.comp hc)
      exact ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.range.comp (by
          have := hN.comp (.fst enc encUnary); fun_prop))
        hterm
    exact computableInPolyTime_liptonDecodeNat hp (hN.comp (.fst enc encUnary)) hys
  have hrems : ComputableInPolyTime
      (fun c ↦ (List.range (ps c).length).map fun pIdx ↦
        liptonDecodeNat ((ps c).getD pIdx 2) (N c)
          ((List.range (N c + 1)).map fun t ↦
            decRecVal (bP c) (pIdx * (N c + 1) + t) (recBits c)))
      enc (encList encNat) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (by fun_prop)) hrem
  exact computableInPolyTime_crtReconstruct.comp (hps.prod hrems)

/-! ### 3. Stage-2 / Stage-1 uniform sampling density-ratio inequality -/

private lemma one_sub_mul_le_pow_real {x : ℝ} (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have h1 : 0 ≤ 1 - x := by linarith
    have h2 : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : 0 ≤ (m : ℝ) * x ^ 2 := by positivity
    push_cast
    nlinarith

private def splitPM_equiv (a b : ℕ) :
    (Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) where
  toFun f := (fun i ↦ f ⟨i.val, by omega⟩, fun j ↦ f ⟨a + j.val, by omega⟩)
  invFun p i := if h : i.val < a then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - a, by omega⟩
  left_inv f := funext fun i ↦ by
    by_cases h : i.val < a
    · simp [h]
    · simp only [dite_eq_right h]; congr 1; exact Fin.ext (by dsimp; omega)
  right_inv p := Prod.ext
    (funext fun i ↦ by simp [i.2])
    (funext fun j ↦ by simp only [show ¬ (a + j.val < a) by omega, ↓reduceDIte,
      Nat.add_sub_cancel_left])

private def matBlocksEquiv (N s_mat : ℕ) :
    (Fin (N * N * s_mat) → Bool) ≃ ((Fin N × Fin N) → (Fin s_mat → Bool)) where
  toFun f idx j :=
    f ⟨(idx.1.val * N + idx.2.val) * s_mat + j.val, by
      have h1 : idx.1.val * N + idx.2.val < N * N := by
        have hlt : (idx.1.val + 1) * N ≤ N * N := Nat.mul_le_mul_right N idx.1.2
        rw [Nat.add_mul, Nat.one_mul] at hlt; have := idx.2.2; omega
      have h2 : (idx.1.val * N + idx.2.val + 1) * s_mat ≤ N * N * s_mat :=
        Nat.mul_le_mul_right s_mat h1
      rw [Nat.add_mul, Nat.one_mul] at h2; have := j.2; omega⟩
  invFun g u :=
    if hN : 0 < N then
      if hs : 0 < s_mat then
        let q := u.val / s_mat
        let hq : q < N * N := (Nat.div_lt_iff_lt_mul hs).mpr u.2
        g (⟨q / N, (Nat.div_lt_iff_lt_mul hN).mpr hq⟩, ⟨q % N, Nat.mod_lt q hN⟩)
          ⟨u.val % s_mat, Nat.mod_lt u.val hs⟩
      else false
    else false
  left_inv f := funext fun u ↦ by
    have hN : 0 < N := by
      by_contra h0; have hN0 : N = 0 := by omega
      exact Nat.not_lt_zero u.val (by simpa [hN0] using u.2)
    have hs : 0 < s_mat := by
      by_contra h0; have hs0 : s_mat = 0 := by omega
      exact Nat.not_lt_zero u.val (by simpa [hs0] using u.2)
    simp only [hN, hs, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp only
    have h1 := Nat.div_add_mod (u.val / s_mat) N
    have h2 := Nat.div_add_mod u.val s_mat
    rw [mul_comm] at h1 h2
    rw [h1, h2]
  right_inv g := funext fun ⟨i, j⟩ ↦ funext fun k ↦ by
    have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
    have hs : 0 < s_mat := Nat.lt_of_le_of_lt (Nat.zero_le _) k.2
    simp only [hN, hs, ↓reduceDIte]
    have hdiv1 : ((i.val * N + j.val) * s_mat + k.val) / s_mat = i.val * N + j.val := by
      rw [mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt k.2, add_zero]
    have hmod1 : ((i.val * N + j.val) * s_mat + k.val) % s_mat = k.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2]
    have hdiv2 : (i.val * N + j.val) / N = i.val := by
      rw [mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt j.2, add_zero]
    have hmod2 : (i.val * N + j.val) % N = j.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    refine congr (congrArg g (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) (Fin.ext ?_)
    · dsimp only; rw [hdiv1, hdiv2]
    · dsimp only; rw [hdiv1, hmod2]
    · dsimp only; exact hmod1

private lemma slice_ofFn_matBlocks {N s_mat : ℕ} (c : Fin (N * N * s_mat) → Bool)
    (i j : Fin N) :
    ((List.ofFn c).drop ((i.val * N + j.val) * s_mat)).take s_mat =
      List.ofFn (matBlocksEquiv N s_mat c (i, j)) := by
  have hbound : (i.val * N + j.val) * s_mat + s_mat ≤ N * N * s_mat := by
    have h1 : i.val * N + j.val < N * N := by
      have hlt : (i.val + 1) * N ≤ N * N := Nat.mul_le_mul_right N i.2
      rw [Nat.add_mul, Nat.one_mul] at hlt; have := j.2; omega
    have h2 : (i.val * N + j.val + 1) * s_mat ≤ N * N * s_mat := Nat.mul_le_mul_right s_mat h1
    rw [Nat.add_mul, Nat.one_mul] at h2; omega
  apply List.ext_getElem (by simp; omega)
  intro k hk1 hk2
  have hk : k < s_mat := by simpa using hk2
  rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
  rfl

private def tableOfFin {N p : ℕ} (M : Fin N × Fin N → Fin p) : List (List ℕ) :=
  (List.range N).map fun i ↦
    (List.range N).map fun j ↦
      if hi : i < N then if hj : j < N then (M (⟨i, hi⟩, ⟨j, hj⟩)).val else 0 else 0

/-- **Stage-2 / Stage-1 density-ratio inequality**: for any prime `p = ps[p_idx]`, Lipton step
`1 ≤ t < p`, and nonnegative observable `F`, the uniform Stage-2 average over shifted matrices
`A_x + t • R (mod p)` is at most `8 * ps.length` times the Stage-1 average over `(p, M)`. -/
theorem stage2_avg_le_eight_mul_stage1_avg {N s_p s_mat t : ℕ} {ps : List ℕ}
    (hN : 1 ≤ N) (p_idx : Fin ps.length)
    (hp : (ps[p_idx.val]'p_idx.2).Prime)
    (ht1 : 1 ≤ t) (htp : t < ps[p_idx.val]'p_idx.2)
    (hsp : 2 * ps.length ≤ 2 ^ s_p)
    (hsmat : 4 * N ^ 2 * (ps[p_idx.val]'p_idx.2) ≤ 2 ^ s_mat)
    (A_x : List (List Bool)) (F : ℕ → List (List ℕ) → ℝ) (hF : ∀ q M, 0 ≤ F q M) :
    let p := ps[p_idx.val]'p_idx.2
    ((2 : ℝ) ^ (N * N * s_mat))⁻¹ *
        ∑ c_R : Fin (N * N * s_mat) → Bool,
          F p (stage2Mat N p A_x t (decMatOnly N p s_mat (List.ofFn c_R))) ≤
      (8 * (ps.length : ℝ)) *
        (((2 : ℝ) ^ (s_p + N * N * s_mat))⁻¹ *
          ∑ c_pm : Fin (s_p + N * N * s_mat) → Bool,
            let q := decCoinPrime ps s_p (List.ofFn c_pm)
            F q (decCoinMat N q s_p s_mat (List.ofFn c_pm))) := by
  intro p
  have hp_pos : 0 < p := hp.pos
  have : Fact p.Prime := ⟨hp⟩
  have hrp_pos : 0 < ps.length := Nat.lt_of_le_of_lt (Nat.zero_le _) p_idx.2
  -- 1. Express `stage2Mat` and `decMatOnly` via `tableOfFin` on `Fin N × Fin N → Fin p`.
  let projS1 (g : (Fin N × Fin N) → (Fin s_mat → Bool)) : (Fin N × Fin N) → Fin p :=
    fun idx ↦ ⟨ofBits (List.ofFn (g idx)) % p, Nat.mod_lt _ hp_pos⟩
  let projS2 (g : (Fin N × Fin N) → (Fin s_mat → Bool)) : (Fin N × Fin N) → Fin p :=
    fun idx ↦
      ⟨(((A_x.getD idx.1.val []).getD idx.2.val false).toNat +
          t * (ofBits (List.ofFn (g idx)) % p)) % p, Nat.mod_lt _ hp_pos⟩
  have hS1_eq (c : Fin (N * N * s_mat) → Bool) :
      decMatOnly N p s_mat (List.ofFn c) = tableOfFin (projS1 (matBlocksEquiv N s_mat c)) := by
    apply List.ext_getElem (by simp [decMatOnly, tableOfFin])
    intro i hi1 hi2
    have hi : i < N := by simpa [decMatOnly] using hi1
    simp only [decMatOnly, tableOfFin, List.getElem_map, List.getElem_range]
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    have hj : j < N := by simpa using hj1
    simp only [List.getElem_map, List.getElem_range, hi, hj, ↓reduceDIte, projS1]
    rw [slice_ofFn_matBlocks c ⟨i, hi⟩ ⟨j, hj⟩]
  have hS2_eq (c : Fin (N * N * s_mat) → Bool) :
      stage2Mat N p A_x t (decMatOnly N p s_mat (List.ofFn c)) =
        tableOfFin (projS2 (matBlocksEquiv N s_mat c)) := by
    apply List.ext_getElem (by simp [stage2Mat, tableOfFin])
    intro i hi1 hi2
    have hi : i < N := by simpa [stage2Mat] using hi1
    simp only [stage2Mat, tableOfFin, List.getElem_map, List.getElem_range]
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    have hj : j < N := by simpa using hj1
    simp only [List.getElem_map, List.getElem_range, hi, hj, ↓reduceDIte, projS2, decMatOnly,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, List.getElem?_range hj,
      Option.map_some, Option.getD_some]
    rw [slice_ofFn_matBlocks c ⟨i, hi⟩ ⟨j, hj⟩]
  -- 2. Single-block residue counting bounds.
  have hblock_card_ge (r : Fin p) :
      (2 ^ s_mat / p : ℕ) ≤
        ((univ : Finset (Fin s_mat → Bool)).filter fun u ↦
          ofBits (List.ofFn u) % p = r.val).card := by
    have hbij :
        ((univ : Finset (Fin s_mat → Bool)).filter fun u ↦
            ofBits (List.ofFn u) % p = r.val).card =
          ((univ : Finset (Fin (2 ^ s_mat))).filter fun k ↦ k.val % p = r.val).card := by
      refine Finset.card_bij (fun u _ ↦ BitString.equivFin s_mat u)
        (fun u hu ↦ by
          rw [mem_filter] at hu ⊢
          exact ⟨mem_univ _, by rw [← Turing.MultiTapeTM.ofBits_ofFn]; exact hu.2⟩)
        (fun _ _ _ _ h ↦ (BitString.equivFin s_mat).injective h)
        (fun k hk ↦ ⟨(BitString.equivFin s_mat).symm k, by
          rw [mem_filter] at hk ⊢
          refine ⟨mem_univ _, ?_⟩
          rw [Turing.MultiTapeTM.ofBits_ofFn, Equiv.apply_symm_apply]; exact hk.2,
          Equiv.apply_symm_apply _ _⟩)
    rw [hbij]
    exact card_mod_ge hp_pos r.2
  have hblock_card_le (r : Fin p) :
      ((univ : Finset (Fin s_mat → Bool)).filter fun u ↦
          ofBits (List.ofFn u) % p = r.val).card ≤
        2 ^ s_mat / p + 1 := by
    have hbij :
        ((univ : Finset (Fin s_mat → Bool)).filter fun u ↦
            ofBits (List.ofFn u) % p = r.val).card =
          ((univ : Finset (Fin (2 ^ s_mat))).filter fun k ↦ k.val % p = r.val).card := by
      refine Finset.card_bij (fun u _ ↦ BitString.equivFin s_mat u)
        (fun u hu ↦ by
          rw [mem_filter] at hu ⊢
          exact ⟨mem_univ _, by rw [← Turing.MultiTapeTM.ofBits_ofFn]; exact hu.2⟩)
        (fun _ _ _ _ h ↦ (BitString.equivFin s_mat).injective h)
        (fun k hk ↦ ⟨(BitString.equivFin s_mat).symm k, by
          rw [mem_filter] at hk ⊢
          refine ⟨mem_univ _, ?_⟩
          rw [Turing.MultiTapeTM.ofBits_ofFn, Equiv.apply_symm_apply]; exact hk.2,
          Equiv.apply_symm_apply _ _⟩)
    rw [hbij]
    exact card_mod_le
  -- 3. Fiber cardinalities for `projS1` (lower bound) and `projS2` (upper bound).
  have hN2_pos : 1 ≤ N * N := Nat.mul_pos hN hN
  have hS1_fiber (M : (Fin N × Fin N) → Fin p) :
      ((1 : ℝ) / 2) * ((2 : ℝ) ^ s_mat / (p : ℝ)) ^ (N * N) ≤
        (((univ : Finset ((Fin N × Fin N) → (Fin s_mat → Bool))).filter fun g ↦
          projS1 g = M).card : ℝ) := by
    have hfilt :
        (univ.filter fun g : (Fin N × Fin N) → (Fin s_mat → Bool) ↦ projS1 g = M) =
          Fintype.piFinset fun idx : Fin N × Fin N ↦
            univ.filter fun u : Fin s_mat → Bool ↦ ofBits (List.ofFn u) % p = (M idx).val := by
      ext g; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff]
      exact forall_congr' fun idx ↦ by simp [projS1, Fin.ext_iff]
    rw [hfilt, Fintype.card_piFinset, Nat.cast_prod]
    have hone (idx : Fin N × Fin N) :
        ((2 : ℝ) ^ s_mat / (p : ℝ)) * (1 - 1 / (4 * ((N * N : ℕ) : ℝ))) ≤
          (((univ : Finset (Fin s_mat → Bool)).filter fun u ↦
            ofBits (List.ofFn u) % p = (M idx).val).card : ℝ) := by
      have hdiv_real : (2 : ℝ) ^ s_mat / (p : ℝ) - 1 ≤ ((2 ^ s_mat / p : ℕ) : ℝ) := by
        have hdm := Nat.div_add_mod (2 ^ s_mat) p
        have hlt : 2 ^ s_mat % p < p := Nat.mod_lt _ hp_pos
        have hle : 2 ^ s_mat ≤ p * (2 ^ s_mat / p) + p := by omega
        have hleR : (2 : ℝ) ^ s_mat ≤ (p : ℝ) * ((2 ^ s_mat / p : ℕ) : ℝ) + (p : ℝ) := by
          exact_mod_cast hle
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
        linarith
      have hratio : (1 : ℝ) ≤ ((2 : ℝ) ^ s_mat / (p : ℝ)) * (1 / (4 * ((N * N : ℕ) : ℝ))) := by
        have hcast : (4 * (N * N) * p : ℝ) ≤ (2 : ℝ) ^ s_mat := by
          have : 4 * (N * N) * p ≤ 2 ^ s_mat := by simpa [sq] using hsmat
          exact_mod_cast this
        have hden : (0 : ℝ) < (p : ℝ) * (4 * ((N * N : ℕ) : ℝ)) := by positivity
        rw [mul_one_div, div_div, le_div_iff₀ hden]; push_cast; linarith
      have hcard : ((2 ^ s_mat / p : ℕ) : ℝ) ≤
          (((univ : Finset (Fin s_mat → Bool)).filter fun u ↦
            ofBits (List.ofFn u) % p = (M idx).val).card : ℝ) := by
        exact_mod_cast hblock_card_ge (M idx)
      nlinarith
    have hprod_ge :
        (((2 : ℝ) ^ s_mat / (p : ℝ)) * (1 - 1 / (4 * ((N * N : ℕ) : ℝ)))) ^ (N * N) ≤
          ∏ idx : Fin N × Fin N,
            (((univ : Finset (Fin s_mat → Bool)).filter fun u ↦
              ofBits (List.ofFn u) % p = (M idx).val).card : ℝ) := by
      have hcard_prod : (univ : Finset (Fin N × Fin N)).card = N * N := by simp
      have hnn : 0 ≤ ((2 : ℝ) ^ s_mat / (p : ℝ)) * (1 - 1 / (4 * ((N * N : ℕ) : ℝ))) := by
        have : (1 : ℝ) / (4 * ((N * N : ℕ) : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast (show 1 ≤ 4 * (N * N) by omega)
        have : 0 ≤ 1 - 1 / (4 * ((N * N : ℕ) : ℝ)) := by linarith
        positivity
      calc
        _ = ∏ _idx : Fin N × Fin N,
              (((2 : ℝ) ^ s_mat / (p : ℝ)) * (1 - 1 / (4 * ((N * N : ℕ) : ℝ)))) := by
            rw [Finset.prod_const, hcard_prod]
        _ ≤ _ := by
            gcongr with idx _
            exact hone idx
    rw [mul_pow] at hprod_ge
    have hbern : (1 : ℝ) / 2 ≤ (1 - 1 / (4 * ((N * N : ℕ) : ℝ))) ^ (N * N) := by
      have hx1 : (1 : ℝ) / (4 * ((N * N : ℕ) : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast (show 1 ≤ 4 * (N * N) by omega)
      have hb := one_sub_mul_le_pow_real hx1 (N * N)
      have hmul : ((N * N : ℕ) : ℝ) * (1 / (4 * ((N * N : ℕ) : ℝ))) = 1 / 4 := by
        have hne : ((N * N : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      linarith
    have hmul_le :=
      mul_le_mul_of_nonneg_left hbern (show (0 : ℝ) ≤
        ((2 : ℝ) ^ s_mat / (p : ℝ)) ^ (N * N) by positivity)
    linarith
  have hS2_fiber (M : (Fin N × Fin N) → Fin p) :
      (((univ : Finset ((Fin N × Fin N) → (Fin s_mat → Bool))).filter fun g ↦
        projS2 g = M).card : ℝ) ≤
      2 * ((2 : ℝ) ^ s_mat / (p : ℝ)) ^ (N * N) := by
    have ht_ne : (t : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ t := (ZMod.natCast_eq_zero_iff t p).mp h0
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    let rStar (idx : Fin N × Fin N) : Fin p :=
      ⟨((((M idx).val : ZMod p) - (((A_x.getD idx.1.val []).getD idx.2.val false).toNat : ZMod p)) *
        (t : ZMod p)⁻¹).val, ZMod.val_lt _⟩
    have hiff (idx : Fin N × Fin N) (u : Fin s_mat → Bool) :
        (((A_x.getD idx.1.val []).getD idx.2.val false).toNat +
          t * (ofBits (List.ofFn u) % p)) % p = (M idx).val ↔
        ofBits (List.ofFn u) % p = (rStar idx).val := by
      set a := ((A_x.getD idx.1.val []).getD idx.2.val false).toNat
      set r := ofBits (List.ofFn u) % p
      have hr_lt : r < p := Nat.mod_lt _ hp_pos
      constructor
      · intro h
        have hcast : ((a + t * r : ℕ) : ZMod p) = ((M idx).val : ZMod p) := by
          rw [← ZMod.natCast_mod, h]
        push_cast at hcast
        have hsolve : (r : ZMod p) = (((M idx).val : ZMod p) - (a : ZMod p)) * (t : ZMod p)⁻¹ := by
          apply mul_right_cancel₀ ht_ne
          rw [mul_assoc, inv_mul_cancel₀ ht_ne, mul_one, mul_comm (r : ZMod p)]
          exact eq_sub_of_add_eq' hcast
        have hval := congrArg ZMod.val hsolve
        rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt] at hval
      · intro h
        have hcast : (r : ZMod p) = (((M idx).val : ZMod p) - (a : ZMod p)) * (t : ZMod p)⁻¹ := by
          rw [h]; dsimp only [rStar, a]; rw [ZMod.natCast_zmod_val]
        have heq : (a : ZMod p) + (t : ZMod p) * (r : ZMod p) = ((M idx).val : ZMod p) := by
          rw [hcast, mul_comm (t : ZMod p), mul_assoc, inv_mul_cancel₀ ht_ne, mul_one,
            add_sub_cancel]
        have hval := congrArg ZMod.val heq
        rw [← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (M idx).2] at hval
        exact hval
    have hfilt :
        (univ.filter fun g : (Fin N × Fin N) → (Fin s_mat → Bool) ↦ projS2 g = M) =
          Fintype.piFinset fun idx : Fin N × Fin N ↦
            univ.filter fun u : Fin s_mat → Bool ↦
              ofBits (List.ofFn u) % p = (rStar idx).val := by
      ext g; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff]
      refine forall_congr' fun idx ↦ ?_
      simp only [projS2, Fin.ext_iff]
      exact hiff idx (g idx)
    rw [hfilt, Fintype.card_piFinset, Nat.cast_prod]
    have hone (idx : Fin N × Fin N) :
        (((univ : Finset (Fin s_mat → Bool)).filter fun u ↦
          ofBits (List.ofFn u) % p = (rStar idx).val).card : ℝ) ≤
        ((2 : ℝ) ^ s_mat / (p : ℝ)) * (1 + 1 / (4 * ((N * N : ℕ) : ℝ))) := by
      have hcard : (((univ : Finset (Fin s_mat → Bool)).filter fun u ↦
          ofBits (List.ofFn u) % p = (rStar idx).val).card : ℝ) ≤
          ((2 ^ s_mat / p : ℕ) : ℝ) + 1 := by
        exact_mod_cast hblock_card_le (rStar idx)
      have hdiv : ((2 ^ s_mat / p : ℕ) : ℝ) ≤ (2 : ℝ) ^ s_mat / (p : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        have : (2 ^ s_mat / p) * p ≤ 2 ^ s_mat := Nat.div_mul_le_self _ _
        exact_mod_cast this
      have hratio : (1 : ℝ) ≤ ((2 : ℝ) ^ s_mat / (p : ℝ)) * (1 / (4 * ((N * N : ℕ) : ℝ))) := by
        have hcast : (4 * (N * N) * p : ℝ) ≤ (2 : ℝ) ^ s_mat := by
          have : 4 * (N * N) * p ≤ 2 ^ s_mat := by simpa [sq] using hsmat
          exact_mod_cast this
        have hden : (0 : ℝ) < (p : ℝ) * (4 * ((N * N : ℕ) : ℝ)) := by positivity
        rw [mul_one_div, div_div, le_div_iff₀ hden]; push_cast; linarith
      linarith
    have hprod_le :
        ∏ idx : Fin N × Fin N,
            (((univ : Finset (Fin s_mat → Bool)).filter fun u ↦
              ofBits (List.ofFn u) % p = (rStar idx).val).card : ℝ) ≤
          (((2 : ℝ) ^ s_mat / (p : ℝ)) * (1 + 1 / (4 * ((N * N : ℕ) : ℝ)))) ^ (N * N) := by
      have hcard_prod : (univ : Finset (Fin N × Fin N)).card = N * N := by simp
      calc
        _ ≤ ∏ _idx : Fin N × Fin N,
              (((2 : ℝ) ^ s_mat / (p : ℝ)) * (1 + 1 / (4 * ((N * N : ℕ) : ℝ)))) := by
            gcongr with idx _
            exact hone idx
        _ = _ := by rw [Finset.prod_const, hcard_prod]
    rw [mul_pow] at hprod_le
    have htwo := one_add_div_pow_le_two hN2_pos
    have hmul_le := mul_le_mul_of_nonneg_left htwo
      (show (0 : ℝ) ≤ ((2 : ℝ) ^ s_mat / (p : ℝ)) ^ (N * N) by positivity)
    linarith
  -- 4. Count Stage-1 prime coins selecting `p_idx`.
  have hp_card_ge :
      ((2 : ℝ) ^ s_p) / (2 * (ps.length : ℝ)) ≤
        (((univ : Finset (Fin s_p → Bool)).filter fun u_p ↦
          ofBits (List.ofFn u_p) % ps.length = p_idx.val).card : ℝ) := by
    have hbij :
        ((univ : Finset (Fin s_p → Bool)).filter fun u_p ↦
            ofBits (List.ofFn u_p) % ps.length = p_idx.val).card =
          ((univ : Finset (Fin (2 ^ s_p))).filter fun k ↦ k.val % ps.length = p_idx.val).card := by
      refine Finset.card_bij (fun u _ ↦ BitString.equivFin s_p u)
        (fun u hu ↦ by
          rw [mem_filter] at hu ⊢
          exact ⟨mem_univ _, by rw [← Turing.MultiTapeTM.ofBits_ofFn]; exact hu.2⟩)
        (fun _ _ _ _ h ↦ (BitString.equivFin s_p).injective h)
        (fun k hk ↦ ⟨(BitString.equivFin s_p).symm k, by
          rw [mem_filter] at hk ⊢
          refine ⟨mem_univ _, ?_⟩
          rw [Turing.MultiTapeTM.ofBits_ofFn, Equiv.apply_symm_apply]; exact hk.2,
          Equiv.apply_symm_apply _ _⟩)
    rw [hbij]
    have hge_nat : 2 ^ s_p / ps.length ≤
        ((univ : Finset (Fin (2 ^ s_p))).filter fun k ↦ k.val % ps.length = p_idx.val).card :=
      card_mod_ge hrp_pos p_idx.2
    have hge_real : ((2 ^ s_p / ps.length : ℕ) : ℝ) ≤
        (((univ : Finset (Fin (2 ^ s_p))).filter fun k ↦ k.val % ps.length = p_idx.val).card :
          ℝ) := by exact_mod_cast hge_nat
    have hdm := Nat.div_add_mod (2 ^ s_p) ps.length
    have hlt : 2 ^ s_p % ps.length < ps.length := Nat.mod_lt _ hrp_pos
    have hle : 2 ^ s_p ≤ ps.length * (2 ^ s_p / ps.length) + ps.length := by omega
    have hleR : (2 : ℝ) ^ s_p ≤
      (ps.length : ℝ) * ((2 ^ s_p / ps.length : ℕ) : ℝ) + (ps.length : ℝ) := by
      exact_mod_cast hle
    have hspR : 2 * (ps.length : ℝ) ≤ (2 : ℝ) ^ s_p := by exact_mod_cast hsp
    have hdiv_ge : (2 : ℝ) ^ s_p / (2 * (ps.length : ℝ)) ≤ ((2 ^ s_p / ps.length : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact hdiv_ge.trans hge_real
  -- 5. Combine via fiberwise summation over `M : Fin N × Fin N → Fin p`.
  have hS2_sum :
      ∑ c_R : Fin (N * N * s_mat) → Bool,
          F p (stage2Mat N p A_x t (decMatOnly N p s_mat (List.ofFn c_R))) ≤
        ∑ M : (Fin N × Fin N) → Fin p,
          (2 * ((2 : ℝ) ^ s_mat / (p : ℝ)) ^ (N * N)) * F p (tableOfFin M) := by
    rw [← Equiv.sum_comp (matBlocksEquiv N s_mat).symm]
    simp_rw [hS2_eq, Equiv.apply_symm_apply]
    rw [← Finset.sum_fiberwise_of_maps_to (g := projS2) (t := univ) (fun _ _ ↦ mem_univ _)]
    refine Finset.sum_le_sum fun M _ ↦ ?_
    have hconst :
        ∑ g ∈ univ.filter (fun g ↦ projS2 g = M), F p (tableOfFin (projS2 g)) =
          ((univ.filter (fun g ↦ projS2 g = M)).card : ℝ) * F p (tableOfFin M) := by
      rw [Finset.sum_congr rfl fun g hg ↦ by rw [(mem_filter.mp hg).2], Finset.sum_const,
        nsmul_eq_mul]
    rw [hconst]
    exact mul_le_mul_of_nonneg_right (hS2_fiber M) (hF p _)
  have hS1_sum :
      ((2 : ℝ) ^ s_p / (2 * (ps.length : ℝ))) *
          ∑ M : (Fin N × Fin N) → Fin p,
            (((1 : ℝ) / 2) * ((2 : ℝ) ^ s_mat / (p : ℝ)) ^ (N * N)) * F p (tableOfFin M) ≤
        ∑ c_pm : Fin (s_p + N * N * s_mat) → Bool,
          let q := decCoinPrime ps s_p (List.ofFn c_pm)
          F q (decCoinMat N q s_p s_mat (List.ofFn c_pm)) := by
    rw [← Equiv.sum_comp (splitPM_equiv s_p (N * N * s_mat)).symm, Fintype.sum_prod_type]
    have hofFn_split (u_p : Fin s_p → Bool) (u_m : Fin (N * N * s_mat) → Bool) :
        List.ofFn ((splitPM_equiv s_p (N * N * s_mat)).symm (u_p, u_m)) =
          List.ofFn u_p ++ List.ofFn u_m := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      rw [List.getElem_ofFn]; dsimp only [splitPM_equiv, Equiv.coe_fn_symm_mk]
      by_cases h : i < s_p
      · rw [dite_eq_left h, List.getElem_append_left (by simp [h]), List.getElem_ofFn]
      · rw [dite_eq_right h, List.getElem_append_right (by simp; omega)]
        simp only [List.length_ofFn, List.getElem_ofFn]
    simp_rw [hofFn_split]
    have hsub_u :
        (∑ u_p ∈ univ.filter (fun u_p : Fin s_p → Bool ↦
            ofBits (List.ofFn u_p) % ps.length = p_idx.val),
          ∑ u_m : Fin (N * N * s_mat) → Bool,
            let q := decCoinPrime ps s_p (List.ofFn u_p ++ List.ofFn u_m)
            F q (decCoinMat N q s_p s_mat (List.ofFn u_p ++ List.ofFn u_m))) ≤
        (∑ u_p : Fin s_p → Bool,
          ∑ u_m : Fin (N * N * s_mat) → Bool,
            let q := decCoinPrime ps s_p (List.ofFn u_p ++ List.ofFn u_m)
            F q (decCoinMat N q s_p s_mat (List.ofFn u_p ++ List.ofFn u_m))) :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ hF _ _
    refine le_trans ?_ hsub_u
    have hterm_u (u_p : Fin s_p → Bool)
        (hu : u_p ∈ univ.filter fun u_p : Fin s_p → Bool ↦
          ofBits (List.ofFn u_p) % ps.length = p_idx.val) :
        ∑ M : (Fin N × Fin N) → Fin p,
            (((1 : ℝ) / 2) * ((2 : ℝ) ^ s_mat / (p : ℝ)) ^ (N * N)) * F p (tableOfFin M) ≤
          ∑ u_m : Fin (N * N * s_mat) → Bool,
            let q := decCoinPrime ps s_p (List.ofFn u_p ++ List.ofFn u_m)
            F q (decCoinMat N q s_p s_mat (List.ofFn u_p ++ List.ofFn u_m)) := by
      have hq_eq (u_m : Fin (N * N * s_mat) → Bool) :
          decCoinPrime ps s_p (List.ofFn u_p ++ List.ofFn u_m) = p := by
        rw [decCoinPrime_append_left (List.length_ofFn (f := u_p)), (mem_filter.mp hu).2,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem p_idx.2, Option.getD_some]
      have hmat_eq (u_m : Fin (N * N * s_mat) → Bool) :
          decCoinMat N p s_p s_mat (List.ofFn u_p ++ List.ofFn u_m) =
            decMatOnly N p s_mat (List.ofFn u_m) :=
        decCoinMat_append_eq_decMatOnly N p s_p s_mat (List.length_ofFn (f := u_p))
      have hrhs :
          (∑ u_m : Fin (N * N * s_mat) → Bool,
            let q := decCoinPrime ps s_p (List.ofFn u_p ++ List.ofFn u_m)
            F q (decCoinMat N q s_p s_mat (List.ofFn u_p ++ List.ofFn u_m))) =
          ∑ M : (Fin N × Fin N) → Fin p,
            ((univ.filter fun g : (Fin N × Fin N) → (Fin s_mat → Bool) ↦
              projS1 g = M).card : ℝ) * F p (tableOfFin M) := by
        simp_rw [hq_eq, hmat_eq]
        rw [← Equiv.sum_comp (matBlocksEquiv N s_mat).symm]
        simp_rw [hS1_eq, Equiv.apply_symm_apply]
        rw [← Finset.sum_fiberwise_of_maps_to (g := projS1) (t := univ) (fun _ _ ↦ mem_univ _)]
        refine Finset.sum_congr rfl fun M _ ↦ ?_
        rw [Finset.sum_congr rfl fun g hg ↦ by rw [(mem_filter.mp hg).2], Finset.sum_const,
          nsmul_eq_mul]
      rw [hrhs]
      exact Finset.sum_le_sum fun M _ ↦ mul_le_mul_of_nonneg_right (hS1_fiber M) (hF p _)
    calc
      ((2 : ℝ) ^ s_p / (2 * (ps.length : ℝ))) *
          ∑ M : (Fin N × Fin N) → Fin p,
            (((1 : ℝ) / 2) * ((2 : ℝ) ^ s_mat / (p : ℝ)) ^ (N * N)) * F p (tableOfFin M)
        ≤ (((univ : Finset (Fin s_p → Bool)).filter fun u_p ↦
            ofBits (List.ofFn u_p) % ps.length = p_idx.val).card : ℝ) *
          ∑ M : (Fin N × Fin N) → Fin p,
            (((1 : ℝ) / 2) * ((2 : ℝ) ^ s_mat / (p : ℝ)) ^ (N * N)) * F p (tableOfFin M) :=
          mul_le_mul_of_nonneg_right hp_card_ge
            (Finset.sum_nonneg fun M _ ↦ mul_nonneg (by positivity) (hF p _))
      _ = ∑ _u_p ∈ univ.filter (fun u_p : Fin s_p → Bool ↦
            ofBits (List.ofFn u_p) % ps.length = p_idx.val),
          ∑ M : (Fin N × Fin N) → Fin p,
            (((1 : ℝ) / 2) * ((2 : ℝ) ^ s_mat / (p : ℝ)) ^ (N * N)) * F p (tableOfFin M) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun u_p hu ↦ hterm_u u_p hu
  -- 6. Algebraically compare LHS and RHS.
  set S_F : ℝ := ∑ M : (Fin N × Fin N) → Fin p,
    ((2 : ℝ) ^ s_mat / (p : ℝ)) ^ (N * N) * F p (tableOfFin M)
  have hS2_eq_S :
      ∑ M : (Fin N × Fin N) → Fin p,
        (2 * ((2 : ℝ) ^ s_mat / (p : ℝ)) ^ (N * N)) * F p (tableOfFin M) = 2 * S_F := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hS1_eq_S :
      ∑ M : (Fin N × Fin N) → Fin p,
        (((1 : ℝ) / 2) * ((2 : ℝ) ^ s_mat / (p : ℝ)) ^ (N * N)) * F p (tableOfFin M) =
      (1 / 2) * S_F := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hS2_eq_S] at hS2_sum
  rw [hS1_eq_S] at hS1_sum
  have h2sp_ne : (2 : ℝ) ^ s_p ≠ 0 := by positivity
  have hrp_ne : (ps.length : ℝ) ≠ 0 := by positivity
  have h2sm_ne : (2 : ℝ) ^ (N * N * s_mat) ≠ 0 := by positivity
  calc
    ((2 : ℝ) ^ (N * N * s_mat))⁻¹ *
        ∑ c_R : Fin (N * N * s_mat) → Bool,
          F p (stage2Mat N p A_x t (decMatOnly N p s_mat (List.ofFn c_R)))
      ≤ ((2 : ℝ) ^ (N * N * s_mat))⁻¹ * (2 * S_F) :=
        mul_le_mul_of_nonneg_left hS2_sum (by positivity)
    _ = (8 * (ps.length : ℝ)) *
          (((2 : ℝ) ^ (s_p + N * N * s_mat))⁻¹ *
            (((2 : ℝ) ^ s_p / (2 * (ps.length : ℝ))) * ((1 / 2) * S_F))) := by
        rw [pow_add]; field_simp [h2sp_ne, hrp_ne, h2sm_ne]; ring
    _ ≤ (8 * (ps.length : ℝ)) *
          (((2 : ℝ) ^ (s_p + N * N * s_mat))⁻¹ *
            ∑ c_pm : Fin (s_p + N * N * s_mat) → Bool,
              let q := decCoinPrime ps s_p (List.ofFn c_pm)
              F q (decCoinMat N q s_p s_mat (List.ofFn c_pm))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS1_sum (by positivity))
          (by positivity)

/-! ### 4. Mixed-state `YQP*` soundness lifting from pure-state additive bounds -/

/-- Lift a per-pure-state additive soundness inequality
`‖stage1AcceptMapAt n x ψ‖ ^ 2 - ε * ‖stage1AcceptMapAt n x ψ‖ ≤ jointProbAt n x b (pureState ψ)`
(with `4 * ε ≤ 1 / 10`) to mixed-state conditional soundness `9 / 10 ≤ condOutProbAt n x b ρ`
whenever `1 / 10 ≤ advProbAt n x ρ`. -/
theorem condOutProbAt_ge_nine_tenths_of_pure_bounds (Y : TwoStageQuantumFamily) (n : ℕ)
    (x : List Bool) (b : Bool) {ε : ℝ} (hε0 : 0 ≤ ε) (hε_le : 4 * ε ≤ 1 / 10)
    (hpure : ∀ ψ : Qubits (Y.adviceLength n), ‖ψ‖ = 1 →
      ‖Y.stage1AcceptMapAt n x ψ‖ ^ 2 - ε * ‖Y.stage1AcceptMapAt n x ψ‖ ≤
        Y.jointProbAt n x b (pureState ψ))
    {ρ : Matrix (Fin (Y.adviceLength n) → Bool) (Fin (Y.adviceLength n) → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) (hadv : 1 / 10 ≤ Y.advProbAt n x ρ) :
    9 / 10 ≤ Y.condOutProbAt n x b ρ := by
  obtain ⟨w, B, hw, hsum, rfl⟩ := exists_convex_pureState_of_isDensityMatrix hρ
  set adv := Y.advProbAt n x (∑ i, (w i : ℂ) • pureState (B i))
  have hadv_pos : 0 < adv := by linarith
  have hadv_eq : adv = ∑ i, w i * ‖Y.stage1AcceptMapAt n x (B i)‖ ^ 2 := by
    dsimp only [adv]
    rw [Y.advProbAt_sum_real]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Y.advProbAt_eq_norm_stage1AcceptMapAt_sq]
  have hjoint_ge :
      adv - ε * ∑ i, w i * ‖Y.stage1AcceptMapAt n x (B i)‖ ≤
        Y.jointProbAt n x b (∑ i, (w i : ℂ) • pureState (B i)) := by
    rw [Y.jointProbAt_sum_real, hadv_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := hpure (B i) (B.orthonormal.1 i)
    have hwi := hw i
    nlinarith
  have hcs : (∑ i, w i * ‖Y.stage1AcceptMapAt n x (B i)‖) ≤ Real.sqrt adv := by
    have hsq := weighted_sum_mul_sqrt_le univ w (fun _ ↦ 1)
      (fun i ↦ ‖Y.stage1AcceptMapAt n x (B i)‖ ^ 2) (fun i _ ↦ hw i) (fun _ _ ↦ sq_nonneg _)
    have hlhs :
        (∑ i, w i * 1 * Real.sqrt (‖Y.stage1AcceptMapAt n x (B i)‖ ^ 2)) =
          ∑ i, w i * ‖Y.stage1AcceptMapAt n x (B i)‖ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_one, Real.sqrt_sq (norm_nonneg _)]
    have hrhs1 : (∑ i, w i * (1 : ℝ) ^ 2) = 1 := by simpa using hsum
    rw [hlhs, hrhs1, one_mul, ← hadv_eq] at hsq
    exact Real.le_sqrt_of_sq_le hsq
  have hsqrt_le : Real.sqrt adv ≤ 4 * adv := by
    have hsq : adv ≤ (4 * adv) ^ 2 := by nlinarith
    exact (Real.sqrt_le_iff).mpr ⟨by linarith, hsq⟩
  rw [Y.le_condOutProbAt_iff hadv_pos]
  change (9 / 10 : ℝ) * adv ≤ Y.jointProbAt n x b (∑ i, (w i : ℂ) • pureState (B i))
  nlinarith

end Papers.arxiv_2403_09994
