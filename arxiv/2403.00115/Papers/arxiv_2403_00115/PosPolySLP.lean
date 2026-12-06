module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser, Julian Dörfler, Gorav
   Jindal, "PosSLP and Sum of Squares", arXiv:2403.00115v1, https://arxiv.org/abs/2403.00115v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2403_00115.Defs
public import Papers.arxiv_2403_00115.PolySLPConstruct
public import Papers.arxiv_2403_00115.RealPosPoly
public import Papers.arxiv_2403_00115.SLPConstruct

import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Foundations.NumberTheory.PrimeCounting
import CslibFrontier.Logics.Propositional.CNF.Compact
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.ModEq
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `coNP`-Hardness of `PosPolySLP` (§4.1)

Formalization of Section 4.1 of *PosSLP and Sum of Squares* (`arXiv:2403.00115`):

- Unary odd-prime generator `oddPrimesList`.
- `perrucciSabiaSLP` and `perrucciSabiaSLP_spec` (`thm:pmwsmallcircuit`, Perrucci–Sabia 2007):
  polynomial-time construction of a `PolySLP` computing a sum-of-squares polynomial `P_M(W)`
  that has a real root if and only if the CNF formula `W` is satisfiable.
- `posPolySLP_coNPHard` (`thm:pospolyslpsonphard`): `PosPolySLP` is `coNP`-hard under
  polynomial-time many-one reductions.
-/

public section

namespace Papers.arxiv_2403_00115

open Cslib.Complexity Cslib.Logic.PL Polynomial Turing.MultiTapeTM
open PolySLP (encPolySLP)

/-! ### Unary Odd-Prime Generator (`oddPrimesList`) -/

/-- Simple trial-division primality test for unary integers. -/
def isPrimeSmall (q : ℕ) : Bool :=
  decide (2 ≤ q) && (List.range q).all fun d => decide (d < 2) || decide (q % d ≠ 0)

private theorem isPrimeSmall_eq_true_iff (q : ℕ) : isPrimeSmall q = true ↔ q.Prime := by
  simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, ne_eq]
  rw [Nat.prime_def_lt]
  constructor
  · rintro ⟨hq2, hall⟩
    refine ⟨hq2, fun d hd hdvd => ?_⟩
    rcases hall d hd with hlt | hmod
    · have : d = 0 ∨ d = 1 := by omega
      rcases this with rfl | rfl
      · simp at hdvd; omega
      · rfl
    · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) hmod
  · rintro ⟨hq2, hdiv⟩
    refine ⟨hq2, fun d hd => ?_⟩
    by_cases h2 : d < 2
    · exact Or.inl h2
    · right
      intro hmod
      have hd1 := hdiv d hd (Nat.dvd_of_mod_eq_zero hmod)
      omega

/-- Generate the first `n` odd primes `3, 5, 7, ...` (in unary, bounded by `(n+2)(2n+8)`). -/
def oddPrimesList (n : ℕ) : List ℕ :=
  let B := (n + 2) * (2 * (n + 2) + 4)
  ((List.range (B + 1)).filter fun q => decide (3 ≤ q) && isPrimeSmall q).take n

private theorem oddPrimesList_spec (n : ℕ) :
    (oddPrimesList n).length = n ∧
    (∀ p ∈ oddPrimesList n, p.Prime ∧ 3 ≤ p ∧ p ≤ (n + 2) * (2 * (n + 2) + 4)) ∧
    (oddPrimesList n).Pairwise (· < ·) := by
  let B := (n + 2) * (2 * (n + 2) + 4)
  let raw := (List.range (B + 1)).filter fun q => decide (3 ≤ q) && isPrimeSmall q
  have hmem : ∀ q, q ∈ raw ↔ q ≤ B ∧ q.Prime ∧ 3 ≤ q := fun q => by
    simp only [raw, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      isPrimeSmall_eq_true_iff]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨by omega, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨by omega, h3, h2⟩⟩
  have hpair_raw : raw.Pairwise (· < ·) :=
    (List.pairwise_lt_range).filter _
  have hnodup_raw : raw.Nodup := hpair_raw.imp (fun h => ne_of_lt h)
  have hlen_ge : n ≤ raw.length := by
    have hlog : Nat.log 2 (n + 2) ≤ n + 2 := Nat.log_le_self 2 (n + 2)
    have hB_ge : (n + 2) * (2 * Nat.log 2 (n + 2) + 4) ≤ B := by
      dsimp only [B]; exact Nat.mul_le_mul_left _ (by omega)
    have hcard := (Nat.le_card_primesLE_mul_log (n + 1)).trans
      (Finset.card_le_card (Nat.primesLE_mono hB_ge))
    have hsub : (Nat.primesLE B).erase 2 ⊆ raw.toFinset := by
      intro q hq
      rw [Finset.mem_erase, Nat.mem_primesLE] at hq
      rw [List.mem_toFinset, hmem]
      exact ⟨hq.2.1, hq.2.2, by have := hq.2.2.two_le; omega⟩
    have hcard_er : n ≤ ((Nat.primesLE B).erase 2).card := by
      have := Finset.card_erase_le (s := Nat.primesLE B) (a := 2)
      have hsub1 : (Nat.primesLE B).card - 1 ≤ ((Nat.primesLE B).erase 2).card :=
        Finset.pred_card_le_card_erase
      omega
    have hle_toF : ((Nat.primesLE B).erase 2).card ≤ raw.toFinset.card := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnodup_raw] at hle_toF
    exact hcard_er.trans hle_toF
  refine ⟨by
      dsimp only [oddPrimesList]; rw [List.length_take]; exact Nat.min_eq_left hlen_ge, ?_, ?_⟩
  · intro p hp
    have hraw := List.mem_of_mem_take hp
    have ⟨h1, h2, h3⟩ := (hmem p).mp hraw
    exact ⟨h2, h3, h1⟩
  · exact hpair_raw.sublist (List.take_sublist n raw)

@[fun_prop]
private theorem computableInPolyTime_isPrimeSmall :
    ComputableInPolyTime isPrimeSmall encUnary encBool := by
  have h2 : ComputableInPolyTime (fun q : ℕ => decide (2 ≤ q)) encUnary encBool :=
    (ComputableInPolyTime.const 2).binary_le' ComputableInPolyTime.unary_to_binary
  have hpred : ComputableInPolyTime
      (fun p : ℕ × ℕ => decide (p.2 < 2) || decide (p.1 % p.2 ≠ 0))
      (encPair encUnary encUnary) encBool := by
    have hq := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.fst encUnary encUnary)
    have hd := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd encUnary encUnary)
    have hlt2 := hd.binary_lt' (ComputableInPolyTime.const 2)
    have hmodpos : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 % p.2 ≠ 0))
        (encPair encUnary encUnary) encBool :=
      (ComputableInPolyTime.binary_pos.comp (hq.binary_mod' hd)).of_enc_eq fun p =>
        congrArg encBool (by
          simp only [Function.comp_apply, Nat.pos_iff_ne_zero])
    exact hlt2.bool_or' hmodpos
  exact h2.bool_and' (ComputableInPolyTime.allWithInput ComputableInPolyTime.range hpred)

@[fun_prop]
private theorem computableInPolyTime_oddPrimesList :
    ComputableInPolyTime oddPrimesList encUnary (encList encUnary) := by
  have hB : ComputableInPolyTime (fun n : ℕ => (n + 2) * (2 * (n + 2) + 4) + 1)
      encUnary encUnary := by
    have hn2 := ComputableInPolyTime.unary_add' ComputableInPolyTime.id'
      (ComputableInPolyTime.const 2)
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' hn2
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn2)
          (ComputableInPolyTime.const 4)))
      (ComputableInPolyTime.const 1)
  have htest : ComputableInPolyTime (fun q : ℕ => decide (3 ≤ q) && isPrimeSmall q)
      encUnary encBool :=
    ((ComputableInPolyTime.const 3).binary_le' ComputableInPolyTime.unary_to_binary).bool_and'
      computableInPolyTime_isPrimeSmall
  have hfilt := (ComputableInPolyTime.filter htest).comp (ComputableInPolyTime.range.comp hB)
  exact ComputableInPolyTime.listTakeWithInput hfilt ComputableInPolyTime.id'

/-! ### Perrucci–Sabia Polynomial SLP (`thm:pmwsmallcircuit`) -/

/-- Compute `T_{∏_{k ∈ ps, k ≠ j} p_k}(X)` as a `PolySLP`. -/
def chebCofactorSLP (ps : List ℕ) (j : ℕ) : PolySLP :=
  (ps.eraseIdx j).foldl (fun acc p => PolySLP.chebyshevT p acc) PolySLP.varX

/-- Compute the literal polynomial `L_M(v, pol)` for a compact formula with prime list `ps`:
- `pol = true` (positive literal): `D_{(p_v - 1)/2}(T_{M / p_v}(X))`
- `pol = false` (negative literal): `T_{M / p_v}(X) - 1`. -/
def literalPolySLP (ps : List ℕ) (lit : Literal ℕ) : PolySLP :=
  let Y := chebCofactorSLP ps lit.1
  if lit.2 then PolySLP.dirichlet ((ps.getD lit.1 3 - 1) / 2) Y
  else PolySLP.sub Y PolySLP.one

/-- Clause polynomial `F_M(C) = ∏_{l ∈ C} L_M(l)`. -/
def clausePolySLP (ps : List ℕ) (c : Clause ℕ) : PolySLP :=
  c.foldl (fun acc lit => PolySLP.combine .mul acc (literalPolySLP ps lit)) PolySLP.one

/-- Perrucci–Sabia sum-of-squares polynomial SLP `P_M(φ)`:
`(T_M(X) - 1)^2 + ∑_{C ∈ φ.compact} (F_M(C))^2`. -/
def perrucciSabiaSLP (φ : CNF ℕ) : PolySLP :=
  let φc := φ.compact
  let n := max φ.vars.length 1
  let ps := oddPrimesList n
  let TM := PolySLP.chebyshevT (ps.headD 3) (chebCofactorSLP ps 0)
  let base := (PolySLP.sub TM PolySLP.one).sq
  φc.foldl (fun acc c => PolySLP.combine .add acc (clausePolySLP ps c).sq) base

private theorem eval_chebCofactorSLP (ps : List ℕ) (j : ℕ) :
    (chebCofactorSLP ps j).eval = Chebyshev.T ℤ (((ps.eraseIdx j).prod : ℕ) : ℤ) := by
  have hgen : ∀ (l : List ℕ) (P : PolySLP) (m : ℕ),
      P.eval = Chebyshev.T ℤ (m : ℤ) →
      (l.foldl (fun acc p => PolySLP.chebyshevT p acc) P).eval =
        Chebyshev.T ℤ (((m * l.prod : ℕ) : ℤ)) := by
    intro l
    induction l with
    | nil => intro P m hm; simpa using hm
    | cons p ps ih =>
      intro P m hm
      simp only [List.foldl_cons, List.prod_cons]
      have h1 : (PolySLP.chebyshevT p P).eval = Chebyshev.T ℤ (((m * p : ℕ) : ℤ)) := by
        rw [PolySLP.eval_chebyshevT, hm, ← Chebyshev.T_mul, mul_comm (p : ℤ) (m : ℤ)]
        push_cast; rfl
      have h2 := ih (PolySLP.chebyshevT p P) (m * p) h1
      rwa [mul_assoc] at h2
  have h := hgen (ps.eraseIdx j) PolySLP.varX 1 (by simp [Chebyshev.T_one])
  rw [one_mul] at h
  exact h

/-- Chinese Remainder Theorem over a list of pairwise coprime positive moduli: given residues
`r : ℕ → ℕ`, there exists `k : ℕ` with `k ≡ r j [MOD ps[j]]` for all `j < ps.length`. -/
private theorem exists_crt_list :
    ∀ (ps : List ℕ) (rs : List ℕ), ps.Pairwise Nat.Coprime → (hlen : ps.length = rs.length) →
      ∃ k : ℕ, ∀ j (hj : j < ps.length), k ≡ rs[j]'(hlen ▸ hj) [MOD ps[j]] := by
  intro ps
  induction ps with
  | nil => intro rs _ _; exact ⟨0, fun j hj => by simp at hj⟩
  | cons p ps ih =>
    intro rs hcop hlen
    cases rs with
    | nil => simp at hlen
    | cons r rs =>
      simp only [List.pairwise_cons] at hcop
      obtain ⟨k', hk'⟩ := ih rs hcop.2 (by simp at hlen; omega)
      have hcop_prod : Nat.Coprime p ps.prod := by
        have haux : ∀ l : List ℕ, (∀ q ∈ l, Nat.Coprime p q) → Nat.Coprime p l.prod := by
          intro l; induction l with
          | nil => intro _; exact Nat.coprime_one_right p
          | cons q qs ihq =>
            intro h
            rw [List.prod_cons]
            exact (h q (List.mem_cons_self ..)).mul_right
              (ihq fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
        exact haux ps hcop.1
      let k := (Nat.chineseRemainder hcop_prod r k').val
      have hk1 : k ≡ r [MOD p] := (Nat.chineseRemainder hcop_prod r k').property.1
      have hk2 : k ≡ k' [MOD ps.prod] := (Nat.chineseRemainder hcop_prod r k').property.2
      refine ⟨k, fun j hj => ?_⟩
      cases j with
      | zero => simpa using hk1
      | succ j =>
        have hj' : j < ps.length := by simp at hj; omega
        have hdvd : ps[j] ∣ ps.prod := List.dvd_prod (List.getElem_mem hj')
        exact (hk2.of_dvd hdvd).trans (hk' j hj')

/-- **Theorem (`thm:pmwsmallcircuit`, Perrucci–Sabia 2007)**:
1. `P_M(φ)` is a sum of squares of real polynomials, hence nonnegative on all of `ℝ`.
2. `P_M(φ)` has a real root if and only if `φ` is satisfiable. -/
theorem perrucciSabiaSLP_spec (φ : CNF ℕ) :
    (∀ x : ℝ, 0 ≤ aeval x (perrucciSabiaSLP φ).eval) ∧
    ((∃ x : ℝ, aeval x (perrucciSabiaSLP φ).eval = 0) ↔ φ.Satisfiable) := by
  set φc := φ.compact
  set n := max φ.vars.length 1
  set ps := oddPrimesList n
  obtain ⟨hps_len, hps_prop, hps_lt⟩ := oddPrimesList_spec n
  have hps_len' : ps.length = n := hps_len
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set M : ℕ := ps.prod
  have hM_pos : 0 < M := List.prod_pos fun p hp => (hps_prop p hp).1.pos
  -- Evaluate `perrucciSabiaSLP φ` as `(T_M(X) - 1)^2 + ∑_{c ∈ φc} (clausePolySLP ps c).eval ^ 2`.
  have heval_fold : ∀ (l : CNF ℕ) (acc : PolySLP),
      (l.foldl (fun a c => PolySLP.combine .add a (clausePolySLP ps c).sq) acc).eval =
        acc.eval + (l.map fun c => (clausePolySLP ps c).eval ^ 2).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons c cs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, PolySLP.eval_combine,
        SLPOp.eval_add, PolySLP.eval_sq]
      ring
  have hTM_eval : (PolySLP.chebyshevT (ps.headD 3) (chebCofactorSLP ps 0)).eval =
      Chebyshev.T ℤ (M : ℤ) := by
    rw [PolySLP.eval_chebyshevT, eval_chebCofactorSLP, ← Chebyshev.T_mul]
    cases hps : ps with
    | nil => rw [hps] at hps_len'; simp at hps_len'; omega
    | cons p₀ rest =>
      simp only [M, hps, List.headD_cons, List.eraseIdx_zero, List.tail_cons, List.prod_cons]
      push_cast; rfl
  have hP_eval : (perrucciSabiaSLP φ).eval =
      (Chebyshev.T ℤ (M : ℤ) - 1) ^ 2 + (φc.map fun c => (clausePolySLP ps c).eval ^ 2).sum := by
    unfold perrucciSabiaSLP
    dsimp only [φc, n, ps]
    rw [heval_fold, PolySLP.eval_sq, PolySLP.eval_sub, hTM_eval, PolySLP.eval_one]
  -- Evaluate `clausePolySLP ps c` as `∏_{l ∈ c} (literalPolySLP ps l).eval`.
  have hclause_eval : ∀ c : Clause ℕ,
      (clausePolySLP ps c).eval = (c.map fun l => (literalPolySLP ps l).eval).prod := by
    intro c
    have hgen : ∀ (l : Clause ℕ) (acc : PolySLP),
        (l.foldl (fun a lit => PolySLP.combine .mul a (literalPolySLP ps lit)) acc).eval =
          acc.eval * (l.map fun lit => (literalPolySLP ps lit).eval).prod := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons lit ls ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, PolySLP.eval_combine,
          SLPOp.eval_mul]
        ring
    simpa [clausePolySLP] using hgen c PolySLP.one
  have hnonneg : ∀ x : ℝ, 0 ≤ aeval x (perrucciSabiaSLP φ).eval := by
    intro x
    rw [hP_eval, map_add, map_pow, map_list_sum]
    refine add_nonneg (sq_nonneg _) ?_
    refine List.sum_nonneg ?_
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    rw [List.mem_map] at hp
    obtain ⟨c, _, rfl⟩ := hp
    rw [map_pow]; exact sq_nonneg _
  refine ⟨hnonneg, ?_⟩
  rw [← CNF.satisfiable_compact]
  -- Helper relating `aeval x (Chebyshev.T ℤ m)` and `(Chebyshev.T ℝ m).eval x`.
  have hT_map : ∀ (m : ℤ) (x : ℝ), aeval x (Chebyshev.T ℤ m) = (Chebyshev.T ℝ m).eval x := by
    intro m x
    have h1 : (Chebyshev.T ℤ m).map (Int.castRingHom ℝ) = Chebyshev.T ℝ m := by
      simp [Chebyshev.map_T]
    rw [aeval_def, eval₂_eq_eval_map]; exact congrArg (eval x) h1
  -- Helper: for `v < n`, `p_v * (ps.eraseIdx v).prod = M`.
  have hprod_erase : ∀ v (hv : v < n), ps[v]'(by omega) * (ps.eraseIdx v).prod = M := by
    intro v hv
    have haux : ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length),
        l[i] * (l.eraseIdx i).prod = l.prod := by
      intro l; induction l with
      | nil => intro i hi; simp at hi
      | cons a as ih =>
        intro i hi
        cases i with
        | zero => simp
        | succ i =>
          simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ, List.prod_cons]
          have := ih i (by simp at hi; omega)
          rw [← this]; ring
    exact haux ps v (by omega)
  -- Helper: vanishing of `literalPolySLP ps (v, pol)` at `x = cos(2 π k / M)` for `v < n`.
  have hlit_zero : ∀ (k : ℤ) (v : ℕ) (hv : v < n) (pol : Bool),
      aeval (Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ))) (literalPolySLP ps (v, pol)).eval = 0 ↔
        (decide (¬ (ps[v]'(by omega) : ℤ) ∣ k) == pol) = true := by
    intro k v hv pol
    set x := Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ))
    have hpv_prime : (ps[v]'(by omega)).Prime := (hps_prop _ (List.getElem_mem (by omega))).1
    have hpv_ge3 : 3 ≤ ps[v]'(by omega) := (hps_prop _ (List.getElem_mem (by omega))).2.1
    have hpv_odd : Odd (ps[v]'(by omega)) := hpv_prime.odd_of_ne_two (by omega)
    have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast hM_pos.ne'
    have hpv_ne : ((ps[v]'(by omega) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hpv_prime.pos.ne'
    have hYv : aeval x (chebCofactorSLP ps v).eval =
        Real.cos (2 * Real.pi * (k : ℝ) / (ps[v]'(by omega) : ℝ)) := by
      dsimp only [x]
      rw [eval_chebCofactorSLP, hT_map, Chebyshev.T_real_cos]
      congr 1
      have hMp : ((ps[v]'(by omega) : ℕ) : ℝ) * (((ps.eraseIdx v).prod : ℕ) : ℝ) = (M : ℝ) := by
        exact_mod_cast hprod_erase v hv
      have her_ne : (((ps.eraseIdx v).prod : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (List.prod_pos fun p hp =>
          (hps_prop p (List.mem_of_mem_eraseIdx hp)).1.pos).ne'
      rw [Int.cast_natCast, ← hMp]
      field_simp [hpv_ne, her_ne]
    have hcos_eq1 : aeval x (chebCofactorSLP ps v).eval = 1 ↔ (ps[v]'(by omega) : ℤ) ∣ k := by
      rw [hYv, Real.cos_eq_one_iff]
      constructor
      · rintro ⟨q, hq⟩
        have hqR : (q : ℝ) * (ps[v]'(by omega) : ℝ) = (k : ℝ) := by
          have hq' : (q : ℝ) * (2 * Real.pi) * (ps[v]'(by omega) : ℝ) = 2 * Real.pi * (k : ℝ) := by
            calc (q : ℝ) * (2 * Real.pi) * (ps[v]'(by omega) : ℝ)
                = (2 * Real.pi * (k : ℝ) / (ps[v]'(by omega) : ℝ)) * (ps[v]'(by omega) : ℝ) := by
                    rw [hq]
              _ = 2 * Real.pi * (k : ℝ) := div_mul_cancel₀ _ hpv_ne
          exact mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linear_combination hq')
        have hqZ : q * (ps[v]'(by omega) : ℤ) = k := by exact_mod_cast hqR
        exact ⟨q, by linarith⟩
      · rintro ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have hqR : (k : ℝ) = (ps[v]'(by omega) : ℝ) * (q : ℝ) := by exact_mod_cast hq
        rw [hqR]; field_simp [hpv_ne]
    cases pol with
    | false =>
      simp only [literalPolySLP, Bool.false_eq_true, ↓reduceIte, PolySLP.eval_sub, PolySLP.eval_one,
        map_sub, map_one, sub_eq_zero, beq_false, Bool.not_eq_true', decide_eq_false_iff_not,
        not_not]
      exact hcos_eq1
    | true =>
      simp only [literalPolySLP, ↓reduceIte, PolySLP.eval_dirichlet, beq_true, decide_eq_true_eq]
      have hgetv : ps.getD v 3 = ps[v]'(by omega) := List.getD_eq_getElem ps 3 (by omega)
      rw [hgetv]
      set r := (ps[v]'(by omega) - 1) / 2
      have h2r1 : 2 * r + 1 = ps[v]'(by omega) := by obtain ⟨t, ht⟩ := hpv_odd; omega
      have haeval_comp : aeval x ((dirichletPoly r).comp (chebCofactorSLP ps v).eval) =
          aeval (aeval x (chebCofactorSLP ps v).eval) (dirichletPoly r) := by
        rw [aeval_comp]
      rw [haeval_comp]
      have hfact := congrArg (aeval (aeval x (chebCofactorSLP ps v).eval)) (T_odd_sub_one_eq r)
      simp only [map_sub, map_one, map_mul, aeval_X, map_pow] at hfact
      have hT_top : aeval (aeval x (chebCofactorSLP ps v).eval)
          (Chebyshev.T ℤ ((2 * r + 1 : ℕ) : ℤ)) = 1 := by
        rw [h2r1, hT_map, hYv, Chebyshev.T_real_cos]
        have harg : (((ps[v]'(by omega) : ℕ) : ℤ) : ℝ) *
            (2 * Real.pi * (k : ℝ) / (ps[v]'(by omega) : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
          push_cast; field_simp [hpv_ne]
        rw [harg]
        exact (Real.cos_eq_one_iff _).mpr ⟨k, rfl⟩
      rw [hT_top, sub_self] at hfact
      constructor
      · intro hD0 hdvd
        have hY1 : aeval x (chebCofactorSLP ps v).eval = 1 := hcos_eq1.mpr hdvd
        rw [hY1] at hD0
        have h1 : aeval (1 : ℝ) (dirichletPoly r) = ((2 * r + 1 : ℤ) : ℝ) := by
          have hmap1 := (Polynomial.hom_eval₂ (dirichletPoly r) (RingHom.id ℤ)
            (Int.castRingHom ℝ) (1 : ℤ)).symm
          have hev : (dirichletPoly r).eval₂ (RingHom.id ℤ) (1 : ℤ) = (2 * r + 1 : ℤ) :=
            dirichletPoly_eval_one r
          rw [Polynomial.aeval_def]
          calc (dirichletPoly r).eval₂ (algebraMap ℤ ℝ) (1 : ℝ)
              = (dirichletPoly r).eval₂ ((Int.castRingHom ℝ).comp (RingHom.id ℤ))
                  ((Int.castRingHom ℝ) (1 : ℤ)) := by simp
            _ = (Int.castRingHom ℝ) ((dirichletPoly r).eval₂ (RingHom.id ℤ) (1 : ℤ)) := hmap1
            _ = ((2 * r + 1 : ℤ) : ℝ) := by rw [hev]; rfl
        rw [h1] at hD0
        have : ((2 * r + 1 : ℤ) : ℝ) ≠ 0 := by positivity
        exact this hD0
      · intro hndvd
        have hYne : aeval x (chebCofactorSLP ps v).eval - 1 ≠ 0 :=
          sub_ne_zero.mpr (mt hcos_eq1.mp hndvd)
        have hsq0 := (mul_eq_zero.mp hfact.symm).resolve_left hYne
        exact sq_eq_zero_iff.mp hsq0
  -- Now prove both directions of `(∃ x, aeval x P_M = 0) ↔ φc.Satisfiable`.
  constructor
  · rintro ⟨x, hx0⟩
    rw [hP_eval, map_add, map_pow, map_list_sum] at hx0
    have hsum_nn : 0 ≤ ((φc.map fun c => (clausePolySLP ps c).eval ^ 2).map (aeval x)).sum := by
      refine List.sum_nonneg fun y hy => ?_
      rw [List.mem_map] at hy; obtain ⟨p, hp, rfl⟩ := hy
      rw [List.mem_map] at hp; obtain ⟨c, _, rfl⟩ := hp
      rw [map_pow]; exact sq_nonneg _
    have hTM0 : aeval x (Chebyshev.T ℤ (M : ℤ) - 1) = 0 := by
      have : (aeval x (Chebyshev.T ℤ (M : ℤ) - 1)) ^ 2 = 0 := by
        linarith [sq_nonneg (aeval x (Chebyshev.T ℤ (M : ℤ) - 1))]
      exact sq_eq_zero_iff.mp this
    have hTM1 : (Chebyshev.T ℝ (M : ℤ)).eval x = 1 := by
      rw [map_sub, map_one, sub_eq_zero, hT_map] at hTM0; exact hTM0
    obtain ⟨k, rfl⟩ := (T_eval_eq_one_iff hM_pos x).mp hTM1
    have hclauses0 : ∀ c ∈ φc, aeval (Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ)))
        (clausePolySLP ps c).eval = 0 := by
      have hsum0 : ((φc.map fun c => (clausePolySLP ps c).eval ^ 2).map
          (aeval (Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ))))).sum = 0 := by
        linarith [sq_nonneg (aeval (Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ)))
          (Chebyshev.T ℤ (M : ℤ) - 1))]
      intro c hc
      have hsq0 : (aeval (Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ)))
          (clausePolySLP ps c).eval) ^ 2 = 0 := by
        have hmem : (aeval (Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ)))
            (clausePolySLP ps c).eval) ^ 2 ∈
            ((φc.map fun c => (clausePolySLP ps c).eval ^ 2).map
              (aeval (Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ))))) := by
          rw [List.mem_map]
          exact ⟨(clausePolySLP ps c).eval ^ 2, List.mem_map.mpr ⟨c, hc, rfl⟩, map_pow _ _ _⟩
        have hle := List.single_le_sum (fun y hy => by
          rw [List.mem_map] at hy; obtain ⟨p, hp, rfl⟩ := hy
          rw [List.mem_map] at hp; obtain ⟨c', _, rfl⟩ := hp
          rw [map_pow]; exact sq_nonneg _) _ hmem
        linarith [sq_nonneg (aeval (Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ)))
          (clausePolySLP ps c).eval)]
      exact sq_eq_zero_iff.mp hsq0
    refine ⟨fun v => if hv : v < n then decide (¬ (ps[v]'(by omega) : ℤ) ∣ k) else false, ?_⟩
    rw [CNF.eval, List.all_eq_true]
    intro c hc
    have hc0 := hclauses0 c hc
    rw [hclause_eval, map_list_prod, List.prod_eq_zero_iff] at hc0
    rw [List.mem_map] at hc0; obtain ⟨p, hp, hp0⟩ := hc0
    rw [List.mem_map] at hp; obtain ⟨lit, hlit, rfl⟩ := hp
    have hlit_lt : lit.1 < n := by
      have hv : lit.1 ∈ φc.vars := by
        simp only [CNF.vars, List.mem_map, List.mem_flatten]
        exact ⟨lit, ⟨c, hc, hlit⟩, rfl⟩
      exact (CNF.mem_vars_compact_lt φ hv).trans_le (le_max_left _ _)
    rw [Clause.eval, List.any_eq_true]
    refine ⟨lit, hlit, ?_⟩
    have hiff := (hlit_zero k lit.1 hlit_lt lit.2).mp hp0
    simpa [Literal.eval, hlit_lt] using hiff
  · rintro ⟨σ, hσ⟩
    have hcop : ps.Pairwise Nat.Coprime := by
      refine hps_lt.imp_of_mem fun {p q} hp hq hlt => ?_
      exact ((Nat.coprime_primes (hps_prop p hp).1 (hps_prop q hq).1).mpr (ne_of_lt hlt))
    let rs : List ℕ := (List.range n).map fun v => if σ v then 1 else 0
    obtain ⟨k, hk⟩ := exists_crt_list ps rs hcop (by simp [rs, hps_len'])
    let x : ℝ := Real.cos (2 * Real.pi * ((k : ℤ) : ℝ) / (M : ℝ))
    refine ⟨x, ?_⟩
    rw [hP_eval, map_add, map_pow, map_sub, map_one, hT_map,
      (T_eval_eq_one_iff hM_pos x).mpr ⟨(k : ℤ), rfl⟩, sub_self, zero_pow (by norm_num), zero_add,
      map_list_sum]
    refine List.sum_eq_zero fun y hy => ?_
    rw [List.mem_map] at hy; obtain ⟨p, hp, rfl⟩ := hy
    rw [List.mem_map] at hp; obtain ⟨c, hc, rfl⟩ := hp
    rw [map_pow, sq_eq_zero_iff, hclause_eval, map_list_prod, List.prod_eq_zero_iff]
    rw [CNF.eval, List.all_eq_true] at hσ
    have hc_true := hσ c hc
    rw [Clause.eval, List.any_eq_true] at hc_true
    obtain ⟨lit, hlit, hlit_true⟩ := hc_true
    have hlit_lt : lit.1 < n := by
      have hv : lit.1 ∈ φc.vars := by
        simp only [CNF.vars, List.mem_map, List.mem_flatten]
        exact ⟨lit, ⟨c, hc, hlit⟩, rfl⟩
      exact (CNF.mem_vars_compact_lt φ hv).trans_le (le_max_left _ _)
    rw [List.mem_map]
    refine ⟨(literalPolySLP ps lit).eval, List.mem_map.mpr ⟨lit, hlit, rfl⟩, ?_⟩
    rw [hlit_zero (k : ℤ) lit.1 hlit_lt lit.2]
    have hmod := hk lit.1 (by omega)
    simp only [rs, List.getElem_map, List.getElem_range] at hmod
    have hpv_ge3 : 3 ≤ ps[lit.1]'(by omega) := (hps_prop _ (List.getElem_mem (by omega))).2.1
    have hdiv_iff : ¬ ((ps[lit.1]'(by omega) : ℤ) ∣ (k : ℤ)) ↔ σ lit.1 = true := by
      rw [Int.natCast_dvd_natCast]
      cases hσv : σ lit.1 with
      | false =>
        simp only [hσv, Bool.false_eq_true, ↓reduceIte, iff_false, not_not] at hmod ⊢
        exact Nat.dvd_of_mod_eq_zero (by rw [Nat.ModEq] at hmod; simpa using hmod)
      | true =>
        simp only [hσv, ↓reduceIte, iff_true] at hmod ⊢
        intro hdvd
        have h0 := Nat.mod_eq_zero_of_dvd hdvd
        rw [Nat.ModEq, h0, Nat.mod_eq_of_lt (by omega)] at hmod
        omega
    have hdec : decide (¬ ((ps[lit.1]'(by omega) : ℤ) ∣ (k : ℤ))) = σ lit.1 := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact hdiv_iff
    rw [hdec]
    exact hlit_true

/-! ### Polynomial-Time Certificate for `perrucciSabiaSLP` & `coNP`-Hardness -/

/-- Upper bound on the gate count of `chebCofactorSLP ps j` when every prime in `ps` is `≤ B`. -/
private theorem size_chebCofactorSLP_le {ps : List ℕ} {B : ℕ} (hB : ∀ p ∈ ps, p ≤ B) (j : ℕ) :
    (chebCofactorSLP ps j).size ≤ ps.length * (2 * B + 4) := by
  have hfold : ∀ (l : List ℕ) (acc : PolySLP), (∀ p ∈ l, p ≤ B) →
      (l.foldl (fun a p => PolySLP.chebyshevT p a) acc).size ≤
        acc.size + l.length * (2 * B + 4) := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons p l ih =>
      intro acc hl
      simp only [List.foldl_cons, List.length_cons]
      have hp : p ≤ B := hl p (List.mem_cons_self ..)
      have h1 := ih (PolySLP.chebyshevT p acc) (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      rw [PolySLP.size_chebyshevT] at h1
      have : (l.length + 1) * (2 * B + 4) = 2 * B + 4 + l.length * (2 * B + 4) := by ring
      omega
  have h1 := hfold (ps.eraseIdx j) PolySLP.varX (fun p hp => hB p (List.mem_of_mem_eraseIdx hp))
  have hlen : (ps.eraseIdx j).length ≤ ps.length := List.length_eraseIdx_le ps j
  have h2 : (ps.eraseIdx j).length * (2 * B + 4) ≤ ps.length * (2 * B + 4) :=
    Nat.mul_le_mul_right _ hlen
  simp only [PolySLP.size_varX, zero_add] at h1
  exact h1.trans h2

@[fun_prop]
private theorem computableInPolyTime_chebCofactorSLP :
    ComputableInPolyTime (fun p : List ℕ × ℕ => chebCofactorSLP p.1 p.2)
      (encPair (encList encUnary) encUnary) encPolySLP := by
  -- Erase element `j` via `zipIdx.filter (·.2 ≠ j).map (·.1)`.
  have herase : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.eraseIdx p.2)
      (encPair (encList encUnary) encUnary) (encList encUnary) := by
    have hzip : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.zipIdx)
        (encPair (encList encUnary) encUnary) (encList (encPair encUnary encUnary)) :=
      (ComputableInPolyTime.zipIdx encUnary).comp (ComputableInPolyTime.fst _ _)
    have htest : ComputableInPolyTime
        (fun q : (List ℕ × ℕ) × (ℕ × ℕ) => decide (q.2.2 ≠ q.1.2))
        (encPair (encPair (encList encUnary) encUnary) (encPair encUnary encUnary)) encBool := by
      have hi := ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd encUnary encUnary).comp
          (ComputableInPolyTime.snd (encPair (encList encUnary) encUnary)
            (encPair encUnary encUnary)))
      have hj := ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd (encList encUnary) encUnary).comp
          (ComputableInPolyTime.fst (encPair (encList encUnary) encUnary)
            (encPair encUnary encUnary)))
      exact (ComputableInPolyTime.bool_not.comp
        ((hi.binary_le' hj).bool_and' (hj.binary_le' hi))).of_enc_eq fun q => congrArg encBool (by
          rw [Bool.eq_iff_iff]
          simp only [Function.comp_apply, Bool.not_eq_true', Bool.and_eq_false_iff,
            decide_eq_false_iff_not, decide_eq_true_eq, ne_eq]
          omega)
    have hfilt := ComputableInPolyTime.filterWithInput
      (test := fun (p : List ℕ × ℕ) (x : ℕ × ℕ) => decide (x.2 ≠ p.2)) hzip htest
    have hmap := (ComputableInPolyTime.map (ComputableInPolyTime.fst encUnary encUnary)).comp hfilt
    convert hmap using 1
    funext ⟨l, j⟩
    have haux : ∀ (l : List ℕ) (k j : ℕ),
        ((l.zipIdx k).filter (fun x => decide (x.2 ≠ j))).map Prod.fst =
          if j < k then l else l.eraseIdx (j - k) := by
      intro l
      induction l with
      | nil => intro k j; simp
      | cons a as ih =>
        intro k j
        simp only [List.zipIdx_cons, List.filter_cons]
        by_cases hjk : k = j
        · subst hjk
          simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
            lt_self_iff_false, Nat.sub_self, List.eraseIdx_zero, List.tail_cons]
          rw [ih (k + 1) k]
          simp only [show k < k + 1 by omega, ↓reduceIte]
        · have hne : decide (k ≠ j) = true := decide_eq_true hjk
          simp only [hne, ↓reduceIte, List.map_cons, ih (k + 1) j]
          by_cases hlt : j < k
          · simp only [show j < k + 1 by omega, hlt, ↓reduceIte]
          · simp only [show ¬ j < k + 1 by omega, hlt, ↓reduceIte]
            have hsub : j - k = (j - (k + 1)) + 1 := by omega
            rw [hsub, List.eraseIdx_cons_succ]
    simpa using (haux l 0 j).symm
  -- Fold `PolySLP.chebyshevT` over `p.1.eraseIdx p.2`, bounding gate count/indices by `O(len^2)`.
  have hpoly : PolyBounded (fun p : List ℕ × ℕ => (encPair (encList encUnary) encUnary p).length)
      (fun p =>
        let L := (encPair (encList encUnary) encUnary p).length
        let G := L * (2 * L + 4)
        G * (2 * (8 * (G + 4) + 40) + 1)) := by
    let P1 : PolyBounded (fun p : List ℕ × ℕ => (encPair (encList encUnary) encUnary p).length)
        (fun p => (encPair (encList encUnary) encUnary p).length *
          (2 * (encPair (encList encUnary) encUnary p).length + 4)) :=
      PolyBounded.self.mul (((PolyBounded.const 2).mul PolyBounded.self).add (PolyBounded.const 4))
    exact P1.mul (((PolyBounded.const 2).mul
      (((PolyBounded.const 8).mul (P1.add (PolyBounded.const 4))).add (PolyBounded.const 40))).add
      (PolyBounded.const 1))
  have hfold := ComputableInPolyTime.foldl_spec
    (encA := encUnary) (encL := encList encUnary) (encB := encPolySLP)
    (list := fun p : List ℕ × ℕ => p.1.eraseIdx p.2)
    (init := fun _ => PolySLP.varX)
    (step := fun acc q => PolySLP.chebyshevT q acc)
    herase (ComputableInPolyTime.const PolySLP.varX)
    (PolySLP.computableInPolyTime_chebyshevT.comp
      ((ComputableInPolyTime.snd PolySLP.encPolySLP encUnary).prod
        (ComputableInPolyTime.fst PolySLP.encPolySLP encUnary)))
    (invariant := fun p consumed state =>
      state.gates.length ≤
        consumed.length * (2 * (encPair (encList encUnary) encUnary p).length + 4))
    (fun _ => by simp)
    (fun p consumed state q hpref hlen => by
      have hq_mem : q ∈ p.1 := List.mem_of_mem_eraseIdx
        (hpref.subset (List.mem_append_right _ (List.mem_singleton_self q)))
      have hq_le : q ≤ (encPair (encList encUnary) encUnary p).length := by
        have h1 : (encUnary q).length ≤ (encList encUnary p.1).length :=
          length_le_encList_of_mem encUnary hq_mem
        have h2 := length_le_encPair_left (encList encUnary) encUnary p
        simp only [encUnary_apply, List.length_replicate] at h1
        omega
      have hsz := PolySLP.size_chebyshevT q state
      simp only [PolySLP.size_eq_length, List.length_append, List.length_singleton] at hsz ⊢
      have hq_step : 4 + 2 * (q - 1) ≤ 2 * (encPair (encList encUnary) encUnary p).length + 4 := by
        omega
      nlinarith)
    (size := fun p =>
      let L := (encPair (encList encUnary) encUnary p).length
      let G := L * (2 * L + 4)
      G * (2 * (8 * (G + 4) + 40) + 1))
    hpoly
    (fun p consumed state hpref hlen => by
      set L := (encPair (encList encUnary) encUnary p).length
      have hc_le : consumed.length ≤ L := by
        have h1 : consumed.length ≤ (p.1.eraseIdx p.2).length := hpref.length_le
        have h2 : (p.1.eraseIdx p.2).length ≤ p.1.length := List.length_eraseIdx_le _ _
        have h3 : p.1.length ≤ (encList encUnary p.1).length :=
          SizedListEncoding.length_le (encA := encUnary) (encL := encList encUnary) p.1
        have h4 := length_le_encPair_left (encList encUnary) encUnary p
        omega
      have hG_le : state.gates.length ≤ L * (2 * L + 4) :=
        hlen.trans (Nat.mul_le_mul_right _ hc_le)
      have hgate_le : ∀ g ∈ state.gates,
          (encSLPGate g).length ≤ 8 * (L * (2 * L + 4) + 4) + 40 := by
        intro g hg
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
        have hv := state.valid i hi
        exact length_encSLPGate_le _ (by omega) (by omega)
      have hle := length_encList_le encSLPGate state.gates hgate_le
      exact hle.trans (Nat.mul_le_mul_right _ hG_le))
  exact hfold.1

/-- General polynomial-time fold of `PolySLP.combine op` over a list of `PolySLP`s. -/
private theorem computableInPolyTime_foldl_combine (op : SLPOp) :
    ComputableInPolyTime
      (fun p : PolySLP × List PolySLP => p.2.foldl (PolySLP.combine op) p.1)
      (encPair encPolySLP (encList encPolySLP)) encPolySLP := by
  have hpoly : PolyBounded (fun p : PolySLP × List PolySLP =>
        (encPair encPolySLP (encList encPolySLP) p).length)
      (fun p =>
        let L := (encPair encPolySLP (encList encPolySLP) p).length
        let G := L + L * (L + 1)
        G * (2 * (8 * (G + 4) + 40) + 1)) := by
    let G : PolyBounded
        (fun p : PolySLP × List PolySLP => (encPair encPolySLP (encList encPolySLP) p).length)
        (fun p =>
          let L := (encPair encPolySLP (encList encPolySLP) p).length
          L + L * (L + 1)) :=
      PolyBounded.self.add (PolyBounded.self.mul (PolyBounded.self.add (PolyBounded.const 1)))
    exact G.mul (((PolyBounded.const 2).mul
      (((PolyBounded.const 8).mul (G.add (PolyBounded.const 4))).add (PolyBounded.const 40))).add
      (PolyBounded.const 1))
  have hfold := ComputableInPolyTime.foldl_spec
    (encA := encPolySLP) (encL := encList encPolySLP) (encB := encPolySLP)
    (list := fun p : PolySLP × List PolySLP => p.2)
    (init := fun p : PolySLP × List PolySLP => p.1)
    (step := PolySLP.combine op)
    (ComputableInPolyTime.snd encPolySLP (encList encPolySLP))
    (ComputableInPolyTime.fst encPolySLP (encList encPolySLP))
    (PolySLP.computableInPolyTime_combine op)
    (invariant := fun p consumed state =>
      state.gates.length ≤
        (encPair encPolySLP (encList encPolySLP) p).length +
          consumed.length * ((encPair encPolySLP (encList encPolySLP) p).length + 1))
    (fun p => by
      have h1 : p.1.gates.length ≤ (encList encSLPGate p.1.gates).length :=
        SizedListEncoding.length_le (encA := encSLPGate) (encL := encList encSLPGate) p.1.gates
      have h2 := length_le_encPair_left encPolySLP (encList encPolySLP) p
      simpa using h1.trans h2)
    (fun p consumed state q hpref hlen => by
      have hq_mem : q ∈ p.2 :=
        hpref.subset (List.mem_append_right _ (List.mem_singleton_self q))
      have hq_le : q.gates.length ≤ (encPair encPolySLP (encList encPolySLP) p).length := by
        have h1 : q.gates.length ≤ (encList encSLPGate q.gates).length :=
          SizedListEncoding.length_le (encA := encSLPGate) (encL := encList encSLPGate) q.gates
        have h2 : (encPolySLP q).length ≤ (encList encPolySLP p.2).length :=
          length_le_encList_of_mem encPolySLP hq_mem
        have h3 := length_le_encPair_right encPolySLP (encList encPolySLP) p
        exact h1.trans (h2.trans h3)
      have hsz := PolySLP.size_combine op state q
      simp only [PolySLP.size_eq_length, List.length_append, List.length_singleton] at hsz ⊢
      nlinarith)
    (size := fun p =>
      let L := (encPair encPolySLP (encList encPolySLP) p).length
      let G := L + L * (L + 1)
      G * (2 * (8 * (G + 4) + 40) + 1))
    hpoly
    (fun p consumed state hpref hlen => by
      set L := (encPair encPolySLP (encList encPolySLP) p).length
      have hc_le : consumed.length ≤ L := by
        have h1 : consumed.length ≤ p.2.length := hpref.length_le
        have h2 : p.2.length ≤ (encList encPolySLP p.2).length :=
          SizedListEncoding.length_le (encA := encPolySLP) (encL := encList encPolySLP) p.2
        have h3 := length_le_encPair_right encPolySLP (encList encPolySLP) p
        omega
      have hG_le : state.gates.length ≤ L + L * (L + 1) :=
        hlen.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc_le) L)
      have hgate_le : ∀ g ∈ state.gates,
          (encSLPGate g).length ≤ 8 * (L + L * (L + 1) + 4) + 40 := by
        intro g hg
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
        have hv := state.valid i hi
        exact length_encSLPGate_le _ (by omega) (by omega)
      have hle := length_encList_le encSLPGate state.gates hgate_le
      exact hle.trans (Nat.mul_le_mul_right _ hG_le))
  exact hfold.1

@[fun_prop]
private theorem computableInPolyTime_literalPolySLP :
    ComputableInPolyTime (fun p : List ℕ × Literal ℕ => literalPolySLP p.1 p.2)
      (encPair (encList encUnary) (encPair encUnary encBool)) encPolySLP := by
  have hps : ComputableInPolyTime (fun p : List ℕ × Literal ℕ => p.1)
      (encPair (encList encUnary) (encPair encUnary encBool)) (encList encUnary) := by fun_prop
  have hv : ComputableInPolyTime (fun p : List ℕ × Literal ℕ => p.2.1)
      (encPair (encList encUnary) (encPair encUnary encBool)) encUnary := by fun_prop
  have hpol : ComputableInPolyTime (fun p : List ℕ × Literal ℕ => p.2.2)
      (encPair (encList encUnary) (encPair encUnary encBool)) encBool := by fun_prop
  have hY := computableInPolyTime_chebCofactorSLP.comp (hps.prod hv)
  have hp := (ComputableInPolyTime.listGetD (encA := encUnary) 3).comp (hps.prod hv)
  have hr := (ComputableInPolyTime.unary_div_const 2).comp
    (ComputableInPolyTime.unary_sub' hp (ComputableInPolyTime.const 1))
  exact ComputableInPolyTime.ite hpol
    (PolySLP.computableInPolyTime_dirichlet.comp (hr.prod hY))
    (PolySLP.computableInPolyTime_sub.comp (hY.prod (ComputableInPolyTime.const PolySLP.one)))

@[fun_prop]
private theorem computableInPolyTime_clausePolySLP :
    ComputableInPolyTime (fun p : List ℕ × Clause ℕ => clausePolySLP p.1 p.2)
      (encPair (encList encUnary) (encList (encPair encUnary encBool))) encPolySLP := by
  have hmap := ComputableInPolyTime.mapWith computableInPolyTime_literalPolySLP
    (ComputableInPolyTime.fst (encList encUnary) (encList (encPair encUnary encBool)))
    (ComputableInPolyTime.snd (encList encUnary) (encList (encPair encUnary encBool)))
  have h := (computableInPolyTime_foldl_combine .mul).comp
    ((ComputableInPolyTime.const PolySLP.one).prod hmap)
  convert h using 1
  funext ⟨ps, c⟩
  simp [clausePolySLP, List.foldl_map]

/-- The Perrucci–Sabia polynomial SLP construction `perrucciSabiaSLP` is computable in polynomial
time on arbitrary CNF formulas. -/
@[fun_prop]
theorem computableInPolyTime_perrucciSabiaSLP :
    ComputableInPolyTime perrucciSabiaSLP encCNF encPolySLP := by
  have hφc : ComputableInPolyTime (CNF.compact (V := ℕ)) encCNF (encCNFOver encUnary) :=
    CNF.isPolyTime_compact encNat
  have hn : ComputableInPolyTime (fun φ : CNF ℕ => max φ.vars.length 1) encCNF encUnary :=
    ComputableInPolyTime.unary_max'
      (CNF.computableInPolyTime_vars_length (ComputableInPolyTime.id' (encIn := encCNF)))
      (ComputableInPolyTime.const 1)
  have hps : ComputableInPolyTime (fun φ : CNF ℕ => oddPrimesList (max φ.vars.length 1))
      encCNF (encList encUnary) :=
    computableInPolyTime_oddPrimesList.comp hn
  have hhead : ComputableInPolyTime
      (fun φ : CNF ℕ => (oddPrimesList (max φ.vars.length 1)).headD 3) encCNF encUnary :=
    (ComputableInPolyTime.headD 3).comp hps
  have hTM := PolySLP.computableInPolyTime_chebyshevT.comp
    (hhead.prod (computableInPolyTime_chebCofactorSLP.comp
      (hps.prod (ComputableInPolyTime.const 0))))
  have hbase := PolySLP.computableInPolyTime_sq.comp
    (PolySLP.computableInPolyTime_sub.comp (hTM.prod (ComputableInPolyTime.const PolySLP.one)))
  have hclSq : ComputableInPolyTime
      (fun p : List ℕ × Clause ℕ => (clausePolySLP p.1 p.2).sq)
      (encPair (encList encUnary) (encList (encPair encUnary encBool))) encPolySLP :=
    PolySLP.computableInPolyTime_sq.comp computableInPolyTime_clausePolySLP
  have hmapped := ComputableInPolyTime.mapWith hclSq hps hφc
  have h := (computableInPolyTime_foldl_combine .add).comp (hbase.prod hmapped)
  convert h using 1
  funext φ
  simp [perrucciSabiaSLP, List.foldl_map]

/-- Many-one reduction from `SATᶜ` (`UNSAT`) to `PosPolySLP`:
given `φ`, build `P = perrucciSabiaSLP φ` of size `s` and output `2^(2^(2*s + 3)) * P - 1`. -/
def unsatToPosPolySLP (φ : CNF ℕ) : PolySLP :=
  let P := perrucciSabiaSLP φ
  let B := PolySLP.ofIntSLP (IntSLP.powTwoPow (2 * P.size + 3))
  PolySLP.sub (PolySLP.mul B P) PolySLP.one

@[fun_prop]
private theorem computableInPolyTime_unsatToPosPolySLP :
    ComputableInPolyTime unsatToPosPolySLP encCNF encPolySLP := by
  have hP := computableInPolyTime_perrucciSabiaSLP
  have hsz : ComputableInPolyTime (fun φ : CNF ℕ => (perrucciSabiaSLP φ).size) encCNF encUnary :=
    (ComputableInPolyTime.length encSLPGate).comp (PolySLP.computableInPolyTime_gates.comp hP)
  have hexp : ComputableInPolyTime (fun φ : CNF ℕ => 2 * (perrucciSabiaSLP φ).size + 3)
      encCNF encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hsz)
      (ComputableInPolyTime.const 3)
  have hB := PolySLP.computableInPolyTime_ofIntSLP.comp
    (IntSLP.computableInPolyTime_powTwoPow.comp hexp)
  exact PolySLP.computableInPolyTime_sub.comp
    ((PolySLP.computableInPolyTime_mul.comp (hB.prod hP)).prod
      (ComputableInPolyTime.const PolySLP.one))

/-- Elementary inequality `2 * s + 4 ≤ 6 * 2 ^ s` for all `s : ℕ`. -/
private theorem two_mul_add_four_le_six_mul_two_pow (s : ℕ) : 2 * s + 4 ≤ 6 * 2 ^ s := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    rw [pow_succ]
    have hpow : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    omega

/-- **Theorem (`thm:pospolyslpsonphard`)**: `PosPolySLP` is `coNP`-hard under polynomial-time
many-one reductions. -/
theorem posPolySLP_coNPHard : coNPHard encPolySLP PosPolySLP := by
  refine CookLevin.SAT_npHard.compl.trans ⟨unsatToPosPolySLP,
    computableInPolyTime_unsatToPosPolySLP, fun φ => ?_⟩
  set P := perrucciSabiaSLP φ
  set s := P.size
  set B : ℤ := (2 : ℤ) ^ (2 ^ (2 * s + 3))
  have hEval : (unsatToPosPolySLP φ).eval = Polynomial.C B * P.eval - 1 := by
    simp [unsatToPosPolySLP, P, s, B, IntSLP.eval_powTwoPow]
  obtain ⟨hnonneg, hroot_iff⟩ := perrucciSabiaSLP_spec φ
  simp only [Set.mem_compl_iff, SAT, mem_PosPolySLP, Set.mem_ofPred_eq]
  constructor
  · intro hunsat x
    have hpos : ∀ y : ℝ, 0 < aeval y P.eval := fun y => by
      rcases lt_or_eq_of_le (hnonneg y) with hlt | heq
      · exact hlt
      · exact absurd (hroot_iff.mp ⟨y, heq.symm⟩) hunsat
    rw [hEval, map_sub, map_mul, map_one, aeval_C, eq_intCast]
    have hB_pos : (0 : ℝ) < (B : ℝ) := by dsimp only [B]; positivity
    suffices hlb : (1 : ℝ) / (B : ℝ) < aeval x P.eval by
      have h1 : (1 : ℝ) < (B : ℝ) * aeval x P.eval := by
        rwa [div_lt_iff₀ hB_pos, mul_comm] at hlb
      linarith
    by_cases hd0 : P.eval.natDegree = 0
    · have hC : P.eval = Polynomial.C (P.eval.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hc0_pos : (0 : ℝ) < (P.eval.coeff 0 : ℝ) := by
        have := hpos 0; rw [hC, aeval_C, eq_intCast] at this; exact this
      have hc0_int : 1 ≤ P.eval.coeff 0 := by
        have : (0 : ℤ) < P.eval.coeff 0 := by exact_mod_cast hc0_pos
        omega
      have hge1 : (1 : ℝ) ≤ aeval x P.eval := by
        rw [hC, aeval_C, eq_intCast]; exact_mod_cast hc0_int
      have hB_ge2 : (2 : ℝ) ≤ (B : ℝ) := by
        dsimp only [B]
        have h1 : 1 ≤ 2 ^ (2 * s + 3) := Nat.one_le_two_pow
        have h2 : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ (2 ^ (2 * s + 3)) :=
          pow_le_pow_right₀ (by norm_num) h1
        exact_mod_cast h2
      have hdiv_lt : (1 : ℝ) / (B : ℝ) < 1 := by
        rw [div_lt_one hB_pos]; linarith
      linarith
    · have hd1 : 1 ≤ P.eval.natDegree := Nat.pos_of_ne_zero hd0
      set d := P.eval.natDegree
      set τ := 2 ^ s + 1
      have hd_le : d ≤ 2 ^ s := P.natDegree_eval_le
      have hτ : ∀ i, |(P.eval.coeff i : ℤ)| < (2 : ℤ) ^ τ := by
        intro i
        have h1 : (P.eval.coeff i).natAbs ≤ 2 ^ (2 ^ s) := P.natAbs_coeff_eval_le i
        have h2 : (|(P.eval.coeff i : ℤ)|) = ((P.eval.coeff i).natAbs : ℤ) := Int.abs_eq_natAbs _
        rw [h2]
        have hlt : 2 ^ (2 ^ s) < 2 ^ τ := Nat.pow_lt_pow_right (by norm_num) (by omega)
        exact_mod_cast lt_of_le_of_lt h1 hlt
      have hmin := minVal_posPoly_on_univ hd1 rfl hτ hpos x
      -- Show `1 / B ≤ 3^(d/2) / (2^((2d-1)τ) * (d+1)^(2d - 1/2))`.
      have hnum_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ ((d : ℝ) / 2) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      have hden_pos : (0 : ℝ) <
          (2 : ℝ) ^ ((2 * (d : ℝ) - 1) * (τ : ℝ)) * ((d : ℝ) + 1) ^ (2 * (d : ℝ) - 1 / 2) := by
        positivity
      have hden_le_B :
          (2 : ℝ) ^ ((2 * (d : ℝ) - 1) * (τ : ℝ)) * ((d : ℝ) + 1) ^ (2 * (d : ℝ) - 1 / 2) ≤
            (B : ℝ) := by
        have hd1_le : (d : ℝ) + 1 ≤ (2 : ℝ) ^ (s + 1) := by
          have : d + 1 ≤ 2 ^ (s + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := s); omega
          exact_mod_cast this
        have hpow_le : ((d : ℝ) + 1) ^ (2 * (d : ℝ) - 1 / 2) ≤
            ((2 : ℝ) ^ (s + 1)) ^ ((2 * d : ℕ) : ℝ) := by
          have hstep1 : ((d : ℝ) + 1) ^ (2 * (d : ℝ) - 1 / 2) ≤
              ((d : ℝ) + 1) ^ ((2 * d : ℕ) : ℝ) := by
            apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ d + 1))
            push_cast; linarith
          have hstep2 : ((d : ℝ) + 1) ^ ((2 * d : ℕ) : ℝ) ≤
              ((2 : ℝ) ^ (s + 1)) ^ ((2 * d : ℕ) : ℝ) :=
            Real.rpow_le_rpow (by positivity) hd1_le (by positivity)
          exact hstep1.trans hstep2
        have h2pow1 : (2 : ℝ) ^ ((2 * (d : ℝ) - 1) * (τ : ℝ)) ≤
            (2 : ℝ) ^ (((2 * d * τ : ℕ) : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast
          have : (0 : ℝ) ≤ (τ : ℝ) := by positivity
          nlinarith
        have h2pow2 : ((2 : ℝ) ^ (s + 1)) ^ ((2 * d : ℕ) : ℝ) =
            (2 : ℝ) ^ ((((s + 1) * (2 * d) : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast (2 : ℝ) (s + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; push_cast; ring
        have hexp_le : 2 * d * τ + (s + 1) * (2 * d) ≤ 2 ^ (2 * s + 3) := by
          have h1 : 2 * d * τ ≤ 2 * 2 ^ s * (2 ^ s + 1) :=
            Nat.mul_le_mul_right τ (Nat.mul_le_mul_left 2 hd_le)
          have h2 : (s + 1) * (2 * d) ≤ (s + 1) * (2 * 2 ^ s) :=
            Nat.mul_le_mul_left (s + 1) (Nat.mul_le_mul_left 2 hd_le)
          have h3 : 2 * s + 4 ≤ 6 * 2 ^ s := two_mul_add_four_le_six_mul_two_pow s
          have h4 : 2 ^ (2 * s + 3) = 8 * (2 ^ s * 2 ^ s) := by
            rw [pow_add, two_mul, pow_add]; ring
          have h5 : (2 * s + 4) * 2 ^ s ≤ 6 * (2 ^ s * 2 ^ s) := by
            have := Nat.mul_le_mul_right (2 ^ s) h3
            simpa [mul_assoc] using this
          calc 2 * d * τ + (s + 1) * (2 * d)
              ≤ 2 * 2 ^ s * (2 ^ s + 1) + (s + 1) * (2 * 2 ^ s) := Nat.add_le_add h1 h2
            _ = 2 * (2 ^ s * 2 ^ s) + (2 * s + 4) * 2 ^ s := by ring
            _ ≤ 2 * (2 ^ s * 2 ^ s) + 6 * (2 ^ s * 2 ^ s) := Nat.add_le_add_left h5 _
            _ = 2 ^ (2 * s + 3) := by rw [h4]; ring
        calc (2 : ℝ) ^ ((2 * (d : ℝ) - 1) * (τ : ℝ)) * ((d : ℝ) + 1) ^ (2 * (d : ℝ) - 1 / 2)
            ≤ (2 : ℝ) ^ (((2 * d * τ : ℕ) : ℝ)) * ((2 : ℝ) ^ (s + 1)) ^ ((2 * d : ℕ) : ℝ) :=
              mul_le_mul h2pow1 hpow_le (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (((2 * d * τ + (s + 1) * (2 * d) : ℕ) : ℝ)) := by
              rw [h2pow2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1; push_cast; ring
          _ ≤ (2 : ℝ) ^ (((2 ^ (2 * s + 3) : ℕ) : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hexp_le)
          _ = (B : ℝ) := by
              dsimp only [B]; rw [Real.rpow_natCast]; push_cast; rfl
      have hfrac_le : (1 : ℝ) / (B : ℝ) ≤
          (3 : ℝ) ^ ((d : ℝ) / 2) /
            ((2 : ℝ) ^ ((2 * (d : ℝ) - 1) * (τ : ℝ)) * ((d : ℝ) + 1) ^ (2 * (d : ℝ) - 1 / 2)) := by
        rw [div_le_div_iff₀ hB_pos hden_pos]
        calc 1 * ((2 : ℝ) ^ ((2 * (d : ℝ) - 1) * (τ : ℝ)) *
              ((d : ℝ) + 1) ^ (2 * (d : ℝ) - 1 / 2))
            = (2 : ℝ) ^ ((2 * (d : ℝ) - 1) * (τ : ℝ)) * ((d : ℝ) + 1) ^ (2 * (d : ℝ) - 1 / 2) :=
              one_mul _
          _ ≤ (B : ℝ) := hden_le_B
          _ = 1 * (B : ℝ) := (one_mul _).symm
          _ ≤ (3 : ℝ) ^ ((d : ℝ) / 2) * (B : ℝ) :=
              mul_le_mul_of_nonneg_right hnum_ge1 hB_pos.le
      exact lt_of_le_of_lt hfrac_le hmin
  · intro hpos hsat
    obtain ⟨x₀, hx₀⟩ := hroot_iff.mpr hsat
    have hlt := hpos x₀
    rw [hEval, map_sub, map_mul, map_one, hx₀, mul_zero, zero_sub] at hlt
    linarith

end Papers.arxiv_2403_00115
