module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Kasper Green Larsen, André
   Nusser, Eva Rotenberg, Yanheng Wang, "Approximating Klee's Measure Problem and a Lower Bound
   for Union Volume Estimation", arXiv:2410.00996, https://arxiv.org/abs/2410.00996. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Communication.Protocol
public import Papers.arxiv_2410_00996.Defs

import CslibFrontier.Probability.Divergence.Pi
import CslibFrontier.Probability.Minimax.LeCam
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query-Gap-Hamming Lower Bound and the Merlin–Arthur Permutation Mini-Game (§5)

This module formalizes the two core information/query-complexity lemmas in Section 5 of
`arXiv:2410.00996` (`main-arxiv.tex:683-695, 733-764`) under standard Lean axioms:

* `Papers.arxiv_2410_00996.GapHammingTree.toProtocol`: the synchronous communication protocol
  simulation from the proof of Lemma 6 (`main-arxiv.tex:693-694`), transforming any
  `Query-Gap-Hamming` query tree into a two-party `Cslib.Communication.Protocol` of equal depth.
* `Papers.arxiv_2410_00996.lem_gap_hamming`: Lemma 6 (`main-arxiv.tex:685-688`), proving
  unconditionally under standard Lean axioms that there exists `δ ∈ (0, 1)` such that for every
  `ℓ ∈ ℕ`, any randomized adaptive algorithm solving `Query-Gap-Hamming` on `{-1, +1}^ℓ` with
  success probability at least `2/3` makes at least `δ ℓ` coordinate accesses in expectation.
* `Papers.arxiv_2410_00996.lem_mini_game`: Lemma 7 (`main-arxiv.tex:733-764`), proving that in
  the `m := ⌊2^{-9/δ} n⌋₊`-round Merlin–Arthur secret-permutation game, no matter what adaptive
  randomized strategy Arthur employs, the probability that Merlin ever answers `"yes"` is at most
  `2 δ / 5`.
-/

public section

namespace Papers.arxiv_2410_00996

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Cslib.Probability.PMF ENNReal NNReal unitInterval

/-! ## Communication simulation & Lemma 6 (`lem:gap-hamming`, `main-arxiv.tex:685-694`) -/

/-- Transform a deterministic `Query-Gap-Hamming` query tree into a two-party communication
protocol (`Cslib.Communication.Protocol`) where Alice sends `x_j` on `queryX j` and Bob sends
`y_j` on `queryY j` (`main-arxiv.tex:693-694`). -/
def GapHammingTree.toProtocol {ℓ : ℕ} :
    GapHammingTree ℓ → Cslib.Communication.Protocol (SignVec ℓ) (SignVec ℓ) Bool
  | .leaf ans => .output ans
  | .queryX j onNeg onPos =>
      .alice (fun x ↦ decide ((x j : ℤ) = 1)) onNeg.toProtocol onPos.toProtocol
  | .queryY j onNeg onPos =>
      .bob (fun y ↦ decide ((y j : ℤ) = 1)) onNeg.toProtocol onPos.toProtocol

/-- The simulated communication protocol computes the exact same boolean output as `t.eval`. -/
@[simp]
theorem GapHammingTree.run_toProtocol {ℓ : ℕ} (t : GapHammingTree ℓ) (x y : SignVec ℓ) :
    t.toProtocol.run x y = t.eval x y := by
  induction t with
  | leaf ans => simp [toProtocol]
  | queryX j onNeg onPos ihN ihP =>
      simp only [toProtocol, Cslib.Communication.Protocol.run_alice, eval_queryX]
      by_cases h : (x j : ℤ) = 1 <;> simp [h, ihN, ihP]
  | queryY j onNeg onPos ihN ihP =>
      simp only [toProtocol, Cslib.Communication.Protocol.run_bob, eval_queryY]
      by_cases h : (y j : ℤ) = 1 <;> simp [h, ihN, ihP]

/-- Communication depth of `t.toProtocol` equals query depth `t.depth` (`main-arxiv.tex:694`). -/
@[simp]
theorem GapHammingTree.depth_toProtocol {ℓ : ℕ} (t : GapHammingTree ℓ) :
    t.toProtocol.depth = t.depth := by
  induction t with
  | leaf _ => simp [toProtocol]
  | queryX _ onNeg onPos ihN ihP =>
      simp [toProtocol, Cslib.Communication.Protocol.depth_alice, ihN, ihP, Nat.add_comm]
  | queryY _ onNeg onPos ihN ihP =>
      simp [toProtocol, Cslib.Communication.Protocol.depth_bob, ihN, ihP, Nat.add_comm]

/-- Truncate a `GapHammingTree` to hard query budget `K`, outputting `false` if `K` is exceeded. -/
def GapHammingTree.truncate {ℓ : ℕ} : ℕ → GapHammingTree ℓ → GapHammingTree ℓ
  | _, .leaf ans => .leaf ans
  | 0, .queryX _ _ _ => .leaf false
  | 0, .queryY _ _ _ => .leaf false
  | K + 1, .queryX j onNeg onPos => .queryX j (onNeg.truncate K) (onPos.truncate K)
  | K + 1, .queryY j onNeg onPos => .queryY j (onNeg.truncate K) (onPos.truncate K)

/-- `t.truncate K` has worst-case query depth at most `K`. -/
theorem GapHammingTree.depth_truncate_le {ℓ : ℕ} :
    ∀ (K : ℕ) (t : GapHammingTree ℓ), (t.truncate K).depth ≤ K
  | _, .leaf _ => by simp [truncate]
  | 0, .queryX _ _ _ => by simp [truncate]
  | 0, .queryY _ _ _ => by simp [truncate]
  | K + 1, .queryX _ onNeg onPos => by
      simp only [truncate, depth_queryX, Nat.add_comm 1]
      exact Nat.add_le_add_right (max_le (depth_truncate_le K onNeg) (depth_truncate_le K onPos)) 1
  | K + 1, .queryY _ onNeg onPos => by
      simp only [truncate, depth_queryY, Nat.add_comm 1]
      exact Nat.add_le_add_right (max_le (depth_truncate_le K onNeg) (depth_truncate_le K onPos)) 1

/-- Any `GapHammingTree` of depth `0` evaluates to the same answer on all inputs. -/
theorem GapHammingTree.eval_eq_of_depth_eq_zero {ℓ : ℕ} {t : GapHammingTree ℓ}
    (ht : t.depth = 0) (x₁ y₁ x₂ y₂ : SignVec ℓ) :
    t.eval x₁ y₁ = t.eval x₂ y₂ := by
  cases t with
  | leaf _ => simp
  | queryX _ _ _ => simp at ht
  | queryY _ _ _ => simp at ht

/-- `t.truncate K` agrees with `t` on `(x, y)` whenever `t.accesses x y ≤ K`. -/
theorem GapHammingTree.eval_truncate_of_accesses_le {ℓ : ℕ} :
    ∀ {K : ℕ} {t : GapHammingTree ℓ} {x y : SignVec ℓ},
      t.accesses x y ≤ K → (t.truncate K).eval x y = t.eval x y
  | _, .leaf _, _, _, _ => by simp [truncate]
  | 0, .queryX _ _ _, _, _, h => by simp at h
  | 0, .queryY _ _ _, _, _, h => by simp at h
  | K + 1, .queryX j onNeg onPos, x, y, h => by
      simp only [truncate, eval_queryX, accesses_queryX] at h ⊢
      split_ifs at h ⊢
      · exact eval_truncate_of_accesses_le (by omega)
      · exact eval_truncate_of_accesses_le (by omega)
  | K + 1, .queryY j onNeg onPos, x, y, h => by
      simp only [truncate, eval_queryY, accesses_queryY] at h ⊢
      split_ifs at h ⊢
      · exact eval_truncate_of_accesses_le (by omega)
      · exact eval_truncate_of_accesses_le (by omega)

/-- Map `y : Fin ℓ → Bool` to `SignVec ℓ` (`true ↦ +1`, `false ↦ -1`). -/
private def signVecOfBool {ℓ : ℕ} (y : Fin ℓ → Bool) : SignVec ℓ :=
  fun j ↦ if y j then posSign else negSign

/-- Fixed all-`+1` sign vector `(+1, …, +1) ∈ {-1, +1}^ℓ`. -/
private def allPosVec (ℓ : ℕ) : SignVec ℓ :=
  fun _ ↦ posSign

/-- Fixed all-`-1` sign vector `(-1, …, -1) ∈ {-1, +1}^ℓ`. -/
private def allNegVec (ℓ : ℕ) : SignVec ℓ :=
  fun _ ↦ negSign

/-- One-sided boolean decision tree on `y : Fin ℓ → Bool` obtained by specializing
`x = allPosVec`. -/
private inductive YQueryTree (ℓ : ℕ) : Type
  | leaf (ans : Bool) : YQueryTree ℓ
  | query (j : Fin ℓ) (onF onT : YQueryTree ℓ) : YQueryTree ℓ

private def YQueryTree.eval {ℓ : ℕ} : YQueryTree ℓ → (Fin ℓ → Bool) → Bool
  | .leaf ans, _ => ans
  | .query j onF onT, y => if y j then onT.eval y else onF.eval y

private def YQueryTree.depth {ℓ : ℕ} : YQueryTree ℓ → ℕ
  | .leaf _ => 0
  | .query _ onF onT => 1 + max onF.depth onT.depth

private def restrictToAllPos {ℓ : ℕ} : GapHammingTree ℓ → YQueryTree ℓ
  | .leaf ans => .leaf ans
  | .queryX _ _ onPos => restrictToAllPos onPos
  | .queryY j onNeg onPos => .query j (restrictToAllPos onNeg) (restrictToAllPos onPos)

private theorem eval_restrictToAllPos {ℓ : ℕ} (t : GapHammingTree ℓ) (y : Fin ℓ → Bool) :
    (restrictToAllPos t).eval y = t.eval (allPosVec ℓ) (signVecOfBool y) := by
  induction t with
  | leaf _ => simp [restrictToAllPos, YQueryTree.eval]
  | queryX j onNeg onPos _ ihP =>
      simp [restrictToAllPos, allPosVec, ihP]
  | queryY j onNeg onPos ihN ihP =>
      simp only [restrictToAllPos, YQueryTree.eval, GapHammingTree.eval_queryY]
      cases h : y j <;> simp [signVecOfBool, h, ihN, ihP]

private theorem depth_restrictToAllPos_le {ℓ : ℕ} (t : GapHammingTree ℓ) :
    (restrictToAllPos t).depth ≤ t.depth := by
  induction t with
  | leaf _ => simp [restrictToAllPos, YQueryTree.depth]
  | queryX _ onNeg onPos _ ihP =>
      simp only [restrictToAllPos, GapHammingTree.depth_queryX]
      exact ihP.trans ((le_max_right onNeg.depth onPos.depth).trans (Nat.le_add_left _ 1))
  | queryY _ onNeg onPos ihN ihP =>
      simp only [restrictToAllPos, YQueryTree.depth, GapHammingTree.depth_queryY]
      exact Nat.add_le_add_left (max_le_max ihN ihP) 1

/-- Oblivious `K`-coin simulator for a `YQueryTree` of depth `≤ K` given revealed-bit cache
`seen`. -/
private def simCoins : {ℓ K : ℕ} → (Fin ℓ → Option Bool) → YQueryTree ℓ → (Fin K → Bool) → Bool
  | _, 0, _, _, _ => false
  | _, _ + 1, _, .leaf ans, _ => ans
  | _, _ + 1, seen, .query j onF onT, c =>
      match seen j with
      | some b =>
          simCoins seen (if b then onT else onF) (Fin.tail c)
      | none =>
          if c 0 then
            simCoins (Function.update seen j (some true)) onT (Fin.tail c)
          else
            simCoins (Function.update seen j (some false)) onF (Fin.tail c)

/-- Conditioned product `PMF` where coordinates with `seen i = some b` are fixed to `b` and
unqueried coordinates have law `q`. -/
private noncomputable def condBoolPi {ℓ : ℕ} (q : PMF Bool) (seen : Fin ℓ → Option Bool) :
    PMF (Fin ℓ → Bool) :=
  Cslib.Probability.PMF.pi fun i ↦
    match seen i with
    | some b => PMF.pure b
    | none => q

/-- Marginalizing the head coin `c 0` from `iid q (K + 1)` recovers `iid q K` on `Fin.tail c`. -/
private theorem map_tail_iid (q : PMF Bool) (K : ℕ) {α : Type*} (f : (Fin K → Bool) → α) :
    (Cslib.Probability.PMF.iid q (K + 1)).map (fun c : Fin (K + 1) → Bool ↦ f (Fin.tail c)) =
      (Cslib.Probability.PMF.iid q K).map f := by
  change (q.bind fun a ↦ (Cslib.Probability.PMF.iid q K).map
    (Fin.cons (α := fun _ ↦ Bool) a)).map
    (fun c : Fin (K + 1) → Bool ↦ f (Fin.tail c)) = _
  rw [PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, Fin.tail_cons, PMF.bind_const]

/-- Symmetric coordinate invariance: for any `t : YQueryTree ℓ` with `t.depth ≤ K` and any coin
distribution `q : PMF Bool`, evaluating `t` on `condBoolPi q seen` has the exact same `Bool`
distribution as running `simCoins (K := K + 1) seen t` on `K + 1` i.i.d. coins `iid q (K + 1)`. -/
private theorem map_eval_condBoolPi_eq_iid :
    ∀ {ℓ K : ℕ} (q : PMF Bool) (seen : Fin ℓ → Option Bool) (t : YQueryTree ℓ),
      t.depth ≤ K →
      (condBoolPi q seen).map t.eval =
        (Cslib.Probability.PMF.iid q (K + 1)).map (simCoins (K := K + 1) seen t)
  | _, 0, q, seen, .leaf ans, _ => by
      change (condBoolPi q seen).map (Function.const _ ans) =
        (Cslib.Probability.PMF.iid q 1).map (Function.const _ ans)
      rw [PMF.map_const, PMF.map_const]
  | _, 0, _, _, .query _ _ _, h => by
      simp [YQueryTree.depth] at h
  | _, K + 1, q, seen, .leaf ans, _ => by
      change (condBoolPi q seen).map (Function.const _ ans) =
        (Cslib.Probability.PMF.iid q (K + 2)).map (Function.const _ ans)
      rw [PMF.map_const, PMF.map_const]
  | _, K + 1, q, seen, .query j onF onT, hdepth => by
      have hF : onF.depth ≤ K := by
        simp only [YQueryTree.depth] at hdepth; omega
      have hT : onT.depth ≤ K := by
        simp only [YQueryTree.depth] at hdepth; omega
      cases hseen : seen j with
      | some b =>
          have hbranch : ∀ y ∈ (condBoolPi q seen).support,
              (YQueryTree.query j onF onT).eval y = (if b then onT else onF).eval y := by
            intro y hy
            have hj := (Cslib.Probability.PMF.mem_support_pi_iff _ y).mp hy j
            simp only [hseen, PMF.mem_support_pure_iff] at hj
            cases b <;> simp [YQueryTree.eval, hj]
          have hmap_eq : (condBoolPi q seen).map (YQueryTree.query j onF onT).eval =
              (condBoolPi q seen).map (if b then onT else onF).eval :=
            Cslib.Probability.PMF.map_congr_on_support _ _ _ hbranch
          have hih := map_eval_condBoolPi_eq_iid q seen (if b then onT else onF)
            (by cases b <;> assumption)
          rw [hmap_eq, hih]
          have hsim : simCoins (K := K + 2) seen (.query j onF onT) =
              fun c ↦ simCoins (K := K + 1) seen (if b then onT else onF) (Fin.tail c) := by
            ext c
            simp [simCoins, hseen]
          rw [hsim, map_tail_iid]
      | none =>
          let fam : Fin _ → PMF Bool := fun i ↦
            match seen i with
            | some b => PMF.pure b
            | none => q
          have hfam_j : fam j = q := by simp [fam, hseen]
          have hupd (b : Bool) :
              Cslib.Probability.PMF.pi (Function.update fam j (PMF.pure b)) =
                condBoolPi q (Function.update seen j (some b)) := by
            congr 1
            ext i
            by_cases hij : i = j
            · subst hij; simp
            · simp [fam, hij]
          have hsplit : (condBoolPi q seen).map (YQueryTree.query j onF onT).eval =
              q.bind fun b ↦
                (condBoolPi q (Function.update seen j (some b))).map
                  (if b then onT.eval else onF.eval) := by
            change (Cslib.Probability.PMF.pi fam).map _ = _
            rw [← Cslib.Probability.PMF.pi_bind_update fam j, hfam_j, PMF.map_bind]
            refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b _ ↦ ?_
            rw [hupd b]
            refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun y hy ↦ ?_
            have hj := (Cslib.Probability.PMF.mem_support_pi_iff _ y).mp hy j
            simp only [Function.update_self, PMF.mem_support_pure_iff] at hj
            cases b <;> simp [YQueryTree.eval, hj]
          rw [hsplit]
          have hihT := map_eval_condBoolPi_eq_iid q (Function.update seen j (some true)) onT hT
          have hihF := map_eval_condBoolPi_eq_iid q (Function.update seen j (some false)) onF hF
          have hrhs : (Cslib.Probability.PMF.iid q (K + 2)).map
              (simCoins (K := K + 2) seen (.query j onF onT)) =
              q.bind fun b ↦
                if b then
                  (Cslib.Probability.PMF.iid q (K + 1)).map
                    (simCoins (K := K + 1) (Function.update seen j (some true)) onT)
                else
                  (Cslib.Probability.PMF.iid q (K + 1)).map
                    (simCoins (K := K + 1) (Function.update seen j (some false)) onF) := by
            change ((q.bind fun b ↦ (Cslib.Probability.PMF.iid q (K + 1)).map (Fin.cons b)).map
              (simCoins (K := K + 2) seen (.query j onF onT))) = _
            rw [PMF.map_bind]
            refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b _ ↦ ?_
            rw [PMF.map_comp]
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]
              congr 1
              ext c
              simp [simCoins, hseen]
            · simp only [↓reduceIte]
              congr 1
              ext c
              simp [simCoins, hseen]
          rw [hrhs]
          refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b _ ↦ ?_
          cases b
          · simpa using hihF
          · simpa using hihT

/-- Under `iid (coin p) ℓ` with `(p : ℝ) = 1/2 + η`, the second centered moment of
`signInnerProd (allPosVec ℓ) (signVecOfBool y) - 2 η ℓ` is at most `ℓ`. -/
private theorem centered_sq_sum_iid_coin_le {ℓ : ℕ} {η : ℝ}
    (p : I) (hp : (p : ℝ) = 1 / 2 + η) :
    ∑ y : Fin ℓ → Bool,
        (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin p) ℓ y).toReal *
          (signInnerProd (allPosVec ℓ) (signVecOfBool y) - 2 * η * (ℓ : ℝ)) ^ 2 ≤ (ℓ : ℝ) := by
  let q := Cslib.Probability.PMF.coin p
  let Z : Bool → ℝ := fun b ↦ (if b then (1 : ℝ) else -1) - 2 * η
  have hmean_Z : ∑ b : Bool, (q b).toReal * Z b = 0 := by
    rw [Fintype.sum_bool]
    simp only [q, Z, Cslib.Probability.PMF.coin_apply_toReal, ↓reduceIte, Bool.false_eq_true, hp]
    ring
  have hvar_Z : ∑ b : Bool, (q b).toReal * (Z b) ^ 2 ≤ 1 := by
    rw [Fintype.sum_bool]
    simp only [q, Z, Cslib.Probability.PMF.coin_apply_toReal, ↓reduceIte, Bool.false_eq_true, hp]
    have hsq : 0 ≤ η ^ 2 := sq_nonneg η
    nlinarith
  have hsum_Z (y : Fin ℓ → Bool) :
      signInnerProd (allPosVec ℓ) (signVecOfBool y) - 2 * η * (ℓ : ℝ) = ∑ j : Fin ℓ, Z (y j) := by
    rw [signInnerProd_eq_sum]
    have h1 : (∑ j : Fin ℓ,
        (((allPosVec ℓ j : ℤ) * (signVecOfBool y j : ℤ) : ℤ) : ℝ)) =
        ∑ j : Fin ℓ, if y j then (1 : ℝ) else -1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [allPosVec, signVecOfBool]
      cases y j <;> simp
    simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast at h1
    rw [h1]
    ring
  simp_rw [hsum_Z, Cslib.Probability.PMF.iid_eq_pi]
  let fam : Fin ℓ → PMF Bool := fun _ ↦ q
  have hexpand :
      (∑ y : Fin ℓ → Bool, (Cslib.Probability.PMF.pi fam y).toReal * (∑ j : Fin ℓ, Z (y j)) ^ 2) =
        ∑ j : Fin ℓ, ∑ k : Fin ℓ,
          ∑ y : Fin ℓ → Bool, (Cslib.Probability.PMF.pi fam y).toReal * (Z (y j) * Z (y k)) := by
    have hsq_sum (y : Fin ℓ → Bool) :
        (∑ j : Fin ℓ, Z (y j)) ^ 2 = ∑ j : Fin ℓ, ∑ k : Fin ℓ, Z (y j) * Z (y k) := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
    simp_rw [hsq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hexpand]
  have hpair (j k : Fin ℓ) :
      (∑ y : Fin ℓ → Bool, (Cslib.Probability.PMF.pi fam y).toReal * (Z (y j) * Z (y k))) ≤
        if j = k then 1 else 0 := by
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, ← sq]
      rw [Cslib.Probability.PMF.sum_pi_mul_eval fam j (fun b ↦ (Z b) ^ 2)]
      exact hvar_Z
    · simp only [hjk, ↓reduceIte]
      have h0 : ∑ y : Fin ℓ → Bool,
          (Cslib.Probability.PMF.pi fam y).toReal * (Z (y j) * Z (y k)) = 0 := by
        have hbind := Cslib.Probability.PMF.pi_bind_update fam j
        have hrew : ∀ y, (Cslib.Probability.PMF.pi fam y).toReal =
            ∑ b : Bool, (q b).toReal *
              (Cslib.Probability.PMF.pi (Function.update fam j (PMF.pure b)) y).toReal := by
          intro y
          rw [← hbind, PMF.bind_apply, tsum_fintype,
            ENNReal.toReal_sum fun b _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
              (PMF.apply_ne_top _ _)]
          exact Finset.sum_congr rfl fun b _ ↦ ENNReal.toReal_mul
        simp_rw [hrew, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hterm_b (b : Bool) :
            (∑ x : Fin ℓ → Bool,
              (q b).toReal *
                (Cslib.Probability.PMF.pi (Function.update fam j (PMF.pure b)) x).toReal *
                  (Z (x j) * Z (x k))) =
              (q b).toReal * Z b * (∑ c : Bool, (q c).toReal * Z c) := by
          let fam' := Function.update fam j (PMF.pure b)
          have hxj (x : Fin ℓ → Bool) :
              (Cslib.Probability.PMF.pi fam' x).toReal * (Z (x j) * Z (x k)) =
                (Cslib.Probability.PMF.pi fam' x).toReal * (Z b * Z (x k)) := by
            by_cases hx : x ∈ (Cslib.Probability.PMF.pi fam').support
            · have hj_eq := (Cslib.Probability.PMF.mem_support_pi_iff fam' x).mp hx j
              simp only [fam', Function.update_self, PMF.mem_support_pure_iff] at hj_eq
              rw [hj_eq]
            · have hzero : Cslib.Probability.PMF.pi fam' x = 0 :=
                (PMF.apply_eq_zero_iff _ _).mpr hx
              simp [hzero]
          have h1 : (∑ x : Fin ℓ → Bool,
              (q b).toReal * (Cslib.Probability.PMF.pi fam' x).toReal * (Z (x j) * Z (x k))) =
              (q b).toReal * Z b *
                ∑ x : Fin ℓ → Bool, (Cslib.Probability.PMF.pi fam' x).toReal * Z (x k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            calc (q b).toReal * (Cslib.Probability.PMF.pi fam' x).toReal * (Z (x j) * Z (x k))
                = (q b).toReal *
                    ((Cslib.Probability.PMF.pi fam' x).toReal * (Z (x j) * Z (x k))) := by ring
              _ = (q b).toReal *
                    ((Cslib.Probability.PMF.pi fam' x).toReal * (Z b * Z (x k))) := by rw [hxj x]
              _ = (q b).toReal * Z b *
                    ((Cslib.Probability.PMF.pi fam' x).toReal * Z (x k)) := by ring
          rw [h1, Cslib.Probability.PMF.sum_pi_mul_eval fam' k Z]
          have hfk : fam' k = q := by
            dsimp [fam', fam]
            rw [Function.update_of_ne (Ne.symm hjk)]
          rw [hfk]
        simp_rw [hterm_b, hmean_Z, mul_zero, Finset.sum_const_zero]
      exact h0.le
  calc ∑ j : Fin ℓ, ∑ k : Fin ℓ,
          ∑ y : Fin ℓ → Bool, (Cslib.Probability.PMF.pi fam y).toReal * (Z (y j) * Z (y k))
      ≤ ∑ j : Fin ℓ, ∑ k : Fin ℓ, if j = k then (1 : ℝ) else 0 :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hpair j k
    _ = (ℓ : ℝ) := by simp

private theorem ite_congr_prop {α : Type*} {P Q : Prop} [Decidable P] [Decidable Q]
    (h : P ↔ Q) (a b : α) : (if P then a else b) = (if Q then a else b) := by
  by_cases hP : P
  · have hQ : Q := h.mp hP
    simp only [hP, hQ, ↓reduceIte]
  · have hQ : ¬ Q := mt h.mpr hP
    simp only [hP, hQ, ↓reduceIte]

/-- Tail probability of failing `IsGapHammingYes` under `iid (coin (1/2 + 3/√ℓ)) ℓ` is `≤ 1/25`. -/
private theorem prob_not_yes_iid_le {ℓ : ℕ} (hℓ : 324 ≤ ℓ) (pT : I)
    (hpT : (pT : ℝ) = 1 / 2 + 3 / Real.sqrt ℓ) :
    ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin pT) ℓ).toOuterMeasure
      {y | ¬ IsGapHammingYes (allPosVec ℓ) (signVecOfBool y)}).toReal ≤ 1 / 25 := by
  classical
  set η : ℝ := 3 / Real.sqrt ℓ
  have hvar := centered_sq_sum_iid_coin_le (ℓ := ℓ) pT hpT
  have h2ηℓ : 2 * η * (ℓ : ℝ) = 6 * Real.sqrt ℓ := by
    dsimp [η]
    have hsq : Real.sqrt ℓ * Real.sqrt ℓ = (ℓ : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg ℓ)
    have hne : Real.sqrt ℓ ≠ 0 := by positivity
    field_simp
    nlinarith
  let μ := Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin pT) ℓ
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hmarkov : (25 * (ℓ : ℝ)) *
      (∑ y : Fin ℓ → Bool,
        if ¬ IsGapHammingYes (allPosVec ℓ) (signVecOfBool y) then (μ y).toReal else 0) ≤
      ∑ y : Fin ℓ → Bool, (μ y).toReal *
        (signInnerProd (allPosVec ℓ) (signVecOfBool y) - 2 * η * (ℓ : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hy : IsGapHammingYes (allPosVec ℓ) (signVecOfBool y)
    · simp only [hy, not_true_eq_false, ↓reduceIte, mul_zero]
      positivity
    · simp only [hy, not_false_eq_true, ↓reduceIte]
      have hy' : ¬ IsGapHammingYes (allPosVec ℓ) (signVecOfBool y) := hy
      rw [isGapHammingYes_iff] at hy'
      have hnot : signInnerProd (allPosVec ℓ) (signVecOfBool y) < Real.sqrt ℓ :=
        not_le.mp hy'
      have hdiff : signInnerProd (allPosVec ℓ) (signVecOfBool y) - 2 * η * (ℓ : ℝ) ≤
          -5 * Real.sqrt ℓ := by linarith
      have hsq : 25 * (ℓ : ℝ) ≤
          (signInnerProd (allPosVec ℓ) (signVecOfBool y) - 2 * η * (ℓ : ℝ)) ^ 2 := by
        have hsqrt_nn : 0 ≤ 5 * Real.sqrt ℓ := by positivity
        calc 25 * (ℓ : ℝ) = (5 * Real.sqrt ℓ) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg ℓ)]; ring
          _ ≤ (signInnerProd (allPosVec ℓ) (signVecOfBool y) - 2 * η * (ℓ : ℝ)) ^ 2 := by
              rw [sq_le_sq, abs_of_nonneg hsqrt_nn, abs_of_nonpos (by linarith)]
              linarith
      have hμ_nn : 0 ≤ (μ y).toReal := ENNReal.toReal_nonneg
      nlinarith
  have hℓ_pos : (0 : ℝ) < ℓ := by positivity
  have hcomb := hmarkov.trans hvar
  have hdiv : (∑ y : Fin ℓ → Bool,
      if ¬ IsGapHammingYes (allPosVec ℓ) (signVecOfBool y) then (μ y).toReal else 0) ≤
      (ℓ : ℝ) / (25 * (ℓ : ℝ)) :=
    (le_div_iff₀' (show (0 : ℝ) < 25 * ℓ by positivity)).mpr hcomb
  have hcancel : (ℓ : ℝ) / (25 * (ℓ : ℝ)) = 1 / 25 := by
    have : (ℓ : ℝ) ≠ 0 := hℓ_pos.ne'
    field_simp
  refine le_trans (le_of_eq ?_) (hdiv.trans_eq hcancel)
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : IsGapHammingYes (allPosVec ℓ) (signVecOfBool y)
  · simp only [Set.mem_ofPred_eq, hy, not_true_eq_false, ↓reduceIte]
  · simp only [Set.mem_ofPred_eq, hy, not_false_eq_true, ↓reduceIte]; rfl

/-- Tail probability of failing `IsGapHammingNo` under `iid (coin (1/2 - 3/√ℓ)) ℓ` is `≤ 1/25`. -/
private theorem prob_not_no_iid_le {ℓ : ℕ} (hℓ : 324 ≤ ℓ) (pF : I)
    (hpF : (pF : ℝ) = 1 / 2 - 3 / Real.sqrt ℓ) :
    ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin pF) ℓ).toOuterMeasure
      {y | ¬ IsGapHammingNo (allPosVec ℓ) (signVecOfBool y)}).toReal ≤ 1 / 25 := by
  classical
  set η : ℝ := -(3 / Real.sqrt ℓ)
  have hpF' : (pF : ℝ) = 1 / 2 + η := by dsimp [η]; linarith
  have hvar := centered_sq_sum_iid_coin_le (ℓ := ℓ) pF hpF'
  have h2ηℓ : 2 * η * (ℓ : ℝ) = -6 * Real.sqrt ℓ := by
    dsimp [η]
    have hne : Real.sqrt ℓ ≠ 0 := by positivity
    field_simp
    nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg ℓ)]
  let μ := Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin pF) ℓ
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hmarkov : (25 * (ℓ : ℝ)) *
      (∑ y : Fin ℓ → Bool,
        if ¬ IsGapHammingNo (allPosVec ℓ) (signVecOfBool y) then (μ y).toReal else 0) ≤
      ∑ y : Fin ℓ → Bool, (μ y).toReal *
        (signInnerProd (allPosVec ℓ) (signVecOfBool y) - 2 * η * (ℓ : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hy : IsGapHammingNo (allPosVec ℓ) (signVecOfBool y)
    · simp only [hy, not_true_eq_false, ↓reduceIte, mul_zero]
      positivity
    · simp only [hy, not_false_eq_true, ↓reduceIte]
      have hy' : ¬ IsGapHammingNo (allPosVec ℓ) (signVecOfBool y) := hy
      rw [isGapHammingNo_iff] at hy'
      have hnot : -Real.sqrt ℓ < signInnerProd (allPosVec ℓ) (signVecOfBool y) :=
        not_le.mp hy'
      have hdiff : 5 * Real.sqrt ℓ ≤
          signInnerProd (allPosVec ℓ) (signVecOfBool y) - 2 * η * (ℓ : ℝ) := by linarith
      have hsq : 25 * (ℓ : ℝ) ≤
          (signInnerProd (allPosVec ℓ) (signVecOfBool y) - 2 * η * (ℓ : ℝ)) ^ 2 := by
        have hsqrt_nn : 0 ≤ 5 * Real.sqrt ℓ := by positivity
        calc 25 * (ℓ : ℝ) = (5 * Real.sqrt ℓ) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg ℓ)]; ring
          _ ≤ (signInnerProd (allPosVec ℓ) (signVecOfBool y) - 2 * η * (ℓ : ℝ)) ^ 2 :=
              sq_le_sq' (by linarith) hdiff
      have hμ_nn : 0 ≤ (μ y).toReal := ENNReal.toReal_nonneg
      nlinarith
  have hℓ_pos : (0 : ℝ) < ℓ := by positivity
  have hcomb := hmarkov.trans hvar
  have hdiv : (∑ y : Fin ℓ → Bool,
      if ¬ IsGapHammingNo (allPosVec ℓ) (signVecOfBool y) then (μ y).toReal else 0) ≤
      (ℓ : ℝ) / (25 * (ℓ : ℝ)) :=
    (le_div_iff₀' (show (0 : ℝ) < 25 * ℓ by positivity)).mpr hcomb
  have hcancel : (ℓ : ℝ) / (25 * (ℓ : ℝ)) = 1 / 25 := by
    have : (ℓ : ℝ) ≠ 0 := hℓ_pos.ne'
    field_simp
  refine le_trans (le_of_eq ?_) (hdiv.trans_eq hcancel)
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : IsGapHammingNo (allPosVec ℓ) (signVecOfBool y)
  · simp only [Set.mem_ofPred_eq, hy, not_true_eq_false, ↓reduceIte]
  · simp only [Set.mem_ofPred_eq, hy, not_false_eq_true, ↓reduceIte]; rfl

/-- **Deterministic depth lower bound on `Query-Gap-Hamming` via `LeCam` + `Divergence.Pi`**:
for `ℓ ≥ 324`, no deterministic `GapHammingTree ℓ` of depth `K` with `8100 * (K + 1) < ℓ` can
achieve `≥ 3/25` acceptance gap between `μT` (`1/2 + 3/√ℓ`) and `μF` (`1/2 - 3/√ℓ`). -/
private theorem abs_accept_diff_le_of_depth {ℓ K : ℕ} (hℓ : 324 ≤ ℓ)
    (pF pT : I) (hpF : (pF : ℝ) = 1 / 2 - 3 / Real.sqrt ℓ)
    (hpT : (pT : ℝ) = 1 / 2 + 3 / Real.sqrt ℓ)
    (t : GapHammingTree ℓ) (ht : t.depth ≤ K) :
    |((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin pT) ℓ).toOuterMeasure
        {y | t.eval (allPosVec ℓ) (signVecOfBool y) = true}).toReal -
      ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin pF) ℓ).toOuterMeasure
        {y | t.eval (allPosVec ℓ) (signVecOfBool y) = true}).toReal| ≤
      9 * Real.sqrt (((K + 1 : ℕ) : ℝ) / (ℓ : ℝ)) := by
  let ty := restrictToAllPos t
  have hty : ty.depth ≤ K := (depth_restrictToAllPos_le t).trans ht
  have hlaw (q : PMF Bool) :
      ((Cslib.Probability.PMF.iid q ℓ).toOuterMeasure
        {y | t.eval (allPosVec ℓ) (signVecOfBool y) = true}).toReal =
      ((Cslib.Probability.PMF.iid q (K + 1)).toOuterMeasure
        {c | simCoins (K := K + 1) (fun _ ↦ none) ty c = true}).toReal := by
    have hcond : condBoolPi q (fun _ ↦ none) = Cslib.Probability.PMF.iid q ℓ :=
      (Cslib.Probability.PMF.iid_eq_pi q ℓ).symm
    have hmap := map_eval_condBoolPi_eq_iid q (fun _ ↦ none) ty hty
    rw [hcond] at hmap
    have h1 : ((Cslib.Probability.PMF.iid q ℓ).map ty.eval true).toReal =
        (((Cslib.Probability.PMF.iid q (K + 1)).map
          (simCoins (K := K + 1) (fun _ ↦ none) ty)) true).toReal :=
      congr_arg ENNReal.toReal (congr_fun (congr_arg DFunLike.coe hmap) true)
    have hL : ((Cslib.Probability.PMF.iid q ℓ).toOuterMeasure
        {y | t.eval (allPosVec ℓ) (signVecOfBool y) = true}) =
        (Cslib.Probability.PMF.iid q ℓ).map ty.eval true := by
      simp only [← eval_restrictToAllPos, ty, PMF.map_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun y ↦ ?_
      cases hy : (restrictToAllPos t).eval y <;> simp [hy]
    have hR : ((Cslib.Probability.PMF.iid q (K + 1)).toOuterMeasure
        {c | simCoins (K := K + 1) (fun _ ↦ none) ty c = true}) =
        (Cslib.Probability.PMF.iid q (K + 1)).map
          (simCoins (K := K + 1) (fun _ ↦ none) ty) true := by
      simp only [PMF.map_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun c ↦ ?_
      cases hc : simCoins (K := K + 1) (fun _ ↦ none) ty c <;> simp [hc]
    rw [hL, hR]
    exact h1
  rw [hlaw (Cslib.Probability.PMF.coin pT), hlaw (Cslib.Probability.PMF.coin pF)]
  have htv := Cslib.Probability.PMF.abs_toOuterMeasure_toReal_sub_le_dist
    (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin pT) (K + 1))
    (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin pF) (K + 1))
    {c | simCoins (K := K + 1) (fun _ ↦ none) ty c = true}
  set η : ℝ := 3 / Real.sqrt ℓ
  have hsqrt_ge : 18 ≤ Real.sqrt ℓ := by
    calc (18 : ℝ) = Real.sqrt (18 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ = Real.sqrt 324 := by norm_num
      _ ≤ Real.sqrt ℓ := Real.sqrt_le_sqrt (by exact_mod_cast hℓ)
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 6 := by
    dsimp [η]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hsupp : (Cslib.Probability.PMF.coin pT).support ⊆
      (Cslib.Probability.PMF.coin pF).support := fun b _ ↦
    Cslib.Probability.PMF.mem_support_coin_of_Ioo
      (by rw [hpF]; linarith) (by rw [hpF]; linarith) b
  let _ : MeasurableSpace Bool := ⊤
  have hpinsker := Cslib.Probability.PMF.dist_iid_le_sqrt_mul_klDiv_div_two hsupp (K + 1)
  have hkl : (InformationTheory.klDiv (Cslib.Probability.PMF.coin pT).toMeasure
      (Cslib.Probability.PMF.coin pF).toMeasure).toReal ≤ 18 * η ^ 2 := by
    simpa only [even_two.neg_pow] using
      Cslib.Probability.PMF.toReal_klDiv_coin_perturbed_le (δ := -η)
        (by rw [abs_neg, abs_of_pos hη_pos]; exact hη_le) pT pF
        (by rw [hpT]; dsimp [η]; ring) (by rw [hpF]; dsimp [η]; ring)
  calc _ ≤ dist
          (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin pT) (K + 1))
          (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin pF) (K + 1)) := htv
    _ ≤ Real.sqrt ((K + 1 : ℕ) *
          (InformationTheory.klDiv (Cslib.Probability.PMF.coin pT).toMeasure
            (Cslib.Probability.PMF.coin pF).toMeasure).toReal / 2) := hpinsker
    _ ≤ Real.sqrt ((K + 1 : ℕ) * (18 * η ^ 2) / 2) := by
          apply Real.sqrt_le_sqrt
          gcongr
    _ = 9 * Real.sqrt (((K + 1 : ℕ) : ℝ) / (ℓ : ℝ)) := by
          have hinside : ((K + 1 : ℕ) : ℝ) * (18 * η ^ 2) / 2 =
              81 * (((K + 1 : ℕ) : ℝ) / (ℓ : ℝ)) := by
            dsimp [η]
            rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg ℓ)]
            ring
          have hsqrt81 : Real.sqrt 81 = (9 : ℝ) := by
            rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [hinside, Real.sqrt_mul (by norm_num), hsqrt81]

/-- Concrete universal constant `δ = 1 / 200000 ∈ (0, 1)` witnessing Lemma 6. -/
noncomputable def gapHammingDelta : ℝ := 1 / 200000

/-- `gapHammingDelta` lies strictly in `(0, 1)`. -/
theorem gapHammingDelta_mem_Ioo : 0 < gapHammingDelta ∧ gapHammingDelta < 1 := by
  unfold gapHammingDelta
  constructor <;> norm_num

/-- Explicit-constant form of Lemma 6 (`lem:gap-hamming`) with `δ = gapHammingDelta`. -/
theorem lem_gap_hamming_delta (ℓ : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (S : Ω → GapHammingTree ℓ) (hS : SolvesQueryGapHamming P S) :
    ∃ x y : SignVec ℓ,
      ENNReal.ofReal (gapHammingDelta * (ℓ : ℝ)) ≤ ∫⁻ ω, ((S ω).accesses x y : ℝ≥0∞) ∂P := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
  · refine ⟨allPosVec 0, allPosVec 0, ?_⟩
    simp
  by_contra hcontra
  push Not at hcontra
  set δ := gapHammingDelta
  have hδ_pos : 0 < δ := gapHammingDelta_mem_Ioo.1
  let K : ℕ := ⌊12 * δ * (ℓ : ℝ)⌋₊
  let SK : Ω → GapHammingTree ℓ := fun ω ↦ (S ω).truncate K
  have hSK_meas : Measurable SK :=
    (Measurable.of_discrete (f := GapHammingTree.truncate K)).comp hS.measurable_tree
  have htrunc_err (x y : SignVec ℓ) :
      P {ω | K + 1 ≤ (S ω).accesses x y} ≤ ENNReal.ofReal (1 / 12) := by
    have hmeas_acc : Measurable fun ω ↦ ((S ω).accesses x y : ℝ≥0∞) :=
      (Measurable.of_discrete (f := fun t : GapHammingTree ℓ ↦
        (t.accesses x y : ℝ≥0∞))).comp hS.measurable_tree
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := P) hmeas_acc.aemeasurable ((K + 1 : ℕ) : ℝ≥0∞)
    have hset_eq : {ω | ((K + 1 : ℕ) : ℝ≥0∞) ≤ ((S ω).accesses x y : ℝ≥0∞)} =
        {ω | K + 1 ≤ (S ω).accesses x y} := by
      ext ω
      exact Nat.cast_le (α := ℝ≥0∞)
    rw [hset_eq] at hmarkov
    have hlt := hcontra x y
    have hfin_prod : ((K + 1 : ℕ) : ℝ≥0∞) * P {ω | K + 1 ≤ (S ω).accesses x y} ≤
        ENNReal.ofReal (δ * (ℓ : ℝ)) := hmarkov.trans hlt.le
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin_prod
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity)] at htr
    have hK_gt : 12 * δ * (ℓ : ℝ) < ((K + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (12 * δ * (ℓ : ℝ))
    have hprob_nn : 0 ≤ (P {ω | K + 1 ≤ (S ω).accesses x y}).toReal := ENNReal.toReal_nonneg
    have h12 : 12 * (δ * (ℓ : ℝ)) * (P {ω | K + 1 ≤ (S ω).accesses x y}).toReal ≤
        δ * (ℓ : ℝ) := by nlinarith
    have hδℓ_pos : 0 < δ * (ℓ : ℝ) := by positivity
    have hprob_le : (P {ω | K + 1 ≤ (S ω).accesses x y}).toReal ≤ 1 / 12 := by nlinarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal hprob_le
  have hyes_SK (x y : SignVec ℓ) (hyes : IsGapHammingYes x y) :
      (7 / 12 : ℝ) ≤ (P {ω | (SK ω).eval x y = true}).toReal := by
    have hsub : {ω | (S ω).eval x y = true} ⊆
        {ω | (SK ω).eval x y = true} ∪ {ω | K + 1 ≤ (S ω).accesses x y} := by
      intro ω hω
      by_cases hle : (S ω).accesses x y ≤ K
      · left
        change (SK ω).eval x y = true
        rw [GapHammingTree.eval_truncate_of_accesses_le hle]
        exact hω
      · right
        change K + 1 ≤ (S ω).accesses x y
        omega
    have hmeas_le := (hS.yes_prob x y hyes).trans
      ((measure_mono hsub).trans (measure_union_le _ _))
    have herr := htrunc_err x y
    have hsum_le : ENNReal.ofReal (2 / 3) ≤
        P {ω | (SK ω).eval x y = true} + ENNReal.ofReal (1 / 12) :=
      hmeas_le.trans (by gcongr)
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _,
      ENNReal.ofReal_ne_top⟩) hsum_le
    rw [ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_add (measure_ne_top P _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num)] at htr
    linarith
  have hno_SK (x y : SignVec ℓ) (hno : IsGapHammingNo x y) :
      (P {ω | (SK ω).eval x y = true}).toReal ≤ 5 / 12 := by
    have hsub : {ω | (S ω).eval x y = false} ⊆
        {ω | (SK ω).eval x y = false} ∪ {ω | K + 1 ≤ (S ω).accesses x y} := by
      intro ω hω
      by_cases hle : (S ω).accesses x y ≤ K
      · left
        change (SK ω).eval x y = false
        rw [GapHammingTree.eval_truncate_of_accesses_le hle]
        exact hω
      · right
        change K + 1 ≤ (S ω).accesses x y
        omega
    have hmeas_le := (hS.no_prob x y hno).trans
      ((measure_mono hsub).trans (measure_union_le _ _))
    have herr := htrunc_err x y
    have hsum_le : ENNReal.ofReal (2 / 3) ≤
        P {ω | (SK ω).eval x y = false} + ENNReal.ofReal (1 / 12) :=
      hmeas_le.trans (by gcongr)
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _,
      ENNReal.ofReal_ne_top⟩) hsum_le
    rw [ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_add (measure_ne_top P _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num)] at htr
    have hmeas_true : MeasurableSet {ω | (SK ω).eval x y = true} :=
      ((Measurable.of_discrete (f := fun t : GapHammingTree ℓ ↦ t.eval x y)).comp hSK_meas)
        (MeasurableSet.singleton true)
    have hcompl : {ω | (SK ω).eval x y = false} = {ω | (SK ω).eval x y = true}ᶜ := by
      ext ω; simp
    have hadd_one : (P {ω | (SK ω).eval x y = true}).toReal +
        (P {ω | (SK ω).eval x y = false}).toReal = 1 := by
      rw [hcompl, ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
        measure_add_measure_compl hmeas_true, measure_univ, ENNReal.toReal_one]
    linarith
  -- Case 1: `K = 0` (`12 δ ℓ < 1`)
  rcases Nat.eq_zero_or_pos K with hK0 | hK_pos
  · have h1_le_ℓ : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.mpr hℓ_pos
    have hsqrt_le : Real.sqrt ℓ ≤ ℓ :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hyes_all : IsGapHammingYes (allPosVec ℓ) (allPosVec ℓ) := by
      rw [isGapHammingYes_iff, signInnerProd_eq_sum]
      have hsum : (∑ _j : Fin ℓ, ((posSign : ℤ) * (posSign : ℤ) : ℝ)) = ℓ := by simp
      dsimp only [allPosVec]
      rwa [hsum]
    have hno_all : IsGapHammingNo (allPosVec ℓ) (allNegVec ℓ) := by
      rw [isGapHammingNo_iff, signInnerProd_eq_sum]
      have hsum : (∑ _j : Fin ℓ, ((posSign : ℤ) * (negSign : ℤ) : ℝ)) = -(ℓ : ℝ) := by simp
      dsimp only [allPosVec, allNegVec]
      rw [hsum]
      exact neg_le_neg hsqrt_le
    have h712 := hyes_SK (allPosVec ℓ) (allPosVec ℓ) hyes_all
    have h512 := hno_SK (allPosVec ℓ) (allNegVec ℓ) hno_all
    have hsame : {ω | (SK ω).eval (allPosVec ℓ) (allPosVec ℓ) = true} =
        {ω | (SK ω).eval (allPosVec ℓ) (allNegVec ℓ) = true} := by
      ext ω
      have hd0 : (SK ω).depth = 0 :=
        Nat.eq_zero_of_le_zero (hK0 ▸ GapHammingTree.depth_truncate_le K (S ω))
      exact Iff.of_eq (congr_arg (· = true)
        (GapHammingTree.eval_eq_of_depth_eq_zero hd0 (allPosVec ℓ) (allPosVec ℓ)
          (allPosVec ℓ) (allNegVec ℓ)))
    rw [hsame] at h712
    linarith
  -- Case 2: `1 ≤ K` (`ℓ ≥ 1 / (12 δ) > 324`)
  have hK_ge_one : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK_pos
  have hK_le : (K : ℝ) ≤ 12 * δ * (ℓ : ℝ) := Nat.floor_le (by positivity)
  have hℓ_ge : 324 ≤ ℓ := by
    have hℓ_r : (324 : ℝ) ≤ ℓ := by
      dsimp [δ, gapHammingDelta] at hK_le
      linarith
    exact_mod_cast hℓ_r
  have hsqrt_ge : 18 ≤ Real.sqrt ℓ := by
    calc (18 : ℝ) = Real.sqrt (18 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ = Real.sqrt 324 := by norm_num
      _ ≤ Real.sqrt ℓ := Real.sqrt_le_sqrt (by exact_mod_cast hℓ_ge)
  set η : ℝ := 3 / Real.sqrt ℓ
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 6 := by
    dsimp [η]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let pF : I := ⟨1 / 2 - η, ⟨by linarith, by linarith⟩⟩
  let pT : I := ⟨1 / 2 + η, ⟨by linarith, by linarith⟩⟩
  let μF := Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin pF) ℓ
  let μT := Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin pT) ℓ
  let indY (y : Fin ℓ → Bool) (ω : Ω) : ℝ :=
    if (SK ω).eval (allPosVec ℓ) (signVecOfBool y) = true then 1 else 0
  have hindY_int (y : Fin ℓ → Bool) : Integrable (indY y) P := by
    have hmeas : Measurable (indY y) :=
      (Measurable.of_discrete (f := fun t : GapHammingTree ℓ ↦
        if t.eval (allPosVec ℓ) (signVecOfBool y) = true then (1 : ℝ) else 0)).comp hSK_meas
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp [indY]; split_ifs <;> norm_num
  have hint_indY (y : Fin ℓ → Bool) :
      ∫ ω, indY y ω ∂P = (P {ω | (SK ω).eval (allPosVec ℓ) (signVecOfBool y) = true}).toReal := by
    have hmeas_ev : MeasurableSet {ω | (SK ω).eval (allPosVec ℓ) (signVecOfBool y) = true} :=
      ((Measurable.of_discrete (f := fun t : GapHammingTree ℓ ↦
        t.eval (allPosVec ℓ) (signVecOfBool y))).comp hSK_meas) (MeasurableSet.singleton true)
    have heq : indY y = {ω | (SK ω).eval (allPosVec ℓ) (signVecOfBool y) = true}.indicator 1 := by
      ext ω; dsimp [indY]; by_cases h : (SK ω).eval (allPosVec ℓ) (signVecOfBool y) = true <;>
        simp [h]
    rw [heq, integral_indicator_one hmeas_ev, Measure.real]
  let accProb (μ : PMF (Fin ℓ → Bool)) (ω : Ω) : ℝ :=
    (μ.toOuterMeasure {y | (SK ω).eval (allPosVec ℓ) (signVecOfBool y) = true}).toReal
  have haccProb_eq (μ : PMF (Fin ℓ → Bool)) (ω : Ω) :
      accProb μ ω = ∑ y : Fin ℓ → Bool, (μ y).toReal * indY y ω := by
    dsimp only [accProb, indY]
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : (SK ω).eval (allPosVec ℓ) (signVecOfBool y) = true <;> simp [hy]
  have haccProb_int (μ : PMF (Fin ℓ → Bool)) : Integrable (accProb μ) P := by
    rw [funext (haccProb_eq μ)]
    exact integrable_finsetSum _ fun y _ ↦ (hindY_int y).const_mul _
  have hint_accProb (μ : PMF (Fin ℓ → Bool)) :
      ∫ ω, accProb μ ω ∂P =
        ∑ y : Fin ℓ → Bool,
          (μ y).toReal * (P {ω | (SK ω).eval (allPosVec ℓ) (signVecOfBool y) = true}).toReal := by
    rw [funext (haccProb_eq μ), integral_finsetSum _ fun y _ ↦ (hindY_int y).const_mul _]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [integral_const_mul, hint_indY y]
  -- Lower bound under `μT`: `≥ 14 / 25`
  have hμT_ge : (14 / 25 : ℝ) ≤ ∫ ω, accProb μT ω ∂P := by
    classical
    rw [hint_accProb μT]
    have hbadT := prob_not_yes_iid_le hℓ_ge pT rfl
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at hbadT
    have hsum1 : ∑ y : Fin ℓ → Bool, (μT y).toReal = 1 := Cslib.Probability.PMF.sum_toReal μT
    let badT : Set (Fin ℓ → Bool) := {y | ¬ IsGapHammingYes (allPosVec ℓ) (signVecOfBool y)}
    have hbadT' : (∑ y : Fin ℓ → Bool, if y ∈ badT then (μT y).toReal else 0) ≤ 1 / 25 := by
      refine le_trans (le_of_eq ?_) hbadT
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : IsGapHammingYes (allPosVec ℓ) (signVecOfBool y)
      · simp only [badT, Set.mem_ofPred_eq, hy, not_true_eq_false, ↓reduceIte]
      · simp only [badT, Set.mem_ofPred_eq, hy, not_false_eq_true, ↓reduceIte]; rfl
    have hgood : (24 / 25 : ℝ) ≤ ∑ y : Fin ℓ → Bool, if y ∈ badT then 0 else (μT y).toReal := by
      have hsplit : (∑ y : Fin ℓ → Bool, (μT y).toReal) =
          (∑ y : Fin ℓ → Bool, if y ∈ badT then (μT y).toReal else 0) +
            ∑ y : Fin ℓ → Bool, if y ∈ badT then 0 else (μT y).toReal := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
      linarith
    calc (14 / 25 : ℝ) = (7 / 12 : ℝ) * (24 / 25) := by norm_num
      _ ≤ (7 / 12 : ℝ) * ∑ y : Fin ℓ → Bool, if y ∈ badT then 0 else (μT y).toReal :=
          mul_le_mul_of_nonneg_left hgood (by norm_num)
      _ = ∑ y : Fin ℓ → Bool, (if y ∈ badT then 0 else (μT y).toReal * (7 / 12)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
      _ ≤ ∑ y : Fin ℓ → Bool,
            (μT y).toReal *
              (P {ω | (SK ω).eval (allPosVec ℓ) (signVecOfBool y) = true}).toReal := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          split_ifs with hy
          · positivity
          · have hyes : IsGapHammingYes (allPosVec ℓ) (signVecOfBool y) := Classical.not_not.mp hy
            exact mul_le_mul_of_nonneg_left (hyes_SK _ _ hyes) ENNReal.toReal_nonneg
  -- Upper bound under `μF`: `≤ 11 / 25`
  have hμF_le : ∫ ω, accProb μF ω ∂P ≤ 11 / 25 := by
    classical
    rw [hint_accProb μF]
    have hbadF := prob_not_no_iid_le hℓ_ge pF rfl
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at hbadF
    let badF : Set (Fin ℓ → Bool) := {y | ¬ IsGapHammingNo (allPosVec ℓ) (signVecOfBool y)}
    have hbadF' : (∑ y : Fin ℓ → Bool, if y ∈ badF then (μF y).toReal else 0) ≤ 1 / 25 := by
      refine le_trans (le_of_eq ?_) hbadF
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : IsGapHammingNo (allPosVec ℓ) (signVecOfBool y)
      · simp only [badF, Set.mem_ofPred_eq, hy, not_true_eq_false, ↓reduceIte]
      · simp only [badF, Set.mem_ofPred_eq, hy, not_false_eq_true, ↓reduceIte]; rfl
    have hsum1 : ∑ y : Fin ℓ → Bool, (μF y).toReal = 1 := Cslib.Probability.PMF.sum_toReal μF
    have hp_le1 (y : Fin ℓ → Bool) :
        (P {ω | (SK ω).eval (allPosVec ℓ) (signVecOfBool y) = true}).toReal ≤ 1 := by
      have hle := measure_mono (μ := P) (Set.subset_univ
        {ω | (SK ω).eval (allPosVec ℓ) (signVecOfBool y) = true})
      exact (ENNReal.toReal_mono (measure_ne_top P _) hle).trans_eq (by simp)
    have hpoint (y : Fin ℓ → Bool) :
        (μF y).toReal * (P {ω | (SK ω).eval (allPosVec ℓ) (signVecOfBool y) = true}).toReal ≤
          (if y ∈ badF then (μF y).toReal else 0) * (7 / 12) + (μF y).toReal * (5 / 12) := by
      split_ifs with hy
      · have hμ_nn : 0 ≤ (μF y).toReal := ENNReal.toReal_nonneg
        nlinarith [hp_le1 y]
      · have hno : IsGapHammingNo (allPosVec ℓ) (signVecOfBool y) := Classical.not_not.mp hy
        have hμ_nn : 0 ≤ (μF y).toReal := ENNReal.toReal_nonneg
        nlinarith [hno_SK _ _ hno]
    calc ∑ y : Fin ℓ → Bool,
            (μF y).toReal *
              (P {ω | (SK ω).eval (allPosVec ℓ) (signVecOfBool y) = true}).toReal
        ≤ ∑ y : Fin ℓ → Bool,
            ((if y ∈ badF then (μF y).toReal else 0) * (7 / 12) + (μF y).toReal * (5 / 12)) :=
          Finset.sum_le_sum fun y _ ↦ hpoint y
      _ = (∑ y : Fin ℓ → Bool, if y ∈ badF then (μF y).toReal else 0) * (7 / 12) +
            (∑ y : Fin ℓ → Bool, (μF y).toReal) * (5 / 12) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ (1 / 25) * (7 / 12) + 1 * (5 / 12) := by linarith [hbadF', hsum1]
      _ ≤ 11 / 25 := by norm_num
  have hpoint_kl (ω : Ω) :
      accProb μT ω - accProb μF ω ≤ 9 * Real.sqrt (((K + 1 : ℕ) : ℝ) / (ℓ : ℝ)) :=
    (le_abs_self _).trans
      (abs_accept_diff_le_of_depth hℓ_ge pF pT rfl rfl (SK ω)
        (GapHammingTree.depth_truncate_le K (S ω)))
  have hint_diff : ∫ ω, accProb μT ω ∂P - ∫ ω, accProb μF ω ∂P ≤
      9 * Real.sqrt (((K + 1 : ℕ) : ℝ) / (ℓ : ℝ)) := by
    rw [← integral_sub (haccProb_int μT) (haccProb_int μF)]
    calc ∫ ω, (accProb μT ω - accProb μF ω) ∂P
        ≤ ∫ _ω, (9 * Real.sqrt (((K + 1 : ℕ) : ℝ) / (ℓ : ℝ))) ∂P :=
          integral_mono (haccProb_int μT |>.sub (haccProb_int μF))
            (integrable_const _) hpoint_kl
      _ = 9 * Real.sqrt (((K + 1 : ℕ) : ℝ) / (ℓ : ℝ)) := by simp [integral_const]
  have hgap : (3 / 25 : ℝ) ≤ 9 * Real.sqrt (((K + 1 : ℕ) : ℝ) / (ℓ : ℝ)) := by
    linarith [hμT_ge, hμF_le, hint_diff]
  have hsqrt_lb : (1 / 75 : ℝ) ≤ Real.sqrt (((K + 1 : ℕ) : ℝ) / (ℓ : ℝ)) := by linarith
  have hsq_lb : (1 / 5625 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) / (ℓ : ℝ) := by
    have h := mul_le_mul hsqrt_lb hsqrt_lb (by norm_num) (Real.sqrt_nonneg _)
    rwa [Real.mul_self_sqrt (by positivity), show (1 / 75 : ℝ) * (1 / 75) = 1 / 5625 by norm_num]
      at h
  have hℓ_ge_K : (ℓ : ℝ) ≤ 5625 * ((K + 1 : ℕ) : ℝ) := by
    have hℓ_pos' : (0 : ℝ) < ℓ := by positivity
    rw [le_div_iff₀ hℓ_pos'] at hsq_lb
    linarith
  have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ 24 * δ * (ℓ : ℝ) := by
    have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; rfl
    rw [hcast]
    linarith
  have hℓ_pos_r : (0 : ℝ) < ℓ := by positivity
  dsimp [δ, gapHammingDelta] at hK1_le
  linarith

/-- **Lemma 6 (`lem:gap-hamming`, `main-arxiv.tex:685-688`)**:
There exists a universal constant `δ ∈ (0, 1)` (`gapHammingDelta = 1 / 200000`) such that for every
`ℓ ∈ ℕ` and every randomized algorithm `(P, S)` solving `Query-Gap-Hamming` on `{-1, +1}^ℓ` with
success probability `≥ 2/3`, there exists an input `(x, y) ∈ {-1, +1}^ℓ × {-1, +1}^ℓ` on which the
expected number of coordinate accesses is at least `δ ℓ`. -/
theorem lem_gap_hamming :
    ∃ δ : ℝ, (0 < δ ∧ δ < 1) ∧
      ∀ (ℓ : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (S : Ω → GapHammingTree ℓ),
        SolvesQueryGapHamming P S →
        ∃ x y : SignVec ℓ,
          ENNReal.ofReal (δ * (ℓ : ℝ)) ≤ ∫⁻ ω, ((S ω).accesses x y : ℝ≥0∞) ∂P :=
  ⟨gapHammingDelta, gapHammingDelta_mem_Ioo, fun ℓ _ _ P _ S hS ↦ lem_gap_hamming_delta ℓ P S hS⟩

/-! ## Lemma 7: Merlin–Arthur secret-permutation mini-game (`main-arxiv.tex:733-764`) -/

/-- Request sent by Arthur to Merlin in each round of the Lemma 7 mini-game
(`main-arxiv.tex:736-739`). -/
inductive MerlinRequest (n : ℕ) : Type
  /-- `Random()`: Merlin answers `"yes"` (`true`) with probability `1 / (n + 1)`. -/
  | random : MerlinRequest n
  /-- `Probe(i, s)`: Merlin answers `"yes"` (`true`) iff `π(i) = s`. -/
  | probe (i s : Fin n) : MerlinRequest n
  deriving DecidableEq

instance {n : ℕ} : MeasurableSpace (MerlinRequest n) := ⊤
instance {n : ℕ} : MeasurableSingletonClass (MerlinRequest n) := ⟨fun _ ↦ trivial⟩

/-- Adaptive strategy for Arthur over `m` rounds on probability space `Ω` (`main-arxiv.tex:735`). -/
structure ArthurStrategy (Ω : Type*) [MeasurableSpace Ω] (n m : ℕ) where
  /-- Round-`t` request given Arthur's internal state `ω` and the `t` previous boolean answers. -/
  chooseReq : (t : Fin m) → Ω → (Fin t → Bool) → MerlinRequest n
  /-- Measurability in `ω` for every history `h : Fin t → Bool`. -/
  measurable_chooseReq : ∀ t h, Measurable fun ω ↦ chooseReq t ω h

/-- Single-round answer of Merlin given secret permutation `π` and round coin `c ∈ Fin (n + 1)`
(`c.1 = 0` occurs with uniform probability `1 / (n + 1)`). -/
def merlinAnswer {n : ℕ} (π : Equiv.Perm (Fin n)) (c : Fin (n + 1)) : MerlinRequest n → Bool
  | .random => decide (c.1 = 0)
  | .probe i s => decide (π i = s)

/-- `merlinAnswer` on `.random` returns `decide (c.1 = 0)`. -/
@[simp]
theorem merlinAnswer_random {n : ℕ} (π : Equiv.Perm (Fin n)) (c : Fin (n + 1)) :
    merlinAnswer π c .random = decide (c.1 = 0) := by rfl

/-- `merlinAnswer` on `.probe i s` returns `decide (π i = s)`. -/
@[simp]
theorem merlinAnswer_probe {n : ℕ} (π : Equiv.Perm (Fin n)) (c : Fin (n + 1)) (i s : Fin n) :
    merlinAnswer π c (.probe i s) = decide (π i = s) := by rfl

/-- Prefix transcript of Merlin's boolean answers over the first `k` rounds (`k ≤ m`). -/
def merlinPrefix {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (strat : ArthurStrategy Ω n m) (ω : Ω) (π : Equiv.Perm (Fin n))
    (coins : Fin m → Fin (n + 1)) : (k : ℕ) → k ≤ m → (Fin k → Bool)
  | 0, _ => Fin.elim0
  | k + 1, hk =>
      let prev := merlinPrefix strat ω π coins k (Nat.le_of_succ_le hk)
      let t : Fin m := ⟨k, hk⟩
      let ans := merlinAnswer π (coins t) (strat.chooseReq t ω prev)
      Fin.snoc prev ans

/-- Full `m`-round answer transcript of the Merlin–Arthur game. -/
def merlinTranscript {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (strat : ArthurStrategy Ω n m) (ω : Ω) (π : Equiv.Perm (Fin n))
    (coins : Fin m → Fin (n + 1)) : Fin m → Bool :=
  merlinPrefix strat ω π coins m le_rfl

/-- `merlinTranscript` equals the full `m`-round `merlinPrefix`. -/
theorem merlinTranscript_eq_prefix {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (strat : ArthurStrategy Ω n m) (ω : Ω) (π : Equiv.Perm (Fin n))
    (coins : Fin m → Fin (n + 1)) :
    merlinTranscript strat ω π coins = merlinPrefix strat ω π coins m le_rfl := by rfl

/-- Boolean indicator that Merlin ever answers `"yes"` (`true`) during the `m` rounds
(`main-arxiv.tex:741`). -/
def merlinEverYes {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (strat : ArthurStrategy Ω n m) (ω : Ω) (π : Equiv.Perm (Fin n))
    (coins : Fin m → Fin (n + 1)) : Bool :=
  decide (∃ t : Fin m, merlinTranscript strat ω π coins t = true)

/-- `merlinEverYes` holds iff some round of `merlinTranscript` returns `true`. -/
theorem merlinEverYes_eq_true_iff {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (strat : ArthurStrategy Ω n m) (ω : Ω) (π : Equiv.Perm (Fin n))
    (coins : Fin m → Fin (n + 1)) :
    merlinEverYes strat ω π coins = true ↔ ∃ t : Fin m, merlinTranscript strat ω π coins t = true :=
  by simp [merlinEverYes]

/-- Earlier entries of `merlinPrefix (k + 1)` agree with `merlinPrefix k`. -/
theorem merlinPrefix_apply_castAdd {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (strat : ArthurStrategy Ω n m) (ω : Ω) (π : Equiv.Perm (Fin n))
    (coins : Fin m → Fin (n + 1)) {k : ℕ} (hk : k + 1 ≤ m) (j : Fin k) :
    merlinPrefix strat ω π coins (k + 1) hk (Fin.castSucc j) =
      merlinPrefix strat ω π coins k (Nat.le_of_succ_le hk) j := by
  simp [merlinPrefix, Fin.snoc_castSucc]

/-- Last entry of `merlinPrefix (k + 1)` is Merlin's answer at round `k`. -/
theorem merlinPrefix_last {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (strat : ArthurStrategy Ω n m) (ω : Ω) (π : Equiv.Perm (Fin n))
    (coins : Fin m → Fin (n + 1)) {k : ℕ} (hk : k + 1 ≤ m) :
    merlinPrefix strat ω π coins (k + 1) hk (Fin.last k) =
      merlinAnswer π (coins ⟨k, hk⟩)
        (strat.chooseReq ⟨k, hk⟩ ω (merlinPrefix strat ω π coins k (Nat.le_of_succ_le hk))) := by
  simp [merlinPrefix, Fin.snoc_last]

private theorem merlinTranscript_eq_prefix_last {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (strat : ArthurStrategy Ω n m) (ω : Ω) (π : Equiv.Perm (Fin n))
    (coins : Fin m → Fin (n + 1)) :
    ∀ {r : ℕ} (hr : r ≤ m) (j : Fin r),
      merlinPrefix strat ω π coins r hr j = merlinTranscript strat ω π coins ⟨j.1, j.2.trans_le hr⟩
  | r, hr, j => by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr
      induction d generalizing r hr with
      | zero =>
          have hrm : r = m := by omega
          subst hrm
          rfl
      | succ d ih =>
          have hr1 : r + 1 ≤ m := by omega
          have hstep := merlinPrefix_apply_castAdd strat ω π coins hr1 j
          rw [← hstep]
          exact ih (r + 1) hr1 (Fin.castSucc j) (by omega)

/-- Key deterministic-all-`"no"`-path observation (`main-arxiv.tex:753`): if Merlin ever answers
`"yes"`, then at the *first* `"yes"` round `t₀`, all earlier answers were `false`, so Arthur's
request at `t₀` equals `strat.chooseReq t₀ ω (fun _ ↦ false)`. -/
private theorem exists_noPath_hit_of_merlinEverYes {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (strat : ArthurStrategy Ω n m) (ω : Ω) (π : Equiv.Perm (Fin n))
    (coins : Fin m → Fin (n + 1))
    (hyes : merlinEverYes strat ω π coins = true) :
    ∃ t₀ : Fin m,
      merlinAnswer π (coins t₀) (strat.chooseReq t₀ ω (fun _ ↦ false)) = true := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < m, merlinTranscript strat ω π coins ⟨k, hk⟩ = true := by
    rcases of_decide_eq_true hyes with ⟨⟨k, hk⟩, htr⟩
    exact ⟨k, hk, htr⟩
  let k₀ := Nat.find hex
  obtain ⟨hk₀, htr₀⟩ := Nat.find_spec hex
  have hprev_false : merlinPrefix strat ω π coins k₀ hk₀.le = fun _ ↦ false := by
    ext j
    rw [merlinTranscript_eq_prefix_last strat ω π coins hk₀.le j]
    by_contra hne
    have htrue : merlinTranscript strat ω π coins ⟨j.1, j.2.trans_le hk₀.le⟩ = true := by
      cases h : merlinTranscript strat ω π coins ⟨j.1, j.2.trans_le hk₀.le⟩
      · exact (hne h).elim
      · rfl
    exact Nat.find_min hex j.2 ⟨j.2.trans hk₀, htrue⟩
  have hlast := merlinPrefix_last strat ω π coins hk₀
  have htr_eq := merlinTranscript_eq_prefix_last strat ω π coins (Nat.succ_le_of_lt hk₀)
    (Fin.last k₀)
  refine ⟨⟨k₀, hk₀⟩, ?_⟩
  rw [← hprev_false, ← hlast, htr_eq]
  exact htr₀

/-- Exact fiber count of `{π : Perm (Fin n) | π i = s}`: `n * #{π | π i = s} = n!`. -/
private theorem mul_card_perm_apply_eq {n : ℕ} (i s : Fin n) :
    n * (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π i = s).card =
      Fintype.card (Equiv.Perm (Fin n)) := by
  classical
  have hpart : (Finset.univ : Finset (Equiv.Perm (Fin n))).card =
      ∑ target : Fin n, (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π i = target).card :=
    Finset.card_eq_sum_card_fiberwise (fun π _ ↦ Finset.mem_univ (π i))
  have hbij (target : Fin n) :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π i = target).card =
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π i = s).card := by
    refine Finset.card_bij (fun π _ ↦ Equiv.swap target s * π) ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      exact ⟨Finset.mem_univ _, by simp [Equiv.Perm.mul_apply, hπ.2]⟩
    · intro π₁ _ π₂ _ heq
      exact mul_left_cancel heq
    · intro π hπ
      rw [Finset.mem_filter] at hπ
      refine ⟨Equiv.swap target s * π, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simp [Equiv.Perm.mul_apply, hπ.2]⟩
      · simp [← mul_assoc]
  rw [← Finset.card_univ, hpart]
  simp [hbij]

/-- Numerical bound `2^{-9 / δ} < 2 δ / 5` for every `δ ∈ (0, 1)`. -/
private theorem two_rpow_neg_nine_div_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (2 : ℝ) ^ (-9 / δ) ≤ 2 * δ / 5 := by
  have hlog2_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp_half : Real.exp (1 / 2) ≤ 2 := by
      have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) ≤ (2 : ℝ) * 2 := by
        have hsq' : (Real.exp (1 / 2)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
          rw [← Real.exp_nat_mul]
          norm_num
          linarith [Real.exp_one_lt_d9]
        simpa only [sq] using hsq'
      exact nonneg_le_nonneg_of_sq_le_sq (by norm_num) hsq
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
      _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp_half
  set y : ℝ := (9 / δ) * Real.log 2
  have hy_ge : 9 / (2 * δ) ≤ y := by
    dsimp [y]
    have h9 : 0 ≤ 9 / δ := by positivity
    calc 9 / (2 * δ) = (9 / δ) * (1 / 2) := by ring
      _ ≤ (9 / δ) * Real.log 2 := mul_le_mul_of_nonneg_left hlog2_ge_half h9
  have hy_gt_4 : 9 / 2 ≤ y := by
    have : 9 / 2 ≤ 9 / (2 * δ) := by
      rw [div_le_div_iff₀ zero_lt_two (by positivity)]
      linarith
    linarith
  have hcubic : y ^ 3 / 6 ≤ Real.exp y := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ y by linarith) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, div_one, zero_add] at hsum
    have h1 : 0 ≤ 1 + y + y ^ 2 / (2 : ℕ) := by positivity
    have hfact : ((6 : ℕ) : ℝ) = 6 := by norm_num
    linarith
  have h2pow_pos : (2 : ℝ) ^ (9 / δ) = Real.exp y := by
    rw [Real.rpow_def_of_pos zero_lt_two]
    dsimp [y]
    ring_nf
  have h2pow_gt : 5 / (2 * δ) ≤ (2 : ℝ) ^ (9 / δ) := by
    rw [h2pow_pos]
    refine le_trans ?_ hcubic
    have hy2 : (9 / 2 : ℝ) ^ 2 ≤ y ^ 2 := sq_le_sq' (by linarith) hy_gt_4
    calc 5 / (2 * δ) ≤ (81 / 4) * (9 / (2 * δ)) / 6 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : (81 / 4 : ℝ) * (9 / (2 * δ)) * (2 * δ) = 729 / 4 := by
              field_simp; ring
            linarith
      _ ≤ y ^ 2 * y / 6 := by
            gcongr
            nlinarith
      _ = y ^ 3 / 6 := by ring
  have hinv : (2 : ℝ) ^ (-9 / δ) = ((2 : ℝ) ^ (9 / δ))⁻¹ := by
    rw [neg_div, Real.rpow_neg zero_le_two]
  rw [hinv]
  have h1 : ((2 : ℝ) ^ (9 / δ))⁻¹ ≤ (5 / (2 * δ))⁻¹ :=
    inv_anti₀ (by positivity) h2pow_gt
  exact h1.trans_eq (by field_simp)

/-- Measurability of `{ω | merlinPrefix strat ω π coins k hk = h}` for every fixed `(π, coins)`
and prefix `h : Fin k → Bool`. -/
private theorem measurableSet_merlinPrefix_eq {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (strat : ArthurStrategy Ω n m) (π : Equiv.Perm (Fin n))
    (coins : Fin m → Fin (n + 1)) :
    ∀ (k : ℕ) (hk : k ≤ m) (h : Fin k → Bool),
      MeasurableSet {ω | merlinPrefix strat ω π coins k hk = h}
  | 0, _, h => by
      have heq : {ω | merlinPrefix strat ω π coins 0 (Nat.zero_le m) = h} = Set.univ := by
        ext ω
        simp only [Set.mem_univ, iff_true]
        ext j
        exact j.elim0
      rw [heq]
      exact MeasurableSet.univ
  | k + 1, hk, h => by
      let h₀ : Fin k → Bool := fun j ↦ h j.castSucc
      let t : Fin m := ⟨k, hk⟩
      have hset_eq : {ω | merlinPrefix strat ω π coins (k + 1) hk = h} =
          {ω | merlinPrefix strat ω π coins k (Nat.le_of_succ_le hk) = h₀} ∩
            ((fun ω ↦ merlinAnswer π (coins t) (strat.chooseReq t ω h₀)) ⁻¹' {h (Fin.last k)}) := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro hpre
          have hprev : merlinPrefix strat ω π coins k (Nat.le_of_succ_le hk) = h₀ := by
            ext j
            rw [← merlinPrefix_apply_castAdd strat ω π coins hk j, hpre]
          refine ⟨hprev, ?_⟩
          have hlast := merlinPrefix_last strat ω π coins hk
          rw [hpre, hprev] at hlast
          exact hlast.symm
        · rintro ⟨hprev, hlast⟩
          ext j
          refine Fin.lastCases ?_ ?_ j
          · rw [merlinPrefix_last strat ω π coins hk, hprev, hlast]
          · intro i
            rw [merlinPrefix_apply_castAdd strat ω π coins hk i, hprev]
      rw [hset_eq]
      refine (measurableSet_merlinPrefix_eq strat π coins k (Nat.le_of_succ_le hk) h₀).inter ?_
      exact ((Measurable.of_discrete (f := merlinAnswer π (coins t))).comp
        (strat.measurable_chooseReq t h₀)) (MeasurableSet.singleton _)

private theorem measurableSet_merlinEverYes {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (strat : ArthurStrategy Ω n m) (π : Equiv.Perm (Fin n))
    (coins : Fin m → Fin (n + 1)) :
    MeasurableSet {ω | merlinEverYes strat ω π coins = true} := by
  classical
  let goodTr : Finset (Fin m → Bool) :=
    Finset.univ.filter fun tr : Fin m → Bool ↦ ∃ t : Fin m, tr t = true
  have heq : {ω | merlinEverYes strat ω π coins = true} =
      ⋃ tr ∈ goodTr, {ω | merlinTranscript strat ω π coins = tr} := by
    ext ω
    simp [merlinEverYes, goodTr]
  rw [heq]
  exact MeasurableSet.biUnion goodTr.countable_toSet fun tr _ ↦
    measurableSet_merlinPrefix_eq strat π coins m le_rfl tr

private theorem toOuterMeasure_uniformOfFintype_eq_card_div {α : Type*} [Fintype α] [Nonempty α]
    (p : α → Bool) :
    ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure {a | p a = true}).toReal =
      ((Finset.univ.filter fun a ↦ p a = true).card : ℝ) / (Fintype.card α : ℝ) := by
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.card_filter, Nat.cast_sum,
    div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  by_cases hp : p a = true <;> simp [hp]

private theorem integrable_uniformOfFintype_bool {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [Nonempty α] (P : Measure Ω) [IsFiniteMeasure P]
    (p : Ω → α → Bool) (hp : ∀ a, MeasurableSet {ω | p ω a = true}) :
    Integrable (fun ω ↦
      ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure
        {a | p ω a = true}).toReal) P := by
  let c : ℝ := ((Fintype.card α : ℝ))⁻¹
  have hsum : (fun ω ↦
      ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure
        {a | p ω a = true}).toReal) =
      fun ω ↦ ∑ a : α, c * (if p ω a = true then (1 : ℝ) else 0) := by
    ext ω
    rw [toOuterMeasure_uniformOfFintype_eq_card_div, div_eq_mul_inv, mul_comm _ c,
      Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hpa : p ω a = true <;> simp [hpa]
  rw [hsum]
  refine integrable_finsetSum _ fun a _ ↦ Integrable.const_mul ?_ c
  have hmeas : Measurable fun ω ↦ if p ω a = true then (1 : ℝ) else 0 :=
    measurable_const.ite (hp a) measurable_const
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  split_ifs <;> norm_num

private theorem mul_card_coin_apply_zero (n m : ℕ) (t : Fin m) :
    (n + 1) * (Finset.univ.filter fun c : Fin m → Fin (n + 1) ↦
        c t = (⟨0, Nat.succ_pos n⟩ : Fin (n + 1))).card =
      Fintype.card (Fin m → Fin (n + 1)) := by
  let z0 : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
  let coinHit : Finset (Fin m → Fin (n + 1)) :=
    Finset.univ.filter fun c : Fin m → Fin (n + 1) ↦ c t = z0
  have hpart : (Finset.univ : Finset (Fin m → Fin (n + 1))).card =
      ∑ v : Fin (n + 1),
        (Finset.univ.filter fun c : Fin m → Fin (n + 1) ↦ c t = v).card :=
    Finset.card_eq_sum_card_fiberwise (fun c _ ↦ Finset.mem_univ (c t))
  have hbij (v : Fin (n + 1)) :
      (Finset.univ.filter fun c : Fin m → Fin (n + 1) ↦ c t = v).card = coinHit.card := by
    let φ : (Fin m → Fin (n + 1)) → (Fin m → Fin (n + 1)) :=
      fun c ↦ Function.update c t (Equiv.swap v z0 (c t))
    have hinv (c : Fin m → Fin (n + 1)) : φ (φ c) = c := by
      ext s
      by_cases hs : s = t <;> simp [φ, hs]
    refine Finset.card_bij (fun c _ ↦ φ c) ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter] at hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [φ, hc.2]⟩
    · intro c₁ _ c₂ _ heq
      calc c₁ = φ (φ c₁) := (hinv c₁).symm
        _ = φ (φ c₂) := by rw [heq]
        _ = c₂ := hinv c₂
    · intro c hc
      rw [Finset.mem_filter] at hc
      refine ⟨φ c, ?_, hinv c⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [φ, hc.2]⟩
  rw [← Finset.card_univ, hpart]
  simp [hbij, coinHit, z0]

private theorem merlin_card_hit_le {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (strat : ArthurStrategy Ω n m) (ω : Ω) :
    n * (Finset.univ.filter fun mr : Equiv.Perm (Fin n) × (Fin m → Fin (n + 1)) ↦
        merlinEverYes strat ω mr.1 mr.2 = true).card ≤
      m * Fintype.card (Equiv.Perm (Fin n) × (Fin m → Fin (n + 1))) := by
  let U := Finset.univ.filter fun mr : Equiv.Perm (Fin n) × (Fin m → Fin (n + 1)) ↦
    merlinEverYes strat ω mr.1 mr.2 = true
  let roundHit (t : Fin m) : Finset (Equiv.Perm (Fin n) × (Fin m → Fin (n + 1))) :=
    Finset.univ.filter fun mr ↦
      merlinAnswer mr.1 (mr.2 t) (strat.chooseReq t ω (fun _ ↦ false)) = true
  have hU_sub : U ⊆ Finset.univ.biUnion roundHit := by
    intro mr hmr
    rcases exists_noPath_hit_of_merlinEverYes strat ω mr.1 mr.2 (Finset.mem_filter.mp hmr).2
      with ⟨t₀, ht₀⟩
    exact Finset.mem_biUnion.mpr ⟨t₀, Finset.mem_univ t₀, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ht₀⟩⟩
  have hround (t : Fin m) :
      n * (roundHit t).card ≤ Fintype.card (Equiv.Perm (Fin n) × (Fin m → Fin (n + 1))) := by
    rw [Fintype.card_prod]
    cases hreq : strat.chooseReq t ω (fun _ ↦ false) with
    | random =>
        let z0 : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
        let coinHit : Finset (Fin m → Fin (n + 1)) :=
          Finset.univ.filter fun c : Fin m → Fin (n + 1) ↦ c t = z0
        have hprod_eq : roundHit t =
            (Finset.univ : Finset (Equiv.Perm (Fin n))) ×ˢ coinHit := by
          ext ⟨π, c⟩
          simp only [roundHit, hreq, merlinAnswer, coinHit, Finset.mem_filter,
            Finset.mem_product, Finset.mem_univ, true_and, decide_eq_true_eq]
          exact ⟨fun h ↦ Fin.ext h, fun h ↦ congr_arg Fin.val h⟩
        rw [hprod_eq, Finset.card_product, Finset.card_univ]
        calc n * (Fintype.card (Equiv.Perm (Fin n)) * coinHit.card)
            ≤ (n + 1) * (Fintype.card (Equiv.Perm (Fin n)) * coinHit.card) :=
              Nat.mul_le_mul_right _ (Nat.le_succ n)
          _ = Fintype.card (Equiv.Perm (Fin n)) * ((n + 1) * coinHit.card) := by ring
          _ = Fintype.card (Equiv.Perm (Fin n)) * Fintype.card (Fin m → Fin (n + 1)) := by
              rw [mul_card_coin_apply_zero n m t]
    | probe i s =>
        let permHit : Finset (Equiv.Perm (Fin n)) :=
          Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π i = s
        have hprod_eq : roundHit t =
            permHit ×ˢ (Finset.univ : Finset (Fin m → Fin (n + 1))) := by
          ext ⟨π, c⟩
          simp [roundHit, hreq, merlinAnswer, permHit]
        rw [hprod_eq, Finset.card_product, Finset.card_univ]
        exact (calc n * (permHit.card * Fintype.card (Fin m → Fin (n + 1)))
            = (n * permHit.card) * Fintype.card (Fin m → Fin (n + 1)) := by ring
          _ = Fintype.card (Equiv.Perm (Fin n)) * Fintype.card (Fin m → Fin (n + 1)) := by
              rw [mul_card_perm_apply_eq i s]).le
  calc n * U.card
      ≤ n * (Finset.univ.biUnion roundHit).card :=
        Nat.mul_le_mul_left n (Finset.card_le_card hU_sub)
    _ ≤ n * ∑ t : Fin m, (roundHit t).card :=
        Nat.mul_le_mul_left n Finset.card_biUnion_le
    _ = ∑ t : Fin m, n * (roundHit t).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _t : Fin m, Fintype.card (Equiv.Perm (Fin n) × (Fin m → Fin (n + 1))) :=
        Finset.sum_le_sum fun t _ ↦ hround t
    _ = m * Fintype.card (Equiv.Perm (Fin n) × (Fin m → Fin (n + 1))) := by simp

/-- **Lemma 7 (`lem:mini-game`, `main-arxiv.tex:733-764`)**:
In any `m`-round game with `(m : ℝ) ≤ 2^{-9/δ} n` (in particular `m = ⌊2^{-9/δ} n⌋₊`) where Merlin
draws a uniform secret permutation `π` of `Fin n` and answers `Random()` with `"yes"` with
probability `1 / (n + 1)` and `Probe(i, s)` with `"yes"` iff `π i = s`, for every adaptive
randomized strategy `strat` of Arthur over `(Ω, P)`, the probability that Merlin ever answers
`"yes"` is at most `2 δ / 5`. -/
theorem lem_mini_game {n m : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : (m : ℝ) ≤ (2 : ℝ) ^ (-9 / δ) * (n : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (strat : ArthurStrategy Ω n m) :
    (∫ ω, ((Cslib.Probability.PMF.uniformOfFintype
        (Equiv.Perm (Fin n) × (Fin m → Fin (n + 1)))).toOuterMeasure
        {mr | merlinEverYes strat ω mr.1 mr.2 = true}).toReal ∂P) ≤
      2 * δ / 5 := by
  have hpoint (ω : Ω) :
      ((Cslib.Probability.PMF.uniformOfFintype
          (Equiv.Perm (Fin n) × (Fin m → Fin (n + 1)))).toOuterMeasure
        {mr | merlinEverYes strat ω mr.1 mr.2 = true}).toReal ≤ 2 * δ / 5 := by
    rw [toOuterMeasure_uniformOfFintype_eq_card_div
      (fun mr : Equiv.Perm (Fin n) × (Fin m → Fin (n + 1)) ↦ merlinEverYes strat ω mr.1 mr.2)]
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · have hcard0 : (Finset.univ.filter fun mr : Equiv.Perm (Fin n) × (Fin m → Fin (n + 1)) ↦
          merlinEverYes strat ω mr.1 mr.2 = true).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro mr _ hyes
        rcases of_decide_eq_true hyes with ⟨t, _⟩
        have ht := t.2
        omega
      rw [hcard0, Nat.cast_zero, zero_div]
      positivity
    have hn_pos : 0 < n := by
      by_contra hn0
      have h0 : n = 0 := by omega
      have hm_le0 : (m : ℝ) ≤ 0 := by simpa [h0] using hm
      have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      linarith
    have hU_real : (n : ℝ) * ((Finset.univ.filter
        fun mr : Equiv.Perm (Fin n) × (Fin m → Fin (n + 1)) ↦
          merlinEverYes strat ω mr.1 mr.2 = true).card : ℝ) ≤
        (m : ℝ) * (Fintype.card (Equiv.Perm (Fin n) × (Fin m → Fin (n + 1))) : ℝ) := by
      exact_mod_cast merlin_card_hit_le strat ω
    have hn_pos_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have htot_pos_r : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n) × (Fin m → Fin (n + 1))) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hprob_le_mn : ((Finset.univ.filter
        fun mr : Equiv.Perm (Fin n) × (Fin m → Fin (n + 1)) ↦
          merlinEverYes strat ω mr.1 mr.2 = true).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin n) × (Fin m → Fin (n + 1))) : ℝ) ≤ (m : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ htot_pos_r hn_pos_r]
      linarith
    have hmn_le : (m : ℝ) / (n : ℝ) ≤ (2 : ℝ) ^ (-9 / δ) := (div_le_iff₀ hn_pos_r).mpr hm
    exact hprob_le_mn.trans (hmn_le.trans (two_rpow_neg_nine_div_le hδ0 hδ1))
  have hprob_int := integrable_uniformOfFintype_bool P
    (fun ω (mr : Equiv.Perm (Fin n) × (Fin m → Fin (n + 1))) ↦ merlinEverYes strat ω mr.1 mr.2)
    (fun mr ↦ measurableSet_merlinEverYes strat mr.1 mr.2)
  calc ∫ ω, ((Cslib.Probability.PMF.uniformOfFintype
          (Equiv.Perm (Fin n) × (Fin m → Fin (n + 1)))).toOuterMeasure
        {mr | merlinEverYes strat ω mr.1 mr.2 = true}).toReal ∂P
      ≤ ∫ _ω, (2 * δ / 5) ∂P := integral_mono hprob_int (integrable_const _) hpoint
    _ = 2 * δ / 5 := by simp [integral_const]

end Papers.arxiv_2410_00996
