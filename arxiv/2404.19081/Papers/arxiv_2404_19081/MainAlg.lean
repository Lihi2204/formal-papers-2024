module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxime Flin, Parth Mittal, "$(\Delta + 1)$
   Vertex Coloring in $O(n)$ Communication", arXiv:2404.19081, https://arxiv.org/abs/2404.19081.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19081.Defs
public import Papers.arxiv_2404_19081.SlackInt
import Papers.arxiv_2404_19081.Prelims
import Papers.arxiv_2404_19081.NonDet
import CslibFrontier.Computability.Communication.Newman
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Algorithm 3, Main Theorem (Theorem 1), and Private-Randomness Corollary (Corollary 1)

This module formalizes Section 4.3 (`main.tex:1188-1247`) and the headline Theorem 1 & Corollary 1
(`main.tex:567-584`) of Flin and Mittal (2024):

* **Algorithm 3 (`alg:actual`, `main.tex:1193-1202`)**: `algActual`, sampling a uniformly random
  vertex permutation `π : Equiv.Perm (Fin n)` and independent Algorithm 2 (`algSetInt`) coin
  tuples per step, coloring vertices in order `π`.
* **Zero-error correctness**: `algActual_zeroError`.
* **Per-step adapted cost decomposition** (`algActualStepCost`, `bitsSent_algActualProtocol_eq_sum`,
  `algActualStepCost_adapted`, `algActualStepCost_le`, `algActualStepCost_cond_mean_le`),
  reused both here and in the high-probability analyses (`HighProbSmall.lean`,
  `HighProbLarge.lean`).
* **Theorem 1 (`thm:main`, `main.tex:567-571, 1204-1240`)**: `thm_main_explicit` and `thm_main`,
  proving that `algActual` solves $(\Delta + 1)$-coloring with zero error and $O(n)$ expected
  communication.
* **Corollary 1 (`main.tex:581-583`)**: `cor_private_randomness`, deriving a worst-case $O(n)$-bit
  private-coin protocol with error at most $1/3$ via Markov truncation (`truncateProtocol`) and
  Newman's theorem (`Cslib.Communication.PrivateCoin.ecomplexity_le_add_clog`).
-/

public section

namespace Papers.arxiv_2404_19081

open Cslib Cslib.Communication Cslib.Probability Finset
open scoped ENNReal

/-! ### Algorithm 3 (`alg:actual`, `main.tex:1193-1202`) -/

/-- Type of random coin samples used by a single invocation of Algorithm 2 at `m = Δ + 1`. -/
abbrev StepCoins (Δ : ℕ) : Type :=
  Fin (Nat.clog 2 (Δ + 1)) → Finset (Fin (Δ + 1))

/-- Take the first `k` entries of an `n`-tuple `C`. -/
private def takePrefix {n : ℕ} {α : Type*} (k : ℕ) (hk : k ≤ n) (C : Fin n → α) : Fin k → α :=
  fun i => C ⟨i.1, i.2.trans_le hk⟩

/-- Prefix of Algorithm 3 coloring the first `k` vertices in order `π` using per-step coins `C`. -/
private noncomputable def actualPrefixProtocol {n Δ : ℕ} (π : Equiv.Perm (Fin n)) :
    (k : ℕ) → k ≤ n → (Fin k → StepCoins Δ) →
      Protocol (SimpleGraph (Fin n)) (SimpleGraph (Fin n)) (Fin n → Fin (Δ + 1))
  | 0, _, _ => Protocol.output fun _ => ⟨0, Nat.zero_lt_succ Δ⟩
  | k + 1, hk, C =>
      (actualPrefixProtocol π k (Nat.le_of_succ_le hk) (Fin.init C)).bind fun col =>
        let v : Fin n := π.symm ⟨k, hk⟩
        let stepP := (algSetIntProtocol (Δ + 1) (Nat.succ_pos Δ) (C (Fin.last k))).comap
          (fun G_A : SimpleGraph (Fin n) => by
            classical exact ((G_A.neighborFinset v).filter fun u => π u < π v).image col)
          (fun G_B : SimpleGraph (Fin n) => by
            classical exact ((G_B.neighborFinset v).filter fun u => π u < π v).image col)
        stepP.map fun c => Function.update col v c

/-- Deterministic instantiation of Algorithm 3 for a fixed permutation `π` and step coins `C`. -/
noncomputable def algActualProtocol {n Δ : ℕ} (π : Equiv.Perm (Fin n))
    (C : Fin n → StepCoins Δ) :
    Protocol (SimpleGraph (Fin n)) (SimpleGraph (Fin n)) (Fin n → Fin (Δ + 1)) :=
  actualPrefixProtocol π n le_rfl C

/-- Distribution of independent per-step Algorithm 2 coins across all `n` steps. -/
noncomputable def algActualStepCoinPMF (n Δ : ℕ) : PMF (Fin n → StepCoins Δ) :=
  Cslib.Probability.PMF.pi fun _ : Fin n => algSetIntCoinPMF (Δ + 1)

/-- **Algorithm 3 (`alg:actual`, `main.tex:1193-1202`)**: zero-error public-coin protocol for
$(\Delta + 1)$-coloring that samples a uniform random ordering `π : Equiv.Perm (Fin n)` and runs
Algorithm 2 (`algSetInt`) with fresh independent coins on each vertex in order `π`. -/
noncomputable def algActual (n Δ : ℕ) :
    PublicCoin (SimpleGraph (Fin n)) (SimpleGraph (Fin n)) (Fin n → Fin (Δ + 1)) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π =>
    (algActualStepCoinPMF n Δ).map fun C => algActualProtocol π C

/-! ### Zero-Error Correctness of Algorithm 3 -/

private theorem actualPrefixProtocol_proper {n Δ : ℕ} (π : Equiv.Perm (Fin n))
    (G_A G_B : SimpleGraph (Fin n)) (hvalid : ValidGraphPartition Δ G_A G_B) :
    ∀ (k : ℕ) (hk : k ≤ n) (C : Fin k → StepCoins Δ) (u w : Fin n),
      (π u).1 < k → (π w).1 < k → (G_A ⊔ G_B).Adj u w →
        (actualPrefixProtocol π k hk C).run G_A G_B u ≠
          (actualPrefixProtocol π k hk C).run G_A G_B w
  | 0, _, _, _, _, hu, _, _ => absurd hu (Nat.not_lt_zero _)
  | k + 1, hk, C, u, w, hu, hw, hadj => by
      classical
      simp only [actualPrefixProtocol, Protocol.run_bind, Protocol.run_map, Protocol.run_comap]
      set col := (actualPrefixProtocol π k (Nat.le_of_succ_le hk) (Fin.init C)).run G_A G_B
      set v : Fin n := π.symm ⟨k, hk⟩
      have hv : (π v).1 = k := by simp [v]
      let X : Finset (Fin (Δ + 1)) := ((G_A.neighborFinset v).filter fun z => π z < π v).image col
      let Y : Finset (Fin (Δ + 1)) := ((G_B.neighborFinset v).filter fun z => π z < π v).image col
      have hX_le : X.card ≤ predDegree G_A π v := by
        rw [predDegree_eq_card_filter]; exact card_image_le
      have hY_le : Y.card ≤ predDegree G_B π v := by
        rw [predDegree_eq_card_filter]; exact card_image_le
      have hlt : X.card + Y.card < Δ + 1 := by
        have hsup := predDegree_sup_of_disjoint hvalid.disjoint π v
        have hdeg := (predDegree_le_vertexDegree (G_A ⊔ G_B) π v).trans (hvalid.degree_le v)
        omega
      have hspec := (algSetIntProtocol_solves (Δ + 1) (Nat.succ_pos Δ) (C (Fin.last k))
        X trivial Y trivial).mem_compl hlt
      set c := (algSetIntProtocol (Δ + 1) (Nat.succ_pos Δ) (C (Fin.last k))).run X Y
      have hcX : c ∉ X := hspec.1
      have hcY : c ∉ Y := hspec.2
      have hih := actualPrefixProtocol_proper π G_A G_B hvalid k (Nat.le_of_succ_le hk) (Fin.init C)
      change Function.update col v c u ≠ Function.update col v c w
      by_cases hu' : (π u).1 < k <;> by_cases hw' : (π w).1 < k
      · have huv : u ≠ v := fun h => by subst h; omega
        have hwv : w ≠ v := fun h => by subst h; omega
        rw [Function.update_of_ne huv, Function.update_of_ne hwv]
        exact hih u w hu' hw' hadj
      · have hwv : w = v := π.injective (Fin.ext (by rw [hv]; omega))
        have huv : u ≠ v := fun h => by subst h; omega
        subst hwv
        rw [Function.update_of_ne huv, Function.update_self]
        intro heq
        have hplt : π u < π v := Fin.lt_def.mpr (by rw [hv]; exact hu')
        rcases hadj with hG_A | hG_B
        · exact hcX (mem_image.mpr ⟨u, mem_filter.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hG_A.symm, hplt⟩, heq⟩)
        · exact hcY (mem_image.mpr ⟨u, mem_filter.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hG_B.symm, hplt⟩, heq⟩)
      · have huv : u = v := π.injective (Fin.ext (by rw [hv]; omega))
        have hwv : w ≠ v := fun h => by subst h; omega
        subst huv
        rw [Function.update_self, Function.update_of_ne hwv]
        intro heq
        have hplt : π w < π v := Fin.lt_def.mpr (by rw [hv]; exact hw')
        rcases hadj with hG_A | hG_B
        · exact hcX (mem_image.mpr ⟨w, mem_filter.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hG_A, hplt⟩, heq.symm⟩)
        · exact hcY (mem_image.mpr ⟨w, mem_filter.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hG_B, hplt⟩, heq.symm⟩)
      · have huv : u = v := π.injective (Fin.ext (by rw [hv]; omega))
        have hwv : w = v := π.injective (Fin.ext (by rw [hv]; omega))
        subst huv; subst hwv
        exact absurd hadj ((G_A ⊔ G_B).loopless.irrefl _)

/-- Every deterministic instantiation `algActualProtocol π C` solves `ColoringRel n Δ`. -/
theorem algActualProtocol_solves {n Δ : ℕ} (π : Equiv.Perm (Fin n)) (C : Fin n → StepCoins Δ) :
    (algActualProtocol π C).Solves (ColoringRel n Δ) Set.univ Set.univ := by
  intro G_A _ G_B _
  refine ColoringRel.mk fun hvalid => IsProperColoring.mk fun u w hadj => ?_
  exact actualPrefixProtocol_proper π G_A G_B hvalid n le_rfl C u w (π u).2 (π w).2 hadj

/-- **Algorithm 3 is zero-error** for $(\Delta + 1)$-coloring on edge-partitioned graphs. -/
theorem algActual_zeroError (n Δ : ℕ) :
    ZeroErrorSolves (algActual n Δ) (ColoringRel n Δ) := by
  refine ZeroErrorSolves.mk fun p hp => ?_
  simp only [algActual, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
  obtain ⟨π, _, C, _, rfl⟩ := hp
  exact algActualProtocol_solves π C

/-! ### Adapted Per-Step Communication Cost Decomposition -/

/-- Exact number of bits sent during step `j : Fin n` (coloring vertex `π.symm j`) of
`algActualProtocol π C` on inputs `(G_A, G_B)`. -/
noncomputable def algActualStepCost {n Δ : ℕ} (π : Equiv.Perm (Fin n))
    (G_A G_B : SimpleGraph (Fin n)) (j : Fin n) (C : Fin n → StepCoins Δ) : ℕ := by
  classical
  let col := (actualPrefixProtocol π j.1 j.2.le (takePrefix j.1 j.2.le C)).run G_A G_B
  let v : Fin n := π.symm j
  let X : Finset (Fin (Δ + 1)) := ((G_A.neighborFinset v).filter fun u => π u < π v).image col
  let Y : Finset (Fin (Δ + 1)) := ((G_B.neighborFinset v).filter fun u => π u < π v).image col
  exact bitsSent (algSetIntProtocol (Δ + 1) (Nat.succ_pos Δ) (C j)) X Y

/-- `algActualStepCost` at step `j` depends only on coordinates `i ≤ j` of `C`. -/
theorem algActualStepCost_adapted {n Δ : ℕ} (π : Equiv.Perm (Fin n))
    (G_A G_B : SimpleGraph (Fin n)) (j : Fin n) (C₁ C₂ : Fin n → StepCoins Δ)
    (h : ∀ i : Fin n, i ≤ j → C₁ i = C₂ i) :
    algActualStepCost π G_A G_B j C₁ = algActualStepCost π G_A G_B j C₂ := by
  have hpre : takePrefix j.1 j.2.le C₁ = takePrefix j.1 j.2.le C₂ := by
    funext i
    exact h ⟨i.1, i.2.trans j.2⟩ (Fin.le_def.mpr i.2.le)
  have hj : C₁ j = C₂ j := h j le_rfl
  simp only [algActualStepCost, hpre, hj]

/-- Exact sum decomposition of total bits sent by `algActualProtocol π C` across all `n` steps. -/
theorem bitsSent_algActualProtocol_eq_sum {n Δ : ℕ} (π : Equiv.Perm (Fin n))
    (G_A G_B : SimpleGraph (Fin n)) (C : Fin n → StepCoins Δ) :
    bitsSent (algActualProtocol π C) G_A G_B =
      ∑ j : Fin n, algActualStepCost π G_A G_B j C := by
  suffices h : ∀ (k : ℕ) (hk : k ≤ n),
      bitsSent (actualPrefixProtocol π k hk (takePrefix k hk C)) G_A G_B =
        ∑ j : Fin k, algActualStepCost π G_A G_B ⟨j.1, j.2.trans_le hk⟩ C by
    have htake : takePrefix n le_rfl C = C := by funext i; rfl
    simpa only [algActualProtocol, htake] using h n le_rfl
  intro k hk
  induction k with
  | zero => simp [actualPrefixProtocol]
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [actualPrefixProtocol, bitsSent_bind, bitsSent_map, bitsSent_comap]
      have hinit : Fin.init (takePrefix (k + 1) hk C) = takePrefix k (Nat.le_of_succ_le hk) C := by
        funext i; rfl
      have hlast : takePrefix (k + 1) hk C (Fin.last k) = C ⟨k, hk⟩ := rfl
      rw [hinit, hlast, ih (Nat.le_of_succ_le hk)]
      rfl

/-- Per-step worst-case bound on `algActualStepCost`. -/
theorem algActualStepCost_le {n Δ : ℕ} (π : Equiv.Perm (Fin n))
    (G_A G_B : SimpleGraph (Fin n)) (j : Fin n) (C : Fin n → StepCoins Δ) :
    algActualStepCost π G_A G_B j C ≤
      2 * Nat.clog 2 (Δ + 1) * (Nat.clog 2 (Δ + 2) + 1) := by
  exact (bitsSent_le_depth _ _ _).trans (algSetIntProtocol_depth_le (Δ + 1) (Nat.succ_pos Δ) (C j))

/-- Worst-case total depth of `algActualProtocol π C` is at most
`n * (2 * ⌈log₂(Δ + 1)⌉ * (⌈log₂(Δ + 2)⌉ + 1))`. -/
theorem bitsSent_algActualProtocol_le_worstCase {n Δ : ℕ} (π : Equiv.Perm (Fin n))
    (G_A G_B : SimpleGraph (Fin n)) (C : Fin n → StepCoins Δ) :
    bitsSent (algActualProtocol π C) G_A G_B ≤
      n * (2 * Nat.clog 2 (Δ + 1) * (Nat.clog 2 (Δ + 2) + 1)) := by
  rw [bitsSent_algActualProtocol_eq_sum]
  calc ∑ j : Fin n, algActualStepCost π G_A G_B j C
      ≤ ∑ _j : Fin n, (2 * Nat.clog 2 (Δ + 1) * (Nat.clog 2 (Δ + 2) + 1)) :=
        sum_le_sum fun j _ => algActualStepCost_le π G_A G_B j C
    _ = n * (2 * Nat.clog 2 (Δ + 1) * (Nat.clog 2 (Δ + 2) + 1)) := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- Conditional expected communication cost of step `j` given any prefix realization `C` is at most
`setIntConst * (log²((Δ + 1) / k_v^π) + 1)` where `v = π.symm j`. -/
theorem algActualStepCost_cond_mean_le {n Δ : ℕ} (π : Equiv.Perm (Fin n))
    {G_A G_B : SimpleGraph (Fin n)} (hvalid : ValidGraphPartition Δ G_A G_B)
    (j : Fin n) (C : Fin n → StepCoins Δ) :
    ∑ a : StepCoins Δ,
        (algSetIntCoinPMF (Δ + 1) a).toReal *
          (algActualStepCost π G_A G_B j (Function.update C j a) : ℝ) ≤
      setIntConst *
        ((Real.log (((Δ + 1 : ℕ) : ℝ) / ((availSlack (G_A ⊔ G_B) Δ π (π.symm j) : ℕ) : ℝ))) ^ 2 +
          1) := by
  classical
  have hpre (a : StepCoins Δ) :
      takePrefix j.1 j.2.le (Function.update C j a) = takePrefix j.1 j.2.le C := by
    funext i
    have hne : (⟨i.1, i.2.trans j.2⟩ : Fin n) ≠ j := fun h => by
      have hval := congrArg Fin.val h
      dsimp only at hval
      have := i.2
      omega
    exact Function.update_of_ne hne a C
  let col := (actualPrefixProtocol π j.1 j.2.le (takePrefix j.1 j.2.le C)).run G_A G_B
  let v : Fin n := π.symm j
  let X : Finset (Fin (Δ + 1)) := ((G_A.neighborFinset v).filter fun u => π u < π v).image col
  let Y : Finset (Fin (Δ + 1)) := ((G_B.neighborFinset v).filter fun u => π u < π v).image col
  have hrew (a : StepCoins Δ) :
      algActualStepCost π G_A G_B j (Function.update C j a) =
        bitsSent (algSetIntProtocol (Δ + 1) (Nat.succ_pos Δ) a) X Y := by
    simp only [algActualStepCost, hpre a, Function.update_self, col, v, X, Y]
  simp_rw [hrew]
  have hslack_pos : 1 ≤ availSlack (G_A ⊔ G_B) Δ π v :=
    one_le_availSlack (hvalid.degree_le v) π
  have hX_le : X.card ≤ predDegree G_A π v := by
    rw [predDegree_eq_card_filter]; exact card_image_le
  have hY_le : Y.card ≤ predDegree G_B π v := by
    rw [predDegree_eq_card_filter]; exact card_image_le
  have hcard_le : X.card + Y.card + availSlack (G_A ⊔ G_B) Δ π v ≤ Δ + 1 := by
    have hsup := predDegree_sup_of_disjoint hvalid.disjoint π v
    have hadd := predDegree_add_availSlack (hvalid.degree_le v) π
    omega
  have hinst : IsKSlackIntInstance (Δ + 1) (availSlack (G_A ⊔ G_B) Δ π v) X Y :=
    IsKSlackIntInstance.mk hslack_pos hcard_le
  exact algSetIntProtocol_expected_bitsSent_le (Nat.succ_pos Δ) hslack_pos hinst

/-! ### Expectation Identity for Coordinate Updates on Finite Product PMFs -/

private theorem pi_expect_eq_cond_update {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (j : Fin n) (F : (∀ i, α i) → ℝ) :
    ∑ C : ∀ i, α i, (Cslib.Probability.PMF.pi p C).toReal * F C =
      ∑ C : ∀ i, α i, (Cslib.Probability.PMF.pi p C).toReal *
        (∑ a : α j, (p j a).toReal * F (Function.update C j a)) := by
  classical
  let e := Equiv.piSplitAt j α
  have hpi_split (C : ∀ i, α i) :
      (Cslib.Probability.PMF.pi p C).toReal =
        (p j (C j)).toReal * ∏ i : {i : Fin n // i ≠ j}, (p i.1 (C i.1)).toReal := by
    rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, ← mul_prod_erase univ _ (mem_univ j)]
    congr 1
    refine prod_bij (fun i hi => ⟨i, (mem_erase.mp hi).1⟩) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun i _ => ⟨i.1, mem_erase.mpr ⟨i.2, mem_univ _⟩, rfl⟩)
      (fun _ _ => rfl)
  have hupd_split (b : α j) (rest : ∀ i : {i : Fin n // i ≠ j}, α i.1) (a : α j) :
      Function.update (e.symm (b, rest)) j a = e.symm (a, rest) := by
    funext i
    by_cases hi : i = j
    · subst hi; simp [e]
    · simp [e, hi]
  symm
  rw [← Fintype.sum_equiv e.symm
    (fun y => (Cslib.Probability.PMF.pi p (e.symm y)).toReal *
      ∑ a : α j, (p j a).toReal * F (Function.update (e.symm y) j a))
    (fun C => (Cslib.Probability.PMF.pi p C).toReal *
      ∑ a : α j, (p j a).toReal * F (Function.update C j a))
    (fun _ => rfl)]
  simp_rw [Fintype.sum_prod_type]
  have hrew (b : α j) (rest : ∀ i : {i : Fin n // i ≠ j}, α i.1) :
      (Cslib.Probability.PMF.pi p (e.symm (b, rest))).toReal *
          (∑ a : α j, (p j a).toReal * F (Function.update (e.symm (b, rest)) j a)) =
        (p j b).toReal *
          ((∏ i : {i : Fin n // i ≠ j}, (p i.1 (rest i)).toReal) *
            (∑ a : α j, (p j a).toReal * F (e.symm (a, rest)))) := by
    rw [hpi_split]
    have h1 : e.symm (b, rest) j = b := by simp [e]
    have h2 (i : {i : Fin n // i ≠ j}) : e.symm (b, rest) i.1 = rest i := by simp [e, i.2]
    simp_rw [h1, h2, hupd_split]
    ring
  simp_rw [hrew, ← mul_sum, ← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  have hlhs :
      ∑ C : ∀ i, α i, (Cslib.Probability.PMF.pi p C).toReal * F C =
        ∑ rest : ∀ i : {i : Fin n // i ≠ j}, α i.1,
          (∏ i : {i : Fin n // i ≠ j}, (p i.1 (rest i)).toReal) *
            (∑ a : α j, (p j a).toReal * F (e.symm (a, rest))) := by
    rw [← Fintype.sum_equiv e.symm
      (fun y => (Cslib.Probability.PMF.pi p (e.symm y)).toReal * F (e.symm y))
      (fun C => (Cslib.Probability.PMF.pi p C).toReal * F C)
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun rest _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [hpi_split]
    have h1 : e.symm (a, rest) j = a := by simp [e]
    have h2 (i : {i : Fin n // i ≠ j}) : e.symm (a, rest) i.1 = rest i := by simp [e, i.2]
    simp_rw [h1, h2]
    ring
  rw [hlhs]

/-! ### Theorem 1: $O(n)$ Expected Communication (`thm:main`, `main.tex:567-571, 1204-1240`) -/

/-- Explicit linear constant for Theorem 1: `mainConst = 11 * setIntConst`. -/
def mainConst : ℝ := 11 * setIntConst

/-- Constant `mainConst` is positive. -/
theorem mainConst_pos : 0 < mainConst := by
  rw [mainConst]; linarith [setIntConst_pos]

/-- Conditional expected communication of Algorithm 3 for a fixed permutation `π`. -/
theorem expected_bitsSent_algActual_given_perm {n Δ : ℕ} (π : Equiv.Perm (Fin n))
    {G_A G_B : SimpleGraph (Fin n)} (hvalid : ValidGraphPartition Δ G_A G_B) :
    ∑ C : Fin n → StepCoins Δ,
        (algActualStepCoinPMF n Δ C).toReal * (bitsSent (algActualProtocol π C) G_A G_B : ℝ) ≤
      ∑ v : Fin n, setIntConst *
        ((Real.log (((Δ + 1 : ℕ) : ℝ) / ((availSlack (G_A ⊔ G_B) Δ π v : ℕ) : ℝ))) ^ 2 + 1) := by
  have hsum_step :
      ∑ C : Fin n → StepCoins Δ,
          (algActualStepCoinPMF n Δ C).toReal * (bitsSent (algActualProtocol π C) G_A G_B : ℝ) =
        ∑ j : Fin n, ∑ C : Fin n → StepCoins Δ,
          (algActualStepCoinPMF n Δ C).toReal * (algActualStepCost π G_A G_B j C : ℝ) := by
    simp_rw [bitsSent_algActualProtocol_eq_sum, Nat.cast_sum, mul_sum]
    rw [sum_comm]
  rw [hsum_step]
  have hreindex :
      ∑ v : Fin n, setIntConst *
          ((Real.log (((Δ + 1 : ℕ) : ℝ) / ((availSlack (G_A ⊔ G_B) Δ π v : ℕ) : ℝ))) ^ 2 + 1) =
        ∑ j : Fin n, setIntConst *
          ((Real.log (((Δ + 1 : ℕ) : ℝ) /
            ((availSlack (G_A ⊔ G_B) Δ π (π.symm j) : ℕ) : ℝ))) ^ 2 + 1) :=
    (Fintype.sum_equiv π.symm _ _ fun _ => rfl).symm
  rw [hreindex]
  refine sum_le_sum fun j _ => ?_
  rw [algActualStepCoinPMF,
    pi_expect_eq_cond_update (fun _ : Fin n => algSetIntCoinPMF (Δ + 1)) j
      (fun C => (algActualStepCost π G_A G_B j C : ℝ))]
  calc ∑ C : Fin n → StepCoins Δ,
          (Cslib.Probability.PMF.pi (fun _ : Fin n => algSetIntCoinPMF (Δ + 1)) C).toReal *
            ∑ a : StepCoins Δ, (algSetIntCoinPMF (Δ + 1) a).toReal *
              (algActualStepCost π G_A G_B j (Function.update C j a) : ℝ)
      ≤ ∑ C : Fin n → StepCoins Δ,
          (Cslib.Probability.PMF.pi (fun _ : Fin n => algSetIntCoinPMF (Δ + 1)) C).toReal *
            (setIntConst *
              ((Real.log (((Δ + 1 : ℕ) : ℝ) /
                ((availSlack (G_A ⊔ G_B) Δ π (π.symm j) : ℕ) : ℝ))) ^ 2 + 1)) :=
        sum_le_sum fun C _ => mul_le_mul_of_nonneg_left
          (algActualStepCost_cond_mean_le π hvalid j C) ENNReal.toReal_nonneg
    _ = setIntConst *
          ((Real.log (((Δ + 1 : ℕ) : ℝ) /
            ((availSlack (G_A ⊔ G_B) Δ π (π.symm j) : ℕ) : ℝ))) ^ 2 + 1) := by
        rw [← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

/-- Average of `log²((Δ + 1) / k_v^π)` over uniform `π : Equiv.Perm (Fin n)` is at most `10`
for every vertex `v` (`main.tex:1213-1239`). -/
theorem avg_log_sq_availSlack_le_ten {n Δ : ℕ} {G : SimpleGraph (Fin n)}
    (hdeg : ∀ v, vertexDegree G v ≤ Δ) (v : Fin n) :
    (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
        ∑ π : Equiv.Perm (Fin n),
          (Real.log (((Δ + 1 : ℕ) : ℝ) / ((availSlack G Δ π v : ℕ) : ℝ))) ^ 2 ≤ 10 := by
  have hrew :
      (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
          ∑ π : Equiv.Perm (Fin n),
            (Real.log (((Δ + 1 : ℕ) : ℝ) / ((availSlack G Δ π v : ℕ) : ℝ))) ^ 2 =
        (1 / (vertexDegree G v + 1 : ℝ)) *
          ∑ j ∈ range (vertexDegree G v + 1),
            (Real.log (((Δ + 1 : ℕ) : ℝ) / ((Δ + 1 - j : ℕ) : ℝ))) ^ 2 := by
    simpa only [availSlack_eq] using
      avg_predDegree_perm_eq G v
        (fun j => (Real.log (((Δ + 1 : ℕ) : ℝ) / ((Δ + 1 - j : ℕ) : ℝ))) ^ 2)
  rw [hrew]
  have hdv : vertexDegree G v ≤ Δ := hdeg v
  have hreindex :
      ∑ j ∈ range (vertexDegree G v + 1),
          (Real.log (((Δ + 1 : ℕ) : ℝ) / ((Δ + 1 - j : ℕ) : ℝ))) ^ 2 =
        ∑ i ∈ Icc (Δ + 1 - vertexDegree G v) (Δ + 1),
          (Real.log (((Δ + 1 : ℕ) : ℝ) / (i : ℝ))) ^ 2 := by
    refine sum_bij (fun j _ => Δ + 1 - j) (fun j hj => ?_) (fun a ha b hb hab => ?_)
      (fun i hi => ?_) (fun _ _ => rfl)
    · have := mem_range.mp hj; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · have := mem_range.mp ha; have := mem_range.mp hb; omega
    · have := mem_Icc.mp hi; exact ⟨Δ + 1 - i, mem_range.mpr (by omega), by omega⟩
  rw [hreindex]
  have havg := prop_avg_antitone_Icc (m := Δ + 1) (r := vertexDegree G v + 1)
    (by omega) (by omega)
    (f := fun i => (Real.log (((Δ + 1 : ℕ) : ℝ) / (i : ℝ))) ^ 2)
    fun i j hi hij hjm => by
      have hiR : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
      have hjR : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
      have hdiv_ge : (1 : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) / (j : ℝ) :=
        (one_le_div hjR).mpr (Nat.cast_le.mpr hjm)
      have hlog_nn : 0 ≤ Real.log (((Δ + 1 : ℕ) : ℝ) / (j : ℝ)) := Real.log_nonneg hdiv_ge
      have hdiv_le : ((Δ + 1 : ℕ) : ℝ) / (j : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) / (i : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hiR (Nat.cast_le.mpr hij)
      exact pow_le_pow_left₀ hlog_nn (Real.log_le_log (by positivity) hdiv_le) 2
  have hlow : Δ + 1 + 1 - (vertexDegree G v + 1) = Δ + 1 - vertexDegree G v := by omega
  rw [hlow] at havg
  have havg' :
      (1 / ((vertexDegree G v : ℝ) + 1)) *
          ∑ i ∈ Icc (Δ + 1 - vertexDegree G v) (Δ + 1),
            (Real.log (((Δ + 1 : ℕ) : ℝ) / (i : ℝ))) ^ 2 ≤
        (1 / ((Δ + 1 : ℕ) : ℝ)) *
          ∑ i ∈ Icc 1 (Δ + 1), (Real.log (((Δ + 1 : ℕ) : ℝ) / (i : ℝ))) ^ 2 := by
    simpa only [Nat.cast_add, Nat.cast_one] using havg
  exact havg'.trans (avg_log_sq_div_le_ten Δ)

/-- Explicit quantitative form of **Theorem 1 (`thm:main`)**: for every `n, Δ` and every valid
edge-partitioned graph `(G_A, G_B)`, `algActual n Δ` uses at most `mainConst * n` expected bits. -/
theorem thm_main_explicit {n Δ : ℕ} (G_A G_B : SimpleGraph (Fin n))
    (hvalid : ValidGraphPartition Δ G_A G_B) :
    expectedBitsSent (algActual n Δ) G_A G_B ≤ ENNReal.ofReal (mainConst * (n : ℝ)) := by
  set G := G_A ⊔ G_B
  rw [algActual, expectedBitsSent_bind_pmf]
  simp_rw [expectedBitsSent_map_fintype]
  have hpi_bound (π : Equiv.Perm (Fin n)) :
      ∑ C : Fin n → StepCoins Δ,
          algActualStepCoinPMF n Δ C * (bitsSent (algActualProtocol π C) G_A G_B : ℝ≥0∞) ≤
        ENNReal.ofReal (∑ v : Fin n, setIntConst *
          ((Real.log (((Δ + 1 : ℕ) : ℝ) / ((availSlack G Δ π v : ℕ) : ℝ))) ^ 2 + 1)) := by
    have hcast :
        ∑ C : Fin n → StepCoins Δ,
            algActualStepCoinPMF n Δ C * (bitsSent (algActualProtocol π C) G_A G_B : ℝ≥0∞) =
          ENNReal.ofReal (∑ C : Fin n → StepCoins Δ,
            (algActualStepCoinPMF n Δ C).toReal *
              (bitsSent (algActualProtocol π C) G_A G_B : ℝ)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ =>
        mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)]
      refine sum_congr rfl fun C _ => ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ENNReal.ofReal_natCast]
    rw [hcast]
    exact ENNReal.ofReal_le_ofReal (expected_bitsSent_algActual_given_perm π hvalid)
  have hexp :
      ∑' π : Equiv.Perm (Fin n),
          PMF.uniformOfFintype (Equiv.Perm (Fin n)) π *
            ∑ C : Fin n → StepCoins Δ,
              algActualStepCoinPMF n Δ C * (bitsSent (algActualProtocol π C) G_A G_B : ℝ≥0∞) ≤
        ENNReal.ofReal ((1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
          ∑ π : Equiv.Perm (Fin n), ∑ v : Fin n, setIntConst *
            ((Real.log (((Δ + 1 : ℕ) : ℝ) / ((availSlack G Δ π v : ℕ) : ℝ))) ^ 2 + 1)) := by
    have hle :
        ∑' π : Equiv.Perm (Fin n),
            PMF.uniformOfFintype (Equiv.Perm (Fin n)) π *
              ∑ C : Fin n → StepCoins Δ,
                algActualStepCoinPMF n Δ C * (bitsSent (algActualProtocol π C) G_A G_B : ℝ≥0∞) ≤
          ∑' π : Equiv.Perm (Fin n),
            PMF.uniformOfFintype (Equiv.Perm (Fin n)) π *
              ENNReal.ofReal (∑ v : Fin n, setIntConst *
                ((Real.log (((Δ + 1 : ℕ) : ℝ) / ((availSlack G Δ π v : ℕ) : ℝ))) ^ 2 + 1)) :=
      tsum_le_tsum fun π => mul_le_mul_of_nonneg_left (hpi_bound π) zero_le
    refine hle.trans (le_of_eq ?_)
    rw [tsum_fintype]
    simp_rw [PMF.uniformOfFintype_apply]
    rw [← mul_sum]
    have hperm_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
      rw [Fintype.card_perm, Fintype.card_fin]
      exact Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [ENNReal.ofReal_mul (by positivity), one_div, ENNReal.ofReal_inv_of_pos hperm_pos,
      ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun π _ => sum_nonneg fun v _ => by
        have := setIntConst_pos; positivity]
  refine hexp.trans (ENNReal.ofReal_le_ofReal ?_)
  have hperm_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hvertex (v : Fin n) :
      (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
          ∑ π : Equiv.Perm (Fin n), setIntConst *
            ((Real.log (((Δ + 1 : ℕ) : ℝ) / ((availSlack G Δ π v : ℕ) : ℝ))) ^ 2 + 1) ≤
        mainConst := by
    have hsplit :
        (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
            ∑ π : Equiv.Perm (Fin n), setIntConst *
              ((Real.log (((Δ + 1 : ℕ) : ℝ) / ((availSlack G Δ π v : ℕ) : ℝ))) ^ 2 + 1) =
          setIntConst * ((1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
            ∑ π : Equiv.Perm (Fin n),
              (Real.log (((Δ + 1 : ℕ) : ℝ) / ((availSlack G Δ π v : ℕ) : ℝ))) ^ 2 + 1) := by
      simp_rw [mul_add, mul_one, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
      field_simp
    rw [hsplit, mainConst]
    have h10 := avg_log_sq_availSlack_le_ten hvalid.degree_le v
    have hpos := setIntConst_pos
    nlinarith
  calc (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
          ∑ π : Equiv.Perm (Fin n), ∑ v : Fin n, setIntConst *
            ((Real.log (((Δ + 1 : ℕ) : ℝ) / ((availSlack G Δ π v : ℕ) : ℝ))) ^ 2 + 1)
      = ∑ v : Fin n, (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
          ∑ π : Equiv.Perm (Fin n), setIntConst *
            ((Real.log (((Δ + 1 : ℕ) : ℝ) / ((availSlack G Δ π v : ℕ) : ℝ))) ^ 2 + 1) := by
        rw [sum_comm, mul_sum]
    _ ≤ ∑ _v : Fin n, mainConst := sum_le_sum fun v _ => hvertex v
    _ = mainConst * (n : ℝ) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- **Theorem 1 (`thm:main`, `main.tex:567-571, 867, 1204-1240`)**: there exists a zero-error
public-coin randomized communication protocol (`algActual`) that solves $(\Delta + 1)$-coloring
on every $n$-vertex edge-partitioned graph of maximum degree at most $\Delta$ using $O(n)$ bits
of communication in expectation. -/
theorem thm_main :
    ∃ C : ℝ, 0 < C ∧ ∀ (n Δ : ℕ),
      ZeroErrorSolves (algActual n Δ) (ColoringRel n Δ) ∧
      ∀ (G_A G_B : SimpleGraph (Fin n)), ValidGraphPartition Δ G_A G_B →
        expectedBitsSent (algActual n Δ) G_A G_B ≤ ENNReal.ofReal (C * (n : ℝ)) :=
  ⟨mainConst, mainConst_pos, fun n Δ =>
    ⟨algActual_zeroError n Δ, fun G_A G_B hvalid => thm_main_explicit G_A G_B hvalid⟩⟩

/-! ### Corollary 1: Worst-Case $O(n)$ Private-Randomness Protocol (`main.tex:581-583`) -/

private theorem thirty_six_mul_sq_le_two_pow_ten_mul (n : ℕ) (hn : 1 ≤ n) :
    36 * n ^ 2 ≤ 2 ^ (10 * n) := by
  induction n with
  | zero => omega
  | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · norm_num
      · have hih := ih hk
        have hsq : (k + 1) ^ 2 ≤ 4 * k ^ 2 := by nlinarith
        calc 36 * (k + 1) ^ 2 ≤ 4 * (36 * k ^ 2) := by linarith
          _ ≤ 4 * 2 ^ (10 * k) := Nat.mul_le_mul_left 4 hih
          _ ≤ 2 ^ 10 * 2 ^ (10 * k) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 2 ^ (10 * (k + 1)) := by rw [← pow_add]; congr 1; omega

/-- **Corollary 1 (`main.tex:581-583`)**: there is a constant `C > 0` such that for all `n, Δ`,
there exists a private-coin randomized protocol solving $(\Delta + 1)$-coloring with error at most
`1 / 3` using at most `C * n` bits in the worst case. -/
theorem cor_private_randomness :
    ∃ C : ℕ, 0 < C ∧ ∀ (n Δ : ℕ),
      PrivateCoin.ecomplexity (1 / 3) (ColoringRel n Δ) Set.univ Set.univ ≤
        ((C * n : ℕ) : ℕ∞) := by
  let M : ℕ := ⌈mainConst⌉₊
  have hM_pos : 0 < M := Nat.ceil_pos.mpr mainConst_pos
  have hmain_le_M : mainConst ≤ (M : ℝ) := Nat.le_ceil mainConst
  let C_pub : ℕ := 6 * M
  refine ⟨C_pub + 10, by positivity, fun n Δ => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- For `n = 0`, the empty coloring solves `ColoringRel 0 Δ` in `0` bits deterministically.
    let p0 : PrivateCoin 0 0 (SimpleGraph (Fin 0)) (SimpleGraph (Fin 0)) (Fin 0 → Fin (Δ + 1)) :=
      Protocol.output Fin.elim0
    have hsol : p0.Solves (1 / 3) (ColoringRel 0 Δ) Set.univ Set.univ := by
      intro G_A _ G_B _
      have hempty : {r : BitString 0 × BitString 0 |
          ¬ColoringRel 0 Δ G_A G_B (p0.run (G_A, r.1) (G_B, r.2))} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        exact ColoringRel.mk fun _ => IsProperColoring.mk fun u _ => Fin.elim0 u
      rw [PrivateCoin.errorProb, hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
      norm_num
    have hdepth : p0.depth = 0 := by simp [p0]
    exact (PrivateCoin.ecomplexity_le_depth hsol).trans (by simp [hdepth])
  · -- Truncate `algActual n Δ` at budget `B = C_pub * n` (error ≤ 1/6 via Markov), then apply
    -- Newman's theorem (`PrivateCoin.ecomplexity_le_add_clog`) with `ε = δ = 1/6`.
    let B : ℕ := C_pub * n
    have hB_pos : 0 < B := Nat.mul_pos (by positivity) hn
    let defaultCol : Fin n → Fin (Δ + 1) := fun _ => ⟨0, Nat.zero_lt_succ Δ⟩
    let μ_trunc : PublicCoin (SimpleGraph (Fin n)) (SimpleGraph (Fin n)) (Fin n → Fin (Δ + 1)) :=
      (algActual n Δ).map (truncateProtocol B defaultCol)
    have hdepth_trunc : μ_trunc.depth ≤ B := by
      rw [PublicCoin.depth_le_iff]
      intro q hq
      simp only [μ_trunc, PMF.mem_support_map_iff] at hq
      obtain ⟨p, _, rfl⟩ := hq
      exact_mod_cast depth_truncateProtocol_le B defaultCol p
    have hsol_trunc : μ_trunc.Solves (1 / 6) (ColoringRel n Δ) Set.univ Set.univ := by
      intro G_A _ G_B _
      by_cases hvalid : ValidGraphPartition Δ G_A G_B
      · have hsub :
            (truncateProtocol B defaultCol) ⁻¹'
                {q | ¬ColoringRel n Δ G_A G_B (q.run G_A G_B)} ⊆
              {p | B < bitsSent p G_A G_B} ∪ (algActual n Δ).supportᶜ := by
          intro p hp
          by_cases hsupp : p ∈ (algActual n Δ).support
          · left
            by_contra hle
            have hle' : bitsSent p G_A G_B ≤ B := Nat.le_of_not_lt hle
            have hrun := run_truncateProtocol_of_bitsSent_le (default := defaultCol) hle'
            have hok := (algActual_zeroError n Δ).solves hsupp G_A trivial G_B trivial
            rw [Set.mem_preimage, Set.mem_ofPred_eq, hrun] at hp
            exact hp hok
          · exact Or.inr hsupp
        have hmarkov := markov_bitsSent_gt (algActual n Δ) G_A G_B hB_pos
        have hmain := thm_main_explicit G_A G_B hvalid
        have hdiv_le : mainConst * (n : ℝ) / (B : ℝ) ≤ 1 / 6 := by
          have hB_eq : (B : ℝ) = 6 * ((M : ℝ) * (n : ℝ)) := by
            dsimp only [B, C_pub]; push_cast; ring
          rw [hB_eq, div_le_iff₀ (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have hprob_le :
            μ_trunc.toOuterMeasure {q | ¬ColoringRel n Δ G_A G_B (q.run G_A G_B)} ≤
              ENNReal.ofReal (1 / 6) := by
          rw [PMF.toOuterMeasure_map_apply]
          have hzero_compl : (algActual n Δ).toOuterMeasure (algActual n Δ).supportᶜ = 0 := by
            rw [PMF.toOuterMeasure_apply_eq_zero_iff]
            exact disjoint_compl_right
          calc (algActual n Δ).toOuterMeasure
                ((truncateProtocol B defaultCol) ⁻¹'
                  {q | ¬ColoringRel n Δ G_A G_B (q.run G_A G_B)})
              ≤ (algActual n Δ).toOuterMeasure
                  ({p | B < bitsSent p G_A G_B} ∪ (algActual n Δ).supportᶜ) :=
                MeasureTheory.measure_mono hsub
            _ ≤ (algActual n Δ).toOuterMeasure {p | B < bitsSent p G_A G_B} +
                  (algActual n Δ).toOuterMeasure (algActual n Δ).supportᶜ :=
                MeasureTheory.measure_union_le _ _
            _ = (algActual n Δ).toOuterMeasure {p | B < bitsSent p G_A G_B} := by
                rw [hzero_compl, add_zero]
            _ ≤ expectedBitsSent (algActual n Δ) G_A G_B / (B : ℝ≥0∞) := hmarkov
            _ ≤ ENNReal.ofReal (mainConst * (n : ℝ)) / (B : ℝ≥0∞) :=
                ENNReal.div_le_div_right hmain _
            _ ≤ ENNReal.ofReal (1 / 6) := by
                rw [← ENNReal.ofReal_natCast B,
                  ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hB_pos)]
                exact ENNReal.ofReal_le_ofReal hdiv_le
        rw [PublicCoin.errorProb, Cslib.Probability.PMF.errorProb]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob_le).trans_eq
          (ENNReal.toReal_ofReal (by norm_num))
      · have hempty :
            {q : Protocol (SimpleGraph (Fin n)) (SimpleGraph (Fin n)) (Fin n → Fin (Δ + 1)) |
              ¬ColoringRel n Δ G_A G_B (q.run G_A G_B)} = ∅ := by
          ext q
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
          exact ColoringRel.mk fun hv => absurd hv hvalid
        rw [PublicCoin.errorProb, Cslib.Probability.PMF.errorProb, hempty,
          MeasureTheory.measure_empty, ENNReal.toReal_zero]
        norm_num
    have hpub_le : PublicCoin.ecomplexity (1 / 6) (ColoringRel n Δ) Set.univ Set.univ ≤ (B : ℕ∞) :=
      (PublicCoin.ecomplexity_le_depth hsol_trunc).trans hdepth_trunc
    have hcardG : Nat.card (SimpleGraph (Fin n)) ≤ 2 ^ (n ^ 2) := by
      classical
      rw [Nat.card_eq_fintype_card]
      let f : SimpleGraph (Fin n) → (Fin n × Fin n → Bool) := fun G p => decide (G.Adj p.1 p.2)
      have hinj : Function.Injective f := fun G₁ G₂ h => by
        ext u v
        have := congrFun h (u, v)
        simpa only [f, decide_eq_decide] using this
      calc Fintype.card (SimpleGraph (Fin n))
          ≤ Fintype.card (Fin n × Fin n → Bool) := Fintype.card_le_of_injective _ hinj
        _ = 2 ^ (n ^ 2) := by simp [pow_two]
    have hnewman := PrivateCoin.ecomplexity_le_add_clog
      (R := ColoringRel n Δ) (A := Set.univ) (B := Set.univ)
      (ε := 1 / 6) (δ := 1 / 6) hcardG hcardG (by norm_num)
    have hthird : (1 / 6 : ℝ) + (1 / 6 : ℝ) = 1 / 3 := by norm_num
    rw [hthird] at hnewman
    have hceil_eq : ⌈((n ^ 2 : ℕ) : ℝ) / (1 / 6 : ℝ) ^ 2⌉₊ = 36 * n ^ 2 := by
      have hdiv : ((n ^ 2 : ℕ) : ℝ) / (1 / 6 : ℝ) ^ 2 = ((36 * n ^ 2 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hdiv, Nat.ceil_natCast]
    have hclog_le : Nat.clog 2 ⌈((n ^ 2 : ℕ) : ℝ) / (1 / 6 : ℝ) ^ 2⌉₊ ≤ 10 * n := by
      rw [hceil_eq]
      exact (Nat.clog_le_iff_le_pow one_lt_two).mpr (thirty_six_mul_sq_le_two_pow_ten_mul n hn)
    calc PrivateCoin.ecomplexity (1 / 3) (ColoringRel n Δ) Set.univ Set.univ
        ≤ PublicCoin.ecomplexity (1 / 6) (ColoringRel n Δ) Set.univ Set.univ +
            Nat.clog 2 ⌈((n ^ 2 : ℕ) : ℝ) / (1 / 6 : ℝ) ^ 2⌉₊ := hnewman
      _ ≤ (B : ℕ∞) + ((10 * n : ℕ) : ℕ∞) :=
          add_le_add hpub_le (Nat.cast_le.mpr hclog_le)
      _ = (((C_pub + 10) * n : ℕ) : ℕ∞) := by
          norm_cast
          dsimp only [B]
          ring

/-! ### Probability Tail API for Algorithm 3 -/

/-- Every protocol in the support of Algorithm 3 (`algActual`) satisfies the deterministic
worst-case communication bound `n * (2 * ⌈log₂(Δ + 1)⌉ * (⌈log₂(Δ + 2)⌉ + 1))`. -/
theorem algActual_bitsSent_le_worstCase_of_mem_support {n Δ : ℕ}
    {p : Protocol (SimpleGraph (Fin n)) (SimpleGraph (Fin n)) (Fin n → Fin (Δ + 1))}
    (hp : p ∈ (algActual n Δ).support) (G_A G_B : SimpleGraph (Fin n)) :
    bitsSent p G_A G_B ≤ n * (2 * Nat.clog 2 (Δ + 1) * (Nat.clog 2 (Δ + 2) + 1)) := by
  simp only [algActual, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
  obtain ⟨π, _, coins, _, rfl⟩ := hp
  exact bitsSent_algActualProtocol_le_worstCase π G_A G_B coins

/-- Event probability under Algorithm 3 (`algActual`) averaged over the uniform random
permutation `π : Equiv.Perm (Fin n)`. -/
theorem algActual_toOuterMeasure_toReal {n Δ : ℕ}
    (E : Set (Protocol (SimpleGraph (Fin n)) (SimpleGraph (Fin n)) (Fin n → Fin (Δ + 1)))) :
    ((algActual n Δ).toOuterMeasure E).toReal =
      (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
        ∑ π : Equiv.Perm (Fin n),
          ((algActualStepCoinPMF n Δ).toOuterMeasure
            {coins | algActualProtocol π coins ∈ E}).toReal := by
  have hbind : (algActual n Δ).toOuterMeasure E =
      ∑ π : Equiv.Perm (Fin n), PMF.uniformOfFintype (Equiv.Perm (Fin n)) π *
        ((algActualStepCoinPMF n Δ).toOuterMeasure
          {coins | algActualProtocol π coins ∈ E}) := by
    rw [algActual, PMF.toOuterMeasure_bind_apply, tsum_fintype]
    refine sum_congr rfl fun π _ => ?_
    congr 1
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  rw [hbind, ENNReal.toReal_sum fun π _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
  simp_rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← mul_sum, one_div]

/-- Adapted martingale Hoeffding upper-tail bound for Algorithm 3 conditioned on a fixed
vertex ordering `π : Equiv.Perm (Fin n)`. -/
theorem algActual_cond_tail_le {n Δ : ℕ} (π : Equiv.Perm (Fin n))
    {G_A G_B : SimpleGraph (Fin n)} (hvalid : ValidGraphPartition Δ G_A G_B)
    {t : ℝ} (ht : 0 ≤ t) :
    ((algActualStepCoinPMF n Δ).toOuterMeasure
      {coins | setIntConst *
          ((∑ v : Fin n,
            (Real.log (((Δ + 1 : ℕ) : ℝ) /
              ((availSlack (G_A ⊔ G_B) Δ π v : ℕ) : ℝ))) ^ 2) + (n : ℝ)) + t ≤
          (bitsSent (algActualProtocol π coins) G_A G_B : ℝ)}).toReal ≤
      Real.exp (-2 * t ^ 2 /
        ((n : ℝ) * ((2 * Nat.clog 2 (Δ + 1) * (Nat.clog 2 (Δ + 2) + 1) : ℕ) : ℝ) ^ 2)) := by
  let μStep : Fin n → ℝ := fun j =>
    setIntConst *
      ((Real.log (((Δ + 1 : ℕ) : ℝ) /
        ((availSlack (G_A ⊔ G_B) Δ π (π.symm j) : ℕ) : ℝ))) ^ 2 + 1)
  have hsum_μ :
      ∑ j : Fin n, μStep j =
        setIntConst *
          ((∑ v : Fin n,
            (Real.log (((Δ + 1 : ℕ) : ℝ) /
              ((availSlack (G_A ⊔ G_B) Δ π v : ℕ) : ℝ))) ^ 2) + (n : ℝ)) := by
    have hreindex :
        ∑ j : Fin n,
            (Real.log (((Δ + 1 : ℕ) : ℝ) /
              ((availSlack (G_A ⊔ G_B) Δ π (π.symm j) : ℕ) : ℝ))) ^ 2 =
          ∑ v : Fin n,
            (Real.log (((Δ + 1 : ℕ) : ℝ) /
              ((availSlack (G_A ⊔ G_B) Δ π v : ℕ) : ℝ))) ^ 2 :=
      Fintype.sum_equiv π.symm _ _ fun _ => rfl
    simp_rw [μStep, mul_add, mul_one, sum_add_distrib, ← mul_sum, hreindex, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hev :
      {coins : Fin n → StepCoins Δ |
        setIntConst *
            ((∑ v : Fin n,
              (Real.log (((Δ + 1 : ℕ) : ℝ) /
                ((availSlack (G_A ⊔ G_B) Δ π v : ℕ) : ℝ))) ^ 2) + (n : ℝ)) + t ≤
            (bitsSent (algActualProtocol π coins) G_A G_B : ℝ)} =
      {coins : Fin n → StepCoins Δ |
        (∑ j : Fin n, μStep j) + t ≤
          ∑ j : Fin n, (algActualStepCost π G_A G_B j coins : ℝ)} := by
    ext coins
    simp only [Set.mem_ofPred_eq, bitsSent_algActualProtocol_eq_sum, Nat.cast_sum, hsum_μ]
  rw [hev, algActualStepCoinPMF]
  exact adapted_hoeffding_upper
    (p := fun _ : Fin n => algSetIntCoinPMF (Δ + 1))
    (C := fun j coins => (algActualStepCost π G_A G_B j coins : ℝ))
    (μ := μStep)
    (B := ((2 * Nat.clog 2 (Δ + 1) * (Nat.clog 2 (Δ + 2) + 1) : ℕ) : ℝ))
    (Nat.cast_nonneg _) ht
    (fun j c₁ c₂ h => by exact_mod_cast algActualStepCost_adapted π G_A G_B j c₁ c₂ h)
    (fun j coins _ => ⟨Nat.cast_nonneg _, by
      exact_mod_cast algActualStepCost_le π G_A G_B j coins⟩)
    (fun j coins _ => algActualStepCost_cond_mean_le π hvalid j coins)

end Papers.arxiv_2404_19081
