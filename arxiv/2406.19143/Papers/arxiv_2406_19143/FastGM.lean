module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyan Qi, Rundong Li, Pinghui Wang, Yufang
   Sun, Rui Xing, "QSketch: An Efficient Sketch for Weighted Cardinality Estimation in Streams",
   arXiv:2406.19143, https://arxiv.org/abs/2406.19143. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.LinearAlgebra.Determinant
public import Papers.arxiv_2406_19143.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Pi
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Fisher-Yates Shuffle and FastGM Order Statistics (§3.1, Appendix A.1)

Formalization of Algorithm 4 (`alg:fisher`, Appendix A.1) and the FastGM ascending exponential
generation method (§3.1, eqs. `equ:expv1`–`equ:expv2`) in `arXiv:2406.19143`.

## Main definitions

* `Papers.arxiv_2406_19143.FisherYatesChoices`,
  `Papers.arxiv_2406_19143.fisherYatesPrefix`,
  `Papers.arxiv_2406_19143.fisherYatesRun`,
  `Papers.arxiv_2406_19143.fisherYatesPMF`: deterministic and probabilistic formulations
  of the Fisher-Yates shuffle (Algorithm 4, Appendix A.1).
* `Papers.arxiv_2406_19143.fastGMAscending`,
  `Papers.arxiv_2406_19143.fastGMUpdateAll`,
  `Papers.arxiv_2406_19143.fastGMUpdateEarlyStop`: Rényi ascending exponential variables
  and FastGM's early-stopping register update (§3.1).

## Main results

* `fisherYatesPrefix_stable`: prefix invariance after step $i$ of Fisher-Yates (Appendix A.1).
* `fisherYatesPMF_eq_uniformOfFintype`, `fisherYatesPMF_toMeasure_eq_uniformOn`:
  Algorithm 4 generates a uniformly distributed permutation on $S_m$.
* `fastGMAscending_zero`, `fastGMAscending_succ`, `fastGMAscending_strictMono`:
  recurrences (`equ:expv1`, `equ:expv2`) and strict ascending order.
* `fastGMUpdateEarlyStop_eq`: early stopping preserves the register array.
* `fastGM_permuted_law_eq_pi_expMeasure`, `fastGM_fisherYates_law_eq_pi_expMeasure`:
  permuting `fastGMAscending` by an independent uniform (or Fisher-Yates) permutation
  recovers $m$ i.i.d. $\mathrm{Exp}(w)$ variables (§3.1).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2406_19143

/-! ### Appendix A.1: Fisher-Yates Shuffle (Algorithm 4) -/

section FisherYates

/-- Choice space for all $m$ steps of Algorithm 4 (`alg:fisher`): at step $i$, pick
$k \in \{i, \dots, m - 1\}$. -/
abbrev FisherYatesChoices (m : ℕ) : Type :=
  ∀ i : Fin m, {k : Fin m // i ≤ k}

/-- Prefix execution of the Fisher-Yates shuffle after the first `k` swaps. -/
def fisherYatesPrefix {m : ℕ} (c : FisherYatesChoices m) :
    (k : ℕ) → k ≤ m → Equiv.Perm (Fin m)
  | 0, _ => 1
  | k + 1, hk =>
      fisherYatesPrefix c k (Nat.le_of_succ_le hk) * Equiv.swap ⟨k, hk⟩ (c ⟨k, hk⟩).1

/-- Full execution of Algorithm 4 (`alg:fisher`) for a sequence of swap choices. -/
def fisherYatesRun {m : ℕ} (c : FisherYatesChoices m) : Equiv.Perm (Fin m) :=
  fisherYatesPrefix c m le_rfl

/-- Prefix stability of Fisher-Yates (Appendix A.1): after step $k_1$, all positions
$j < k_1$ are permanently fixed. -/
theorem fisherYatesPrefix_stable {m : ℕ} (c : FisherYatesChoices m)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ m) {j : Fin m} (hj : j.1 < k₁) :
    fisherYatesPrefix c k₂ hk₂ j = fisherYatesPrefix c k₁ (h12.trans hk₂) j := by
  induction k₂ with
  | zero =>
    have h0 : k₁ = 0 := Nat.eq_zero_of_le_zero h12
    omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · rfl
    · have hk1 : k₁ ≤ k := Nat.le_of_lt_succ hlt
      have hk : k ≤ m := Nat.le_of_succ_le hk₂
      rw [fisherYatesPrefix, Equiv.Perm.mul_apply]
      have hne1 : j ≠ ⟨k, hk₂⟩ := by
        intro h
        have : j.1 = k := congrArg Fin.val h
        omega
      have hne2 : j ≠ (c ⟨k, hk₂⟩).1 := by
        intro h
        have hle : k ≤ (c ⟨k, hk₂⟩).1.1 := (c ⟨k, hk₂⟩).2
        have heq : j.1 = (c ⟨k, hk₂⟩).1.1 := congrArg Fin.val h
        omega
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact ih hk1 hk

private lemma fisherYatesPrefix_congr {m : ℕ} {c₁ c₂ : FisherYatesChoices m}
    {k : ℕ} (hk : k ≤ m) (h : ∀ i : Fin m, i.1 < k → c₁ i = c₂ i) :
    fisherYatesPrefix c₁ k hk = fisherYatesPrefix c₂ k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fisherYatesPrefix, fisherYatesPrefix,
      ih (Nat.le_of_succ_le hk) (fun i hi ↦ h i (Nat.lt_succ_of_lt hi)),
      h ⟨k, hk⟩ (Nat.lt_succ_self k)]

/-- Distinct swap choice sequences produce distinct permutations. -/
theorem fisherYatesRun_injective {m : ℕ} : Function.Injective (fisherYatesRun (m := m)) := by
  intro c₁ c₂ hrun
  have hcoord : ∀ (n : ℕ) (hn : n < m), c₁ ⟨n, hn⟩ = c₂ ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have hpref : fisherYatesPrefix c₁ n (Nat.le_of_lt hn) =
          fisherYatesPrefix c₂ n (Nat.le_of_lt hn) :=
        fisherYatesPrefix_congr (Nat.le_of_lt hn) fun i hi ↦ ih i.1 hi i.2
      have h1 : fisherYatesRun c₁ ⟨n, hn⟩ =
          fisherYatesPrefix c₁ n (Nat.le_of_lt hn) (c₁ ⟨n, hn⟩).1 := by
        rw [fisherYatesRun, fisherYatesPrefix_stable c₁ (Nat.succ_le_of_lt hn) le_rfl
          (Nat.lt_succ_self n), fisherYatesPrefix, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      have h2 : fisherYatesRun c₂ ⟨n, hn⟩ =
          fisherYatesPrefix c₂ n (Nat.le_of_lt hn) (c₂ ⟨n, hn⟩).1 := by
        rw [fisherYatesRun, fisherYatesPrefix_stable c₂ (Nat.succ_le_of_lt hn) le_rfl
          (Nat.lt_succ_self n), fisherYatesPrefix, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      have heq : fisherYatesPrefix c₁ n (Nat.le_of_lt hn) (c₁ ⟨n, hn⟩).1 =
          fisherYatesPrefix c₁ n (Nat.le_of_lt hn) (c₂ ⟨n, hn⟩).1 := by
        rw [← h1, hrun, h2, hpref]
      exact Subtype.ext ((fisherYatesPrefix c₁ n (Nat.le_of_lt hn)).injective heq)
  funext i
  exact hcoord i.1 i.2

private lemma card_fin_ge (m : ℕ) (i : Fin m) :
    Fintype.card {k : Fin m // i ≤ k} = m - i.1 := by
  have heq : Fintype.card {k : Fin m // i ≤ k} = Fintype.card (Finset.Ico i.1 m) := by
    refine Fintype.card_of_bijective (f := fun x : {k : Fin m // i ≤ k} ↦
      (⟨x.1.1, Finset.mem_Ico.mpr ⟨x.2, x.1.2⟩⟩ : Finset.Ico i.1 m)) ⟨?_, ?_⟩
    · intro a b hab
      exact Subtype.ext (Fin.ext (congrArg Subtype.val hab))
    · intro y
      have hy := Finset.mem_Ico.mp y.2
      exact ⟨⟨⟨y.1, hy.2⟩, hy.1⟩, Subtype.ext rfl⟩
  rw [heq, Fintype.card_coe, Nat.card_Ico]

private lemma card_fisherYatesChoices (m : ℕ) :
    Fintype.card (FisherYatesChoices m) = m.factorial := by
  rw [Fintype.card_pi]
  simp_rw [card_fin_ge]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, ih,
      Nat.factorial_succ]

/-- The Fisher-Yates choice map is a bijection onto $S_m$. -/
theorem fisherYatesRun_bijective {m : ℕ} : Function.Bijective (fisherYatesRun (m := m)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fisherYatesRun_injective, ?_⟩
  rw [card_fisherYatesChoices, Fintype.card_perm, Fintype.card_fin]

/-- Step-by-step probabilistic execution of Algorithm 4 (`alg:fisher`) for the first `k` steps. -/
def fisherYatesPrefixPMF (m : ℕ) : (k : ℕ) → k ≤ m → PMF (Equiv.Perm (Fin m))
  | 0, _ => PMF.pure 1
  | k + 1, hk =>
      (fisherYatesPrefixPMF m k (Nat.le_of_succ_le hk)).bind fun σ ↦
        (Cslib.Probability.PMF.uniformOfFintype {j : Fin m // ⟨k, hk⟩ ≤ j}).map fun j ↦
          σ * Equiv.swap ⟨k, hk⟩ j.1

/-- Output distribution of Algorithm 4 (`alg:fisher`), the Fisher-Yates shuffle. -/
def fisherYatesPMF (m : ℕ) : PMF (Equiv.Perm (Fin m)) :=
  fisherYatesPrefixPMF m m le_rfl

private abbrev PrefixChoices (m k : ℕ) (hk : k ≤ m) : Type :=
  ∀ i : Fin k, {j : Fin m // ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ ≤ j}

private def prefixChoicesRun {m : ℕ} :
    (k : ℕ) → (hk : k ≤ m) → PrefixChoices m k hk → Equiv.Perm (Fin m)
  | 0, _, _ => 1
  | k + 1, hk, c =>
      prefixChoicesRun k (Nat.le_of_succ_le hk)
        (fun i ↦ c ⟨i.1, Nat.lt_succ_of_lt i.2⟩) *
        Equiv.swap ⟨k, hk⟩ (c ⟨k, Nat.lt_succ_self k⟩).1

private instance instNonemptyPrefixChoices (m k : ℕ) (hk : k ≤ m) :
    Nonempty (PrefixChoices m k hk) :=
  ⟨fun i ↦ ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩, le_rfl⟩⟩

private lemma fisherYatesPrefixPMF_eq_map (m k : ℕ) (hk : k ≤ m) :
    fisherYatesPrefixPMF m k hk =
      (Cslib.Probability.PMF.uniformOfFintype (PrefixChoices m k hk)).map
        (prefixChoicesRun k hk) := by
  induction k with
  | zero =>
    have huniq : Unique (PrefixChoices m 0 hk) :=
      { default := fun i ↦ Fin.elim0 i
        uniq := fun c ↦ by funext i; exact Fin.elim0 i }
    ext σ
    simp only [fisherYatesPrefixPMF, PMF.pure_apply, PMF.map_apply,
      Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_unique, Nat.cast_one, inv_one]
    rw [tsum_eq_single huniq.default fun a ha ↦ absurd (huniq.uniq a) ha]
    simp only [prefixChoicesRun]
    by_cases h : σ = 1 <;> simp [h]
  | succ k ih =>
    have hne_last : Nonempty {j : Fin m // ⟨k, hk⟩ ≤ j} := ⟨⟨⟨k, hk⟩, le_rfl⟩⟩
    let e : PrefixChoices m k (Nat.le_of_succ_le hk) × {j : Fin m // ⟨k, hk⟩ ≤ j} ≃
        PrefixChoices m (k + 1) hk :=
      { toFun := fun p i ↦
          if hi : i.1 < k then p.1 ⟨i.1, hi⟩
          else
            have heq : i.1 = k := by omega
            ⟨p.2.1, by simpa [Fin.le_def, heq] using p.2.2⟩
        invFun := fun c ↦
          (fun i ↦ c ⟨i.1, Nat.lt_succ_of_lt i.2⟩, c ⟨k, Nat.lt_succ_self k⟩)
        left_inv := fun p ↦ by
          ext i
          · simp [i.2]
          · simp
        right_inv := fun c ↦ by
          funext i
          by_cases hi : i.1 < k
          · simp [hi]
          · have heq : i.1 = k := by omega
            have hfin : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext heq
            subst hfin
            simp }
    have hcomp : ∀ p, prefixChoicesRun (k + 1) hk (e p) =
        prefixChoicesRun k (Nat.le_of_succ_le hk) p.1 * Equiv.swap ⟨k, hk⟩ p.2.1 := by
      intro p
      simp only [prefixChoicesRun, e, Equiv.coe_fn_mk, lt_self_iff_false, dite_false]
      congr 1
      congr 1
      funext i
      simp [i.2]
    rw [fisherYatesPrefixPMF, ih (Nat.le_of_succ_le hk), PMF.bind_map]
    have hprod := Cslib.Probability.PMF.uniformOfFintype_prod
      (PrefixChoices m k (Nat.le_of_succ_le hk)) {j : Fin m // ⟨k, hk⟩ ≤ j}
    have hmap_e := Cslib.Probability.PMF.uniformOfFintype_map_equiv e
    rw [← hmap_e, PMF.map_comp, ← hprod, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun c ↦ ?_)
    dsimp only [Function.comp_def]
    rw [PMF.map_comp]
    refine congrArg (fun f ↦ PMF.map f _) (funext fun j ↦ ?_)
    exact (hcomp (c, j)).symm

private lemma prefixChoicesRun_eq_fisherYatesRun (m : ℕ) (c : FisherYatesChoices m) :
    prefixChoicesRun m le_rfl c = fisherYatesRun c := by
  have haux : ∀ (k : ℕ) (hk : k ≤ m),
      prefixChoicesRun k hk (fun i ↦ c ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) =
      fisherYatesPrefix c k hk := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [prefixChoicesRun, fisherYatesPrefix, ih (Nat.le_of_succ_le hk)]
  simpa only [fisherYatesRun] using haux m le_rfl

/-- Algorithm 4 (`alg:fisher`) generates a uniformly distributed permutation on $S_m$
(Appendix A.1). -/
theorem fisherYatesPMF_eq_uniformOfFintype (m : ℕ) :
    fisherYatesPMF m = Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin m)) := by
  have hne : Nonempty (FisherYatesChoices m) := instNonemptyPrefixChoices m m le_rfl
  rw [fisherYatesPMF, fisherYatesPrefixPMF_eq_map m m le_rfl]
  have hfun : prefixChoicesRun m le_rfl = fisherYatesRun := by
    funext c
    exact prefixChoicesRun_eq_fisherYatesRun m c
  rw [hfun]
  exact Cslib.Probability.PMF.uniformOfFintype_map_equiv
    (Equiv.ofBijective fisherYatesRun fisherYatesRun_bijective)

/-- Measure-level uniformity of Algorithm 4 (`alg:fisher`): `(fisherYatesPMF m).toMeasure`
equals `uniformOn Set.univ` on `Equiv.Perm (Fin m)`. -/
theorem fisherYatesPMF_toMeasure_eq_uniformOn (m : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin m))] [MeasurableSingletonClass (Equiv.Perm (Fin m))] :
    (fisherYatesPMF m).toMeasure =
      uniformOn (Set.univ : Set (Equiv.Perm (Fin m))) := by
  classical
  rw [fisherYatesPMF_eq_uniformOfFintype]
  ext s _
  rw [PMF.toMeasure_apply_fintype _ s,
    ← Finset.coe_univ, Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Measure.uniformOfFinset_apply]
  simp only [Set.indicator, Cslib.Probability.PMF.uniformOfFintype_apply,
    Finset.card_univ]
  have hsum : (∑ x : Equiv.Perm (Fin m),
      if x ∈ s then (Fintype.card (Equiv.Perm (Fin m)) : ℝ≥0∞)⁻¹ else 0) =
      ((Finset.univ.filter (· ∈ s)).card : ℝ≥0∞) *
        (Fintype.card (Equiv.Perm (Fin m)) : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, div_eq_mul_inv]

end FisherYates

/-! ### Section 3.1: FastGM Ascending Exponential Order Statistics -/

section FastGM

/-- Ascending Rényi cumulative exponential variables generated by FastGM
(§3.1, eqs. `equ:expv1`–`equ:expv2`):
$S_j = \sum_{k=0}^{j} e_k / (m - k)$. -/
def fastGMAscending {m : ℕ} (e : Fin m → ℝ) (j : Fin m) : ℝ :=
  ∑ k ∈ Finset.univ.filter (· ≤ j), e k / ((m - k.1 : ℕ) : ℝ)

/-- First variable of FastGM (§3.1, eq. `equ:expv1`): $S_0 = \frac{1}{m} e_0$. -/
theorem fastGMAscending_zero {m : ℕ} (hm : 0 < m) (e : Fin m → ℝ) :
    fastGMAscending e ⟨0, hm⟩ = (1 / (m : ℝ)) * e ⟨0, hm⟩ := by
  have hfilt : Finset.univ.filter (· ≤ (⟨0, hm⟩ : Fin m)) = {⟨0, hm⟩} := by
    ext k
    simp [Fin.le_def, Fin.ext_iff]
  simp [fastGMAscending, hfilt, div_eq_mul_inv, mul_comm]

/-- Recurrence of FastGM (§3.1, eq. `equ:expv2`):
$S_{j+1} = S_j + \frac{1}{m - (j + 1)} e_{j+1}$. -/
theorem fastGMAscending_succ {m : ℕ} (e : Fin m → ℝ) {j : ℕ} (hj : j + 1 < m) :
    fastGMAscending e ⟨j + 1, hj⟩ =
      fastGMAscending e ⟨j, Nat.lt_of_succ_lt hj⟩ +
        (1 / ((m - (j + 1) : ℕ) : ℝ)) * e ⟨j + 1, hj⟩ := by
  have hfilt : Finset.univ.filter (· ≤ (⟨j + 1, hj⟩ : Fin m)) =
      insert ⟨j + 1, hj⟩ (Finset.univ.filter (· ≤ (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin m))) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.le_def, Fin.ext_iff]
    omega
  have hnotmem : (⟨j + 1, hj⟩ : Fin m) ∉
      Finset.univ.filter (· ≤ (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin m)) := by
    simp [Fin.le_def]
  simp only [fastGMAscending, hfilt, Finset.sum_insert hnotmem]
  ring

/-- When all base exponential inputs are positive, `fastGMAscending e` is strictly increasing
(§3.1). -/
theorem fastGMAscending_strictMono {m : ℕ} {e : Fin m → ℝ} (he : ∀ k, 0 < e k) :
    StrictMono (fastGMAscending e) := by
  intro i j hij
  have hsub : Finset.univ.filter (· ≤ i) ⊆ Finset.univ.filter (· ≤ j) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.trans hij.le
  refine Finset.sum_lt_sum_of_subset hsub (i := j)
    (by simp) (by simp [hij]) ?_ ?_
  · have hm : (0 : ℝ) < ((m - j.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt j.2)
    exact div_pos (he j) hm
  · intro k _ _
    have hm : (0 : ℝ) < ((m - k.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt k.2)
    exact div_nonneg (he k).le hm.le

/-- Full (non-early-stopping) single-element register update in FastGM / Lemiesz. -/
def fastGMUpdateAll {m : ℕ} (R : Fin m → WithTop ℝ) (r : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) : Fin m → WithTop ℝ :=
  fun i ↦ min (R i) (r (σ⁻¹ i) : WithTop ℝ)

/-- Forward loop of FastGM's early-stopping update: starting at index `k`, immediately breaks
and returns `R` once `r k ≥ max_i R i` (§3.1). -/
def fastGMUpdateLoop {m : ℕ} (r : Fin m → ℝ) (σ : Equiv.Perm (Fin m))
    (k : ℕ) (R : Fin m → WithTop ℝ) : Fin m → WithTop ℝ :=
  if hk : k < m then
    if ∀ i : Fin m, R i ≤ (r ⟨k, hk⟩ : WithTop ℝ) then R
    else
      fastGMUpdateLoop r σ (k + 1)
        (Function.update R (σ ⟨k, hk⟩) (min (R (σ ⟨k, hk⟩)) (r ⟨k, hk⟩ : WithTop ℝ)))
  else R
termination_by m - k

/-- FastGM single-element update with early stopping (§3.1). -/
def fastGMUpdateEarlyStop {m : ℕ} (R : Fin m → WithTop ℝ) (r : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) : Fin m → WithTop ℝ :=
  fastGMUpdateLoop r σ 0 R

/-- Early stopping in FastGM produces the exact same register array as updating all $m$
registers when `r` is monotone ascending (§3.1). -/
theorem fastGMUpdateEarlyStop_eq {m : ℕ} (R : Fin m → WithTop ℝ) {r : Fin m → ℝ}
    (hr : Monotone r) (σ : Equiv.Perm (Fin m)) :
    fastGMUpdateEarlyStop R r σ = fastGMUpdateAll R r σ := by
  have haux : ∀ (d : ℕ) (k : ℕ) (hd : m - k = d) (S : Fin m → WithTop ℝ),
      fastGMUpdateLoop r σ k S =
        fun i ↦ if k ≤ (σ⁻¹ i).1 then min (S i) (r (σ⁻¹ i) : WithTop ℝ) else S i := by
    intro d
    induction d with
    | zero =>
      intro k hd S
      have hge : m ≤ k := Nat.sub_eq_zero_iff_le.mp hd
      unfold fastGMUpdateLoop
      rw [dite_eq_right (not_lt.mpr hge)]
      ext i
      have hnot : ¬ k ≤ (σ⁻¹ i).1 := by omega
      rw [ite_eq_right hnot]
    | succ d ih =>
      intro k hd S
      have hk : k < m := by omega
      unfold fastGMUpdateLoop
      rw [dite_eq_left hk]
      split_ifs with hstop
      · ext i
        split_ifs with hle
        · have hmono : (r ⟨k, hk⟩ : WithTop ℝ) ≤ (r (σ⁻¹ i) : WithTop ℝ) :=
            WithTop.coe_le_coe.mpr (hr hle)
          exact (min_eq_left ((hstop i).trans hmono)).symm
        · rfl
      · have hd' : m - (k + 1) = d := by omega
        rw [ih (k + 1) hd']
        ext i
        by_cases hi : i = σ ⟨k, hk⟩
        · subst hi
          have hinv : σ⁻¹ (σ ⟨k, hk⟩) = ⟨k, hk⟩ := σ.symm_apply_apply ⟨k, hk⟩
          have hnot : ¬ k + 1 ≤ (σ⁻¹ (σ ⟨k, hk⟩)).1 := by rw [hinv]; change ¬ k + 1 ≤ k; omega
          have hle : k ≤ (σ⁻¹ (σ ⟨k, hk⟩)).1 := by rw [hinv]
          rw [ite_eq_right hnot, ite_eq_left hle, Function.update_self, hinv]
        · rw [Function.update_of_ne hi]
          have hne : (σ⁻¹ i).1 ≠ k := by
            intro h
            apply hi
            have hfin : σ⁻¹ i = ⟨k, hk⟩ := Fin.ext h
            rw [← hfin]
            exact (σ.apply_symm_apply i).symm
          have hiff : k + 1 ≤ (σ⁻¹ i).1 ↔ k ≤ (σ⁻¹ i).1 := by omega
          by_cases hle : k ≤ (σ⁻¹ i).1
          · rw [ite_eq_left (hiff.mpr hle), ite_eq_left hle]
          · rw [ite_eq_right (mt hiff.mp hle), ite_eq_right hle]
  ext i
  rw [fastGMUpdateEarlyStop, haux m 0 (Nat.sub_zero m) R]
  simp [fastGMUpdateAll]

/-! #### Distributional Equivalence of FastGM (Rényi Representation) -/

/-- The linear map `e ↦ fastGMAscending e` on `Fin m → ℝ`. -/
def fastGMLinearMap (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun := fastGMAscending
  map_add' x y := by
    ext j
    simp [fastGMAscending, add_div, Finset.sum_add_distrib]
  map_smul' c x := by
    ext j
    simp [fastGMAscending, mul_div_assoc, Finset.mul_sum]

/-- Explicit inverse of `fastGMLinearMap m`: recovers the normalized spacings
$(m - k)(y_k - y_{k-1})$. -/
def fastGMInvFun (m : ℕ) (y : Fin m → ℝ) (k : Fin m) : ℝ :=
  ((m - k.1 : ℕ) : ℝ) *
    (if hk : k.1 = 0 then y k else y k - y ⟨k.1 - 1, by omega⟩)

/-- `fastGMLinearMap m` as a linear equivalence on `Fin m → ℝ`. -/
def fastGMLinearEquiv (m : ℕ) : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
  LinearEquiv.ofLinearMap (fastGMLinearMap m)
    { toFun := fastGMInvFun m
      map_add' := fun x y ↦ by
        ext k
        simp only [fastGMInvFun, Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext k
        simp only [fastGMInvFun, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
    (LinearMap.ext fun y ↦ funext fun j ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.id_apply, fastGMLinearMap]
      obtain ⟨n, hn⟩ := j
      induction n with
      | zero =>
        rw [fastGMAscending_zero hn]
        simp only [fastGMInvFun, Nat.sub_zero, dite_true]
        have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
        field_simp [hm]
      | succ n ih =>
        rw [fastGMAscending_succ _ hn, ih (Nat.lt_of_succ_lt hn)]
        simp only [fastGMInvFun, Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel]
        have hm : ((m - (n + 1) : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.sub_pos_of_lt hn))
        field_simp [hm]
        ring)
    (LinearMap.ext fun e ↦ funext fun k ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.id_apply, fastGMLinearMap, fastGMInvFun]
      obtain ⟨n, hn⟩ := k
      cases n with
      | zero =>
        simp only [Nat.sub_zero, dite_true, fastGMAscending_zero hn]
        have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
        field_simp [hm]
      | succ n =>
        simp only [Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel]
        rw [fastGMAscending_succ e hn]
        have hm : ((m - (n + 1) : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.sub_pos_of_lt hn))
        field_simp [hm]
        ring)

private lemma prod_sub_fin_eq_factorial (m : ℕ) :
    ∏ i : Fin m, ((m - i.1 : ℕ) : ℝ) = (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub,
      Nat.factorial_succ, Nat.cast_mul, ih]

/-- Determinant of `fastGMLinearMap m` is `(m!)⁻¹`. -/
theorem det_fastGMLinearMap (m : ℕ) :
    LinearMap.det (fastGMLinearMap m) = (m.factorial : ℝ)⁻¹ := by
  rw [← LinearMap.det_toMatrix']
  have hlow : (LinearMap.toMatrix' (fastGMLinearMap m)).IsLowerTriangular := by
    intro i j hij
    rw [LinearMap.toMatrix'_apply]
    simp only [fastGMLinearMap, LinearMap.coe_mk, AddHom.coe_mk, fastGMAscending]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hkj : k ≠ j := ne_of_lt (lt_of_le_of_lt hk hij)
    simp [hkj]
  rw [Matrix.det_of_isLowerTriangular _ hlow]
  have hdiag : ∀ i : Fin m,
      LinearMap.toMatrix' (fastGMLinearMap m) i i = (((m - i.1 : ℕ) : ℝ))⁻¹ := by
    intro i
    rw [LinearMap.toMatrix'_apply]
    simp only [fastGMLinearMap, LinearMap.coe_mk, AddHom.coe_mk, fastGMAscending]
    rw [Finset.sum_eq_single i]
    · simp [one_div]
    · intro k _ hki
      simp [hki]
    · intro hi
      exact absurd (by simp) hi
  simp_rw [hdiag, Finset.prod_inv_distrib]
  congr 1
  exact prod_sub_fin_eq_factorial m

/-- Telescoping identity: the sum of normalized spacings equals the sum of coordinates. -/
theorem sum_fastGMInvFun (m : ℕ) (y : Fin m → ℝ) :
    ∑ k : Fin m, fastGMInvFun m y k = ∑ j : Fin m, y j := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero =>
      simp [fastGMInvFun]
    | succ n =>
      let y' : Fin (n + 1) → ℝ := fun i ↦ y i.succ
      have h0 : fastGMInvFun (n + 2) y 0 = ((n + 2 : ℕ) : ℝ) * y 0 := by
        simp [fastGMInvFun]
      have hstep : ∑ i : Fin (n + 1), fastGMInvFun (n + 2) y i.succ =
          (∑ i : Fin (n + 1), fastGMInvFun (n + 1) y' i) - ((n + 1 : ℕ) : ℝ) * y 0 := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        have hf0 : fastGMInvFun (n + 2) y (0 : Fin (n + 1)).succ =
            fastGMInvFun (n + 1) y' 0 - ((n + 1 : ℕ) : ℝ) * y 0 := by
          simp [fastGMInvFun, y']
          ring
        have hfs : ∀ i : Fin n, fastGMInvFun (n + 2) y i.succ.succ =
            fastGMInvFun (n + 1) y' i.succ := by
          intro i
          simp [fastGMInvFun, y', Nat.succ_sub_succ_eq_sub]
        rw [hf0]
        simp_rw [hfs]
        ring
      rw [Fin.sum_univ_succ, h0, hstep, ih y', Fin.sum_univ_succ (f := y)]
      simp only [y', Nat.cast_add, Nat.cast_one]
      ring

private lemma volume_hyperplane_eq_zero {m : ℕ} (f : (Fin m → ℝ) →ₗ[ℝ] ℝ) (hf : f ≠ 0) :
    (volume : Measure (Fin m → ℝ)) {y | f y = 0} = 0 := by
  have hker : LinearMap.ker f ≠ ⊤ := by
    intro h
    apply hf
    refine LinearMap.ext fun x ↦ ?_
    have hx : x ∈ LinearMap.ker f := h ▸ Submodule.mem_top
    exact hx
  exact Measure.addHaar_submodule volume (LinearMap.ker f) hker

private lemma ae_pos_and_injective_pi_real (m : ℕ) :
    ∀ᵐ y ∂(volume : Measure (Fin m → ℝ)), (∀ i, y i ≠ 0) ∧ Function.Injective y := by
  have h0 : ∀ i : Fin m, ∀ᵐ y ∂(volume : Measure (Fin m → ℝ)), y i ≠ 0 := by
    intro i
    rw [ae_iff]
    let Li : (Fin m → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i
    have hne : Li ≠ 0 := by
      intro h
      have h1 := LinearMap.congr_fun h (Pi.single i (1 : ℝ))
      simp [Li] at h1
    simpa [Li, not_not] using volume_hyperplane_eq_zero Li hne
  have hij : ∀ p : Fin m × Fin m, p.1 ≠ p.2 →
      ∀ᵐ y ∂(volume : Measure (Fin m → ℝ)), y p.1 ≠ y p.2 := by
    intro ⟨i, j⟩ hne
    rw [ae_iff]
    let L : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i -
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j
    have hL : L ≠ 0 := by
      intro h
      have h1 := LinearMap.congr_fun h (Pi.single i (1 : ℝ))
      simp [L, hne.symm] at h1
    have hset : {y : Fin m → ℝ | ¬ y i ≠ y j} = {y | L y = 0} := by
      ext y; simp [L, sub_eq_zero]
    rw [hset]
    exact volume_hyperplane_eq_zero L hL
  have hall : ∀ᵐ y ∂(volume : Measure (Fin m → ℝ)),
      ∀ p : Fin m × Fin m, p.1 ≠ p.2 → y p.1 ≠ y p.2 := by
    rw [ae_all_iff]
    intro p
    by_cases hp : p.1 = p.2
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hp h
    · exact (hij p hp).mono fun y hy _ ↦ hy
  exact (ae_all_iff.mpr h0).and (hall.mono fun y hy i j hij' ↦ by
    by_contra hne
    exact hy (i, j) hne hij')

private lemma prod_exponentialPDF_fastGMInv {m : ℕ} {w : ℝ} (hw : 0 < w) {y : Fin m → ℝ}
    (hy0 : ∀ i, y i ≠ 0) (hyinj : Function.Injective y) :
    (∏ k : Fin m, exponentialPDF w (fastGMInvFun m y k)) =
      if (∀ i, 0 < y i) ∧ StrictMono y then ∏ j : Fin m, exponentialPDF w (y j) else 0 := by
  by_cases hcond : (∀ i, 0 < y i) ∧ StrictMono y
  · rw [ite_eq_left hcond]
    have hpos_inv : ∀ k : Fin m, 0 ≤ fastGMInvFun m y k := by
      intro k
      simp only [fastGMInvFun]
      refine mul_nonneg (Nat.cast_nonneg _) ?_
      split_ifs with hk
      · exact (hcond.1 k).le
      · have hlt : (⟨k.1 - 1, by omega⟩ : Fin m) < k := by
          change k.1 - 1 < k.1; omega
        exact sub_nonneg.mpr (hcond.2 hlt).le
    have hprod_lhs : ∏ k : Fin m, exponentialPDF w (fastGMInvFun m y k) =
        ENNReal.ofReal (w ^ m * Real.exp (-(w * ∑ k : Fin m, fastGMInvFun m y k))) := by
      rw [Finset.prod_congr rfl fun k _ ↦ exponentialPDF_of_nonneg (hpos_inv k),
        ← ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ mul_nonneg hw.le (Real.exp_nonneg _))]
      congr 1
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    have hprod_rhs : ∏ j : Fin m, exponentialPDF w (y j) =
        ENNReal.ofReal (w ^ m * Real.exp (-(w * ∑ j : Fin m, y j))) := by
      rw [Finset.prod_congr rfl fun j _ ↦ exponentialPDF_of_nonneg (hcond.1 j).le,
        ← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ mul_nonneg hw.le (Real.exp_nonneg _))]
      congr 1
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [hprod_lhs, hprod_rhs, sum_fastGMInvFun]
  · rw [ite_eq_right hcond]
    have hex : ∃ k : Fin m, fastGMInvFun m y k < 0 := by
      by_cases hmono : StrictMono y
      · have hnotpos : ∃ i, y i < 0 := by
          by_contra hall
          push Not at hall
          exact hcond ⟨fun i ↦ lt_of_le_of_ne (hall i) (hy0 i).symm, hmono⟩
        obtain ⟨i, hi⟩ := hnotpos
        have hm : 0 < m := Fin.pos i
        refine ⟨⟨0, hm⟩, ?_⟩
        have hy0_lt : y ⟨0, hm⟩ < 0 := by
          rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
          · have : i = ⟨0, hm⟩ := Fin.ext h0
            rwa [← this]
          · exact lt_trans (hmono (show (⟨0, hm⟩ : Fin m) < i from hpos)) hi
        simp only [fastGMInvFun, Nat.sub_zero, dite_true]
        exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hm) hy0_lt
      · have hex_pair : ∃ k : Fin m, ∃ hk : k.1 ≠ 0, y k < y ⟨k.1 - 1, by omega⟩ := by
          by_contra hall
          push Not at hall
          apply hmono
          have hle_step : ∀ (a : ℕ) (ha : a + 1 < m),
              y ⟨a, Nat.lt_of_succ_lt ha⟩ ≤ y ⟨a + 1, ha⟩ := by
            intro a ha
            have h := hall ⟨a + 1, ha⟩ (Nat.succ_ne_zero a)
            simpa using h
          have hle : Monotone y := by
            intro a b hab
            obtain ⟨a, ha⟩ := a
            obtain ⟨b, hb⟩ := b
            change a ≤ b at hab
            induction b with
            | zero =>
              have : a = 0 := Nat.eq_zero_of_le_zero hab
              subst this; rfl
            | succ b ih =>
              rcases Nat.eq_or_lt_of_le hab with rfl | hlt
              · rfl
              · exact (ih (Nat.lt_of_succ_lt hb) (Nat.le_of_lt_succ hlt)).trans (hle_step b hb)
          exact hle.strictMono_of_injective hyinj
        obtain ⟨k, hk, hlt⟩ := hex_pair
        refine ⟨k, ?_⟩
        simp only [fastGMInvFun]
        rw [dite_eq_right hk]
        exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (Nat.sub_pos_of_lt k.2))
          (sub_neg.mpr hlt)
    obtain ⟨k, hk⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ k) (exponentialPDF_of_neg hk)

private lemma existsUnique_perm_strictMono {m : ℕ} {y : Fin m → ℝ}
    (hyinj : Function.Injective y) :
    ∃! σ : Equiv.Perm (Fin m), StrictMono (y ∘ σ) := by
  refine ⟨Tuple.sort y, ?_, ?_⟩
  · exact (Tuple.monotone_sort y).strictMono_of_injective (hyinj.comp (Tuple.sort y).injective)
  · intro σ hσ
    have hcomp : y ∘ σ = y ∘ Tuple.sort y :=
      Tuple.comp_sort_eq_comp_iff_monotone.mpr hσ.monotone
    exact Equiv.ext fun i ↦ hyinj (congrFun hcomp i)

/-- Distributional equivalence of FastGM (§3.1): applying an independent uniform random
permutation to `fastGMAscending e` of $m$ i.i.d. $\mathrm{Exp}(w)$ variables yields
$m$ i.i.d. $\mathrm{Exp}(w)$ variables. -/
theorem fastGM_permuted_law_eq_pi_expMeasure {m : ℕ} {w : ℝ} (hw : 0 < w)
    [MeasurableSpace (Equiv.Perm (Fin m))] [MeasurableSingletonClass (Equiv.Perm (Fin m))] :
    ((Measure.pi (fun _ : Fin m ↦ expMeasure w)).prod
        (uniformOn (Set.univ : Set (Equiv.Perm (Fin m))))).map
      (fun p j ↦ fastGMAscending p.1 (p.2 j)) =
      Measure.pi (fun _ : Fin m ↦ expMeasure w) := by
  classical
  have hprob_e : IsProbabilityMeasure (expMeasure w) := isProbabilityMeasure_expMeasure hw
  let μ_e : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m ↦ expMeasure w)
  let μ_p : Measure (Equiv.Perm (Fin m)) := uniformOn (Set.univ : Set (Equiv.Perm (Fin m)))
  have hμ_e_dens : μ_e = volume.withDensity (fun e : Fin m → ℝ ↦
      ∏ k : Fin m, exponentialPDF w (e k)) := by
    have h1 : μ_e = Measure.pi (fun _ : Fin m ↦ gammaMeasure 1 w) := by
      simp only [μ_e, expMeasure_eq_gammaMeasure_one]
    rw [h1, TauCeti.Probability.pi_gammaMeasure_eq_withDensity]
    refine congrArg (volume.withDensity ·) (funext fun e ↦ Finset.prod_congr rfl fun k _ ↦ ?_)
    rw [gammaPDF_eq, exponentialPDF_eq]
    by_cases hx : 0 ≤ e k
    · simp [hx, Real.Gamma_one]
    · simp [hx]
  let Φ := fastGMLinearEquiv m
  have hdet : LinearMap.det (fastGMLinearMap m) ≠ 0 := by
    rw [det_fastGMLinearMap]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  have hvol_Φ : (volume : Measure (Fin m → ℝ)).map Φ =
      ENNReal.ofReal (m.factorial : ℝ) • (volume : Measure (Fin m → ℝ)) := by
    have h := Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet
    rw [det_fastGMLinearMap, inv_inv, abs_of_nonneg (Nat.cast_nonneg _)] at h
    exact h
  have hmeas_Φ : Measurable (Φ : (Fin m → ℝ) → (Fin m → ℝ)) :=
    (Φ.toLinearMap.continuous_of_finiteDimensional).measurable
  have hmeas_Φ_symm : Measurable (Φ.symm : (Fin m → ℝ) → (Fin m → ℝ)) :=
    (Φ.symm.toLinearMap.continuous_of_finiteDimensional).measurable
  have hmeas_pdf : Measurable (fun e : Fin m → ℝ ↦ ∏ k : Fin m, exponentialPDF w (e k)) :=
    Finset.measurable_prod _ fun k _ ↦
      ((measurable_exponentialPDFReal w).ennreal_ofReal).comp (measurable_pi_apply k)
  have hmap_Φ : μ_e.map Φ = volume.withDensity (fun y : Fin m → ℝ ↦
      ENNReal.ofReal (m.factorial : ℝ) * ∏ k : Fin m, exponentialPDF w (Φ.symm y k)) := by
    ext s hs
    rw [Measure.map_apply hmeas_Φ hs, hμ_e_dens, withDensity_apply _ (hmeas_Φ hs),
      withDensity_apply _ hs]
    have hch : ∫⁻ y in s, (∏ k : Fin m, exponentialPDF w (Φ.symm y k)) ∂(volume.map Φ) =
        ∫⁻ e in Φ ⁻¹' s, (∏ k : Fin m, exponentialPDF w (e k)) ∂volume := by
      change ∫⁻ y in s, ((fun e ↦ ∏ k, exponentialPDF w (e k)) ∘ Φ.symm) y ∂(volume.map Φ) = _
      rw [setLIntegral_map hs (hmeas_pdf.comp hmeas_Φ_symm) hmeas_Φ]
      refine setLIntegral_congr_fun (hmeas_Φ hs) fun e _ ↦ ?_
      simp [Φ.symm_apply_apply]
    rw [← hch, hvol_Φ, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    exact (lintegral_const_mul _ (hmeas_pdf.comp hmeas_Φ_symm)).symm
  have hmeas_pair : Measurable (fun p : (Fin m → ℝ) × Equiv.Perm (Fin m) ↦
      fun j : Fin m ↦ fastGMAscending p.1 (p.2 j)) := by
    refine Measurable.of_eval fun j ↦ ?_
    have h1 : (fun p : (Fin m → ℝ) × Equiv.Perm (Fin m) ↦ fastGMAscending p.1 (p.2 j)) =
        fun p ↦ (Φ p.1) (p.2 j) := rfl
    rw [h1]
    have hmeas_eval : Measurable (fun q : (Fin m → ℝ) × Fin m ↦ q.1 q.2) :=
      measurable_from_prod_countable_left fun k ↦ measurable_pi_apply k
    exact hmeas_eval.comp ((hmeas_Φ.comp measurable_fst).prodMk
      ((measurable_of_countable (fun σ : Equiv.Perm (Fin m) ↦ σ j)).comp measurable_snd))
  ext s hs
  rw [Measure.map_apply hmeas_pair hs]
  have hprod_eval : (μ_e.prod μ_p) ((fun p j ↦ fastGMAscending p.1 (p.2 j)) ⁻¹' s) =
      ∫⁻ σ, μ_e {e | (fun j ↦ Φ e (σ j)) ∈ s} ∂μ_p := by
    rw [Measure.prod_apply_symm (hmeas_pair hs)]
    rfl
  rw [hprod_eval]
  have hμ_p_int : ∀ g : Equiv.Perm (Fin m) → ℝ≥0∞,
      ∫⁻ σ, g σ ∂μ_p = (m.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin m), g σ := by
    intro g
    dsimp only [μ_p]
    rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_eq_uniformOfFinset,
      Measure.uniformOfFinset, lintegral_finsetSum_measure]
    simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    rw [← Finset.mul_sum]
    simp [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [hμ_p_int]
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      μ_e {e | (fun j ↦ Φ e (σ j)) ∈ s} =
        ∫⁻ y in s, ENNReal.ofReal (m.factorial : ℝ) *
          (∏ k : Fin m, exponentialPDF w (Φ.symm (fun j ↦ y (σ⁻¹ j)) k)) ∂volume := by
    intro σ
    let actσ : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) :=
      MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl ℝ)
    have hmp : MeasurePreserving actσ volume volume :=
      measurePreserving_arrowCongr' (fun _ ↦ volume) (fun _ ↦ volume)
        σ.symm (MeasurableEquiv.refl ℝ) (fun _ ↦ MeasurePreserving.id _)
    have hact_apply : ∀ (e : Fin m → ℝ) (j : Fin m), actσ e j = e (σ j) := fun _ _ ↦ rfl
    have hsymm_eq : ∀ y : Fin m → ℝ, actσ.symm y = fun j ↦ y (σ⁻¹ j) := fun _ ↦ rfl
    have hset : {e : Fin m → ℝ | (fun j ↦ Φ e (σ j)) ∈ s} =
        Φ ⁻¹' (actσ ⁻¹' s) := by
      ext e
      change (fun j ↦ Φ e (σ j)) ∈ s ↔ actσ (Φ e) ∈ s
      have heq : actσ (Φ e) = fun j ↦ Φ e (σ j) := funext (hact_apply (Φ e))
      rw [heq]
    rw [hset, ← Measure.map_apply hmeas_Φ (actσ.measurable hs), hmap_Φ,
      withDensity_apply _ (actσ.measurable hs)]
    have hch := hmp.setLIntegral_comp_preimage_emb actσ.measurableEmbedding
      (fun y : Fin m → ℝ ↦ ENNReal.ofReal (m.factorial : ℝ) *
        ∏ k : Fin m, exponentialPDF w (Φ.symm (actσ.symm y) k)) s
    have hcongr : ∀ y : Fin m → ℝ, actσ.symm (actσ y) = y := fun y ↦ actσ.symm_apply_apply y
    simp_rw [hcongr] at hch
    rw [hch]
    refine setLIntegral_congr_fun hs fun y _ ↦ ?_
    rw [hsymm_eq]
  simp_rw [hterm]
  rw [← lintegral_finsetSum _ (fun σ _ ↦ by
    have hmeas_act : Measurable (fun y : Fin m → ℝ ↦ fun j ↦ y (σ⁻¹ j)) :=
      Measurable.of_eval fun j ↦ measurable_pi_apply (σ⁻¹ j)
    exact measurable_const.mul (hmeas_pdf.comp (hmeas_Φ_symm.comp hmeas_act)))]
  rw [← lintegral_const_mul' _ _
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)))]
  change _ = μ_e s
  rw [hμ_e_dens, withDensity_apply _ hs]
  refine setLIntegral_congr_fun_ae hs ?_
  filter_upwards [ae_pos_and_injective_pi_real m] with y ⟨hy0, hyinj⟩ _
  have hsum_eq : ∑ σ : Equiv.Perm (Fin m),
      ENNReal.ofReal (m.factorial : ℝ) *
        ∏ k : Fin m, exponentialPDF w (Φ.symm (fun j ↦ y (σ⁻¹ j)) k) =
      ENNReal.ofReal (m.factorial : ℝ) * ∏ j : Fin m, exponentialPDF w (y j) := by
    rw [← Finset.mul_sum]
    congr 1
    have hterm_y : ∀ σ : Equiv.Perm (Fin m),
        (∏ k : Fin m, exponentialPDF w (Φ.symm (fun j ↦ y (σ⁻¹ j)) k)) =
          if (∀ i, 0 < y i) ∧ StrictMono (fun j ↦ y (σ⁻¹ j)) then
            ∏ j : Fin m, exponentialPDF w (y j)
          else 0 := by
      intro σ
      have h1 := prod_exponentialPDF_fastGMInv hw
        (y := fun j ↦ y (σ⁻¹ j)) (fun i ↦ hy0 (σ⁻¹ i)) (hyinj.comp σ⁻¹.injective)
      have hall_iff : (∀ i, 0 < y (σ⁻¹ i)) ↔ (∀ i, 0 < y i) := by
        constructor
        · intro h i; simpa using h (σ i)
        · intro h i; exact h (σ⁻¹ i)
      have hprod_perm : ∏ j : Fin m, exponentialPDF w (y (σ⁻¹ j)) =
          ∏ j : Fin m, exponentialPDF w (y j) :=
        Equiv.prod_comp σ⁻¹ (fun j ↦ exponentialPDF w (y j))
      change (∏ k : Fin m, exponentialPDF w (fastGMInvFun m (fun j ↦ y (σ⁻¹ j)) k)) = _
      simpa only [hall_iff, hprod_perm] using h1
    simp_rw [hterm_y]
    by_cases hpos : ∀ i, 0 < y i
    · obtain ⟨τ, hτ_mono, hτ_uniq⟩ := existsUnique_perm_strictMono hyinj
      rw [Finset.sum_eq_single τ⁻¹]
      · refine ite_eq_left ⟨hpos, ?_⟩
        intro a b hab
        simpa only [inv_inv, Function.comp_apply] using hτ_mono hab
      · intro σ _ hne
        have hnot : ¬ StrictMono (fun j ↦ y (σ⁻¹ j)) := by
          intro hsm
          have heq : σ⁻¹ = τ := hτ_uniq σ⁻¹ hsm
          exact hne (inv_inj.mp (by simpa using heq))
        exact ite_eq_right fun h ↦ hnot h.2
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hpos, false_and, ↓reduceIte, Finset.sum_const_zero]
      have hneg : ∃ j, y j < 0 := by
        by_contra hall
        push Not at hall
        exact hpos fun j ↦ lt_of_le_of_ne (hall j) (hy0 j).symm
      obtain ⟨j, hj⟩ := hneg
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (exponentialPDF_of_neg hj)).symm
  rw [hsum_eq, ← mul_assoc, ENNReal.ofReal_natCast,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
      (ENNReal.natCast_ne_top _), one_mul]

/-- FastGM paired specifically with Algorithm 4 (the Fisher-Yates shuffle `fisherYatesPMF m`)
produces $m$ i.i.d. $\mathrm{Exp}(w)$ variables (§3.1, Appendix A.1). -/
theorem fastGM_fisherYates_law_eq_pi_expMeasure {m : ℕ} {w : ℝ} (hw : 0 < w)
    [MeasurableSpace (Equiv.Perm (Fin m))] [MeasurableSingletonClass (Equiv.Perm (Fin m))] :
    ((Measure.pi (fun _ : Fin m ↦ expMeasure w)).prod (fisherYatesPMF m).toMeasure).map
      (fun p j ↦ fastGMAscending p.1 (p.2 j)) =
      Measure.pi (fun _ : Fin m ↦ expMeasure w) := by
  rw [fisherYatesPMF_toMeasure_eq_uniformOn]
  exact fastGM_permuted_law_eq_pi_expMeasure hw

end FastGM

end Papers.arxiv_2406_19143
