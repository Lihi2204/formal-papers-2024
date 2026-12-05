module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esme Bajo, Matthias Beck, Andrés R.
   Vindas-Meléndez, "$q$-Chromatic polynomials", arXiv:2403.19573,
   https://arxiv.org/abs/2403.19573. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.RingTheory.LaurentSeries
public import PaperLib.Combinatorics.Derangements.MajorIndex
public import PaperLib.Combinatorics.OrderPolytope.Ehrhart
public import PaperLib.Combinatorics.SimpleGraph.AcyclicOrientation
public import Papers.arxiv_2403_19573.ChromaticSymmAndDeletion
public import Papers.arxiv_2403_19573.Defs
public import Papers.arxiv_2403_19573.LeadingCoeff
public import Papers.arxiv_2403_19573.QEhrhartPolynomial

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_19573.MobiusAndUniqueness
import Papers.arxiv_2403_19573.StarLeadingCoeff

/-!
# $G$-Partitions, Stable Principal Evaluations, and Tree-Distinguishing Conjectures

Formalizes Section 5 ($G$-partitions) and the tree-distinguishing conjectures (`conj:main`,
lines 250–266 and Section 5, lines 1076–1167) of Bajo–Beck–Vindas-Meléndez, including
`cor:leadingcoeffgpartition`, `cor:leadingtostable`, star uniqueness, and the
equivalence/implication hierarchy among the tree-distinguishing conjectures.

## Source correspondence

- `qchromatic.tex`: Introduction (`conj:main`,
  lines 250–266) and Section 5 (lines 1076–1167).
-/

public section

open scoped Polynomial LaurentSeries PowerSeries

namespace Papers.arxiv_2403_19573

open Order (IsNaturalLabeling jordanHolderSet naturalLabeling isNaturalLabeling_naturalLabeling
  mem_jordanHolderSet one_mem_jordanHolderSet_of_isNaturalLabeling)
open SimpleGraph.AcyclicOrientation (InducedPoset)

section StrictPPartitions

/-- Strict $P$-partitions of $n \in \mathbb{N}$ ($x < y \implies m(x) < m(y)$). -/
def strictPPartitionSet (P : Type*) [PartialOrder P] [Fintype P] (n : ℕ) : Set (P → ℕ) :=
  {m | (∀ p : P, 0 < m p) ∧ (∑ p : P, m p = n) ∧ StrictMono m}

/-- Definitional unfolding of `strictPPartitionSet`. -/
theorem strictPPartitionSet_def (P : Type*) [PartialOrder P] [Fintype P] (n : ℕ) :
    strictPPartitionSet P n = {m | (∀ p : P, 0 < m p) ∧ (∑ p : P, m p = n) ∧ StrictMono m} :=
  by unfold strictPPartitionSet; rfl

/-- Membership characterization for `strictPPartitionSet`. -/
@[simp, grind =] theorem mem_strictPPartitionSet {P : Type*} [PartialOrder P] [Fintype P]
    {n : ℕ} {m : P → ℕ} : m ∈ strictPPartitionSet P n ↔
      (∀ p : P, 0 < m p) ∧ (∑ p : P, m p = n) ∧ StrictMono m := Iff.rfl

/-- For any finite poset $P$ and $n \in \mathbb{N}$, `strictPPartitionSet P n` is finite. -/
theorem finite_strictPPartitionSet (P : Type*) [PartialOrder P] [Fintype P] (n : ℕ) :
    (strictPPartitionSet P n).Finite :=
  (Set.Finite.pi fun _ : P ↦ Set.finite_Iic n).subset fun _ hm p _ ↦
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)).trans_eq
      (mem_strictPPartitionSet.mp hm).2.1

/-- The number $p_P(n)$ of strict $P$-partitions of $n$. -/
noncomputable def strictPPartitionCount (P : Type*) [PartialOrder P] [Fintype P] (n : ℕ) : ℕ :=
  Nat.card (strictPPartitionSet P n)

/-- Definitional unfolding of `strictPPartitionCount`. -/
theorem strictPPartitionCount_def (P : Type*) [PartialOrder P] [Fintype P] (n : ℕ) :
    strictPPartitionCount P n = Nat.card (strictPPartitionSet P n) := by
  unfold strictPPartitionCount; rfl

/-- For a nonempty poset $P$, there are no strict $P$-partitions of $0$. -/
@[simp, grind =] theorem strictPPartitionCount_zero_of_nonempty
    (P : Type*) [PartialOrder P] [Fintype P] [Nonempty P] : strictPPartitionCount P 0 = 0 := by
  rw [strictPPartitionCount_def]; refine @Nat.card_of_isEmpty _ ⟨fun m ↦ ?_⟩
  obtain ⟨hpos, _, _⟩ := mem_strictPPartitionSet.mp m.2; obtain ⟨p₀⟩ := ‹Nonempty P›
  have := Finset.single_le_sum (f := m.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p₀)
  have := hpos p₀; omega

/-- The formal power series $P_P(q) = \sum_{n > 0} p_P(n) q^n \in \mathbb{Q}[[q]]$. -/
noncomputable def strictPPartitionSeries (P : Type*) [PartialOrder P] [Fintype P] :
    PowerSeries ℚ := PowerSeries.mk fun n ↦ if n = 0 then 0 else (strictPPartitionCount P n : ℚ)

/-- Definitional unfolding of `strictPPartitionSeries`. -/
theorem strictPPartitionSeries_def (P : Type*) [PartialOrder P] [Fintype P] :
    strictPPartitionSeries P = PowerSeries.mk fun n ↦
      if n = 0 then 0 else (strictPPartitionCount P n : ℚ) := by
  unfold strictPPartitionSeries; rfl

/-- Coefficient formula for `strictPPartitionSeries P`. -/
@[simp, grind =] theorem coeff_strictPPartitionSeries (P : Type*) [PartialOrder P] [Fintype P]
    (n : ℕ) : PowerSeries.coeff n (strictPPartitionSeries P) =
      if n = 0 then 0 else (strictPPartitionCount P n : ℚ) := by
  rw [strictPPartitionSeries_def, PowerSeries.coeff_mk]

/-- For nonempty $P$, `coeff n (strictPPartitionSeries P) = strictPPartitionCount P n`. -/
theorem coeff_strictPPartitionSeries_of_nonempty (P : Type*) [PartialOrder P]
    [Fintype P] [Nonempty P] (n : ℕ) :
    PowerSeries.coeff n (strictPPartitionSeries P) = (strictPPartitionCount P n : ℚ) := by
  rw [coeff_strictPPartitionSeries]; split_ifs with hn <;> [subst hn; rfl]; simp

/-- The rational generating function $P_P(q) \in \mathbb{Q}(q)$ of a finite poset $P$. -/
noncomputable def strictPPartitionRatFunc (P : Type*) [PartialOrder P] [Fintype P] : RatFunc ℚ :=
  (ratFuncQ ^ Fintype.card P * ∑ σ ∈ jordanHolderSet P (naturalLabeling P),
    ratFuncQ ^ (σ * Fin.revPerm).majorIndex) /
    ∏ j ∈ Finset.Icc 1 (Fintype.card P), (1 - ratFuncQ ^ j)

/-- Definitional unfolding of `strictPPartitionRatFunc`. -/
theorem strictPPartitionRatFunc_def (P : Type*) [PartialOrder P] [Fintype P] :
    strictPPartitionRatFunc P = (ratFuncQ ^ Fintype.card P * ∑ σ ∈ jordanHolderSet P
      (naturalLabeling P), ratFuncQ ^ (σ * Fin.revPerm).majorIndex) /
      ∏ j ∈ Finset.Icc 1 (Fintype.card P), (1 - ratFuncQ ^ j) := by
  unfold strictPPartitionRatFunc; rfl

/-- Formula $\mathrm{maj}(\sigma^{\mathrm{op}}) = \sum_{j \in \mathrm{Asc}(\sigma)} (d-j-1)$. -/
theorem majorIndex_mul_revPerm {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    (σ * Fin.revPerm).majorIndex = ∑ j ∈ σ.ascentSet, (d - ((j : ℕ) + 1)) := by
  cases d with
  | zero => simp [Equiv.Perm.majorIndex_zero]
  | succ n =>
    rw [Equiv.Perm.majorIndex_succ_eq_sum_filter, Equiv.Perm.ascentSet_succ_eq_map,
      Finset.sum_map]
    refine Finset.sum_bij (fun j _ ↦ j.rev) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.rev_injective h)
      (fun k hk ↦ ⟨k.rev, ?_, Fin.rev_rev k⟩) fun j _ ↦ ?_ <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSuccEmb_apply,
        Fin.val_castSucc, Fin.val_rev] at *
    · exact ((Equiv.Perm.isAscentAt_iff _ _).mp ((Equiv.Perm.mem_ascentSet_iff _ _).mp
        ((Equiv.Perm.castSucc_mem_descentSet_mul_revPerm_iff σ j).mp
          ((Equiv.Perm.mem_descentSet_iff _ _).mpr ⟨Nat.succ_lt_succ j.isLt, hj⟩)))).2
    · exact ((Equiv.Perm.isDescentAt_iff _ _).mp ((Equiv.Perm.mem_descentSet_iff _ _).mp
        ((Equiv.Perm.castSucc_mem_descentSet_mul_revPerm_iff σ k.rev).mpr <| by
          rw [Fin.rev_rev, Equiv.Perm.mem_ascentSet_iff, Equiv.Perm.isAscentAt_iff]
          exact ⟨Nat.succ_lt_succ k.isLt, hk⟩))).2
    · omega

private noncomputable def geomPowSeries (j : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m ↦ if j ∣ m then 1 else 0

private theorem geomPowSeries_def (j : ℕ) : geomPowSeries j =
    PowerSeries.mk fun m ↦ if j ∣ m then 1 else 0 := by unfold geomPowSeries; rfl

private lemma one_sub_X_pow_mul_geomPowSeries {j : ℕ} (hj : 0 < j) :
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ j) * geomPowSeries j = 1 := by
  ext m; rw [sub_mul, one_mul, map_sub, geomPowSeries_def, PowerSeries.coeff_mk,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hm : j ≤ m
  · have hd : j ∣ m ↔ j ∣ m - j := ⟨fun h ↦ Nat.dvd_sub h dvd_rfl,
      fun h ↦ Nat.sub_add_cancel hm ▸ dvd_add h dvd_rfl⟩
    simp only [hm, ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : m ≠ 0)]
    by_cases hdiv : j ∣ m - j <;> simp [hd, hdiv]
  · rcases Nat.eq_zero_or_pos m with rfl | hp; · simp [hm]
    simp [hm, hp.ne', show ¬ j ∣ m from fun h ↦ hm (Nat.le_of_dvd hp h)]

private lemma coeff_prod_geomPowSeries :
    ∀ (K : ℕ) (w : Fin K → ℕ) (_hw : ∀ k : Fin K, 0 < w k) (m : ℕ),
      PowerSeries.coeff m (∏ k : Fin K, geomPowSeries (w k)) =
        (Fintype.card {c : Fin K → Fin (m + 1) // ∑ k : Fin K, w k * (c k : ℕ) = m} : ℚ)
  | 0, w, _, m => by
    rw [Fintype.prod_empty, PowerSeries.coeff_one]; split_ifs with hm
    · subst hm; have : Unique {c : Fin 0 → Fin 1 // ∑ k : Fin 0, w k * (c k : ℕ) = 0} :=
        ⟨⟨fun x ↦ Fin.elim0 x, by simp⟩, fun _ ↦ Subtype.ext (funext fun x ↦ Fin.elim0 x)⟩; simp
    · rw [@Fintype.card_eq_zero _ _ ⟨fun c ↦ hm (by simpa using c.2.symm)⟩, Nat.cast_zero]
  | K + 1, w, hw, m => by
    rw [Fin.prod_univ_castSucc, PowerSeries.coeff_mul]
    simp_rw [coeff_prod_geomPowSeries K (fun k ↦ w k.castSucc) (fun k ↦ hw k.castSucc)]
    let S a b := {c : Fin (K + 1) → Fin (m + 1) // (∑ k : Fin K,
      w k.castSucc * (c k.castSucc : ℕ) = a) ∧ w (Fin.last K) * (c (Fin.last K) : ℕ) = b}
    have hterm (p : ℕ × ℕ) (hp : p ∈ Finset.HasAntidiagonal.antidiagonal m) :
        (Fintype.card {c : Fin K → Fin (p.1 + 1) // ∑ k, w k.castSucc * (c k : ℕ) = p.1} : ℚ) *
          PowerSeries.coeff p.2 (geomPowSeries (w (Fin.last K))) =
          (Fintype.card (S p.1 p.2) : ℚ) := by
      rw [geomPowSeries_def, PowerSeries.coeff_mk]
      have hp_sum : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases hdvd : w (Fin.last K) ∣ p.2
      · obtain ⟨q, hq⟩ := hdvd; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨q, hq⟩ h, mul_one]
        exact congrArg Nat.cast <| Fintype.card_congr
          ⟨fun c ↦ ⟨Fin.snoc (fun k ↦ ⟨(c.1 k : ℕ), by have := (c.1 k).isLt; omega⟩)
              ⟨q, by have := hw (Fin.last K); nlinarith⟩,
            (Finset.sum_congr rfl fun _ _ ↦ by simp).trans c.2, by simp [hq]⟩,
           fun c ↦ ⟨fun k ↦ ⟨(c.1 k.castSucc : ℕ), by
              have := Finset.single_le_sum (f := fun j : Fin K ↦ w j.castSucc *
                (c.1 j.castSucc : ℕ)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
              have := hw k.castSucc; nlinarith [c.2.1]⟩, c.2.1⟩,
           fun _ ↦ Subtype.ext (funext fun _ ↦ Fin.ext (by simp)),
           fun c ↦ Subtype.ext (funext <| Fin.lastCases (Fin.ext <| by simpa using
              (Nat.eq_of_mul_eq_mul_left (hw (Fin.last K)) (c.2.2.trans hq)).symm)
            fun _ ↦ Fin.ext (by simp))⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdvd, mul_zero, @Fintype.card_eq_zero _ _
          ⟨fun c ↦ hdvd ⟨(c.1 (Fin.last K) : ℕ), c.2.2.symm⟩⟩, Nat.cast_zero]
    rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum, ← Finset.sum_coe_sort
      (Finset.HasAntidiagonal.antidiagonal m) (fun p ↦ Fintype.card (S p.1 p.2)),
      ← Fintype.card_sigma]
    refine (congrArg Nat.cast (Fintype.card_congr (α := {c : Fin (K + 1) → Fin (m + 1) //
        ∑ k : Fin (K + 1), w k * (c k : ℕ) = m})
      ⟨fun c ↦ ⟨⟨(_, _), Finset.HasAntidiagonal.mem_antidiagonal.mpr
          ((Fin.sum_univ_castSucc _).symm.trans c.2)⟩, ⟨c.1, rfl, rfl⟩⟩,
       fun ⟨p, c⟩ ↦ ⟨c.1, (Fin.sum_univ_castSucc _).trans
          (by rw [c.2.1, c.2.2]; exact Finset.HasAntidiagonal.mem_antidiagonal.mp p.2)⟩,
       fun _ ↦ rfl, fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, h1, h2⟩⟩ ↦ by dsimp at h1 h2; subst h1 h2; rfl⟩)).symm

private lemma sum_weighted_diffs_succ :
    ∀ {n : ℕ} (s : Fin (n + 1) → ℕ), Monotone s → ∑ k : Fin (n + 1), s k =
      (n + 1) * s 0 + ∑ j : Fin n, (n - (j : ℕ)) * (s j.succ - s j.castSucc)
  | 0, _, _ => by simp
  | n + 1, s, hs => by
    rw [Fin.sum_univ_succ, sum_weighted_diffs_succ _ fun _ _ h ↦ hs (Fin.succ_le_succ_iff.mpr h),
      Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Fin.succ_zero_eq_one, Fin.castSucc_zero]
    simp_rw [show ∀ j : Fin n, j.castSucc.succ = j.succ.castSucc from fun _ ↦ rfl,
      show ∀ j : Fin n, n + 1 - ((j : ℕ) + 1) = n - (j : ℕ) from fun _ ↦ by omega]
    have h1 : (n + 1) * s 1 = (n + 1) * s 0 + (n + 1) * (s 1 - s 0) := by
      rw [← mul_add, Nat.add_sub_of_le (hs (Fin.le_def.mpr (Nat.zero_le 1)))]
    have h2 : (n + 1 + 1) * s 0 = (n + 1) * s 0 + s 0 := by ring
    omega

private def strictBuildS {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (c : Fin (n + 1) → ℕ)
    (k : Fin (n + 1)) : ℕ := 1 + c 0 + ∑ j : Fin n, if (j : ℕ) < (k : ℕ) then
  c j.succ + (if j.castSucc ∈ σ.ascentSet then 1 else 0) else 0

private theorem strictBuildS_def {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (c : Fin (n + 1) → ℕ)
    (k : Fin (n + 1)) : strictBuildS σ c k = 1 + c 0 + ∑ j : Fin n, if (j : ℕ) < (k : ℕ) then
      c j.succ + (if j.castSucc ∈ σ.ascentSet then 1 else 0) else 0 := by unfold strictBuildS; rfl

private lemma strictBuildS_zero {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (c : Fin (n + 1) → ℕ) :
    strictBuildS σ c 0 = 1 + c 0 := by simp [strictBuildS_def]

private lemma strictBuildS_succ {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (c : Fin (n + 1) → ℕ)
    (j : Fin n) : strictBuildS σ c j.succ = strictBuildS σ c j.castSucc +
      (c j.succ + if j.castSucc ∈ σ.ascentSet then 1 else 0) := by
  let f (i : Fin n) := c i.succ + if i.castSucc ∈ σ.ascentSet then 1 else 0
  have hs : (∑ i : Fin n, if (i : ℕ) < (j : ℕ) + 1 then f i else 0) =
      (∑ i : Fin n, if (i : ℕ) < (j : ℕ) then f i else 0) + f j := by
    rw [show f j = ∑ i : Fin n, if i = j then f i else 0 by simp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      by_cases h : i = j; · subst h; simp
      · have := Fin.val_ne_of_ne h; simp [h]; split_ifs <;> omega
  dsimp only [f] at hs; simp only [strictBuildS_def, Fin.val_succ, Fin.val_castSucc]; omega

private lemma strictBuildS_mono {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (c : Fin (n + 1) → ℕ) :
    Monotone (strictBuildS σ c) :=
  Fin.monotone_iff_le_succ.mpr fun j ↦ by rw [strictBuildS_succ]; omega

private lemma strictBuildS_sum {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (c : Fin (n + 1) → ℕ) :
    ∑ k : Fin (n + 1), strictBuildS σ c k = (n + 1) + (σ * Fin.revPerm).majorIndex +
      ∑ k : Fin (n + 1), (n + 1 - (k : ℕ)) * c k := by
  have hasc : (σ * Fin.revPerm).majorIndex =
      ∑ j : Fin n, (n - (j : ℕ)) * if j.castSucc ∈ σ.ascentSet then 1 else 0 := by
    rw [majorIndex_mul_revPerm, Equiv.Perm.ascentSet_succ_eq_map, Finset.sum_map, eq_comm,
      Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ ↦ by simp [Fin.castSuccEmb_apply]
  rw [sum_weighted_diffs_succ _ (strictBuildS_mono σ c), strictBuildS_zero]
  simp_rw [show ∀ j : Fin n, strictBuildS σ c j.succ - strictBuildS σ c j.castSucc =
    c j.succ + if j.castSucc ∈ σ.ascentSet then 1 else 0 from
      fun j ↦ by rw [strictBuildS_succ]; omega, mul_add, Finset.sum_add_distrib, ← hasc,
    Fin.sum_univ_succ, Fin.val_zero, Nat.sub_zero, Fin.val_succ,
    show ∀ j : Fin n, n + 1 - ((j : ℕ) + 1) = n - (j : ℕ) from fun _ ↦ by omega]; ring

private lemma strictBuildS_eq_imp_perm_lt {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (c : Fin (n + 1) → ℕ) {a b : Fin (n + 1)} (hab : a < b)
    (heq : strictBuildS σ c a = strictBuildS σ c b) : σ b < σ a := by
  have hstep : ∀ k (_ : (a : ℕ) + k ≤ (b : ℕ)), 0 < k → σ ⟨(a : ℕ) + k, by omega⟩ < σ a := by
    intro k; induction k with
    | zero => intro _ h0; omega
    | succ k ih =>
      intro hk _; let j : Fin n := ⟨(a : ℕ) + k, by omega⟩
      have hseq : strictBuildS σ c j.succ = strictBuildS σ c j.castSucc := le_antisymm
        (by have := strictBuildS_mono σ c (Fin.le_def.mpr (by simp [j]) : a ≤ j.castSucc)
            have := strictBuildS_mono σ c (Fin.le_def.mpr (by simp [j]; omega) : j.succ ≤ b)
            omega) (strictBuildS_mono σ c (Fin.le_def.mpr (Nat.le_succ _)))
      rw [strictBuildS_succ] at hseq
      have hltj := ((Equiv.Perm.isDescentAt_iff σ j.castSucc).mp ((Equiv.Perm.mem_descentSet_iff σ
        j.castSucc).mp (((Equiv.Perm.mem_descentSet_or_ascentSet_iff σ j.castSucc).mpr
          (Nat.succ_lt_succ j.isLt)).resolve_right fun h ↦ by simp [h] at hseq))).2
      rcases Nat.eq_zero_or_pos k with rfl | hkpos; · simpa [j] using hltj
      · exact lt_trans hltj (ih (by omega) hkpos)
  exact (Fin.ext (by dsimp; omega) : (⟨(a : ℕ) + ((b : ℕ) - (a : ℕ)), by omega⟩ :
    Fin (n + 1)) = b) ▸ hstep ((b : ℕ) - (a : ℕ)) (by omega) (Nat.sub_pos_of_lt hab)

private lemma exists_strictPPartitionEquivSucc {P : Type*} [PartialOrder P] [Fintype P]
    {n : ℕ} (ω : P ≃ Fin (n + 1)) (hω : IsNaturalLabeling ω) (m : ℕ) :
    Nonempty (strictPPartitionSet P m ≃ Σ σ : jordanHolderSet P ω,
      {c : Fin (n + 1) → Fin (m + 1) // (n + 1) + (σ.1 * Fin.revPerm).majorIndex +
        ∑ k : Fin (n + 1), (n + 1 - (k : ℕ)) * (c k : ℕ) = m}) := by
  classical
  let fwdG (f : P → ℕ) (a : Fin (n + 1)) : Lex (ℕ × (Fin (n + 1))ᵒᵈ) :=
    toLex (f (ω.symm a), OrderDual.toDual a)
  let fwdσ (f : P → ℕ) := Tuple.sort (fwdG f)
  let fwdS (f : P → ℕ) (k : Fin (n + 1)) := f (ω.symm (fwdσ f k))
  let fwdC (f : P → ℕ) : Fin (n + 1) → ℕ := Fin.cons (fwdS f 0 - 1) fun j : Fin n ↦
    fwdS f j.succ - fwdS f j.castSucc - if j.castSucc ∈ (fwdσ f).ascentSet then 1 else 0
  have hfwd_eq f (hf : f ∈ strictPPartitionSet P m) k :
      strictBuildS (fwdσ f) (fwdC f) k = fwdS f k := by
    induction k using Fin.induction with
    | zero => have := (mem_strictPPartitionSet.mp hf).1 (ω.symm (fwdσ f 0))
              simp only [strictBuildS_zero, fwdC, Fin.cons_zero, fwdS]; omega
    | succ j ih =>
      rw [strictBuildS_succ, ih]; simp only [fwdC, Fin.cons_succ]
      rcases Prod.Lex.le_iff.mp (Tuple.monotone_sort (fwdG f)
        (Fin.le_def.mpr (Nat.le_succ _) : j.castSucc ≤ j.succ)) with hlt | ⟨heq, hd⟩
      · change fwdS f j.castSucc < fwdS f j.succ at hlt; split_ifs <;> omega
      · change fwdS f j.castSucc = fwdS f j.succ at heq
        by_cases hj : j.castSucc ∈ (fwdσ f).ascentSet
        · exact False.elim <| not_lt_of_ge (OrderDual.toDual_le_toDual.mp hd)
            ((Equiv.Perm.isAscentAt_iff _ _).mp ((Equiv.Perm.mem_ascentSet_iff _ _).mp hj)).2
        · simp only [hj, ↓reduceIte]; omega
  have hfwd_sum f (hf : f ∈ strictPPartitionSet P m) : (n + 1) + (fwdσ f * Fin.revPerm).majorIndex
      + ∑ k : Fin (n + 1), (n + 1 - (k : ℕ)) * fwdC f k = m := by
    rw [← strictBuildS_sum, Finset.sum_congr rfl fun k _ ↦ hfwd_eq f hf k,
      ← (mem_strictPPartitionSet.mp hf).2.1]
    exact Fintype.sum_equiv ((fwdσ f).trans ω.symm) _ f fun _ ↦ rfl
  have hfwd_lt f (hf : f ∈ strictPPartitionSet P m) (k : Fin (n + 1)) : fwdC f k < m + 1 := by
    have := Finset.single_le_sum (f := fun i : Fin (n + 1) ↦ (n + 1 - (i : ℕ)) * fwdC f i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k); have := hfwd_sum f hf
    have := Nat.le_mul_of_pos_left (fwdC f k) (Nat.sub_pos_of_lt k.isLt); omega
  exact ⟨⟨fun ⟨f, hf⟩ ↦ ⟨⟨fwdσ f, mem_jordanHolderSet.mpr fun x y hxy ↦ by_contra fun hge ↦
      not_lt_of_ge (by simpa [fwdσ] using Tuple.monotone_sort (fwdG f) (le_of_not_gt hge))
        (by have := (mem_strictPPartitionSet.mp hf).2.2 hxy
            simpa [fwdG] using Prod.Lex.toLex_lt_toLex.mpr (Or.inl this))⟩,
      ⟨fun k ↦ ⟨fwdC f k, hfwd_lt f hf k⟩, hfwd_sum f hf⟩⟩,
    fun ⟨⟨σ, hσ⟩, ⟨c, hc⟩⟩ ↦ let s := strictBuildS σ fun k ↦ (c k : ℕ);
      ⟨fun p ↦ s (σ.symm (ω p)), mem_strictPPartitionSet.mpr ⟨fun p ↦ by
        have := strictBuildS_mono σ (fun k ↦ (c k : ℕ)) (Fin.zero_le (σ.symm (ω p)))
        rw [strictBuildS_zero] at this; dsimp [s]; omega, (Fintype.sum_equiv (ω.trans σ.symm) _ _
          fun _ ↦ rfl).trans ((strictBuildS_sum σ fun k ↦ (c k : ℕ)).trans hc), fun x y hxy ↦ by
        have hidx : σ.symm (ω x) < σ.symm (ω y) := mem_jordanHolderSet.mp hσ hxy
        refine lt_of_le_of_ne (strictBuildS_mono σ _ hidx.le) fun heq ↦ ?_
        have hlt := strictBuildS_eq_imp_perm_lt σ _ hidx heq
        simp only [Equiv.apply_symm_apply] at hlt; exact not_lt_of_ge hlt.le (hω hxy)⟩⟩,
    fun ⟨f, hf⟩ ↦ by ext p; exact (hfwd_eq f hf _).trans (by simp [fwdS]),
    fun ⟨⟨σ, hσ⟩, ⟨c, hc⟩⟩ ↦ by
      dsimp only at hc; let s := strictBuildS σ fun k ↦ (c k : ℕ); let f p := s (σ.symm (ω p))
      have hsort : fwdσ f = σ := (Tuple.eq_sort_iff.mpr ⟨fun a b hab ↦ ?_, fun a b _ heq ↦
          (OrderDual.toDual.injective (congrArg (fun x ↦ (ofLex x).2) heq)).le⟩).symm
      · have hmk {τ} (hτ : τ ∈ jordanHolderSet P ω) {c' : Fin (n + 1) → Fin (m + 1)} {hc'}
            (h1 : τ = σ) (h2 : ∀ k, (c' k : ℕ) = (c k : ℕ)) : (⟨⟨τ, hτ⟩, ⟨c', hc'⟩⟩ :
            Σ s : jordanHolderSet P ω, {c : Fin (n + 1) → Fin (m + 1) // (n + 1) +
              (s.1 * Fin.revPerm).majorIndex + ∑ k : Fin (n + 1), (n + 1 - (k : ℕ)) *
                (c k : ℕ) = m}) = ⟨⟨σ, hσ⟩, ⟨c, hc⟩⟩ := by subst h1; congr 1; ext k; exact h2 k
        have hsk (i : Fin (n + 1)) : fwdS f i = s i := by simp [fwdS, hsort, f]
        refine hmk _ hsort (Fin.cases (by
            change fwdC f 0 = (c 0 : ℕ); simp only [fwdC, Fin.cons_zero]
            rw [hsk 0]; dsimp only [s]; rw [strictBuildS_zero]; omega)
          fun j ↦ by
            change fwdC f j.succ = (c j.succ : ℕ); simp only [fwdC, Fin.cons_succ]
            rw [hsk j.succ, hsk j.castSucc, hsort]; dsimp only [s]; rw [strictBuildS_succ]; omega)
      · rcases eq_or_lt_of_le hab with rfl | hlt; · exact le_rfl
        simp only [Function.comp_apply, fwdG, f, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
        rcases lt_or_eq_of_le (strictBuildS_mono σ (fun k ↦ (c k : ℕ)) hlt.le) with hsl | hsq
        · exact Prod.Lex.toLex_le_toLex.mpr (Or.inl hsl)
        · exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨hsq, (OrderDual.toDual_lt_toDual.mpr
            (strictBuildS_eq_imp_perm_lt σ (fun k ↦ (c k : ℕ)) hlt hsq)).le⟩)⟩⟩

/-- Strict $P$-partition power-series identity with respect to any natural labeling $\omega$. -/
theorem prod_one_sub_X_pow_mul_strictPPartitionSeries_of_isNaturalLabeling
    {P : Type*} [PartialOrder P] [Fintype P] [Nonempty P] {d : ℕ} {ω : P ≃ Fin d}
    (hω : IsNaturalLabeling ω) :
    ((∏ j ∈ Finset.Icc 1 (Fintype.card P), (1 - (PowerSeries.X : PowerSeries ℚ) ^ j)) :
        PowerSeries ℚ) * strictPPartitionSeries P =
      ((Polynomial.X ^ Fintype.card P * ∑ σ ∈ jordanHolderSet P ω,
        Polynomial.X ^ (σ * Fin.revPerm).majorIndex : ℚ[X]) : PowerSeries ℚ) := by
  have hd : Fintype.card P = d := (Fintype.card_congr ω).trans (Fintype.card_fin d)
  cases d with
  | zero => have : 0 < Fintype.card P := Fintype.card_pos; omega
  | succ n =>
    rw [hd]; let G : PowerSeries ℚ := ∏ k : Fin (n + 1), geomPowSeries (n + 1 - (k : ℕ))
    have hprod : (∏ j ∈ Finset.Icc 1 (n + 1),
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ j)) * G = 1 := by
      have hIcc : ∏ j ∈ Finset.Icc 1 (n + 1), (1 - (PowerSeries.X : PowerSeries ℚ) ^ j) =
          ∏ k : Fin (n + 1), (1 - (PowerSeries.X : PowerSeries ℚ) ^ (n + 1 - (k : ℕ))) :=
        (Finset.prod_bij (fun (k : Fin (n + 1)) _ ↦ n + 1 - (k : ℕ))
          (fun k _ ↦ Finset.mem_Icc.mpr (by have := k.isLt; omega))
          (fun k₁ _ k₂ _ h ↦ Fin.ext (by have := k₁.isLt; have := k₂.isLt; omega))
          (fun j hj ↦ ⟨⟨n + 1 - j, by rw [Finset.mem_Icc] at hj; omega⟩, Finset.mem_univ _,
            by rw [Finset.mem_Icc] at hj; dsimp; omega⟩) fun _ _ ↦ rfl).symm
      rw [hIcc, ← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun k _ ↦
        one_sub_X_pow_mul_geomPowSeries (by have := k.isLt; omega)
    have hG_mul : G * ((Polynomial.X ^ (n + 1) * ∑ σ ∈ jordanHolderSet P ω,
        Polynomial.X ^ (σ * Fin.revPerm).majorIndex : ℚ[X]) : PowerSeries ℚ) =
        strictPPartitionSeries P := by
      ext m; rw [coeff_strictPPartitionSeries_of_nonempty, Polynomial.coe_mul, Polynomial.coe_pow,
        Polynomial.coe_X, ← Polynomial.coeToPowerSeries.ringHom_apply,
        map_sum Polynomial.coeToPowerSeries.ringHom]
      simp_rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_pow, Polynomial.coe_X,
        Finset.mul_sum, map_sum (PowerSeries.coeff m)]
      have hterm (σ : Equiv.Perm (Fin (n + 1))) : PowerSeries.coeff m (G * ((PowerSeries.X :
          PowerSeries ℚ) ^ (n + 1) * PowerSeries.X ^ (σ * Fin.revPerm).majorIndex)) =
          (Fintype.card {c : Fin (n + 1) → Fin (m + 1) // (n + 1) +
            (σ * Fin.revPerm).majorIndex + ∑ k : Fin (n + 1),
            (n + 1 - (k : ℕ)) * (c k : ℕ) = m} : ℚ) := by
        rw [← pow_add, mul_comm G _, PowerSeries.coeff_X_pow_mul']; split_ifs with hm
        · rw [coeff_prod_geomPowSeries (n + 1) _ (fun k ↦ by have := k.isLt; omega)]
          exact congrArg Nat.cast <| Fintype.card_congr
            ⟨fun c ↦ ⟨fun k ↦ ⟨(c.1 k : ℕ), by have := (c.1 k).isLt; omega⟩,
                by have := c.2; dsimp; omega⟩,
             fun c ↦ ⟨fun k ↦ ⟨(c.1 k : ℕ), Nat.lt_succ_of_le <| ((Nat.le_mul_of_pos_left _
                (by have := k.isLt; omega)).trans (Finset.single_le_sum (f := fun i :
                  Fin (n + 1) ↦ (n + 1 - (i : ℕ)) * (c.1 i : ℕ)) (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_univ k))).trans_eq (Nat.eq_sub_of_add_eq' c.2)⟩,
                by dsimp; exact Nat.eq_sub_of_add_eq' c.2⟩,
             fun _ ↦ Subtype.ext (funext fun _ ↦ Fin.ext rfl),
             fun _ ↦ Subtype.ext (funext fun _ ↦ Fin.ext rfl)⟩
        · rw [@Fintype.card_eq_zero _ _ ⟨fun c ↦ hm (by have := c.2; omega)⟩, Nat.cast_zero]
      rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, ← Nat.cast_sum]; congr 1
      obtain ⟨e⟩ := exists_strictPPartitionEquivSucc ω hω m
      rw [strictPPartitionCount_def, Nat.card_congr e, Nat.card_eq_fintype_card,
        Fintype.card_sigma]; exact (Finset.sum_coe_sort (jordanHolderSet P ω) _).symm
    rw [← hG_mul, ← mul_assoc, hprod, one_mul]

/-- Exact strict $P$-partition generating function for `Order.naturalLabeling P`. -/
theorem prod_one_sub_X_pow_mul_strictPPartitionSeries
    (P : Type*) [PartialOrder P] [Fintype P] [Nonempty P] :
    ((∏ j ∈ Finset.Icc 1 (Fintype.card P), (1 - (PowerSeries.X : PowerSeries ℚ) ^ j)) :
        PowerSeries ℚ) * strictPPartitionSeries P =
      ((Polynomial.X ^ Fintype.card P * ∑ σ ∈ jordanHolderSet P (naturalLabeling P),
        Polynomial.X ^ (σ * Fin.revPerm).majorIndex : ℚ[X]) : PowerSeries ℚ) :=
  prod_one_sub_X_pow_mul_strictPPartitionSeries_of_isNaturalLabeling
    (isNaturalLabeling_naturalLabeling P)

/-- Ascent-set form of the strict $P$-partition generating function in `PowerSeries ℚ`. -/
theorem prod_one_sub_X_pow_mul_strictPPartitionSeries_ascentSet
    (P : Type*) [PartialOrder P] [Fintype P] [Nonempty P] :
    ((∏ j ∈ Finset.Icc 1 (Fintype.card P), (1 - (PowerSeries.X : PowerSeries ℚ) ^ j)) :
        PowerSeries ℚ) * strictPPartitionSeries P =
      ((Polynomial.X ^ Fintype.card P * ∑ σ ∈ jordanHolderSet P (naturalLabeling P),
        Polynomial.X ^ (∑ j ∈ σ.ascentSet, (Fintype.card P - ((j : ℕ) + 1))) : ℚ[X]) :
          PowerSeries ℚ) := by
  rw [prod_one_sub_X_pow_mul_strictPPartitionSeries]; simp_rw [majorIndex_mul_revPerm]

private noncomputable def ratFuncToLaurentSeriesHom : RatFunc ℚ →+* ℚ⸨X⸩ :=
  @algebraMap (RatFunc ℚ) ℚ⸨X⸩ _ _ (RatFunc.liftAlgebra ℚ ℚ⸨X⸩)

private theorem ratFuncToLaurentSeriesHom_def : ratFuncToLaurentSeriesHom =
    @algebraMap (RatFunc ℚ) ℚ⸨X⸩ _ _ (RatFunc.liftAlgebra ℚ ℚ⸨X⸩) := by
  unfold ratFuncToLaurentSeriesHom; rfl

private lemma ratFuncToLaurentSeries_injective : Function.Injective
    (fun R : RatFunc ℚ ↦ (R : ℚ⸨X⸩)) := RingHom.injective ratFuncToLaurentSeriesHom

/-- Identification of `strictPPartitionRatFunc P` with `strictPPartitionSeries P` in `ℚ⸨X⸩`. -/
theorem strictPPartitionRatFunc_eq_laurentSeries
    (P : Type*) [PartialOrder P] [Fintype P] [Nonempty P] :
    (strictPPartitionRatFunc P : LaurentSeries ℚ) =
      (strictPPartitionSeries P : LaurentSeries ℚ) := by
  let D : ℚ[X] := ∏ j ∈ Finset.Icc 1 (Fintype.card P), (1 - Polynomial.X ^ j)
  let N : ℚ[X] := Polynomial.X ^ Fintype.card P *
    ∑ σ ∈ jordanHolderSet P (naturalLabeling P), Polynomial.X ^ (σ * Fin.revPerm).majorIndex
  have hD : algebraMap ℚ[X] (RatFunc ℚ) D = ∏ j ∈ Finset.Icc 1 (Fintype.card P),
      (1 - ratFuncQ ^ j) := by simp only [D, map_prod, map_sub, map_one, map_pow, ratFuncQ_def]
  have hN : algebraMap ℚ[X] (RatFunc ℚ) N = ratFuncQ ^ Fintype.card P * ∑ σ ∈ jordanHolderSet P
      (naturalLabeling P), ratFuncQ ^ (σ * Fin.revPerm).majorIndex := by
    simp only [N, map_mul, map_pow, map_sum, ratFuncQ_def]
  have hD_ne : algebraMap ℚ[X] (RatFunc ℚ) D ≠ 0 := hD ▸ Finset.prod_ne_zero_iff.mpr
    fun _ hj ↦ one_sub_ratFuncQ_pow_ne_zero (Finset.mem_Icc.mp hj).1
  have hls : ((D : ℚ⟦X⟧) : ℚ⸨X⸩) * (strictPPartitionSeries P : ℚ⸨X⸩) = ((N : ℚ⟦X⟧) : ℚ⸨X⸩) := by
    simpa only [PowerSeries.coe_mul] using congrArg (HahnSeries.ofPowerSeries ℤ ℚ)
      (show ((D : ℚ⟦X⟧) : PowerSeries ℚ) * strictPPartitionSeries P = (N : PowerSeries ℚ) from by
        rw [← Polynomial.coeToPowerSeries.ringHom_apply,
          map_prod Polynomial.coeToPowerSeries.ringHom]
        simpa only [D, N, map_sub, map_one, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
          Polynomial.coe_X] using prod_one_sub_X_pow_mul_strictPPartitionSeries P)
  have hcoe (Q : ℚ[X]) : ((Q : ℚ⟦X⟧) : ℚ⸨X⸩) = ratFuncToLaurentSeriesHom (algebraMap _ _ Q) :=
    by simpa [ratFuncToLaurentSeriesHom, RatFunc.coePolynomial] using RatFunc.coe_coe Q
  rw [hcoe D, hcoe N] at hls; change ratFuncToLaurentSeriesHom (strictPPartitionRatFunc P) = _
  rw [strictPPartitionRatFunc_def, ← hD, ← hN, map_div₀]
  exact ((eq_div_iff ((map_ne_zero ratFuncToLaurentSeriesHom).mpr hD_ne)).mpr
    (by simpa only [mul_comm] using hls)).symm

private lemma revPerm_conj_mul_revPerm {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    Fin.revPerm * (Fin.revPerm * σ * Fin.revPerm) * Fin.revPerm = σ := by
  ext i; simp [Equiv.Perm.mul_apply]

private lemma revPerm_conj_symm_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    (Fin.revPerm * σ * Fin.revPerm).symm i = Fin.revPerm (σ.symm (Fin.revPerm i)) := by
  rw [← Equiv.Perm.inv_def, mul_inv_rev, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  simp only [Equiv.Perm.inv_def, Fin.revPerm_symm]

private lemma majorIndex_revPerm_conj_mul_revPerm {d : ℕ} (τ : Equiv.Perm (Fin d)) :
    ((Fin.revPerm * τ * Fin.revPerm) * Fin.revPerm).majorIndex = d.choose 2 - τ.majorIndex := by
  rw [show (Fin.revPerm * τ * Fin.revPerm) * Fin.revPerm = Fin.revPerm * τ from
      by ext i; simp [Equiv.Perm.mul_apply],
    Equiv.Perm.majorIndex_def, Equiv.Perm.descentSet_revPerm_mul, ← Equiv.Perm.ascentIndexSum_def]
  have := Equiv.Perm.majorIndex_add_ascentIndexSum τ; omega

private lemma sum_jordanHolderSet_revPerm_conj {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    {d : ℕ} (e : Q ≃o Pᵒᵈ) (ω : P ≃ Fin d) {α : Type*} [AddCommMonoid α]
    (f : Equiv.Perm (Fin d) → α) : ∑ σ ∈ jordanHolderSet P ω, f σ = ∑ τ ∈ jordanHolderSet Q
      (((e.toEquiv.trans OrderDual.ofDual).trans ω).trans Fin.revPerm),
      f (Fin.revPerm * τ * Fin.revPerm) := by
  let ω' : Q ≃ Fin d := ((e.toEquiv.trans OrderDual.ofDual).trans ω).trans Fin.revPerm
  refine Finset.sum_bij (fun σ _ ↦ Fin.revPerm * σ * Fin.revPerm) ?_
    (fun _ _ _ _ h ↦ mul_left_cancel (mul_right_cancel h)) ?_
    fun σ _ ↦ by rw [revPerm_conj_mul_revPerm]
  · intro σ hσ; rw [mem_jordanHolderSet] at hσ ⊢; intro x y hxy
    have hs (z : Q) : (Fin.revPerm * σ * Fin.revPerm).symm (ω' z) = Fin.revPerm (σ.symm
        (ω (OrderDual.ofDual (e z)))) := by rw [revPerm_conj_symm_apply]; simp [ω']
    rw [hs, hs]; exact Fin.rev_lt_rev.mpr (hσ (OrderDual.toDual_lt_toDual.mp (e.strictMono hxy)))
  · intro τ hτ; refine ⟨Fin.revPerm * τ * Fin.revPerm, ?_, revPerm_conj_mul_revPerm τ⟩
    rw [mem_jordanHolderSet] at hτ ⊢; intro x y hxy
    have hs (z : P) : τ.symm (ω' (e.symm (OrderDual.toDual z))) =
        Fin.revPerm ((Fin.revPerm * τ * Fin.revPerm).symm (ω z)) := by
      rw [revPerm_conj_symm_apply]; simp [ω']
    have hlt := hτ (e.symm.strictMono (OrderDual.toDual_lt_toDual.mpr hxy))
    rw [hs, hs] at hlt; exact Fin.rev_lt_rev.mp hlt

private lemma sum_jordanHolderSet_X_pow_majorIndex_mul_revPerm_eq_any
    (P : Type*) [PartialOrder P] {d₁ d₂ : ℕ} {ω₁ : P ≃ Fin d₁} {ω₂ : P ≃ Fin d₂}
    (hω₁ : IsNaturalLabeling ω₁) (hω₂ : IsNaturalLabeling ω₂) :
    ∑ σ ∈ jordanHolderSet P ω₁, (Polynomial.X : ℚ[X]) ^ (σ * Fin.revPerm).majorIndex =
      ∑ σ ∈ jordanHolderSet P ω₂, (Polynomial.X : ℚ[X]) ^ (σ * Fin.revPerm).majorIndex := by
  let _ : Fintype P := Fintype.ofEquiv (Fin d₁) ω₁.symm; by_cases hP : Nonempty P
  · exact mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) (Polynomial.coe_injective ℚ
      ((prod_one_sub_X_pow_mul_strictPPartitionSeries_of_isNaturalLabeling hω₁).symm.trans
        (prod_one_sub_X_pow_mul_strictPPartitionSeries_of_isNaturalLabeling hω₂)))
  · have : IsEmpty P := not_nonempty_iff.mp hP
    have h0 {d} (ω : P ≃ Fin d) : d = 0 := by
      rw [← Fintype.card_fin d, ← Fintype.card_congr ω, Fintype.card_eq_zero]
    obtain rfl := h0 ω₁; obtain rfl := h0 ω₂
    have hJ {ω' : P ≃ Fin 0} (h : IsNaturalLabeling ω') : jordanHolderSet P ω' = {1} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨one_mem_jordanHolderSet_of_isNaturalLabeling h, fun σ _ ↦ Subsingleton.elim σ 1⟩
    simp [hJ hω₁, hJ hω₂, Equiv.Perm.majorIndex_zero]

/-- Natural-labeling independence of $\sum_\sigma q^{\mathrm{maj}(\sigma^{\mathrm{op}})}$. -/
theorem sum_jordanHolderSet_X_pow_majorIndex_mul_revPerm_eq_of_isNaturalLabeling
    (P : Type*) [PartialOrder P] [Fintype P]
    {ω : P ≃ Fin (Fintype.card P)} (hω : IsNaturalLabeling ω) :
    ∑ σ ∈ jordanHolderSet P ω, (Polynomial.X : ℚ[X]) ^ (σ * Fin.revPerm).majorIndex =
      ∑ σ ∈ jordanHolderSet P (naturalLabeling P), Polynomial.X ^ (σ * Fin.revPerm).majorIndex :=
  sum_jordanHolderSet_X_pow_majorIndex_mul_revPerm_eq_any P hω
    (isNaturalLabeling_naturalLabeling P)

private lemma sum_jordanHolderSet_X_pow_choose_sub_majorIndex_eq {P : Type*} [PartialOrder P]
    {d₁ d₂ : ℕ} {ω₁ : P ≃ Fin d₁} {ω₂ : P ≃ Fin d₂}
    (hω₁ : IsNaturalLabeling ω₁) (hω₂ : IsNaturalLabeling ω₂) :
    ∑ σ ∈ jordanHolderSet P ω₁, (Polynomial.X : ℚ[X]) ^ (d₁.choose 2 - σ.majorIndex) =
      ∑ σ ∈ jordanHolderSet P ω₂, (Polynomial.X : ℚ[X]) ^ (d₂.choose 2 - σ.majorIndex) := by
  have hdual (d : ℕ) (ω : P ≃ Fin d) :
      ∑ σ ∈ jordanHolderSet P ω, (Polynomial.X : ℚ[X]) ^ (d.choose 2 - σ.majorIndex) =
        ∑ τ ∈ jordanHolderSet Pᵒᵈ ((OrderDual.ofDual.trans ω).trans Fin.revPerm),
          (Polynomial.X : ℚ[X]) ^ (τ * Fin.revPerm).majorIndex :=
    (sum_jordanHolderSet_revPerm_conj (OrderIso.refl Pᵒᵈ) ω _).trans (Finset.sum_congr rfl
      fun τ _ ↦ by rw [← majorIndex_revPerm_conj_mul_revPerm (Fin.revPerm * τ * Fin.revPerm),
        revPerm_conj_mul_revPerm])
  rw [hdual d₁ ω₁, hdual d₂ ω₂]; exact sum_jordanHolderSet_X_pow_majorIndex_mul_revPerm_eq_any Pᵒᵈ
    (fun _ _ h ↦ Fin.rev_lt_rev.mpr (hω₁ (OrderDual.ofDual_lt_ofDual.mpr h)))
    (fun _ _ h ↦ Fin.rev_lt_rev.mpr (hω₂ (OrderDual.ofDual_lt_ofDual.mpr h)))

/-- Independence of $\sum_\sigma q^{\mathrm{maj}(\sigma)}$ from natural labeling $\omega$. -/
theorem sum_jordanHolderSet_X_pow_majorIndex_eq_any
    (P : Type*) [PartialOrder P] {d₁ d₂ : ℕ} {ω₁ : P ≃ Fin d₁} {ω₂ : P ≃ Fin d₂}
    (hω₁ : IsNaturalLabeling ω₁) (hω₂ : IsNaturalLabeling ω₂) :
    ∑ σ ∈ jordanHolderSet P ω₁, (Polynomial.X : ℚ[X]) ^ σ.majorIndex =
      ∑ σ ∈ jordanHolderSet P ω₂, (Polynomial.X : ℚ[X]) ^ σ.majorIndex := by
  let _ : Fintype P := Fintype.ofEquiv (Fin d₁) ω₁.symm; have hd : d₁ = d₂ := by
    rw [← Fintype.card_fin d₁, ← Fintype.card_congr ω₁, Fintype.card_congr ω₂, Fintype.card_fin]
  subst hd
  have hinv := congrArg (fun p ↦ ratFuncQ ^ d₁.choose 2 * invQ (algebraMap ℚ[X] (RatFunc ℚ) p))
    (sum_jordanHolderSet_X_pow_choose_sub_majorIndex_eq hω₁ hω₂)
  have hmap (ω : P ≃ Fin d₁) : ratFuncQ ^ d₁.choose 2 * invQ (algebraMap ℚ[X] (RatFunc ℚ)
      (∑ σ ∈ jordanHolderSet P ω, (Polynomial.X : ℚ[X]) ^ (d₁.choose 2 - σ.majorIndex))) =
      ∑ σ ∈ jordanHolderSet P ω, ratFuncQ ^ σ.majorIndex := by
    simp only [map_sum, map_pow, ← ratFuncQ_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_; have := Equiv.Perm.majorIndex_le_choose_two σ
    rw [invQ_ratFuncQ, ← zpow_natCast ratFuncQ (d₁.choose 2), ← zpow_natCast ratFuncQ⁻¹,
      inv_zpow, ← zpow_neg, ← zpow_add₀ ratFuncQ_ne_zero, ← zpow_natCast ratFuncQ σ.majorIndex]
    congr 1; omega
  rw [hmap ω₁, hmap ω₂] at hinv; exact RatFunc.algebraMap_injective ℚ
    (by simpa only [map_sum, map_pow, ← ratFuncQ_def] using hinv)

/-- Natural-labeling independence of $\sum_\sigma q^{\mathrm{maj}(\sigma)}$. -/
theorem sum_jordanHolderSet_X_pow_majorIndex_eq_of_isNaturalLabeling
    (P : Type*) [PartialOrder P] [Fintype P]
    {ω : P ≃ Fin (Fintype.card P)} (hω : IsNaturalLabeling ω) :
    ∑ σ ∈ jordanHolderSet P ω, (Polynomial.X : ℚ[X]) ^ σ.majorIndex =
      ∑ σ ∈ jordanHolderSet P (naturalLabeling P), Polynomial.X ^ σ.majorIndex :=
  sum_jordanHolderSet_X_pow_majorIndex_eq_any P hω (isNaturalLabeling_naturalLabeling P)

end StrictPPartitions

section GPartitions

/-- The set of $G$-partitions of $n \in \mathbb{N}$. -/
def gPartitionSet {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ) : Set (V → ℕ) :=
  {m | (∀ v : V, 0 < m v) ∧ (∑ v : V, m v = n) ∧ ∀ ⦃u v : V⦄, G.Adj u v → m u ≠ m v}

/-- Definitional unfolding of `gPartitionSet`. -/
theorem gPartitionSet_def {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ) :
    gPartitionSet G n = {m | (∀ v : V, 0 < m v) ∧ (∑ v : V, m v = n) ∧
      ∀ ⦃u v : V⦄, G.Adj u v → m u ≠ m v} := by unfold gPartitionSet; rfl

/-- Membership characterization for `gPartitionSet`. -/
@[simp, grind =] theorem mem_gPartitionSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} {m : V → ℕ} : m ∈ gPartitionSet G n ↔
      (∀ v : V, 0 < m v) ∧ (∑ v : V, m v = n) ∧ ∀ ⦃u v : V⦄, G.Adj u v → m u ≠ m v := Iff.rfl

/-- For any finite simple graph $G$ and $n \in \mathbb{N}$, `gPartitionSet G n` is finite. -/
theorem finite_gPartitionSet {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ) :
    (gPartitionSet G n).Finite :=
  (Set.Finite.pi fun _ : V ↦ Set.finite_Iic n).subset fun _ hm v _ ↦
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)).trans_eq
      (mem_gPartitionSet.mp hm).2.1

/-- The number $p_G(n)$ of $G$-partitions of $n$. -/
noncomputable def gPartitionCount {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ) : ℕ :=
  Nat.card (gPartitionSet G n)

/-- Definitional unfolding of `gPartitionCount`. -/
theorem gPartitionCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ) :
    gPartitionCount G n = Nat.card (gPartitionSet G n) := by unfold gPartitionCount; rfl

/-- For a nonempty graph $G$, there are no $G$-partitions of $0$. -/
@[simp, grind =] theorem gPartitionCount_zero_of_nonempty {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : gPartitionCount G 0 = 0 := by
  rw [gPartitionCount_def]; refine @Nat.card_of_isEmpty _ ⟨fun m ↦ ?_⟩
  obtain ⟨hpos, _, _⟩ := mem_gPartitionSet.mp m.2; obtain ⟨v₀⟩ := ‹Nonempty V›
  have := Finset.single_le_sum (f := m.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v₀)
  have := hpos v₀; omega

/-- The formal power series $P_G(q) = \sum_{n > 0} p_G(n) q^n \in \mathbb{Q}[[q]]$. -/
noncomputable def gPartitionSeries {V : Type*} [Fintype V] (G : SimpleGraph V) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (gPartitionCount G n : ℚ)

/-- Definitional unfolding of `gPartitionSeries`. -/
theorem gPartitionSeries_def {V : Type*} [Fintype V] (G : SimpleGraph V) : gPartitionSeries G =
    PowerSeries.mk fun n ↦ if n = 0 then 0 else (gPartitionCount G n : ℚ) := by
  unfold gPartitionSeries; rfl

/-- Coefficient formula for `gPartitionSeries G`. -/
@[simp, grind =] theorem coeff_gPartitionSeries {V : Type*} [Fintype V] (G : SimpleGraph V)
    (n : ℕ) : PowerSeries.coeff n (gPartitionSeries G) =
      if n = 0 then 0 else (gPartitionCount G n : ℚ) := by
  rw [gPartitionSeries_def, PowerSeries.coeff_mk]

/-- For a nonempty graph $G$, `coeff n (gPartitionSeries G) = gPartitionCount G n`. -/
theorem coeff_gPartitionSeries_of_nonempty {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (n : ℕ) :
    PowerSeries.coeff n (gPartitionSeries G) = (gPartitionCount G n : ℚ) := by
  rw [coeff_gPartitionSeries]; split_ifs with hn <;> [subst hn; rfl]; simp

/-- Acyclic-orientation decomposition of $p_G(n)$. -/
theorem gPartitionCount_eq_sum_acyclicOrientation {V : Type*} [Fintype V] (G : SimpleGraph V)
    (n : ℕ) :
    gPartitionCount G n = ∑ ρ : G.AcyclicOrientation, strictPPartitionCount ρ.InducedPoset n := by
  classical
  let _ := (finite_gPartitionSet G n).fintype
  let _ (ρ : G.AcyclicOrientation) := (finite_strictPPartitionSet ρ.InducedPoset n).fintype
  have hmk {ρ₁ ρ₂ : G.AcyclicOrientation} {m₁ : strictPPartitionSet ρ₁.InducedPoset n}
      {m₂ : strictPPartitionSet ρ₂.InducedPoset n} (hρ : ρ₁ = ρ₂)
      (hm : ∀ v, m₁.1 ⟨v⟩ = m₂.1 ⟨v⟩) : (⟨ρ₁, m₁⟩ : Σ ρ : G.AcyclicOrientation,
        strictPPartitionSet ρ.InducedPoset n) = ⟨ρ₂, m₂⟩ := by
    subst hρ; exact congrArg (Sigma.mk _) (Subtype.ext (funext fun x ↦ hm x.toVertex))
  rw [gPartitionCount_def, Nat.card_congr (α := gPartitionSet G n)
    (β := Σ ρ : G.AcyclicOrientation, strictPPartitionSet ρ.InducedPoset n)
    ⟨fun ⟨m, hm⟩ ↦ have hm' := mem_gPartitionSet.mp hm
        let ρ := SimpleGraph.AcyclicOrientation.ofHeight G m fun _ _ huv ↦
          lt_or_gt_of_ne (hm'.2.2 huv)
        ⟨ρ, ⟨fun x ↦ m x.toVertex, mem_strictPPartitionSet.mpr ⟨fun x ↦ hm'.1 x.toVertex,
          (Fintype.sum_equiv (InducedPoset.equivVertex ρ) _ m fun _ ↦ rfl).symm ▸ hm'.2.1,
          InducedPoset.strictMono_of_adj_lt fun _ _ huv ↦
            ((SimpleGraph.AcyclicOrientation.ofHeight_adj_iff G m _ _ _).mp huv).2⟩⟩⟩,
     fun ⟨ρ, ⟨m', hm'⟩⟩ ↦ have hm'' := mem_strictPPartitionSet.mp hm'; ⟨fun v ↦ m' ⟨v⟩,
        mem_gPartitionSet.mpr ⟨fun v ↦ hm''.1 ⟨v⟩, (Fintype.sum_equiv (InducedPoset.equivVertex ρ)
          _ (fun v ↦ m' ⟨v⟩) fun ⟨_⟩ ↦ rfl).symm.trans hm''.2.1, fun {u v} huv ↦
            (ρ.adj_iff_or_rev.mp huv).elim
              (fun hd ↦ (hm''.2.2 (InducedPoset.mk_lt_mk_of_adj hd)).ne)
              (fun hd ↦ (hm''.2.2 (InducedPoset.mk_lt_mk_of_adj hd)).ne')⟩⟩,
     fun ⟨_, _⟩ ↦ rfl,
     fun ⟨ρ, ⟨m', hm'⟩⟩ ↦ hmk (SimpleGraph.AcyclicOrientation.toDigraph_injective <| by
        have hm'' := mem_strictPPartitionSet.mp hm'; ext u v
        rw [SimpleGraph.AcyclicOrientation.ofHeight_adj_iff]
        exact ⟨fun ⟨huv, _⟩ ↦ (ρ.adj_iff_or_rev.mp huv).resolve_right fun hd ↦ by
            have := hm''.2.2 (InducedPoset.mk_lt_mk_of_adj hd); omega,
          fun hd ↦ ⟨ρ.adj_of_toDigraph_adj hd, hm''.2.2 (InducedPoset.mk_lt_mk_of_adj hd)⟩⟩)
        fun _ ↦ rfl⟩, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [strictPPartitionCount_def, Nat.card_eq_fintype_card]

/-- Power-series decomposition $P_G(q) = \sum_{\rho \in \mathcal{A}(G)} P_{\Pi_\rho}(q)$. -/
theorem gPartitionSeries_eq_sum_acyclicOrientation {V : Type*} [Fintype V] (G : SimpleGraph V) :
    gPartitionSeries G = ∑ ρ : G.AcyclicOrientation, strictPPartitionSeries ρ.InducedPoset := by
  ext n; rw [coeff_gPartitionSeries, map_sum (PowerSeries.coeff n)]
  simp_rw [coeff_strictPPartitionSeries]
  split_ifs with hn <;> [simp; rw [gPartitionCount_eq_sum_acyclicOrientation, Nat.cast_sum]]

/-- The rational generating function $P_G(q) \in \mathbb{Q}(q)$. -/
noncomputable def gPartitionRatFunc {V : Type*} [Fintype V] (G : SimpleGraph V) : RatFunc ℚ :=
  (ratFuncQ ^ Fintype.card V * ∑ ρ : G.AcyclicOrientation,
    ∑ σ ∈ jordanHolderSet ρ.InducedPoset (naturalLabeling ρ.InducedPoset),
      ratFuncQ ^ (σ * Fin.revPerm).majorIndex) /
    ∏ j ∈ Finset.Icc 1 (Fintype.card V), (1 - ratFuncQ ^ j)

/-- Definitional unfolding of `gPartitionRatFunc`. -/
theorem gPartitionRatFunc_def {V : Type*} [Fintype V] (G : SimpleGraph V) : gPartitionRatFunc G =
    (ratFuncQ ^ Fintype.card V * ∑ ρ : G.AcyclicOrientation, ∑ σ ∈ jordanHolderSet ρ.InducedPoset
      (naturalLabeling ρ.InducedPoset), ratFuncQ ^ (σ * Fin.revPerm).majorIndex) /
      ∏ j ∈ Finset.Icc 1 (Fintype.card V), (1 - ratFuncQ ^ j) := by unfold gPartitionRatFunc; rfl

/-- Decomposition $P_G(q) = \sum_{\rho \in \mathcal{A}(G)} P_{\Pi_\rho}(q)$ in $\mathbb{Q}(q)$. -/
theorem gPartitionRatFunc_eq_sum_strictPPartitionRatFunc {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    gPartitionRatFunc G = ∑ ρ : G.AcyclicOrientation, strictPPartitionRatFunc ρ.InducedPoset := by
  rw [gPartitionRatFunc_def, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  have hc := Fintype.card_congr (InducedPoset.equivVertex ρ)
  rw [strictPPartitionRatFunc_def, div_eq_mul_inv]
  exact congrArg₂ (· * ·) (congrArg (· * _) (congrArg (ratFuncQ ^ ·) hc.symm))
    (congrArg (fun k ↦ (∏ j ∈ Finset.Icc 1 k, (1 - ratFuncQ ^ j))⁻¹) hc.symm)

/-- Rational generating function identity for $P_G(q)$ in `PowerSeries ℚ`. -/
theorem prod_one_sub_X_pow_mul_gPartitionSeries {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    ((∏ j ∈ Finset.Icc 1 (Fintype.card V), (1 - (PowerSeries.X : PowerSeries ℚ) ^ j)) :
        PowerSeries ℚ) * gPartitionSeries G =
      ((Polynomial.X ^ Fintype.card V * ∑ ρ : G.AcyclicOrientation,
        ∑ σ ∈ jordanHolderSet ρ.InducedPoset (naturalLabeling ρ.InducedPoset),
          Polynomial.X ^ (σ * Fin.revPerm).majorIndex : ℚ[X]) : PowerSeries ℚ) := by
  rw [gPartitionSeries_eq_sum_acyclicOrientation, Finset.mul_sum, Finset.mul_sum,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_congr rfl fun ρ _ ↦ ?_]
  simpa [Fintype.card_congr (InducedPoset.equivVertex ρ)] using
    @prod_one_sub_X_pow_mul_strictPPartitionSeries ρ.InducedPoset _ _ ⟨⟨Classical.arbitrary V⟩⟩

/-- Identification of `gPartitionRatFunc G` with `gPartitionSeries G` in `LaurentSeries ℚ`. -/
theorem gPartitionRatFunc_eq_laurentSeries {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    (gPartitionRatFunc G : LaurentSeries ℚ) = (gPartitionSeries G : LaurentSeries ℚ) := by
  rw [gPartitionRatFunc_eq_sum_strictPPartitionRatFunc,
    gPartitionSeries_eq_sum_acyclicOrientation]
  change ratFuncToLaurentSeriesHom _ = HahnSeries.ofPowerSeries ℤ ℚ _; rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun ρ _ ↦ @strictPPartitionRatFunc_eq_laurentSeries _ _ _
    ⟨⟨Classical.arbitrary V⟩⟩

/-- Second rational formula for $P_G(q)$ using $\rho^{\mathrm{op}}$ and $\mathrm{maj}(\sigma)$. -/
theorem gPartitionRatFunc_eq_choose_two_sum_neg_majorIndex {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    gPartitionRatFunc G = (ratFuncQ ^ (Fintype.card V + 1).choose 2 * ∑ ρ : G.AcyclicOrientation,
      ∑ σ ∈ jordanHolderSet ρ.InducedPoset (naturalLabeling ρ.InducedPoset),
        ratFuncQ ^ (-(σ.majorIndex : ℤ))) /
        ∏ j ∈ Finset.Icc 1 (Fintype.card V), (1 - ratFuncQ ^ j) := by
  rw [gPartitionRatFunc_def]; congr 1; let d := Fintype.card V
  rw [show (Fintype.card V + 1).choose 2 = d + d.choose 2 from by
    rw [Nat.choose_succ_succ d 1, Nat.choose_one_right], pow_add, mul_assoc]; congr 1
  let ω (ρ : G.AcyclicOrientation) : ρ.InducedPoset ≃ Fin d :=
    (naturalLabeling ρ.InducedPoset).trans
      (finCongr (Fintype.card_congr (InducedPoset.equivVertex ρ)))
  have hρ_term (ρ : G.AcyclicOrientation) : ∑ σ ∈ jordanHolderSet ρ.InducedPoset
        (naturalLabeling ρ.InducedPoset), ratFuncQ ^ (σ * Fin.revPerm).majorIndex =
      ratFuncQ ^ d.choose 2 * ∑ τ ∈ jordanHolderSet ρ.reverse.InducedPoset
        (naturalLabeling ρ.reverse.InducedPoset), ratFuncQ ^ (-(τ.majorIndex : ℤ)) := by
    have hω : IsNaturalLabeling (ω ρ) := fun _ _ h ↦ isNaturalLabeling_naturalLabeling _ h
    have hωrev : IsNaturalLabeling (((ρ.reverseOrderIso.toEquiv.trans OrderDual.ofDual).trans
        (ω ρ)).trans Fin.revPerm) := fun _ _ h ↦ Fin.rev_lt_rev.mpr
      (hω (OrderDual.toDual_lt_toDual.mp (ρ.reverseOrderIso.strictMono h)))
    have h1 := congrArg (algebraMap ℚ[X] (RatFunc ℚ))
      (sum_jordanHolderSet_X_pow_majorIndex_mul_revPerm_eq_any ρ.InducedPoset hω
        (isNaturalLabeling_naturalLabeling _)).symm
    have h2 := congrArg (fun p ↦ invQ (algebraMap ℚ[X] (RatFunc ℚ) p))
      (sum_jordanHolderSet_X_pow_majorIndex_eq_any ρ.reverse.InducedPoset hωrev
        (isNaturalLabeling_naturalLabeling _))
    simp only [map_sum, map_pow, ← ratFuncQ_def, invQ_ratFuncQ, ← zpow_natCast ratFuncQ⁻¹,
      inv_zpow, ← zpow_neg] at h1 h2
    rw [h1, (sum_jordanHolderSet_revPerm_conj ρ.reverseOrderIso (ω ρ) _).trans
      (Finset.sum_congr rfl fun τ _ ↦ by rw [majorIndex_revPerm_conj_mul_revPerm]), ← h2,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_; have := Equiv.Perm.majorIndex_le_choose_two τ
    simp only [← zpow_natCast]; rw [← zpow_add₀ ratFuncQ_ne_zero]; congr 1; omega
  simp_rw [hρ_term, ← Finset.mul_sum]; congr 1
  exact Fintype.sum_equiv (SimpleGraph.AcyclicOrientation.reverseEquiv G) _ _ fun _ ↦ rfl

end GPartitions

section LeadingCoeffGPartitionAndStable

/-- Product formula $[d]_q! = \frac{\prod_{j=1}^d (1 - q^j)}{(1 - q)^d}$ in $\mathbb{Q}(q)$. -/
theorem ratFuncQFactorial_eq_prod_Icc_div (d : ℕ) :
    ratFuncQFactorial d = (∏ j ∈ Finset.Icc 1 d, (1 - ratFuncQ ^ j)) / (1 - ratFuncQ) ^ d := by
  rw [ratFuncQFactorial_def]; refine eq_div_of_mul_eq
    (pow_ne_zero d (by simpa using one_sub_ratFuncQ_pow_ne_zero (k := 1) Nat.one_pos)) ?_
  rw [mul_comm, ← QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial,
    QAnalogue.qPochhammer_self_eq_prod_Icc]

/-- Identity $\prod_{j=1}^d (1 - q^{-j}) = (-1)^d q^{-\binom{d+1}{2}} \prod_{j=1}^d (1 - q^j)$. -/
theorem prod_Icc_one_sub_ratFuncQ_inv_pow (d : ℕ) :
    ∏ j ∈ Finset.Icc 1 d, (1 - ratFuncQ⁻¹ ^ j) = (-1 : RatFunc ℚ) ^ d *
      ratFuncQ ^ (-((d + 1).choose 2 : ℤ)) * ∏ j ∈ Finset.Icc 1 d, (1 - ratFuncQ ^ j) := by
  have hfac (j : ℕ) : (1 : RatFunc ℚ) - ratFuncQ⁻¹ ^ j =
      (-1 : RatFunc ℚ) * ratFuncQ ^ (-(j : ℤ)) * (1 - ratFuncQ ^ j) := by
    have : (ratFuncQ ^ (j : ℤ)) ≠ 0 := zpow_ne_zero _ ratFuncQ_ne_zero
    rw [inv_pow, ← zpow_natCast ratFuncQ j, zpow_neg]; field_simp; ring
  have hnat : ∀ k, ∑ j ∈ Finset.Icc 1 k, j = (k + 1).choose 2 := Nat.rec (by simp) fun k ih ↦ by
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih]
    conv_rhs => rw [← Nat.succ_eq_add_one (k + 1), Nat.choose_succ_succ,
      Nat.choose_one_right, add_comm]
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
    prod_zpow_eq_zpow_sum _ ratFuncQ_ne_zero]
  rw [Finset.sum_neg_distrib, ← Nat.cast_sum, hnat d]

/-- Leading-coefficient $G$-partition formula $c_G^{\mathbf{1}}(q) = (q^2 - q)^{|V|} P_G(1/q)$
(`cor:leadingcoeffgpartition`). -/
theorem qChromaticLeadCoeff_one_eq_gPartition {V : Type*} [Fintype V] (G : SimpleGraph V) :
    qChromaticLeadCoeff G (fun _ ↦ 1) =
      (ratFuncQ ^ 2 - ratFuncQ) ^ Fintype.card V * invQ (gPartitionRatFunc G) := by
  let d := Fintype.card V
  rw [qChromaticLeadCoeff_one_eq G,
    gPartitionRatFunc_eq_choose_two_sum_neg_majorIndex G, map_div₀]
  have hnum : invQ (ratFuncQ ^ (d + 1).choose 2 * ∑ ρ : G.AcyclicOrientation,
        ∑ σ ∈ jordanHolderSet ρ.InducedPoset (naturalLabeling ρ.InducedPoset),
          ratFuncQ ^ (-(σ.majorIndex : ℤ))) = ratFuncQ ^ (-((d + 1).choose 2 : ℤ)) *
      ∑ ρ : G.AcyclicOrientation, ∑ σ ∈ jordanHolderSet ρ.InducedPoset
        (naturalLabeling ρ.InducedPoset), ratFuncQ ^ σ.majorIndex := by
    simp only [map_mul, map_pow, invQ_ratFuncQ, map_sum, invQ_zpow, neg_neg]
    rw [← zpow_natCast ratFuncQ⁻¹, inv_zpow, ← zpow_neg]; simp only [zpow_natCast]
  have hden : invQ (∏ j ∈ Finset.Icc 1 d, (1 - ratFuncQ ^ j)) = (-1 : RatFunc ℚ) ^ d *
      ratFuncQ ^ (-((d + 1).choose 2 : ℤ)) * ∏ j ∈ Finset.Icc 1 d, (1 - ratFuncQ ^ j) := by
    simpa only [map_prod, map_sub, map_one, map_pow, invQ_ratFuncQ] using
      prod_Icc_one_sub_ratFuncQ_inv_pow d
  have hfac : (ratFuncQ ^ 2 - ratFuncQ) ^ d =
      (-1 : RatFunc ℚ) ^ d * ratFuncQ ^ d * (1 - ratFuncQ) ^ d := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    ring
  rw [hnum, hden, ratFuncQFactorial_eq_prod_Icc_div d, inv_div]
  change _ = (ratFuncQ ^ 2 - ratFuncQ) ^ d * _
  rw [hfac]
  simp_rw [show ∀ k, ratFuncQ ^ (Fintype.card V + k) = ratFuncQ ^ d * ratFuncQ ^ k from
    fun _ ↦ pow_add _ d _, ← Finset.mul_sum]
  have : (-1 : RatFunc ℚ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
  have : ratFuncQ ^ (-((d + 1).choose 2 : ℤ)) ≠ 0 := zpow_ne_zero _ ratFuncQ_ne_zero
  have : (∏ j ∈ Finset.Icc 1 d, (1 - ratFuncQ ^ j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ one_sub_ratFuncQ_pow_ne_zero (Finset.mem_Icc.mp hj).1
  field_simp

private lemma qChromaticLeadCoeff_one_ne_zero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    qChromaticLeadCoeff G (fun _ ↦ 1) ≠ 0 := by
  have hmul := ratFuncQFactorial_mul_qChromaticLeadCoeff_one_eq G
  intro h0; rw [h0, mul_zero] at hmul
  refine mul_ne_zero (pow_ne_zero _ ratFuncQ_ne_zero) ?_ hmul.symm
  rw [ne_eq, ← map_zero (algebraMap ℚ[X] (RatFunc ℚ)), (RatFunc.algebraMap_injective ℚ).eq_iff]
  exact fun hp ↦ leadCoeffPoly_ne_zero G
    (Polynomial.map_injective (Nat.castRingHom ℚ) Nat.cast_injective (by simpa using hp))

/-- Equality $P_G(q) = X_G(q, q^2, q^3, \dots)$ for every nonempty finite graph $G$. -/
theorem gPartitionSeries_eq_stablePrincipalEval {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : gPartitionSeries G = stablePrincipalEval G ℚ := by
  ext k; rw [coeff_gPartitionSeries_of_nonempty, coeff_stablePrincipalEval, gPartitionCount_def]
  exact congrArg Nat.cast <| Nat.card_congr ⟨fun ⟨m, hm⟩ ↦ have hm' := mem_gPartitionSet.mp hm
      ⟨SimpleGraph.Coloring.mk (fun v ↦ m v - 1) fun {u v} huv _ ↦ hm'.2.2 huv
        (by have := hm'.1 u; have := hm'.1 v; omega), (Finset.sum_congr rfl fun v _ ↦ by
          change m v - 1 + 1 = m v; have := hm'.1 v; omega).trans hm'.2.1⟩,
    fun ⟨c, hc⟩ ↦ ⟨fun v ↦ c v + 1, mem_gPartitionSet.mpr ⟨fun _ ↦ Nat.succ_pos _, hc,
      fun {u v} huv _ ↦ c.valid huv (by omega)⟩⟩,
    fun ⟨m, hm⟩ ↦ by
      ext v; have := (mem_gPartitionSet.mp hm).1 v; change m v - 1 + 1 = m v; omega,
    fun ⟨_, _⟩ ↦ by ext; rfl⟩

/-- `gPartitionRatFunc G` equals `stablePrincipalEval G ℚ` in `LaurentSeries ℚ`. -/
theorem gPartitionRatFunc_eq_laurentSeries_stablePrincipalEval
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (gPartitionRatFunc G : LaurentSeries ℚ) = (stablePrincipalEval G ℚ : LaurentSeries ℚ) := by
  rw [gPartitionRatFunc_eq_laurentSeries, gPartitionSeries_eq_stablePrincipalEval]

private lemma coeff_zero_stablePrincipalEval_isEmpty {W : Type*} [Fintype W] (G : SimpleGraph W)
    (hE : IsEmpty W) : PowerSeries.coeff 0 (stablePrincipalEval G ℚ) = 1 := by
  rw [coeff_stablePrincipalEval]
  have : Unique {c : G.Coloring ℕ // ∑ v : W, (c v + 1) = 0} :=
    ⟨⟨⟨hE.elim, fun {v} ↦ hE.elim v⟩, by simp⟩, fun _ ↦ by ext v; exact hE.elim v⟩; simp

/-- Leading-coefficient formula for $c_G^{\mathbf{1}}(q)$ via $R = X_G(q, q^2, \dots)$
(`cor:leadingtostable`). -/
theorem qChromaticLeadCoeff_one_eq_stablePrincipal
    {V : Type*} [Fintype V] (G : SimpleGraph V) (R : RatFunc ℚ)
    (hR : (R : LaurentSeries ℚ) = (stablePrincipalEval G ℚ : LaurentSeries ℚ)) :
    qChromaticLeadCoeff G (fun _ ↦ 1) =
      (ratFuncQ ^ 2 - ratFuncQ) ^ Fintype.card V * invQ R := by
  by_cases hV : Nonempty V
  · rw [ratFuncToLaurentSeries_injective
      (hR.trans (gPartitionRatFunc_eq_laurentSeries_stablePrincipalEval G).symm)]
    exact qChromaticLeadCoeff_one_eq_gPartition G
  · have hE : IsEmpty V := not_nonempty_iff.mp hV
    have hsp : stablePrincipalEval G ℚ = 1 := by
      ext k
      rw [PowerSeries.coeff_one]
      cases k with
      | zero =>
        rw [ite_eq_left (rfl : 0 = 0)]
        exact coeff_zero_stablePrincipalEval_isEmpty G hE
      | succ k =>
        rw [ite_eq_right (fun h ↦ False.elim (Nat.succ_ne_zero k h)), coeff_stablePrincipalEval]
        have : IsEmpty {c : G.Coloring ℕ // ∑ v : V, (c v + 1) = k + 1} :=
          ⟨fun ⟨_, hc⟩ ↦ by
            rw [Fintype.sum_empty] at hc
            exact Nat.zero_ne_add_one k hc⟩
        simp
    have hR1 : R = 1 := ratFuncToLaurentSeries_injective <| by
      dsimp only
      exact hR.trans (by
        rw [hsp, PowerSeries.coe_one]
        exact (map_one ratFuncToLaurentSeriesHom).symm)
    have hcard : Fintype.card V = 0 := Fintype.card_eq_zero
    have hpoly : qChromaticPoly G (fun _ ↦ 1) = 1 :=
      eq_of_eval_ratFuncQInt_eq_nat fun n ↦ by
        rw [qChromaticPoly_eval_ratFuncQInt _ (fun _ ↦ Nat.one_pos), qChromaticCount_isEmpty,
          Polynomial.eval_one]
    rw [qChromaticLeadCoeff_def, hpoly, Fintype.sum_empty, Polynomial.coeff_one,
      ite_eq_left (rfl : 0 = 0), hR1, hcard, pow_zero, one_mul, RingEquiv.map_one]

end LeadingCoeffGPartitionAndStable

section StarUniquenessAndConjectures

private lemma exists_gPartitionAddOneEquiv {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Nonempty (gPartitionSet G (Fintype.card V + 1) ≃
      {c : V // ∀ ⦃u v : V⦄, G.Adj u v → u = c ∨ v = c}) := by
  classical
  have hex (m : V → ℕ) (hp : ∀ v, 0 < m v) (hs : ∑ v, m v = Fintype.card V + 1) :
      ∃! c : V, m c = 2 ∧ ∀ v ≠ c, m v = 1 := by
    have h1 := (Finset.sum_congr rfl fun v _ ↦ by have := hp v; omega :
      ∑ v : V, ((m v - 1) + 1) = ∑ v, m v).trans hs
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h1
    obtain ⟨c, _, _⟩ : ∃ c ∈ (Finset.univ : Finset V), m c - 1 ≠ 0 :=
      by_contra fun h ↦ by push Not at h; have := Finset.sum_eq_zero h; omega
    have := Finset.add_sum_erase Finset.univ (fun v ↦ m v - 1) (Finset.mem_univ c)
    have hr : ∀ v ≠ c, m v = 1 := fun v hvc ↦ by
      have := Finset.sum_eq_zero_iff.mp (by omega : ∑ v ∈ Finset.univ.erase c, (m v - 1) = 0)
        v (Finset.mem_erase.mpr ⟨hvc, Finset.mem_univ v⟩); have := hp v; omega
    exact ⟨c, ⟨by omega, hr⟩, fun c' ⟨_, _⟩ ↦ by_contra fun h ↦ by have := hr c' h; omega⟩
  let mk (c v : V) : ℕ := 1 + if v = c then 1 else 0
  have hmk (c : V) (hc : ∀ ⦃u v : V⦄, G.Adj u v → u = c ∨ v = c) :
      mk c ∈ gPartitionSet G (Fintype.card V + 1) :=
    mem_gPartitionSet.mpr ⟨fun _ ↦ Nat.add_pos_left Nat.one_pos _,
      by simp [mk, Finset.sum_add_distrib],
      fun u v huv ↦ by rcases hc huv with rfl | rfl <;> simp [mk, huv.ne, huv.ne.symm]⟩
  exact ⟨⟨fun ⟨m, hm⟩ ↦ have hm' := mem_gPartitionSet.mp hm; let hc := hex m hm'.1 hm'.2.1
      ⟨hc.choose, fun u v huv ↦ by_contra fun hn ↦ hm'.2.2 huv
        ((hc.choose_spec.1.2 u (mt Or.inl hn)).trans (hc.choose_spec.1.2 v (mt Or.inr hn)).symm)⟩,
    fun ⟨c, hc⟩ ↦ ⟨mk c, hmk c hc⟩, fun ⟨m, hm⟩ ↦ by
      ext v; have hm' := mem_gPartitionSet.mp hm; have hc := (hex m hm'.1 hm'.2.1).choose_spec.1
      dsimp [mk]; split_ifs with hv <;> [rw [hv, hc.1]; rw [hc.2 v hv]],
    fun ⟨c, hc⟩ ↦ Subtype.ext <| have hm' := mem_gPartitionSet.mp (hmk c hc)
      (hex (mk c) hm'.1 hm'.2.1).unique (hex (mk c) hm'.1 hm'.2.1).choose_spec.1
        ⟨by simp [mk], fun v hv ↦ by simp [mk, hv]⟩⟩⟩

/-- For $3 \le |V|$, $p_{\mathrm{starGraph}\, c_0}(|V| + 1) = 1$. -/
theorem gPartitionCount_starGraph_add_one {V : Type*} [Fintype V] (c₀ : V)
    (hd : 3 ≤ Fintype.card V) :
    gPartitionCount (SimpleGraph.starGraph c₀) (Fintype.card V + 1) = 1 := by
  classical
  obtain ⟨e⟩ := exists_gPartitionAddOneEquiv (SimpleGraph.starGraph c₀)
  have : Unique {c : V // ∀ ⦃u v : V⦄, (SimpleGraph.starGraph c₀).Adj u v → u = c ∨ v = c} :=
    ⟨⟨c₀, fun {u v} huv ↦ (SimpleGraph.starGraph_adj.mp huv).2⟩, fun ⟨c, hc⟩ ↦ Subtype.ext <|
      by_contra fun hne ↦ by
        obtain ⟨w, _, hw⟩ := Finset.not_subset.mp (fun hsub ↦ by
          have := (Finset.card_le_card hsub).trans Finset.card_le_two
          rw [Finset.card_univ] at *; omega : ¬ (Finset.univ : Finset V) ⊆ {c₀, c})
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        rcases hc (SimpleGraph.starGraph_adj.mpr ⟨Ne.symm hw.1, Or.inl rfl⟩) with rfl | rfl <;>
          [exact hne rfl; exact hw.2 rfl]⟩
  rw [gPartitionCount_def, Nat.card_congr e, Nat.card_unique]

/-- Boundary case $|V| = 2$ of star uniqueness: $p_{K_{1,1}}(3) = 2$. -/
theorem gPartitionCount_starGraph_fin_two :
    gPartitionCount (SimpleGraph.starGraph (0 : Fin 2)) 3 = 2 := by
  obtain ⟨e0⟩ := exists_gPartitionAddOneEquiv (SimpleGraph.starGraph (0 : Fin 2))
  rw [show (3 : ℕ) = Fintype.card (Fin 2) + 1 by simp, gPartitionCount_def, Nat.card_congr e0,
    Nat.card_congr (β := Fin 2) ⟨(·.1), fun c ↦ ⟨c, fun {u v} huv ↦ by
      fin_cases c <;> fin_cases u <;> fin_cases v <;> simp_all [SimpleGraph.starGraph_adj]⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Boundary case $|V| = 1$ of star uniqueness: $p_{K_1}(2) = 1$. -/
theorem gPartitionCount_starGraph_fin_one :
    gPartitionCount (SimpleGraph.starGraph (0 : Fin 1)) 2 = 1 := by
  obtain ⟨e0⟩ := exists_gPartitionAddOneEquiv (SimpleGraph.starGraph (0 : Fin 1))
  have : Unique {c : Fin 1 // ∀ ⦃u v : Fin 1⦄, (SimpleGraph.starGraph (0 : Fin 1)).Adj u v →
      u = c ∨ v = c} := ⟨⟨0, fun {u v} huv ↦ absurd (Subsingleton.elim u v) huv.ne⟩,
    fun c ↦ Subtype.ext (Subsingleton.elim c.1 0)⟩
  rw [show (2 : ℕ) = Fintype.card (Fin 1) + 1 by simp, gPartitionCount_def,
    Nat.card_congr e0, Nat.card_unique]

/-- Graph isomorphism preserves `gPartitionCount`. -/
theorem gPartitionCount_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) (n : ℕ) :
    gPartitionCount G₁ n = gPartitionCount G₂ n := by
  rw [gPartitionCount_def, gPartitionCount_def]; exact Nat.card_congr ⟨fun ⟨m, hm⟩ ↦
      have hm' := mem_gPartitionSet.mp hm
      ⟨fun w ↦ m (φ.symm w), mem_gPartitionSet.mpr ⟨fun _ ↦ hm'.1 _, (Fintype.sum_equiv φ.symm _
        m fun _ ↦ by simp).trans hm'.2.1, fun {u v} huv ↦ hm'.2.2 (φ.symm.map_adj_iff.mpr huv)⟩⟩,
    fun ⟨m, hm⟩ ↦ have hm' := mem_gPartitionSet.mp hm
      ⟨fun v ↦ m (φ v), mem_gPartitionSet.mpr ⟨fun _ ↦ hm'.1 _, (Fintype.sum_equiv φ.toEquiv _ m
        fun _ ↦ rfl).trans hm'.2.1, fun {u v} huv ↦ hm'.2.2 (φ.map_adj_iff.mpr huv)⟩⟩,
    fun ⟨_, _⟩ ↦ by ext; simp, fun ⟨_, _⟩ ↦ by ext; simp⟩

/-- Graph isomorphism preserves `gPartitionSeries`. -/
theorem gPartitionSeries_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) :
    gPartitionSeries G₁ = gPartitionSeries G₂ := by
  ext n; simp [coeff_gPartitionSeries, gPartitionCount_congr φ]

/-- For connected $G$ on $d \ge 3$ vertices, $p_G(d + 1) = 1 \iff G \simeq K_{1,d-1}$. -/
theorem gPartitionCount_add_one_eq_one_iff_iso_star {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hd : 3 ≤ Fintype.card V) :
    gPartitionCount G (Fintype.card V + 1) = 1 ↔ Nonempty (G ≃g SimpleGraph.starGraph
      (⟨0, Nat.lt_of_lt_of_le (by decide) hd⟩ : Fin (Fintype.card V))) := by
  constructor
  · intro hp; obtain ⟨e0⟩ := exists_gPartitionAddOneEquiv G
    rw [gPartitionCount_def, Nat.card_congr e0] at hp
    obtain ⟨⟨c, hc⟩⟩ : Nonempty {c : V // ∀ ⦃u v : V⦄, G.Adj u v → u = c ∨ v = c} :=
      by_contra fun hn ↦ by have := not_nonempty_iff.mp hn; rw [Nat.card_of_isEmpty] at hp; omega
    have hstar : ∀ w, w ≠ c → G.Adj c w := fun w hw ↦ by
      obtain ⟨p⟩ := hconn w c; cases p with
      | nil => exact absurd rfl hw
      | @cons _ _ _ hwz _ => exact ((hc hwz).resolve_left hw ▸ hwz).symm
    have hG : G = SimpleGraph.starGraph c := by
      ext u v; rw [SimpleGraph.starGraph_adj]; refine ⟨fun huv ↦ ⟨huv.ne, hc huv⟩, ?_⟩
      rintro ⟨hne, rfl | rfl⟩; exacts [hstar v hne.symm, (hstar u hne).symm]
    subst hG; let e : V ≃ Fin (Fintype.card V) := (Fintype.equivFin V).trans
      (Equiv.swap (Fintype.equivFin V c) ⟨0, Nat.lt_of_lt_of_le (by decide) hd⟩)
    refine ⟨⟨e, fun {a b} ↦ ?_⟩⟩
    rw [SimpleGraph.starGraph_adj, SimpleGraph.starGraph_adj,
      ← show e c = ⟨0, _⟩ from by simp [e]]; simp [EmbeddingLike.apply_eq_iff_eq]
  · rintro ⟨φ⟩; rw [gPartitionCount_congr φ]
    simpa using gPartitionCount_starGraph_add_one (⟨0, _⟩ : Fin _) (by simpa using hd)

/-- Star uniqueness for trees on $d \ge 3$ vertices. -/
theorem gPartitionCount_add_one_eq_one_iff_iso_star_of_isTree {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (hd : 3 ≤ Fintype.card V) :
    gPartitionCount T (Fintype.card V + 1) = 1 ↔ Nonempty (T ≃g SimpleGraph.starGraph
      (⟨0, Nat.lt_of_lt_of_le (by decide) hd⟩ : Fin (Fintype.card V))) :=
  gPartitionCount_add_one_eq_one_iff_iso_star T hT.connected hd

/-- Graph isomorphism preserves `qChromaticPoly G (fun _ ↦ 1)`. -/
theorem qChromaticPoly_one_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) :
    qChromaticPoly G₁ (fun _ ↦ 1) = qChromaticPoly G₂ (fun _ ↦ 1) :=
  eq_of_eval_ratFuncQInt_eq_nat fun n ↦ by
    simp_rw [qChromaticPoly_eval_ratFuncQInt _ fun _ ↦ Nat.one_pos]
    exact qChromaticCount_congr φ (lamG := fun _ ↦ 1) (lamH := fun _ ↦ 1) (fun _ ↦ rfl) _ n

/-- Graph isomorphism preserves `qChromaticLeadCoeff G (fun _ ↦ 1)`. -/
theorem qChromaticLeadCoeff_one_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) :
    qChromaticLeadCoeff G₁ (fun _ ↦ 1) = qChromaticLeadCoeff G₂ (fun _ ↦ 1) := by
  simp [qChromaticLeadCoeff_def, qChromaticPoly_one_congr φ, Fintype.card_congr φ.toEquiv]

/-- Graph isomorphism preserves `stablePrincipalEval G R`. -/
theorem stablePrincipalEval_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) (R : Type*) [CommRing R] :
    stablePrincipalEval G₁ R = stablePrincipalEval G₂ R := by
  ext k; rw [coeff_stablePrincipalEval, coeff_stablePrincipalEval]; exact congrArg Nat.cast <|
    Nat.card_congr ⟨fun ⟨c, hc⟩ ↦ ⟨c.comp φ.symm.toHom, (Fintype.sum_equiv φ.symm
        (fun w ↦ c (φ.symm w) + 1) _ fun _ ↦ by simp).trans hc⟩,
      fun ⟨c, hc⟩ ↦ ⟨c.comp φ.toHom, (Fintype.sum_equiv φ.toEquiv
        (fun v ↦ c (φ v) + 1) _ fun _ ↦ rfl).trans hc⟩,
      fun ⟨_, _⟩ ↦ by ext; simp, fun ⟨_, _⟩ ↦ by ext; simp⟩

/-- Graph isomorphism preserves `chromaticSymm R G`. -/
theorem chromaticSymm_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) (R : Type*) [CommRing R] :
    chromaticSymm R G₁ = chromaticSymm R G₂ := by
  refine TauCeti.SymmetricFunction.ext_specialization fun d ↦ ?_
  simp_rw [specialization_chromaticSymm, chromaticMvPoly_def]
  let e : G₁.Coloring (Fin d) ≃ G₂.Coloring (Fin d) :=
    ⟨(·.comp φ.symm.toHom), (·.comp φ.toHom), fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩
  exact Fintype.sum_equiv e _ _ fun _ ↦ Fintype.prod_equiv φ.toEquiv _ _ fun _ ↦ by simp [e]

private lemma polyQFactorial_coeff_zero : ∀ d : ℕ, (QAnalogue.polyQFactorial ℚ d).coeff 0 = 1
  | 0 => by simp
  | d + 1 => by rw [QAnalogue.polyQFactorial_succ, Polynomial.mul_coeff_zero,
      polyQFactorial_coeff_zero d, one_mul, QAnalogue.polyQInt_def, QAnalogue.qInt_succ']; simp

private lemma leadCoeffPoly_coeff_zero_ne_zero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (leadCoeffPoly G).coeff 0 ≠ 0 := by
  rw [leadCoeffPoly_def]; simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  obtain ⟨ρ⟩ := SimpleGraph.nonempty_acyclicOrientation G
  have h1 : 1 ≤ ∑ σ ∈ jordanHolderSet ρ.InducedPoset (naturalLabeling ρ.InducedPoset),
      if 0 = σ.majorIndex then 1 else 0 := by
    simpa [Equiv.Perm.majorIndex_perm_one] using Finset.single_le_sum (f := fun σ : Equiv.Perm
      (Fin (Fintype.card ρ.InducedPoset)) ↦ if 0 = σ.majorIndex then 1 else 0)
      (fun _ _ ↦ Nat.zero_le _)
      (one_mem_jordanHolderSet_of_isNaturalLabeling (isNaturalLabeling_naturalLabeling _))
  have := Finset.single_le_sum (f := fun r : G.AcyclicOrientation ↦ ∑ σ ∈ jordanHolderSet
    r.InducedPoset (naturalLabeling r.InducedPoset), if 0 = σ.majorIndex then 1 else 0)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ρ); omega

/-- $c_{G_1}^{\mathbf{1}}(q) = c_{G_2}^{\mathbf{1}}(q)$ implies $|V_1| = |V_2|$. -/
theorem card_eq_of_qChromaticLeadCoeff_one_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (h : qChromaticLeadCoeff G₁ (fun _ ↦ 1) = qChromaticLeadCoeff G₂ (fun _ ↦ 1)) :
    Fintype.card V₁ = Fintype.card V₂ := by
  let P₁ := (leadCoeffPoly G₁).map (Nat.castRingHom ℚ)
  let P₂ := (leadCoeffPoly G₂).map (Nat.castRingHom ℚ)
  have hpoly : P₁ * QAnalogue.polyQFactorial ℚ (Fintype.card V₂) *
        Polynomial.X ^ Fintype.card V₁ =
      P₂ * QAnalogue.polyQFactorial ℚ (Fintype.card V₁) * Polynomial.X ^ Fintype.card V₂ :=
    RatFunc.algebraMap_injective ℚ <| by
      have hrf : ratFuncQ ^ Fintype.card V₁ * algebraMap ℚ[X] (RatFunc ℚ) P₁ *
          ratFuncQFactorial (Fintype.card V₂) = ratFuncQ ^ Fintype.card V₂ *
          algebraMap ℚ[X] (RatFunc ℚ) P₂ * ratFuncQFactorial (Fintype.card V₁) := by
        rw [← ratFuncQFactorial_mul_qChromaticLeadCoeff_one_eq G₁,
          ← ratFuncQFactorial_mul_qChromaticLeadCoeff_one_eq G₂, h]; ring
      simpa only [map_mul, map_pow, algebraMap_poly_eq_aeval, QAnalogue.aeval_polyQFactorial,
        ← ratFuncQFactorial_def, Polynomial.aeval_X, mul_comm, mul_left_comm, mul_assoc] using hrf
  have hp0 (p : ℕ[X]) (hp : p.coeff 0 ≠ 0) (d : ℕ) :
      (p.map (Nat.castRingHom ℚ) * QAnalogue.polyQFactorial ℚ d).coeff 0 ≠ 0 := by
    rw [Polynomial.mul_coeff_zero, polyQFactorial_coeff_zero, mul_one]; simp [hp]
  have h1 := hp0 _ (leadCoeffPoly_coeff_zero_ne_zero G₁) (Fintype.card V₂)
  have h2 := hp0 _ (leadCoeffPoly_coeff_zero_ne_zero G₂) (Fintype.card V₁)
  have hd := congrArg Polynomial.natTrailingDegree hpoly
  rwa [Polynomial.natTrailingDegree_mul_X_pow (fun h0 ↦ h1 (by rw [h0, Polynomial.coeff_zero])),
    Polynomial.natTrailingDegree_mul_X_pow (fun h0 ↦ h2 (by rw [h0, Polynomial.coeff_zero])),
    Nat.eq_zero_of_le_zero (Polynomial.natTrailingDegree_le_of_ne_zero h1),
    Nat.eq_zero_of_le_zero (Polynomial.natTrailingDegree_le_of_ne_zero h2), zero_add, zero_add]
    at hd

private lemma not_card_lt_of_gPartitionSeries_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (h : gPartitionSeries G₁ = gPartitionSeries G₂)
    (hlt : Fintype.card V₁ < Fintype.card V₂) : False := by
  have hne₂ : Nonempty V₂ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hlt)
  let N₂ : ℚ[X] := Polynomial.X ^ Fintype.card V₂ * ∑ ρ : G₂.AcyclicOrientation,
    ∑ σ ∈ jordanHolderSet ρ.InducedPoset (naturalLabeling ρ.InducedPoset),
      Polynomial.X ^ (σ * Fin.revPerm).majorIndex
  have hN₂ : 0 < N₂.eval 1 := by
    obtain ⟨ρ⟩ := SimpleGraph.nonempty_acyclicOrientation G₂
    simp only [N₂, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul,
      Polynomial.eval_finsetSum, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact lt_of_lt_of_le (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,
      one_mem_jordanHolderSet_of_isNaturalLabeling (isNaturalLabeling_naturalLabeling _)⟩))
      (Finset.single_le_sum (f := fun r : G₂.AcyclicOrientation ↦ ((jordanHolderSet
        r.InducedPoset (naturalLabeling r.InducedPoset)).card : ℚ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ ρ))
  have hmul₂ := prod_one_sub_X_pow_mul_gPartitionSeries G₂
  by_cases hne₁ : Nonempty V₁
  · have heq : (((∏ j ∈ Finset.Ioc (Fintype.card V₁) (Fintype.card V₂), (1 - Polynomial.X ^ j)) *
          (Polynomial.X ^ Fintype.card V₁ * ∑ ρ : G₁.AcyclicOrientation,
            ∑ σ ∈ jordanHolderSet ρ.InducedPoset (naturalLabeling ρ.InducedPoset),
              Polynomial.X ^ (σ * Fin.revPerm).majorIndex) : ℚ[X]) : PowerSeries ℚ) =
        (N₂ : PowerSeries ℚ) := by
      rw [Polynomial.coe_mul, ← prod_one_sub_X_pow_mul_gPartitionSeries G₁,
        ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod Polynomial.coeToPowerSeries.ringHom]
      simp only [map_sub, map_one, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X]
      rw [← mul_assoc, mul_comm (∏ j ∈ Finset.Ioc _ _, _), ← Finset.prod_union
        (Finset.disjoint_left.mpr fun j h1 h2 ↦ by simp at h1 h2; omega),
        show Finset.Icc 1 (Fintype.card V₁) ∪ Finset.Ioc (Fintype.card V₁) (Fintype.card V₂) =
          Finset.Icc 1 (Fintype.card V₂) from by ext; simp; omega, h]; exact hmul₂
    have hev := congrArg (Polynomial.eval (1 : ℚ)) (Polynomial.coe_injective ℚ heq)
    rw [Polynomial.eval_mul, Polynomial.eval_prod, Finset.prod_eq_zero
      (Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩) (by simp), zero_mul] at hev; exact hN₂.ne hev
  · have : IsEmpty V₁ := not_nonempty_iff.mp hne₁
    have hg0 : gPartitionSeries G₁ = 0 := by
      ext k; rw [coeff_gPartitionSeries]; split_ifs with hk; · rfl
      have : IsEmpty (gPartitionSet G₁ k) := ⟨fun ⟨_, hm⟩ ↦ hk (by simpa using hm.2.1.symm)⟩
      simp [gPartitionCount_def, Nat.card_of_isEmpty]
    rw [← h, hg0, mul_zero] at hmul₂
    have hN0 : N₂ = 0 := Polynomial.coe_injective ℚ (hmul₂.symm.trans Polynomial.coe_zero.symm)
    rw [hN0, Polynomial.eval_zero] at hN₂; exact lt_irrefl 0 hN₂

/-- Equal $G$-partition series $P_{G_1}(q) = P_{G_2}(q)$ imply equal vertex counts. -/
theorem card_eq_of_gPartitionSeries_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (h : gPartitionSeries G₁ = gPartitionSeries G₂) :
    Fintype.card V₁ = Fintype.card V₂ :=
  (lt_trichotomy (Fintype.card V₁) (Fintype.card V₂)).elim
    (fun hlt ↦ False.elim (not_card_lt_of_gPartitionSeries_eq G₁ G₂ h hlt)) fun h' ↦
    h'.elim id fun hgt ↦ False.elim (not_card_lt_of_gPartitionSeries_eq G₂ G₁ h.symm hgt)

/-- $X_{G_1}(q, q^2, \dots) = X_{G_2}(q, q^2, \dots)$ implies equal vertex counts. -/
theorem card_eq_of_stablePrincipalEval_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (h : stablePrincipalEval G₁ ℚ = stablePrincipalEval G₂ ℚ) :
    Fintype.card V₁ = Fintype.card V₂ := by
  by_cases h1 : Nonempty V₁ <;> by_cases h2 : Nonempty V₂
  · simp_rw [← gPartitionSeries_eq_stablePrincipalEval] at h
    exact card_eq_of_gPartitionSeries_eq G₁ G₂ h
  · have := congrArg (PowerSeries.coeff 0) h; simp [← gPartitionSeries_eq_stablePrincipalEval G₁,
      coeff_zero_stablePrincipalEval_isEmpty G₂ (not_nonempty_iff.mp h2)] at this
  · have := congrArg (PowerSeries.coeff 0) h; simp [← gPartitionSeries_eq_stablePrincipalEval G₂,
      coeff_zero_stablePrincipalEval_isEmpty G₁ (not_nonempty_iff.mp h1)] at this
  · have := not_nonempty_iff.mp h1; have := not_nonempty_iff.mp h2; simp [Fintype.card_eq_zero]

private lemma natDegree_qChromaticPoly_one {W : Type*} [Fintype W] (G : SimpleGraph W) :
    (qChromaticPoly G (fun _ ↦ 1)).natDegree = Fintype.card W :=
  le_antisymm
    (by simpa using qChromaticPoly_natDegree_le G (lam := fun _ ↦ 1) (fun _ ↦ Nat.one_pos))
    (Polynomial.le_natDegree_of_ne_zero
      (by simpa [qChromaticLeadCoeff_def] using qChromaticLeadCoeff_one_ne_zero G))

/-- Equal unweighted $q$-chromatic polynomials imply equal vertex counts. -/
theorem card_eq_of_qChromaticPoly_one_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (h : qChromaticPoly G₁ (fun _ ↦ 1) = qChromaticPoly G₂ (fun _ ↦ 1)) :
    Fintype.card V₁ = Fintype.card V₂ := by
  rw [← natDegree_qChromaticPoly_one G₁, ← natDegree_qChromaticPoly_one G₂, h]

/-- For nonempty graphs, $c_G^{\mathbf{1}}(q)$ equality iff $p_G(n)$ equality. -/
theorem qChromaticLeadCoeff_one_eq_iff_gPartitionCount_eq {V₁ V₂ : Type*} [Fintype V₁]
    [Fintype V₂] [Nonempty V₁] [Nonempty V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    qChromaticLeadCoeff G₁ (fun _ ↦ 1) = qChromaticLeadCoeff G₂ (fun _ ↦ 1) ↔
      ∀ n : ℕ, gPartitionCount G₁ n = gPartitionCount G₂ n := by
  constructor
  · intro h n; have hcard := card_eq_of_qChromaticLeadCoeff_one_eq G₁ G₂ h
    simp_rw [qChromaticLeadCoeff_one_eq_gPartition, hcard] at h
    have hq2q : (ratFuncQ ^ 2 - ratFuncQ : RatFunc ℚ) ≠ 0 := by
      rw [show ratFuncQ ^ 2 - ratFuncQ = (-ratFuncQ) * (1 - ratFuncQ) by ring]
      exact mul_ne_zero (neg_ne_zero.mpr ratFuncQ_ne_zero)
        (by simpa using one_sub_ratFuncQ_pow_ne_zero (k := 1) Nat.one_pos)
    have hrf : gPartitionRatFunc G₁ = gPartitionRatFunc G₂ := by
      have hinv := congrArg invQ (mul_left_cancel₀ (pow_ne_zero _ hq2q) h)
      rwa [invQ_invQ, invQ_invQ] at hinv
    have hps : gPartitionSeries G₁ = gPartitionSeries G₂ :=
      HahnSeries.ofPowerSeries_injective <| by
        rw [← gPartitionRatFunc_eq_laurentSeries G₁, ← gPartitionRatFunc_eq_laurentSeries G₂, hrf]
    exact Nat.cast_injective <| by
      simpa only [coeff_gPartitionSeries_of_nonempty] using congrArg (PowerSeries.coeff n) hps
  · intro h; have hps : gPartitionSeries G₁ = gPartitionSeries G₂ := by ext n; simp [h n]
    have hrf : gPartitionRatFunc G₁ = gPartitionRatFunc G₂ :=
      ratFuncToLaurentSeries_injective <| by
        dsimp only; simp_rw [gPartitionRatFunc_eq_laurentSeries, hps]
    simp_rw [qChromaticLeadCoeff_one_eq_gPartition,
      card_eq_of_gPartitionSeries_eq G₁ G₂ hps, hrf]

/-- For nonempty graphs, $P_G(q)$ equality iff $X_G(q, q^2, \dots)$ equality. -/
theorem gPartitionSeries_eq_iff_stablePrincipalEval_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Nonempty V₁] [Nonempty V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    gPartitionSeries G₁ = gPartitionSeries G₂ ↔
      stablePrincipalEval G₁ ℚ = stablePrincipalEval G₂ ℚ := by
  rw [gPartitionSeries_eq_stablePrincipalEval, gPartitionSeries_eq_stablePrincipalEval]

/-- For nonempty graphs, $\forall n,\, p_{G_1}(n) = p_{G_2}(n) \iff P_{G_1}(q) = P_{G_2}(q)$. -/
theorem forall_gPartitionCount_eq_iff_gPartitionSeries_eq {V₁ V₂ : Type*} [Fintype V₁]
    [Fintype V₂] [Nonempty V₁] [Nonempty V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (∀ n : ℕ, gPartitionCount G₁ n = gPartitionCount G₂ n) ↔
      gPartitionSeries G₁ = gPartitionSeries G₂ :=
  ⟨fun h ↦ by ext n; simp [h n],
   fun h n ↦ Nat.cast_injective <| by
     simpa only [coeff_gPartitionSeries_of_nonempty] using congrArg (PowerSeries.coeff n) h⟩

/-- For nonempty graphs, $c_G^{\mathbf{1}}(q)$ equality iff $X_G(q, q^2, \dots)$ equality. -/
theorem qChromaticLeadCoeff_one_eq_iff_stablePrincipalEval_eq
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    qChromaticLeadCoeff G₁ (fun _ ↦ 1) = qChromaticLeadCoeff G₂ (fun _ ↦ 1) ↔
      stablePrincipalEval G₁ ℚ = stablePrincipalEval G₂ ℚ := by
  rw [qChromaticLeadCoeff_one_eq_iff_gPartitionCount_eq,
    forall_gPartitionCount_eq_iff_gPartitionSeries_eq,
    gPartitionSeries_eq_iff_stablePrincipalEval_eq]

private lemma qChromaticOneCount_ratFuncQ_eq_algebraMap {V : Type*} [Fintype V]
    (G : SimpleGraph V) (n : ℕ) : qChromaticOneCount G ratFuncQ n =
      algebraMap ℚ[X] (RatFunc ℚ) (qChromaticOneCount G Polynomial.X n) := by
  classical
  rw [qChromaticOneCount_def, qChromaticOneCount_def, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_pow, ← ratFuncQ_def]

private lemma qChromaticOneCount_X_eq_of_qChromaticPoly_one_eq {V₁ V₂ : Type*} [Fintype V₁]
    [Fintype V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (h : qChromaticPoly G₁ (fun _ ↦ 1) = qChromaticPoly G₂ (fun _ ↦ 1)) (k : ℕ) :
    qChromaticOneCount G₁ (Polynomial.X : ℚ[X]) k =
      qChromaticOneCount G₂ (Polynomial.X : ℚ[X]) k := by
  have hev := congrArg (fun p : Polynomial (RatFunc ℚ) ↦ p.eval (ratFuncQInt k)) h
  simp_rw [qChromaticPoly_eval_ratFuncQInt _ fun _ ↦ Nat.one_pos] at hev
  exact RatFunc.algebraMap_injective ℚ <| by
    rw [← qChromaticOneCount_ratFuncQ_eq_algebraMap, ← qChromaticOneCount_ratFuncQ_eq_algebraMap]
    simpa [qChromaticOneCount_def, qChromaticCount_def] using hev

/-- Equality of $\widetilde{\chi}_G^{\mathbf{1}}$ implies equality of $X_G(q, q^2, \dots)$. -/
theorem stablePrincipalEval_eq_of_qChromaticPoly_one_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (h : qChromaticPoly G₁ (fun _ ↦ 1) = qChromaticPoly G₂ (fun _ ↦ 1)) :
    stablePrincipalEval G₁ ℚ = stablePrincipalEval G₂ ℚ := by
  ext k; simp_rw [coeff_stablePrincipalEval_eq_coeff_qChromaticOneCount _ ℚ le_rfl]
  have hps := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℚ))
    (qChromaticOneCount_X_eq_of_qChromaticPoly_one_eq G₁ G₂ h k)
  simp only [qChromaticOneCount_def, map_sum, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_X] at hps
  simpa only [qChromaticOneCount_def] using congrArg (PowerSeries.coeff k) hps

private lemma aeval_principal_chromaticSymm_eq {W : Type*} [Fintype W] (G : SimpleGraph W)
    (n : ℕ) : MvPolynomial.aeval (fun i : Fin n ↦ (Polynomial.X : ℚ[X]) ^ ((i : ℕ) + 1))
      (TauCeti.SymmetricFunction.specialization ℚ n (chromaticSymm ℚ G)) =
      qChromaticOneCount G (Polynomial.X : ℚ[X]) n := by
  rw [specialization_chromaticSymm, chromaticMvPoly_def, qChromaticOneCount_def, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [map_prod, MvPolynomial.aeval_X, Finset.prod_pow_eq_pow_sum]

/-- Equality of $\widetilde{\chi}_G^{\mathbf{1}}$ iff equality of finite principal evaluations. -/
theorem qChromaticPoly_one_eq_iff_forall_eval_principal {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    qChromaticPoly G₁ (fun _ ↦ 1) = qChromaticPoly G₂ (fun _ ↦ 1) ↔
      ∀ n : ℕ, MvPolynomial.aeval (fun i : Fin n ↦ (Polynomial.X : ℚ[X]) ^ ((i : ℕ) + 1))
        (TauCeti.SymmetricFunction.specialization ℚ n (chromaticSymm ℚ G₁)) =
        MvPolynomial.aeval (fun i : Fin n ↦ (Polynomial.X : ℚ[X]) ^ ((i : ℕ) + 1))
          (TauCeti.SymmetricFunction.specialization ℚ n (chromaticSymm ℚ G₂)) := by
  simp_rw [aeval_principal_chromaticSymm_eq]
  refine ⟨fun h n ↦ qChromaticOneCount_X_eq_of_qChromaticPoly_one_eq G₁ G₂ h n, fun h ↦
    eq_of_eval_ratFuncQInt_eq_nat fun n ↦ ?_⟩
  simp_rw [qChromaticPoly_eval_ratFuncQInt _ fun _ ↦ Nat.one_pos]
  have h1 := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) (h n)
  simp_rw [← qChromaticOneCount_ratFuncQ_eq_algebraMap] at h1
  simpa [qChromaticOneCount_def, qChromaticCount_def] using h1

/-- Equality of $X_G$ over $\mathbb{Q}$ implies equality of $\widetilde{\chi}_G^{\mathbf{1}}$. -/
theorem qChromaticPoly_one_eq_of_chromaticSymm_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (h : chromaticSymm ℚ G₁ = chromaticSymm ℚ G₂) :
    qChromaticPoly G₁ (fun _ ↦ 1) = qChromaticPoly G₂ (fun _ ↦ 1) := by
  rw [qChromaticPoly_one_eq_iff_forall_eval_principal]; intro n; rw [h]

/-- Open conjecture: $c_T^{\mathbf{1}}(q)$ distinguishes trees. -/
def LeadingCoeffDistinguishesTrees : Prop :=
  ∀ {d : ℕ} (T₁ T₂ : SimpleGraph (Fin d)), T₁.IsTree → T₂.IsTree →
    qChromaticLeadCoeff T₁ (fun _ ↦ 1) = qChromaticLeadCoeff T₂ (fun _ ↦ 1) → Nonempty (T₁ ≃g T₂)

/-- Definitional unfolding of `LeadingCoeffDistinguishesTrees`. -/
theorem LeadingCoeffDistinguishesTrees_def : LeadingCoeffDistinguishesTrees =
    (∀ {d : ℕ} (T₁ T₂ : SimpleGraph (Fin d)), T₁.IsTree → T₂.IsTree →
      qChromaticLeadCoeff T₁ (fun _ ↦ 1) = qChromaticLeadCoeff T₂ (fun _ ↦ 1) →
      Nonempty (T₁ ≃g T₂)) := by unfold LeadingCoeffDistinguishesTrees; rfl

/-- Open conjecture: the $G$-partition function $p_T(n)$ distinguishes trees. -/
def GPartitionDistinguishesTrees : Prop :=
  ∀ {d : ℕ} (T₁ T₂ : SimpleGraph (Fin d)), T₁.IsTree → T₂.IsTree →
    (∀ n : ℕ, gPartitionCount T₁ n = gPartitionCount T₂ n) → Nonempty (T₁ ≃g T₂)

/-- Definitional unfolding of `GPartitionDistinguishesTrees`. -/
theorem GPartitionDistinguishesTrees_def : GPartitionDistinguishesTrees =
    (∀ {d : ℕ} (T₁ T₂ : SimpleGraph (Fin d)), T₁.IsTree → T₂.IsTree →
      (∀ n : ℕ, gPartitionCount T₁ n = gPartitionCount T₂ n) → Nonempty (T₁ ≃g T₂)) := by
  unfold GPartitionDistinguishesTrees; rfl

/-- Open conjecture: $X_T(q, q^2, q^3, \dots)$ distinguishes trees. -/
def StablePrincipalDistinguishesTrees : Prop :=
  ∀ {d : ℕ} (T₁ T₂ : SimpleGraph (Fin d)), T₁.IsTree → T₂.IsTree →
    stablePrincipalEval T₁ ℚ = stablePrincipalEval T₂ ℚ → Nonempty (T₁ ≃g T₂)

/-- Definitional unfolding of `StablePrincipalDistinguishesTrees`. -/
theorem StablePrincipalDistinguishesTrees_def : StablePrincipalDistinguishesTrees =
    (∀ {d : ℕ} (T₁ T₂ : SimpleGraph (Fin d)), T₁.IsTree → T₂.IsTree →
      stablePrincipalEval T₁ ℚ = stablePrincipalEval T₂ ℚ → Nonempty (T₁ ≃g T₂)) := by
  unfold StablePrincipalDistinguishesTrees; rfl

/-- Open conjecture (Loehr–Warrington): $\widetilde{\chi}_T^{\mathbf{1}}$ distinguishes trees. -/
def PrincipalEvalDistinguishesTrees : Prop :=
  ∀ {d : ℕ} (T₁ T₂ : SimpleGraph (Fin d)), T₁.IsTree → T₂.IsTree →
    qChromaticPoly T₁ (fun _ ↦ 1) = qChromaticPoly T₂ (fun _ ↦ 1) → Nonempty (T₁ ≃g T₂)

/-- Definitional unfolding of `PrincipalEvalDistinguishesTrees`. -/
theorem PrincipalEvalDistinguishesTrees_def : PrincipalEvalDistinguishesTrees =
    (∀ {d : ℕ} (T₁ T₂ : SimpleGraph (Fin d)), T₁.IsTree → T₂.IsTree →
      qChromaticPoly T₁ (fun _ ↦ 1) = qChromaticPoly T₂ (fun _ ↦ 1) → Nonempty (T₁ ≃g T₂)) := by
  unfold PrincipalEvalDistinguishesTrees; rfl

/-- Open conjecture (Stanley's tree conjecture): $X_T$ over $\mathbb{Q}$ distinguishes trees. -/
def ChromaticSymmDistinguishesTrees : Prop :=
  ∀ {d : ℕ} (T₁ T₂ : SimpleGraph (Fin d)), T₁.IsTree → T₂.IsTree →
    chromaticSymm ℚ T₁ = chromaticSymm ℚ T₂ → Nonempty (T₁ ≃g T₂)

/-- Definitional unfolding of `ChromaticSymmDistinguishesTrees`. -/
theorem ChromaticSymmDistinguishesTrees_def : ChromaticSymmDistinguishesTrees =
    (∀ {d : ℕ} (T₁ T₂ : SimpleGraph (Fin d)), T₁.IsTree → T₂.IsTree →
      chromaticSymm ℚ T₁ = chromaticSymm ℚ T₂ → Nonempty (T₁ ≃g T₂)) := by
  unfold ChromaticSymmDistinguishesTrees; rfl

universe u

private lemma distinguishesTrees_iff_forall_types_aux {α : Type*}
    (F₀ : ∀ {d : ℕ}, SimpleGraph (Fin d) → α) (Fᵤ : ∀ {V : Type u} [Fintype V], SimpleGraph V → α)
    (hcongr : ∀ {d : ℕ} {V : Type u} [Fintype V] {T₀ : SimpleGraph (Fin d)} {T : SimpleGraph V},
      T₀ ≃g T → F₀ T₀ = Fᵤ T)
    (hcard : ∀ {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂] (T₁ : SimpleGraph V₁)
      (T₂ : SimpleGraph V₂), T₁.IsTree → T₂.IsTree → Fᵤ T₁ = Fᵤ T₂ →
        Fintype.card V₁ = Fintype.card V₂) : (∀ {d : ℕ} (T₁ T₂ : SimpleGraph (Fin d)),
      T₁.IsTree → T₂.IsTree → F₀ T₁ = F₀ T₂ → Nonempty (T₁ ≃g T₂)) ↔
    (∀ {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂] (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂),
      T₁.IsTree → T₂.IsTree → Fᵤ T₁ = Fᵤ T₂ → Nonempty (T₁ ≃g T₂)) := by
  refine ⟨fun h V₁ V₂ _ _ T₁ T₂ hT₁ hT₂ heq ↦ ?_, fun h d T₁ T₂ hT₁ hT₂ heq ↦ ?_⟩
  · let e₂ := (Fintype.equivFin V₂).trans (finCongr (hcard T₁ T₂ hT₁ hT₂ heq).symm)
    have φ₁ : T₁.comap (Fintype.equivFin V₁).symm ≃g T₁ := ⟨_, fun {_ _} ↦ Iff.rfl⟩
    have φ₂ : T₂.comap e₂.symm ≃g T₂ := ⟨e₂.symm, fun {_ _} ↦ Iff.rfl⟩
    obtain ⟨ψ⟩ := h _ _ (φ₁.isTree_iff.mpr hT₁) (φ₂.isTree_iff.mpr hT₂)
      (by rw [hcongr φ₁, hcongr φ₂, heq]); exact ⟨(φ₁.symm.trans ψ).trans φ₂⟩
  · let u : ULift.{u} (Fin d) ≃ Fin d := Equiv.ulift
    have φ₁ : T₁ ≃g T₁.comap u := ⟨u.symm, fun {_ _} ↦ Iff.rfl⟩
    have φ₂ : T₂ ≃g T₂.comap u := ⟨u.symm, fun {_ _} ↦ Iff.rfl⟩
    obtain ⟨ψ⟩ := h _ _ (φ₁.isTree_iff.mp hT₁) (φ₂.isTree_iff.mp hT₂)
      (by rw [← hcongr φ₁, ← hcongr φ₂, heq]); exact ⟨(φ₁.trans ψ).trans φ₂.symm⟩

/-- Equivalence of `LeadingCoeffDistinguishesTrees` with `Type u` quantification. -/
theorem leadingCoeffDistinguishesTrees_iff_forall_types : LeadingCoeffDistinguishesTrees ↔
    ∀ {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂] (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂),
      T₁.IsTree → T₂.IsTree → qChromaticLeadCoeff T₁ (fun _ ↦ 1) =
        qChromaticLeadCoeff T₂ (fun _ ↦ 1) → Nonempty (T₁ ≃g T₂) :=
  distinguishesTrees_iff_forall_types_aux _ _ (fun φ ↦ qChromaticLeadCoeff_one_congr φ)
    fun T₁ T₂ _ _ ↦ card_eq_of_qChromaticLeadCoeff_one_eq T₁ T₂

/-- Equivalence of `GPartitionDistinguishesTrees` with `Type u` quantification. -/
theorem gPartitionDistinguishesTrees_iff_forall_types : GPartitionDistinguishesTrees ↔
    ∀ {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂] (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂),
      T₁.IsTree → T₂.IsTree → (∀ n : ℕ, gPartitionCount T₁ n = gPartitionCount T₂ n) →
      Nonempty (T₁ ≃g T₂) := by
  simpa [GPartitionDistinguishesTrees_def, funext_iff] using
    distinguishesTrees_iff_forall_types_aux (fun G n ↦ gPartitionCount G n)
      (fun G n ↦ gPartitionCount G n) (fun φ ↦ funext fun n ↦ gPartitionCount_congr φ n)
      fun T₁ T₂ hT₁ hT₂ heq ↦ have : Nonempty _ := hT₁.nonempty; have : Nonempty _ := hT₂.nonempty
        card_eq_of_gPartitionSeries_eq T₁ T₂
          ((forall_gPartitionCount_eq_iff_gPartitionSeries_eq T₁ T₂).mp (congrFun heq))

/-- Equivalence of `StablePrincipalDistinguishesTrees` with `Type u` quantification. -/
theorem stablePrincipalDistinguishesTrees_iff_forall_types : StablePrincipalDistinguishesTrees ↔
    ∀ {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂] (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂),
      T₁.IsTree → T₂.IsTree → stablePrincipalEval T₁ ℚ = stablePrincipalEval T₂ ℚ →
      Nonempty (T₁ ≃g T₂) :=
  distinguishesTrees_iff_forall_types_aux _ _ (fun φ ↦ stablePrincipalEval_congr φ ℚ)
    fun T₁ T₂ _ _ ↦ card_eq_of_stablePrincipalEval_eq T₁ T₂

/-- Equivalence of `PrincipalEvalDistinguishesTrees` with `Type u` quantification. -/
theorem principalEvalDistinguishesTrees_iff_forall_types : PrincipalEvalDistinguishesTrees ↔
    ∀ {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂] (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂),
      T₁.IsTree → T₂.IsTree → qChromaticPoly T₁ (fun _ ↦ 1) = qChromaticPoly T₂ (fun _ ↦ 1) →
      Nonempty (T₁ ≃g T₂) :=
  distinguishesTrees_iff_forall_types_aux _ _ (fun φ ↦ qChromaticPoly_one_congr φ)
    fun T₁ T₂ _ _ ↦ card_eq_of_qChromaticPoly_one_eq T₁ T₂

/-- Equivalence of `ChromaticSymmDistinguishesTrees` with `Type u` quantification. -/
theorem chromaticSymmDistinguishesTrees_iff_forall_types : ChromaticSymmDistinguishesTrees ↔
    ∀ {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂] (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂),
      T₁.IsTree → T₂.IsTree → chromaticSymm ℚ T₁ = chromaticSymm ℚ T₂ → Nonempty (T₁ ≃g T₂) :=
  distinguishesTrees_iff_forall_types_aux _ _ (fun φ ↦ chromaticSymm_congr φ ℚ)
    fun T₁ T₂ _ _ ↦ card_eq_of_chromaticSymm_eq T₁ T₂

/-- Equivalence between `LeadingCoeffDistinguishesTrees` and `GPartitionDistinguishesTrees`. -/
theorem leadingCoeffDistinguishesTrees_iff_gPartitionDistinguishesTrees :
    LeadingCoeffDistinguishesTrees ↔ GPartitionDistinguishesTrees :=
  ⟨fun h _ T₁ T₂ hT₁ hT₂ heq ↦ have : Nonempty _ := hT₁.nonempty
    h T₁ T₂ hT₁ hT₂ ((qChromaticLeadCoeff_one_eq_iff_gPartitionCount_eq T₁ T₂).mpr heq),
   fun h _ T₁ T₂ hT₁ hT₂ heq ↦ have : Nonempty _ := hT₁.nonempty
    h T₁ T₂ hT₁ hT₂ ((qChromaticLeadCoeff_one_eq_iff_gPartitionCount_eq T₁ T₂).mp heq)⟩

/-- Equivalence between `GPartitionDistinguishesTrees` and `StablePrincipalDistinguishesTrees`. -/
theorem gPartitionDistinguishesTrees_iff_stablePrincipalDistinguishesTrees :
    GPartitionDistinguishesTrees ↔ StablePrincipalDistinguishesTrees :=
  ⟨fun h _ T₁ T₂ hT₁ hT₂ heq ↦ have : Nonempty _ := hT₁.nonempty
    h T₁ T₂ hT₁ hT₂ (fun n ↦ (forall_gPartitionCount_eq_iff_gPartitionSeries_eq T₁ T₂).mpr
      ((gPartitionSeries_eq_iff_stablePrincipalEval_eq T₁ T₂).mpr heq) n),
   fun h _ T₁ T₂ hT₁ hT₂ heq ↦ have : Nonempty _ := hT₁.nonempty
    h T₁ T₂ hT₁ hT₂ ((gPartitionSeries_eq_iff_stablePrincipalEval_eq T₁ T₂).mp
      ((forall_gPartitionCount_eq_iff_gPartitionSeries_eq T₁ T₂).mp heq))⟩

/-- `LeadingCoeffDistinguishesTrees` ↔ `StablePrincipalDistinguishesTrees`. -/
theorem leadingCoeffDistinguishesTrees_iff_stablePrincipalDistinguishesTrees :
    LeadingCoeffDistinguishesTrees ↔ StablePrincipalDistinguishesTrees :=
  leadingCoeffDistinguishesTrees_iff_gPartitionDistinguishesTrees.trans
    gPartitionDistinguishesTrees_iff_stablePrincipalDistinguishesTrees

/-- `StablePrincipalDistinguishesTrees` implies `PrincipalEvalDistinguishesTrees`. -/
theorem stablePrincipalDistinguishesTrees_imp_principalEvalDistinguishesTrees :
    StablePrincipalDistinguishesTrees → PrincipalEvalDistinguishesTrees :=
  fun h _ _ _ h1 h2 heq ↦ h _ _ h1 h2 (stablePrincipalEval_eq_of_qChromaticPoly_one_eq _ _ heq)

/-- `PrincipalEvalDistinguishesTrees` implies `ChromaticSymmDistinguishesTrees`. -/
theorem principalEvalDistinguishesTrees_imp_chromaticSymmDistinguishesTrees :
    PrincipalEvalDistinguishesTrees → ChromaticSymmDistinguishesTrees :=
  fun h _ T₁ T₂ h1 h2 heq ↦ h T₁ T₂ h1 h2 (qChromaticPoly_one_eq_of_chromaticSymm_eq T₁ T₂ heq)

end StarUniquenessAndConjectures

end Papers.arxiv_2403_19573
