module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Jain, Jiawei Li, Robert Robere,
   Zhiyang Xun, "On Pigeonhole Principles and Ramsey in TFNP", arXiv:2401.12604,
   https://arxiv.org/abs/2401.12604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.Erdos
public import Papers.arxiv_2401_12604.PeckingOrder
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ramsey and Bipartite Ramsey Number Bounds

This module formalizes Section 3 (and the black-box refutation of Conjecture `conj:ramsey-ppp`
from Section 1) of *On Pigeonhole Principles and Ramsey in TFNP* (arXiv:2401.12604):

## Main definitions

* `ramseyNumber`, `IsKRamsey`, `IsBiClique`, `IsBiIndepSet`, `IsKBiRamsey`, `biRamseyNumber`:
  Ramsey and bipartite Ramsey properties and numbers (reusing `SimpleGraph.ramseyNumber` from
  `CslibFrontier`).
* `RamseyOut`, `ramseyRel`, `biRamseyRel`, `ramseyFamily`, `biRamseyFamily`,
  `biRamseyWeakFamily`: the `K-Ramsey` and `K-BiRamsey` query total search problems.
* `GoldbergPapadimitriouConjecture`: the black-box conjecture `ramseyFamily ∈ PPPdt`
  (Conjecture `conj:ramsey-ppp`).

## Main results

* `biRamseyNumber_le_four_pow`: bipartite Ramsey upper bound `R_b(K, K) ≤ 4 ^ K` via discrete
  Jensen / Kővári–Sós–Turán double counting.
* `lt_biRamseyNumber_of_sq_le`: Erdős bipartite Ramsey lower bound `N < R_b(K, K)` for `K ≥ 2`
  and `N ^ 2 ≤ 2 ^ K`.
* `pigeonToRamseyReduction`, `pigeonToBiRamseyReduction`: Lemma `lem:pigeon2ramsey`
  (`main.tex:840`, graph hash product reductions).
* `exists_pigeonToRamsey_of_erdos`, `exists_pigeonToBiRamsey_of_erdos`: Theorem
  `thm:ramseyinstantiated` (`main.tex:310`).
* `ramseyFamily_not_mem_SAPdt`, `biRamseyFamily_not_mem_SAPdt`: Corollary `cor:ramsey-ppp`
  (`main.tex:862`, `Ramsey^{dt}, BiRamsey^{dt} ∉ SAP^{dt}`).
* `ramseyFamily_not_mem_PPPdt`: Theorem `thm:ramsey-pigeon` (`main.tex:283`, refutation of
  `GoldbergPapadimitriouConjecture` in the black-box setting).
* `biRamseyWeakFamily_mem_PAPdt`: Lemma `lem:biramsey-pap` (`main.tex:887`,
  `((n - log n)/2)-BiRamsey ∈ PAP^{dt}`).
-/

public section

namespace Papers.arxiv_2401_12604

open Cslib

/-! ### Ramsey and Bipartite Ramsey Numbers -/

/-- Recall the diagonal/off-diagonal Ramsey number `R(s, t)` from `CslibFrontier`. -/
noncomputable abbrev ramseyNumber : ℕ → ℕ → ℕ := SimpleGraph.ramseyNumber

/-- A graph `G` on `Fin N` is `K`-Ramsey if it has neither a `K`-clique nor a `K`-independent set
(Section 2, Definition of `K`-Ramsey). -/
@[expose] def IsKRamsey {N : ℕ} (G : SimpleGraph (Fin N)) (K : ℕ) : Prop :=
  G.CliqueFree K ∧ G.IndepSetFree K

/-- `(U, V)` is an `(s, s)`-biclique in a bipartite graph `E : Fin N → Fin N → Bool`. -/
@[expose] def IsBiClique {N : ℕ} (E : Fin N → Fin N → Bool) (s : ℕ) (U V : Finset (Fin N)) : Prop :=
  U.card = s ∧ V.card = s ∧ ∀ u ∈ U, ∀ v ∈ V, E u v = true

theorem isBiClique_iff {N : ℕ} (E : Fin N → Fin N → Bool) (s : ℕ) (U V : Finset (Fin N)) :
    IsBiClique E s U V ↔ U.card = s ∧ V.card = s ∧ ∀ u ∈ U, ∀ v ∈ V, E u v = true := Iff.rfl

/-- `(U, V)` is a `(t, t)`-bi-independent set in a bipartite graph `E : Fin N → Fin N → Bool`. -/
@[expose] def IsBiIndepSet {N : ℕ} (E : Fin N → Fin N → Bool) (t : ℕ) (U V : Finset (Fin N)) :
    Prop :=
  U.card = t ∧ V.card = t ∧ ∀ u ∈ U, ∀ v ∈ V, E u v = false

theorem isBiIndepSet_iff {N : ℕ} (E : Fin N → Fin N → Bool) (t : ℕ) (U V : Finset (Fin N)) :
    IsBiIndepSet E t U V ↔ U.card = t ∧ V.card = t ∧ ∀ u ∈ U, ∀ v ∈ V, E u v = false := Iff.rfl

/-- A bipartite graph `E` on `(N, N)` vertices is `K`-BiRamsey if it contains neither a `(K, K)`
biclique nor a `(K, K)` bi-independent set. -/
@[expose] def IsKBiRamsey {N : ℕ} (E : Fin N → Fin N → Bool) (K : ℕ) : Prop :=
  (∀ U V, ¬ IsBiClique E K U V) ∧ (∀ U V, ¬ IsBiIndepSet E K U V)

/-- Bipartite Ramsey property at size `N`: every bipartite graph on `(N, N)` vertices has an
`(s, s)`-biclique or a `(t, t)`-bi-independent set. -/
@[expose] def HasBiRamseyProp (s t N : ℕ) : Prop :=
  ∀ E : Fin N → Fin N → Bool,
    (∃ U V, IsBiClique E s U V) ∨ (∃ U V, IsBiIndepSet E t U V)

private theorem descFactorial_mono_left {a b : ℕ} (hab : a ≤ b) (k : ℕ) :
    a.descFactorial k ≤ b.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    exact Nat.mul_le_mul (by omega) ih

/-- Discrete convexity of `x ↦ x.descFactorial k` on `ℕ`: shifting one unit from `b` to `a`
(`a + 1 ≤ b`) cannot increase `a.descFactorial k + b.descFactorial k`. -/
private theorem descFactorial_step_le (k a b : ℕ) (hab : a + 1 ≤ b) :
    (a + 1).descFactorial k + (b - 1).descFactorial k ≤
      a.descFactorial k + b.descFactorial k := by
  cases k with
  | zero => simp
  | succ k =>
    have hpas_all : ∀ x : ℕ, (x + 1).descFactorial (k + 1) =
        x.descFactorial (k + 1) + (k + 1) * x.descFactorial k := by
      intro x
      rw [Nat.descFactorial_eq_factorial_mul_choose (x + 1) (k + 1),
        Nat.descFactorial_eq_factorial_mul_choose x (k + 1),
        Nat.descFactorial_eq_factorial_mul_choose x k,
        Nat.choose_succ_succ, Nat.mul_add, Nat.factorial_succ]
      ring
    have hb1 : b = (b - 1) + 1 := by omega
    have hmono : a.descFactorial k ≤ (b - 1).descFactorial k :=
      descFactorial_mono_left (by omega) k
    have h1 := hpas_all a
    have h2 := hpas_all (b - 1)
    rw [← hb1] at h2
    have hmul : (k + 1) * a.descFactorial k ≤ (k + 1) * (b - 1).descFactorial k :=
      Nat.mul_le_mul_left (k + 1) hmono
    omega

/-- Discrete Jensen inequality on `ℕ` for `x ↦ x.descFactorial k`: if `N * q ≤ ∑ v : Fin N, d v`,
then `N * q.descFactorial k ≤ ∑ v : Fin N, (d v).descFactorial k`. -/
private theorem mul_descFactorial_le_sum {N : ℕ} (k q : ℕ) (d : Fin N → ℕ)
    (hsum : N * q ≤ ∑ v : Fin N, d v) :
    N * q.descFactorial k ≤ ∑ v : Fin N, (d v).descFactorial k := by
  -- Induct on the deficit `∑ v : Fin N, (q - d v)`!
  suffices hgen : ∀ (D : ℕ) (d : Fin N → ℕ),
      (∑ v : Fin N, (q - d v)) = D →
      N * q ≤ ∑ v : Fin N, d v →
      N * q.descFactorial k ≤ ∑ v : Fin N, (d v).descFactorial k from
    hgen _ d rfl hsum
  intro D
  induction D with
  | zero =>
    intro d hD _
    have hall : ∀ v : Fin N, q ≤ d v := by
      intro v
      have h0 : q - d v = 0 :=
        (Finset.sum_eq_zero_iff.mp hD) v (Finset.mem_univ v)
      omega
    calc N * q.descFactorial k = ∑ _v : Fin N, q.descFactorial k := by simp
      _ ≤ ∑ v : Fin N, (d v).descFactorial k :=
          Finset.sum_le_sum fun v _ => descFactorial_mono_left (hall v) k
  | succ D ih =>
    intro d hD hsum
    -- There exists `a` with `d a < q` (since `∑ (q - d v) = D + 1 > 0`).
    have hex_a : ∃ a : Fin N, d a < q := by
      by_contra hno
      push Not at hno
      have h0 : ∑ v : Fin N, (q - d v) = 0 :=
        Finset.sum_eq_zero fun v _ => Nat.sub_eq_zero_of_le (hno v)
      omega
    obtain ⟨a, ha⟩ := hex_a
    -- There exists `b` with `q < d b` (since `∑ d v ≥ N * q` and `d a < q`).
    have hex_b : ∃ b : Fin N, q < d b := by
      by_contra hno
      push Not at hno
      have hlt : ∑ v : Fin N, d v < ∑ _v : Fin N, q :=
        Finset.sum_lt_sum (fun v _ => hno v) ⟨a, Finset.mem_univ a, ha⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
      omega
    obtain ⟨b, hb⟩ := hex_b
    have hab : a ≠ b := fun heq => by subst heq; omega
    let d' : Fin N → ℕ := fun v => if v = a then d a + 1 else if v = b then d b - 1 else d v
    have hD' : ∑ v : Fin N, (q - d' v) = D := by
      have hsplit : ∀ f : Fin N → ℕ,
          ∑ v : Fin N, f v = f a + f b +
            ∑ v ∈ (Finset.univ.erase a).erase b, f v := by
        intro f
        have hba : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
          ← Finset.add_sum_erase (Finset.univ.erase a) f hba]
        ring
      have hrest : ∑ v ∈ (Finset.univ.erase a).erase b, (q - d' v) =
          ∑ v ∈ (Finset.univ.erase a).erase b, (q - d v) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvb : v ≠ b := (Finset.mem_erase.mp hv).1
        have hva : v ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        simp [d', hva, hvb]
      have h1 := hsplit (fun v => q - d' v)
      have h2 := hsplit (fun v => q - d v)
      rw [hrest] at h1
      have hda' : d' a = d a + 1 := by simp [d']
      have hdb' : d' b = d b - 1 := by simp [d', hab.symm]
      rw [hda', hdb'] at h1
      omega
    have hsum' : N * q ≤ ∑ v : Fin N, d' v := by
      have hsplit : ∀ f : Fin N → ℕ,
          ∑ v : Fin N, f v = f a + f b +
            ∑ v ∈ (Finset.univ.erase a).erase b, f v := by
        intro f
        have hba : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
          ← Finset.add_sum_erase (Finset.univ.erase a) f hba]
        ring
      have hrest : ∑ v ∈ (Finset.univ.erase a).erase b, d' v =
          ∑ v ∈ (Finset.univ.erase a).erase b, d v := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvb : v ≠ b := (Finset.mem_erase.mp hv).1
        have hva : v ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        simp [d', hva, hvb]
      have h1 := hsplit d'
      have h2 := hsplit d
      rw [hrest] at h1
      have hda' : d' a = d a + 1 := by simp [d']
      have hdb' : d' b = d b - 1 := by simp [d', hab.symm]
      rw [hda', hdb'] at h1
      omega
    have hih := ih d' hD' hsum'
    have hle_df : ∑ v : Fin N, (d' v).descFactorial k ≤ ∑ v : Fin N, (d v).descFactorial k := by
      have hsplit : ∀ f : Fin N → ℕ,
          ∑ v : Fin N, f v = f a + f b +
            ∑ v ∈ (Finset.univ.erase a).erase b, f v := by
        intro f
        have hba : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
          ← Finset.add_sum_erase (Finset.univ.erase a) f hba]
        ring
      have hrest : ∑ v ∈ (Finset.univ.erase a).erase b, (d' v).descFactorial k =
          ∑ v ∈ (Finset.univ.erase a).erase b, (d v).descFactorial k := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvb : v ≠ b := (Finset.mem_erase.mp hv).1
        have hva : v ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        simp [d', hva, hvb]
      rw [hsplit (fun v => (d' v).descFactorial k), hsplit (fun v => (d v).descFactorial k), hrest]
      have hda' : d' a = d a + 1 := by simp [d']
      have hdb' : d' b = d b - 1 := by simp [d', hab.symm]
      rw [hda', hdb']
      have hstep := descFactorial_step_le k (d a) (d b) (by omega)
      omega
    exact hih.trans hle_df

/-- Kővári–Sós–Turán / double-counting bipartite Ramsey upper bound: for every `K : ℕ`,
every bipartite graph on `N ≥ 4 ^ K` vertices per side contains a `(K, K)`-biclique or a
`(K, K)`-bi-independent set. -/
theorem hasBiRamseyProp_of_four_pow_le {K N : ℕ} (hN : 4 ^ K ≤ N) :
    HasBiRamseyProp K K N := by
  classical
  intro E
  by_cases hK0 : K = 0
  · subst hK0; left; exact ⟨∅, ∅, by simp [IsBiClique]⟩
  by_cases hK1 : K = 1
  · subst hK1
    have hN1 : 0 < N := by omega
    let u₀ : Fin N := ⟨0, hN1⟩
    cases hE : E u₀ u₀
    · right; exact ⟨{u₀}, {u₀}, by simp [IsBiIndepSet, hE]⟩
    · left; exact ⟨{u₀}, {u₀}, by simp [IsBiClique, hE]⟩
  have hK2 : 2 ≤ K := by omega
  -- Helper: if a Boolean predicate `P : Fin N → Fin N → Bool` has at least `N^2 / 2` true entries
  -- (specifically `N * (N / 2) ≤ ∑ v, deg v`), then `P` contains a `(K, K)` monochromatic
  -- rectangle.
  have hmono : ∀ (P : Fin N → Fin N → Bool),
      N * (N / 2) ≤ ∑ v : Fin N, (Finset.univ.filter fun u : Fin N => P u v = true).card →
      ∃ U V : Finset (Fin N), U.card = K ∧ V.card = K ∧ ∀ u ∈ U, ∀ v ∈ V, P u v = true := by
    intro P hsum_deg
    -- Double-count pairs `(U, v)` with `|U| = K` and `∀ u ∈ U, P u v = true`.
    let subsetsK : Finset (Finset (Fin N)) := Finset.univ.powersetCard K
    let degV (v : Fin N) : ℕ := (Finset.univ.filter fun u : Fin N => P u v = true).card
    have hdouble :
        ∑ U ∈ subsetsK, (Finset.univ.filter fun v : Fin N => ∀ u ∈ U, P u v = true).card =
        ∑ v : Fin N, (degV v).choose K := by
      have h1 : ∀ U ∈ subsetsK,
          (Finset.univ.filter fun v : Fin N => ∀ u ∈ U, P u v = true).card =
          ∑ v : Fin N, if ∀ u ∈ U, P u v = true then 1 else 0 := fun U _ => by
        rw [Finset.sum_boole, Nat.cast_id]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]
      have heq : subsetsK.filter (fun U => ∀ u ∈ U, P u v = true) =
          (Finset.univ.filter fun u : Fin N => P u v = true).powersetCard K := by
        ext U
        simp only [subsetsK, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
          true_and]
        constructor
        · rintro ⟨hcard, hall⟩
          exact ⟨fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, hall u hu⟩, hcard⟩
        · rintro ⟨hsub, hcard⟩
          exact ⟨hcard, fun u hu => (Finset.mem_filter.mp (hsub hu)).2⟩
      rw [heq, Finset.card_powersetCard]
    -- Show `K! * ∑_v (degV v).choose K > K! * ((K - 1) * N.choose K)`.
    have hstrict : (K - 1) * N.choose K < ∑ v : Fin N, (degV v).choose K := by
      have hfac_pos : 0 < K.factorial := Nat.factorial_pos K
      suffices hmul : (K - 1) * N.descFactorial K < ∑ v : Fin N, (degV v).descFactorial K by
        have h1 : K.factorial * ((K - 1) * N.choose K) = (K - 1) * N.descFactorial K := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
        have h2 : K.factorial * ∑ v : Fin N, (degV v).choose K =
            ∑ v : Fin N, (degV v).descFactorial K := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ =>
            (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
        nlinarith
      have hjensen : N * (N / 2).descFactorial K ≤ ∑ v : Fin N, (degV v).descFactorial K :=
        mul_descFactorial_le_sum K (N / 2) degV hsum_deg
      -- Key arithmetic bound: `(K - 1) * N.descFactorial K < N * (N / 2).descFactorial K` for `N ≥
      -- 4^K, K ≥ 2`!
      have hkey : (K - 1) * N.descFactorial K < N * (N / 2).descFactorial K := by
        by_cases hK2eq : K = 2
        · subst hK2eq
          have hN16 : 16 ≤ N := by norm_num at hN; exact hN
          simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero]
          have hq : N ≤ 2 * (N / 2) + 1 := by omega
          have hq8 : 8 ≤ N / 2 := by omega
          have hsub : N - 1 < (N / 2 - 1) * (N / 2) := by
            calc N - 1 ≤ 2 * (N / 2) := by omega
              _ < 7 * (N / 2) := by omega
              _ ≤ (N / 2 - 1) * (N / 2) := Nat.mul_le_mul_right _ (by omega)
          have hmul : N * (N - 1) < N * ((N / 2 - 1) * (N / 2)) :=
            Nat.mul_lt_mul_of_pos_left hsub (by omega)
          have hlhs : (2 - 1) * ((N - 1) * N) = N * (N - 1) := by ring
          omega
        · have hK3 : 3 ≤ K := by omega
          -- Prove `3 ^ K * (N / 2).descFactorial K ≥ N.descFactorial K` since `N ≥ 4 ^ K ≥ 16 * K`!
          have h16K : 16 * K ≤ N := by
            have hpow : ∀ m ≥ 3, 16 * m ≤ 4 ^ m := by
              intro m hm
              obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
              induction m' with
              | zero => norm_num
              | succ m' ihm =>
                have : 4 ^ (3 + (m' + 1)) = 4 * 4 ^ (3 + m') := by rw [← Nat.add_assoc, pow_succ']
                omega
            exact (hpow K hK3).trans hN
          have hratio : N.descFactorial K ≤ 3 ^ K * (N / 2).descFactorial K := by
            -- Prove by induction on `j ≤ K` that `N.descFactorial j ≤ 3 ^ j * (N / 2).descFactorial
            -- j`.
            suffices hgen : ∀ j ≤ K, N.descFactorial j ≤ 3 ^ j * (N / 2).descFactorial j from
              hgen K le_rfl
            intro j
            induction j with
            | zero => intro _; simp
            | succ j ihj =>
              intro hjK
              rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ']
              have hfactor : N - j ≤ 3 * (N / 2 - j) := by omega
              have hprev := ihj (by omega)
              calc (N - j) * N.descFactorial j
                  ≤ (3 * (N / 2 - j)) * (3 ^ j * (N / 2).descFactorial j) :=
                    Nat.mul_le_mul hfactor hprev
                _ = 3 * 3 ^ j * ((N / 2 - j) * (N / 2).descFactorial j) := by ring
          -- Also `(K - 1) * 3 ^ K < 4 ^ K ≤ N` for all `K ≥ 3`!
          have h34 : (K - 1) * 3 ^ K < 4 ^ K := by
            have hstep : ∀ m ≥ 3, (m - 1) * 3 ^ m < 4 ^ m := by
              intro m hm
              obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
              induction m' with
              | zero => norm_num
              | succ m' ihm =>
                cases m' with
                | zero => norm_num
                | succ m'' =>
                  have h4 : 4 ^ (3 + (m'' + 2)) = 4 * 4 ^ (3 + (m'' + 1)) := by
                    rw [show 3 + (m'' + 2) = (3 + (m'' + 1)) + 1 by omega, pow_succ']
                  have h3 : 3 ^ (3 + (m'' + 2)) = 3 * 3 ^ (3 + (m'' + 1)) := by
                    rw [show 3 + (m'' + 2) = (3 + (m'' + 1)) + 1 by omega, pow_succ']
                  rw [h4, h3]
                  have hlin : (3 + (m'' + 2) - 1) * 3 ≤ 4 * (3 + (m'' + 1) - 1) := by omega
                  calc (3 + (m'' + 2) - 1) * (3 * 3 ^ (3 + (m'' + 1)))
                      = ((3 + (m'' + 2) - 1) * 3) * 3 ^ (3 + (m'' + 1)) := by ring
                    _ ≤ (4 * (3 + (m'' + 1) - 1)) * 3 ^ (3 + (m'' + 1)) :=
                        Nat.mul_le_mul_right _ hlin
                    _ = 4 * ((3 + (m'' + 1) - 1) * 3 ^ (3 + (m'' + 1))) := by ring
                    _ < 4 * 4 ^ (3 + (m'' + 1)) :=
                        Nat.mul_lt_mul_of_pos_left (ihm (by omega)) (by omega)
            exact hstep K hK3
          have hpos_df : 0 < (N / 2).descFactorial K :=
            Nat.descFactorial_pos.mpr (by omega)
          calc (K - 1) * N.descFactorial K
              ≤ (K - 1) * (3 ^ K * (N / 2).descFactorial K) := Nat.mul_le_mul_left _ hratio
            _ = ((K - 1) * 3 ^ K) * (N / 2).descFactorial K := by ring
            _ < 4 ^ K * (N / 2).descFactorial K := Nat.mul_lt_mul_of_pos_right h34 hpos_df
            _ ≤ N * (N / 2).descFactorial K := Nat.mul_le_mul_right _ hN
      exact lt_of_lt_of_le hkey hjensen
    -- By pigeonhole, some `U ∈ subsetsK` has `|common neighbors| ≥ K`!
    have hcard_sub : subsetsK.card = N.choose K := by
      simp [subsetsK, Finset.card_powersetCard]
    have hsum_gt : ∑ _U ∈ subsetsK, (K - 1) <
        ∑ U ∈ subsetsK, (Finset.univ.filter fun v : Fin N => ∀ u ∈ U, P u v = true).card := by
      rw [hdouble, Finset.sum_const, hcard_sub, smul_eq_mul, Nat.mul_comm]
      exact hstrict
    obtain ⟨U, hUK, hUgt⟩ := Finset.exists_lt_of_sum_lt hsum_gt
    have hUcard : U.card = K := (Finset.mem_powersetCard.mp hUK).2
    have hgeK : K ≤ (Finset.univ.filter fun v : Fin N => ∀ u ∈ U, P u v = true).card := by omega
    obtain ⟨V, hVsub, hVcard⟩ := Finset.exists_subset_card_eq hgeK
    exact ⟨U, V, hUcard, hVcard, fun u hu v hv => (Finset.mem_filter.mp (hVsub hv)).2 u hu⟩
  -- Either `E` or `¬E` has at least `N * (N / 2)` true entries!
  have hsum_compl :
      (∑ v : Fin N, (Finset.univ.filter fun u : Fin N => E u v = true).card) +
      (∑ v : Fin N, (Finset.univ.filter fun u : Fin N => (!E u v) = true).card) = N * N := by
    rw [← Finset.sum_add_distrib]
    have heach : ∀ v : Fin N,
        (Finset.univ.filter fun u : Fin N => E u v = true).card +
        (Finset.univ.filter fun u : Fin N => (!E u v) = true).card = N := by
      intro v
      have hdisj : Disjoint (Finset.univ.filter fun u : Fin N => E u v = true)
          (Finset.univ.filter fun u : Fin N => (!E u v) = true) := by
        rw [Finset.disjoint_left]
        intro u h1 h2
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        rw [e1] at e2; cases e2
      have hunion : (Finset.univ.filter fun u : Fin N => E u v = true) ∪
          (Finset.univ.filter fun u : Fin N => (!E u v) = true) = Finset.univ := by
        ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases E u v <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl fun v _ => heach v]
    simp
  by_cases hhalf : N * (N / 2) ≤
      ∑ v : Fin N, (Finset.univ.filter fun u : Fin N => E u v = true).card
  · left
    obtain ⟨U, V, hU, hV, hall⟩ := hmono E hhalf
    exact ⟨U, V, hU, hV, hall⟩
  · right
    have hhalf' : N * (N / 2) ≤
        ∑ v : Fin N, (Finset.univ.filter fun u : Fin N => (!E u v) = true).card := by
      have : 2 * (N * (N / 2)) ≤ N * N := by
        calc 2 * (N * (N / 2)) = N * (2 * (N / 2)) := by ring
          _ ≤ N * N := Nat.mul_le_mul_left N (by omega)
      omega
    obtain ⟨U, V, hU, hV, hall⟩ := hmono (fun u v => !E u v) hhalf'
    refine ⟨U, V, hU, hV, fun u hu v hv => ?_⟩
    have := hall u hu v hv
    cases h : E u v <;> simp_all

/-- The bipartite Ramsey number `R_b(s, t)` (least `N` such that `HasBiRamseyProp s t N`). -/
noncomputable def biRamseyNumber (s t : ℕ) : ℕ :=
  by
    classical
    exact Nat.find (⟨4 ^ max s t, fun E => by
      rcases hasBiRamseyProp_of_four_pow_le (K := max s t) le_rfl E with
        ⟨U, V, hU, hV, hall⟩ | ⟨U, V, hU, hV, hall⟩
      · left
        obtain ⟨U', hU'sub, hU'card⟩ := Finset.exists_subset_card_eq (show s ≤ U.card by omega)
        obtain ⟨V', hV'sub, hV'card⟩ := Finset.exists_subset_card_eq (show s ≤ V.card by omega)
        exact ⟨U', V', hU'card, hV'card, fun u hu v hv => hall u (hU'sub hu) v (hV'sub hv)⟩
      · right
        obtain ⟨U', hU'sub, hU'card⟩ := Finset.exists_subset_card_eq (show t ≤ U.card by omega)
        obtain ⟨V', hV'sub, hV'card⟩ := Finset.exists_subset_card_eq (show t ≤ V.card by omega)
        exact ⟨U', V', hU'card, hV'card, fun u hu v hv => hall u (hU'sub hu) v (hV'sub hv)⟩⟩ :
      ∃ N, HasBiRamseyProp s t N)

theorem biRamseyNumber_le_four_pow (K : ℕ) : biRamseyNumber K K ≤ 4 ^ K := by
  classical
  unfold biRamseyNumber
  exact Nat.find_min' _ (hasBiRamseyProp_of_four_pow_le le_rfl)

theorem hasBiRamseyProp_of_biRamseyNumber_le {s t N : ℕ} (h : biRamseyNumber s t ≤ N) :
    HasBiRamseyProp s t N := by
  classical
  have hbase : HasBiRamseyProp s t (biRamseyNumber s t) := Nat.find_spec _
  intro E
  let emb : Fin (biRamseyNumber s t) → Fin N := fun i => ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  have hemb_inj : Function.Injective emb := fun _ _ heq =>
    Fin.ext (congrArg (Fin.val (n := N)) heq)
  rcases hbase (fun u v => E (emb u) (emb v)) with ⟨U, V, hU, hV, hall⟩ | ⟨U, V, hU, hV, hall⟩
  · left
    refine ⟨U.image emb, V.image emb, by rw [Finset.card_image_of_injective U hemb_inj, hU],
      by rw [Finset.card_image_of_injective V hemb_inj, hV], fun u hu v hv => ?_⟩
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    exact hall u' hu' v' hv'
  · right
    refine ⟨U.image emb, V.image emb, by rw [Finset.card_image_of_injective U hemb_inj, hU],
      by rw [Finset.card_image_of_injective V hemb_inj, hV], fun u hu v hv => ?_⟩
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    exact hall u' hu' v' hv'

/-- Erdős probabilistic lower bound for bipartite Ramsey numbers: whenever `2 ≤ K` and
`N ^ 2 ≤ 2 ^ K`, there exists a `K`-BiRamsey bipartite graph on `(N, N)` vertices. -/
theorem exists_isKBiRamsey_of_sq_le {N K : ℕ} (hK : 2 ≤ K) (hN : N ^ 2 ≤ 2 ^ K) :
    ∃ E : Fin N → Fin N → Bool, IsKBiRamsey E K := by
  classical
  by_cases hKN : N < K
  · refine ⟨fun _ _ => false, fun U V h => ?_, fun U V h => ?_⟩
    · have hU : U.card = K := h.1
      have hle := U.card_le_univ; simp at hle; omega
    · have hU : U.card = K := h.1
      have hle := U.card_le_univ; simp at hle; omega
  push Not at hKN
  let G := Fin N × Fin N → Bool
  let pairsK := (Finset.univ : Finset (Fin N)).powersetCard K ×ˢ
    (Finset.univ : Finset (Fin N)).powersetCard K
  let badOf (UV : Finset (Fin N) × Finset (Fin N)) (b : Bool) : Finset G :=
    Finset.univ.filter fun E : G => ∀ u ∈ UV.1, ∀ v ∈ UV.2, E (u, v) = b
  have hbad_card : ∀ UV ∈ pairsK, ∀ b : Bool,
      (badOf UV b).card = 2 ^ (N * N - K * K) := by
    intro UV hUV b
    have hU : UV.1.card = K := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hUV).1).2
    have hV : UV.2.card = K := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hUV).2).2
    let S : Finset (Fin N × Fin N) := UV.1 ×ˢ UV.2
    have hScard : S.card = K * K := by rw [Finset.card_product, hU, hV]
    let rest : Finset (Fin N × Fin N) := Finset.univ \ S
    have hrest_card : rest.card = N * N - K * K := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, hScard]
    have hbij : (badOf UV b).card = Fintype.card (rest → Bool) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun E _ x => E x.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro E₁ hE₁ E₂ hE₂ heq
        funext p
        by_cases hp : p ∈ S
        · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
          have h1 := (Finset.mem_filter.mp hE₁).2 p.1 hp1 p.2 hp2
          have h2 := (Finset.mem_filter.mp hE₂).2 p.1 hp1 p.2 hp2
          exact h1.trans h2.symm
        · have hpr : p ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp⟩
          exact congrFun heq ⟨p, hpr⟩
      · intro f _
        let E : G := fun p => if hp : p ∈ S then b else f ⟨p, Finset.mem_sdiff.mpr ⟨by simp, hp⟩⟩
        refine ⟨E, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu v hv => ?_⟩, ?_⟩
        · have hp : (u, v) ∈ S := Finset.mem_product.mpr ⟨hu, hv⟩
          simp [E, hp]
        · funext ⟨p, hp⟩
          have hnot : p ∉ S := (Finset.mem_sdiff.mp hp).2
          simp [E, hnot]
    rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hrest_card]
  let allBad : Finset G := pairsK.biUnion (fun UV => badOf UV true ∪ badOf UV false)
  have hK2_le : K * K ≤ N * N := Nat.mul_le_mul hKN hKN
  have h2choose : 2 * (N.choose K) ^ 2 < 2 ^ (K * K) := by
    have hfac : 2 ≤ K.factorial := by
      calc 2 = Nat.factorial 2 := by decide
        _ ≤ K.factorial := Nat.factorial_le hK
    have hdesc : 2 * N.choose K ≤ N ^ K := by
      calc 2 * N.choose K ≤ K.factorial * N.choose K := Nat.mul_le_mul_right _ hfac
        _ = N.descFactorial K := (Nat.descFactorial_eq_factorial_mul_choose N K).symm
        _ ≤ N ^ K := Nat.descFactorial_le_pow N K
    have hsq : 4 * (N.choose K) ^ 2 ≤ 2 ^ (K * K) := by
      calc 4 * (N.choose K) ^ 2 = (2 * N.choose K) ^ 2 := by ring
        _ ≤ (N ^ K) ^ 2 := Nat.pow_le_pow_left hdesc 2
        _ = (N ^ 2) ^ K := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ ≤ (2 ^ K) ^ K := Nat.pow_le_pow_left hN K
        _ = 2 ^ (K * K) := (pow_mul 2 K K).symm
    have hpos : 0 < 2 ^ (K * K) := Nat.two_pow_pos _
    omega
  have hallBad_lt : allBad.card < (Finset.univ : Finset G).card := by
    have hcard_pairs : pairsK.card = (N.choose K) ^ 2 := by
      simp [pairsK, Finset.card_product, Finset.card_powersetCard, sq]
    have hle : allBad.card ≤ 2 * (N.choose K) ^ 2 * 2 ^ (N * N - K * K) := by
      calc allBad.card
          ≤ ∑ UV ∈ pairsK, (badOf UV true ∪ badOf UV false).card := Finset.card_biUnion_le
        _ ≤ ∑ UV ∈ pairsK, ((badOf UV true).card + (badOf UV false).card) :=
            Finset.sum_le_sum fun UV _ => Finset.card_union_le _ _
        _ = ∑ _UV ∈ pairsK, (2 * 2 ^ (N * N - K * K)) :=
            Finset.sum_congr rfl fun UV hUV => by
              rw [hbad_card UV hUV true, hbad_card UV hUV false]; ring
        _ = pairsK.card * (2 * 2 ^ (N * N - K * K)) := by simp
        _ = 2 * (N.choose K) ^ 2 * 2 ^ (N * N - K * K) := by rw [hcard_pairs]; ring
    have htot : (Finset.univ : Finset G).card = 2 ^ (N * N) := by
      simp [G, Fintype.card_prod, Fintype.card_fin]
    rw [htot]
    calc allBad.card ≤ 2 * (N.choose K) ^ 2 * 2 ^ (N * N - K * K) := hle
      _ < 2 ^ (K * K) * 2 ^ (N * N - K * K) :=
          Nat.mul_lt_mul_of_pos_right h2choose (Nat.two_pow_pos _)
      _ = 2 ^ (K * K + (N * N - K * K)) := (pow_add 2 _ _).symm
      _ = 2 ^ (N * N) := by rw [Nat.add_sub_cancel' hK2_le]
  obtain ⟨E, _, hEnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hallBad_lt
  refine ⟨fun u v => E (u, v), fun U V hbc => ?_, fun U V hbi => ?_⟩
  · apply hEnot
    refine Finset.mem_biUnion.mpr ⟨(U, V), Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, hbc.1⟩,
       Finset.mem_powersetCard.mpr ⟨Finset.subset_univ V, hbc.2.1⟩⟩,
      Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc.2.2⟩)⟩
  · apply hEnot
    refine Finset.mem_biUnion.mpr ⟨(U, V), Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, hbi.1⟩,
       Finset.mem_powersetCard.mpr ⟨Finset.subset_univ V, hbi.2.1⟩⟩,
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi.2.2⟩)⟩

theorem lt_biRamseyNumber_of_sq_le {N K : ℕ} (hK : 2 ≤ K) (hN : N ^ 2 ≤ 2 ^ K) :
    N < biRamseyNumber K K := by
  by_contra hle
  push Not at hle
  obtain ⟨E, hE⟩ := exists_isKBiRamsey_of_sq_le hK hN
  rcases hasBiRamseyProp_of_biRamseyNumber_le hle E with ⟨U, V, h⟩ | ⟨U, V, h⟩
  · exact hE.1 U V h
  · exact hE.2 U V h


end Papers.arxiv_2401_12604
