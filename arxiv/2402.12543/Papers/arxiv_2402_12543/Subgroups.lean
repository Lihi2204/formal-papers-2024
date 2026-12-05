module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Hyčko, "An algorithm for counting
   number of all (normal) fuzzy subgroups in $U_{6n}$", arXiv:2402.12543v1,
   https://arxiv.org/abs/2402.12543v1. Original paper copyright (c) 2024 Marek Hyčko, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12543.GroupU6n

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Classification and Inclusion Laws for Subgroups of $U_{6n}$

This module classifies all subgroups of $U_{6n}$ ($n \ge 1$) and establishes necessary and
sufficient inclusion criteria among them:

- **Canonical subgroup families** (`subgroupA`, `subgroupAB`, `subgroupAB1`, `subgroupAB2`,
  `subgroupABPow`): exact membership, cardinality, and structural characterizations of
  $\langle a^t \rangle$, $\langle a^t, b \rangle$, $\langle a^t b \rangle$, and
  $\langle a^t b^2 \rangle$ for $t \mid 2n$.
- **Subgroup inclusion criteria** (`subgroupNonInclusion_AB_A`,
  `subgroupNonInclusion_divisibility`, `subgroupABPow_le_iff`,
  `subgroupABPow_nonInclusion_repaired`, `subgroupABPow_inclusion_counterexample`): proves the
  non-inclusion laws between $\langle a^t, b \rangle$ and $\langle a^{t'} \rangle$, the
  divisibility obstruction for $\langle a^{t_2} \rangle \le \langle a^{t_1} \rangle$ and
  $\langle a^{t_2}, b \rangle \le \langle a^{t_1}, b \rangle$, a concrete counterexample on
  $U_{12}$ ($n = 2$) showing that the unrestricted power criterion fails when $s \in \{1, 2\}$,
  $t_1$ is even, and $3 \nmid (2n/t_1)$, and the exact necessary-and-sufficient inclusion criterion.
- **Complete subgroup classification** (`SubgroupTag`, `subgroupEquiv`,
  `allSubgroups_classification`): every subgroup of $U_{6n}$ is equal to a unique member of
  the disjoint union of the four canonical families.

## Main declarations

- `Papers.arxiv_2402_12543.U6n.subgroupA`, `Papers.arxiv_2402_12543.U6n.subgroupAB`,
  `Papers.arxiv_2402_12543.U6n.subgroupAB1`, `Papers.arxiv_2402_12543.U6n.subgroupAB2`,
  `Papers.arxiv_2402_12543.U6n.subgroupABPow`.
- `Papers.arxiv_2402_12543.U6n.subgroupNonInclusion_AB_A`,
  `Papers.arxiv_2402_12543.U6n.subgroupNonInclusion_divisibility`,
  `Papers.arxiv_2402_12543.U6n.subgroupABPow_le_iff`,
  `Papers.arxiv_2402_12543.U6n.subgroupABPow_nonInclusion_repaired`,
  `Papers.arxiv_2402_12543.U6n.subgroupABPow_inclusion_counterexample`.
- `Papers.arxiv_2402_12543.U6n.SubgroupTag`, `Papers.arxiv_2402_12543.U6n.subgroupEquiv`,
  `Papers.arxiv_2402_12543.U6n.allSubgroups_classification`.

## Source correspondence

Formalizes Section 1 (Subgroup structure of $U_{6n}$) of Marek Hyčko,
*"An algorithm for counting number of all (normal) fuzzy subgroups in $U_{6n}$"*,
`arXiv:2402.12543v1` (`main.tex`, lines 89–146):
- `\label{lem:subg}`: `subgroupNonInclusion_AB_A`, `subgroupNonInclusion_divisibility`,
  `subgroupABPow_inclusion_counterexample`, `subgroupABPow_nonInclusion_repaired`,
  `subgroupABPow_le_iff`.
- `\label{thm:allsubgroups}`: `allSubgroups_classification`, `subgroupEquiv`.

## Formalization Notes

- In `arXiv:2402.12543v1`, the third part of the subgroup non-inclusion lemma (`\label{lem:subg}`,
  `main.tex:103, 112`) omits the condition $s = 0 \vee \mathrm{Odd}(t_1) \vee 3 \mid (2n/t_1)$.
  When $s \in \{1, 2\}$, $t_1$ is even, and $3 \nmid (2n/t_1)$, we have
  $\langle a^{t_1} b^s \rangle = \langle a^{t_1}, b \rangle$, so $\langle a^{t_2} b^s \rangle \le
  \langle a^{t_1} b^s \rangle$ can hold even when $(a^{t_1} b^s)^{t_2/t_1} \neq a^{t_2} b^s$
  (for example, in $U_{12}$ with $n = 2$, $t_1 = 2$, $t_2 = 4$, $s = 1$, where
  $(a^2 b)^2 = b^2 \neq a^4 b$ yet $(a^2 b)^4 = a^4 b$).
-/

public section

namespace Papers.arxiv_2402_12543

namespace U6n

/-! ### 1. Canonical Subgroup Families $\langle a^t \rangle$, $\langle a^t, b \rangle$,
$\langle a^t b^s \rangle$ -/

/-- The cyclic subgroup $\langle a^t \rangle \le U_{6n}$. -/
@[expose] def subgroupA (n t : ℕ) : Subgroup (U6n n) :=
  Subgroup.closure {(a n) ^ t}

/-- Unfolding equation for `U6n.subgroupA`. -/
theorem subgroupA_def (n t : ℕ) :
    subgroupA n t = Subgroup.closure {(a n) ^ t} :=
  rfl

/-- The metacyclic subgroup $\langle a^t, b \rangle \le U_{6n}$. -/
@[expose] def subgroupAB (n t : ℕ) : Subgroup (U6n n) :=
  Subgroup.closure {(a n) ^ t, b n}

/-- Unfolding equation for `U6n.subgroupAB`. -/
theorem subgroupAB_def (n t : ℕ) :
    subgroupAB n t = Subgroup.closure {(a n) ^ t, b n} :=
  rfl

/-- The cyclic subgroup $\langle a^t b \rangle \le U_{6n}$. -/
@[expose] def subgroupAB1 (n t : ℕ) : Subgroup (U6n n) :=
  Subgroup.closure {(a n) ^ t * b n}

/-- Unfolding equation for `U6n.subgroupAB1`. -/
theorem subgroupAB1_def (n t : ℕ) :
    subgroupAB1 n t = Subgroup.closure {(a n) ^ t * b n} :=
  rfl

/-- The cyclic subgroup $\langle a^t b^2 \rangle \le U_{6n}$. -/
@[expose] def subgroupAB2 (n t : ℕ) : Subgroup (U6n n) :=
  Subgroup.closure {(a n) ^ t * (b n) ^ 2}

/-- Unfolding equation for `U6n.subgroupAB2`. -/
theorem subgroupAB2_def (n t : ℕ) :
    subgroupAB2 n t = Subgroup.closure {(a n) ^ t * (b n) ^ 2} :=
  rfl

/-- Parameterized cyclic subgroup $\langle a^t b^s \rangle \le U_{6n}$ unifying
$\langle a^t \rangle$ ($s = 0$), $\langle a^t b \rangle$ ($s = 1$), and
$\langle a^t b^2 \rangle$ ($s = 2$). -/
@[expose] def subgroupABPow (n t s : ℕ) : Subgroup (U6n n) :=
  Subgroup.closure {(a n) ^ t * (b n) ^ s}

/-- Unfolding equation for `U6n.subgroupABPow`. -/
theorem subgroupABPow_def (n t s : ℕ) :
    subgroupABPow n t s = Subgroup.closure {(a n) ^ t * (b n) ^ s} :=
  rfl

@[simp] lemma subgroupABPow_zero (n t : ℕ) : subgroupABPow n t 0 = subgroupA n t := by
  simp [subgroupABPow, subgroupA]

@[simp] lemma subgroupABPow_one (n t : ℕ) : subgroupABPow n t 1 = subgroupAB1 n t := by
  simp [subgroupABPow, subgroupAB1]

@[simp] lemma subgroupABPow_two (n t : ℕ) : subgroupABPow n t 2 = subgroupAB2 n t := by
  simp [subgroupABPow, subgroupAB2]

@[simp] lemma pow_a_mem_subgroupA (n t : ℕ) : (a n) ^ t ∈ subgroupA n t :=
  Subgroup.subset_closure (Set.mem_singleton _)

@[simp] lemma pow_a_mem_subgroupAB (n t : ℕ) : (a n) ^ t ∈ subgroupAB n t :=
  Subgroup.subset_closure (Set.mem_insert _ _)

@[simp] lemma b_mem_subgroupAB (n t : ℕ) : b n ∈ subgroupAB n t :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

@[simp] lemma gen_mem_subgroupABPow (n t s : ℕ) :
    (a n) ^ t * (b n) ^ s ∈ subgroupABPow n t s :=
  Subgroup.subset_closure (Set.mem_singleton _)

lemma subgroupA_le_subgroupAB (n t : ℕ) : subgroupA n t ≤ subgroupAB n t := by
  rw [subgroupA_def, Subgroup.closure_le, Set.singleton_subset_iff]
  exact pow_a_mem_subgroupAB n t

lemma subgroupABPow_le_subgroupAB (n t s : ℕ) : subgroupABPow n t s ≤ subgroupAB n t := by
  rw [subgroupABPow_def, Subgroup.closure_le, Set.singleton_subset_iff]
  exact mul_mem (pow_a_mem_subgroupAB n t) (pow_mem (b_mem_subgroupAB n t) s)

private def finiteSubgroupOfMulClosed {G : Type*} [Group G] [Finite G]
    (carrier : Set G) (hone : (1 : G) ∈ carrier)
    (hmul : ∀ {x y : G}, x ∈ carrier → y ∈ carrier → x * y ∈ carrier) :
    Subgroup G where
  carrier := carrier
  one_mem' := hone
  mul_mem' := hmul
  inv_mem' := by
    intro x hx
    have hpow : ∀ m : ℕ, x ^ m ∈ carrier := by
      intro m
      induction m with
      | zero => simpa using hone
      | succ k ih => rw [pow_succ]; exact hmul ih hx
    have hord : 0 < orderOf x := orderOf_pos x
    have hinv : x⁻¹ = x ^ (orderOf x - 1) := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
    rw [hinv]
    exact hpow (orderOf x - 1)

private lemma mem_zpowers_eq_pow_of_finite {G : Type*} [Group G] [Finite G] (g x : G) :
    x ∈ Subgroup.closure {g} ↔ ∃ k : ℕ, g ^ k = x := by
  rw [← Subgroup.zpowers_eq_closure, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨z, rfl⟩
    have hord : 0 < orderOf g := orderOf_pos g
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le
      (Int.emod_nonneg z (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hord)))
    refine ⟨m, ?_⟩
    rw [← zpow_natCast, ← hm, zpow_mod_orderOf]
  · rintro ⟨k, rfl⟩
    exact ⟨k, zpow_natCast g k⟩

lemma zmod_mul_eq_iff_of_dvd {m t k₁ k₂ : ℕ} (hm : 0 < m) (ht : t ∣ m)
    (hk₁ : k₁ < m / t) (hk₂ : k₂ < m / t) :
    ((t * k₁ : ℕ) : ZMod m) = ((t * k₂ : ℕ) : ZMod m) ↔ k₁ = k₂ := by
  have ht0 : 0 < t := Nat.pos_of_dvd_of_pos ht hm
  have hmul₁ : t * k₁ < m := by
    calc t * k₁ < t * (m / t) := Nat.mul_lt_mul_of_pos_left hk₁ ht0
      _ = m := Nat.mul_div_cancel' ht
  have hmul₂ : t * k₂ < m := by
    calc t * k₂ < t * (m / t) := Nat.mul_lt_mul_of_pos_left hk₂ ht0
      _ = m := Nat.mul_div_cancel' ht
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hmul₁, ZMod.val_natCast_of_lt hmul₂] at hv
    exact Nat.eq_of_mul_eq_mul_left ht0 hv
  · rintro rfl; rfl

private lemma a_pow_mul_mod (n t m : ℕ) (ht : t ∣ 2 * n) :
    (a n) ^ (t * (m % (2 * n / t))) = (a n) ^ (t * m) := by
  have hm : t * m = (2 * n) * (m / (2 * n / t)) + t * (m % (2 * n / t)) := by
    calc t * m = t * ((2 * n / t) * (m / (2 * n / t)) + m % (2 * n / t)) := by
          rw [Nat.div_add_mod]
      _ = (t * (2 * n / t)) * (m / (2 * n / t)) + t * (m % (2 * n / t)) := by ring
      _ = (2 * n) * (m / (2 * n / t)) + t * (m % (2 * n / t)) := by
          rw [Nat.mul_div_cancel' ht]
  conv_rhs => rw [hm, pow_add, pow_mul, a_pow_two_mul, one_pow, one_mul]

lemma exists_lt_div_of_zmod_mul_eq {m t s : ℕ} (hm : 0 < m) (ht : t ∣ m)
    (h : ∃ z : ℤ, (s : ZMod m) = z * (t : ZMod m)) :
    ∃ k < m / t, ((t * k : ℕ) : ZMod m) = (s : ZMod m) := by
  obtain ⟨z, hz⟩ := h
  have ht0 : 0 < t := Nat.pos_of_dvd_of_pos ht hm
  have hq0 : 0 < m / t := Nat.div_pos (Nat.le_of_dvd hm ht) ht0
  have hdvd_s : t ∣ s := by
    have hzdvd : ((m : ℕ) : ℤ) ∣ (s : ℤ) - z * (t : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hz, sub_self]
    have hts : (t : ℤ) ∣ (s : ℤ) := by
      obtain ⟨c, hc⟩ := hzdvd
      obtain ⟨q, hq⟩ := ht
      have h1 : (s : ℤ) = (t : ℤ) * ((q : ℤ) * c + z) := by
        calc (s : ℤ) = ((s : ℤ) - z * (t : ℤ)) + z * (t : ℤ) := by ring
          _ = (m : ℤ) * c + z * (t : ℤ) := by rw [hc]
          _ = ((t * q : ℕ) : ℤ) * c + z * (t : ℤ) := by rw [hq]
          _ = (t : ℤ) * ((q : ℤ) * c + z) := by push_cast; ring
      exact ⟨_, h1⟩
    exact Int.ofNat_dvd.mp hts
  obtain ⟨r, rfl⟩ := hdvd_s
  refine ⟨r % (m / t), Nat.mod_lt r hq0, ?_⟩
  have hr_eq : t * r = m * (r / (m / t)) + t * (r % (m / t)) := by
    calc t * r = t * ((m / t) * (r / (m / t)) + r % (m / t)) := by rw [Nat.div_add_mod]
      _ = (t * (m / t)) * (r / (m / t)) + t * (r % (m / t)) := by ring
      _ = m * (r / (m / t)) + t * (r % (m / t)) := by rw [Nat.mul_div_cancel' ht]
  rw [hr_eq]
  push_cast
  simp

/-- Exact membership characterization of $\langle a^t \rangle$ when $t \mid 2n$:
`x ∈ subgroupA n t` iff `∃ k < 2 * n / t, x = (a n) ^ (t * k)`. -/
theorem mem_subgroupA_iff (n t : ℕ) [NeZero n] (ht : t ∣ 2 * n) (x : U6n n) :
    x ∈ subgroupA n t ↔ ∃ k < 2 * n / t, x = (a n) ^ (t * k) := by
  have h2n : 0 < 2 * n := Nat.mul_pos two_pos (NeZero.pos n)
  have ht0 : 0 < t := Nat.pos_of_dvd_of_pos ht h2n
  have hq0 : 0 < 2 * n / t := Nat.div_pos (Nat.le_of_dvd h2n ht) ht0
  rw [subgroupA_def, mem_zpowers_eq_pow_of_finite]
  constructor
  · rintro ⟨m, rfl⟩
    refine ⟨m % (2 * n / t), Nat.mod_lt m hq0, ?_⟩
    rw [← pow_mul, ← a_pow_mul_mod n t m ht, pow_mul]
  · rintro ⟨k, _, rfl⟩
    exact ⟨k, (pow_mul (a n) t k).symm⟩

/-- Canonical-coordinate membership in $\langle a^t \rangle$ for $t \mid 2n$:
`(a n) ^ r * (b n) ^ s ∈ subgroupA n t` (for $s < 3$) iff `t ∣ r ∧ s = 0`. -/
theorem canonical_mem_subgroupA_iff (n t r s : ℕ) [NeZero n] (ht : t ∣ 2 * n) (hs : s < 3) :
    (a n) ^ r * (b n) ^ s ∈ subgroupA n t ↔ t ∣ r ∧ s = 0 := by
  have h2n : 0 < 2 * n := Nat.mul_pos two_pos (NeZero.pos n)
  have ht0 : 0 < t := Nat.pos_of_dvd_of_pos ht h2n
  constructor
  · intro hx
    obtain ⟨k, hk, heq⟩ := (mem_subgroupA_iff n t ht _).mp hx
    have htk : t * k < 2 * n := by
      calc t * k < t * (2 * n / t) := Nat.mul_lt_mul_of_pos_left hk ht0
        _ = 2 * n := Nat.mul_div_cancel' ht
    have hmod : (a n) ^ (r % (2 * n)) * (b n) ^ s = (a n) ^ (t * k) * (b n) ^ 0 := by
      rw [pow_zero, mul_one, ← heq]
      conv_rhs => rw [canonical_mod, Nat.mod_eq_of_lt hs]
    obtain ⟨hr_eq, rfl⟩ := (canonical_eq_iff n (Nat.mod_lt r h2n) htk hs (by decide)).mp hmod
    refine ⟨?_, rfl⟩
    rw [← Nat.div_add_mod r (2 * n), hr_eq]
    exact dvd_add (dvd_mul_of_dvd_left ht _) (dvd_mul_right t k)
  · rintro ⟨⟨q, rfl⟩, rfl⟩
    rw [pow_zero, mul_one, pow_mul]
    exact pow_mem (pow_a_mem_subgroupA n t) q

/-- `b n` never belongs to $\langle a^t \rangle$ for any $t \mid 2n$. -/
lemma b_not_mem_subgroupA (n t : ℕ) [NeZero n] (ht : t ∣ 2 * n) :
    b n ∉ subgroupA n t := by
  have h := (canonical_mem_subgroupA_iff n t 0 1 ht (by decide)).not
  simpa using h.mpr (by simp)

/-- Exact membership characterization of $\langle a^t, b \rangle$ when $t \mid 2n$:
`x ∈ subgroupAB n t` iff `∃ k < 2 * n / t, ∃ u < 3, x = (a n) ^ (t * k) * (b n) ^ u`. -/
theorem mem_subgroupAB_iff (n t : ℕ) [NeZero n] (ht : t ∣ 2 * n) (x : U6n n) :
    x ∈ subgroupAB n t ↔ ∃ k < 2 * n / t, ∃ u < 3, x = (a n) ^ (t * k) * (b n) ^ u := by
  have h2n : 0 < 2 * n := Nat.mul_pos two_pos (NeZero.pos n)
  have ht0 : 0 < t := Nat.pos_of_dvd_of_pos ht h2n
  have hq0 : 0 < 2 * n / t := Nat.div_pos (Nat.le_of_dvd h2n ht) ht0
  let H : Subgroup (U6n n) := finiteSubgroupOfMulClosed
    {y : U6n n | ∃ k < 2 * n / t, ∃ u < 3, y = (a n) ^ (t * k) * (b n) ^ u}
    ⟨0, hq0, 0, by decide, by simp⟩
    (by
      rintro y₁ y₂ ⟨k₁, hk₁, u₁, hu₁, rfl⟩ ⟨k₂, hk₂, u₂, hu₂, rfl⟩
      rcases Nat.even_or_odd (t * k₂) with heven | hodd
      · rw [canonical_mul_even n (t * k₁) u₁ (t * k₂) u₂ heven]
        refine ⟨(k₁ + k₂) % (2 * n / t), Nat.mod_lt _ hq0, (u₁ + u₂) % 3, Nat.mod_lt _ (by decide),
          ?_⟩
        rw [← mul_add, ← a_pow_mul_mod n t (k₁ + k₂) ht]
        conv_lhs => rw [b_pow_mod n (u₁ + u₂)]
      · rw [canonical_mul_odd n (t * k₁) u₁ (t * k₂) u₂ hodd]
        refine ⟨(k₁ + k₂) % (2 * n / t), Nat.mod_lt _ hq0, (2 * u₁ + u₂) % 3,
          Nat.mod_lt _ (by decide), ?_⟩
        rw [← mul_add, ← a_pow_mul_mod n t (k₁ + k₂) ht]
        conv_lhs => rw [b_pow_mod n (2 * u₁ + u₂)])
  have heq : subgroupAB n t = H := by
    refine le_antisymm ?_ ?_
    · rw [subgroupAB_def, Subgroup.closure_le]
      intro y hy
      rcases hy with rfl | rfl
      · change ∃ k < 2 * n / t, ∃ u < 3, (a n) ^ t = (a n) ^ (t * k) * (b n) ^ u
        rcases eq_or_lt_of_le (Nat.le_of_dvd h2n ht) with ht2n | htlt
        · refine ⟨0, hq0, 0, by decide, ?_⟩
          rw [ht2n, a_pow_two_mul]
          simp
        · have h1q : 1 < 2 * n / t := by
            by_contra hle
            push Not at hle
            have h2 : 2 * n ≤ t := by
              calc 2 * n = t * (2 * n / t) := (Nat.mul_div_cancel' ht).symm
                _ ≤ t * 1 := Nat.mul_le_mul_left t hle
                _ = t := mul_one t
            omega
          exact ⟨1, h1q, 0, by decide, by simp⟩
      · exact ⟨0, hq0, 1, by decide, by simp⟩
    · intro y ⟨k, _, u, _, hy⟩
      rw [hy]
      exact mul_mem (by rw [pow_mul]; exact pow_mem (pow_a_mem_subgroupAB n t) k)
        (pow_mem (b_mem_subgroupAB n t) u)
  rw [heq]
  rfl

/-- Canonical-coordinate membership in $\langle a^t, b \rangle$ for $t \mid 2n$:
`(a n) ^ r * (b n) ^ s ∈ subgroupAB n t` iff `t ∣ r`. -/
theorem canonical_mem_subgroupAB_iff (n t r s : ℕ) [NeZero n] (ht : t ∣ 2 * n) :
    (a n) ^ r * (b n) ^ s ∈ subgroupAB n t ↔ t ∣ r := by
  have h2n : 0 < 2 * n := Nat.mul_pos two_pos (NeZero.pos n)
  have ht0 : 0 < t := Nat.pos_of_dvd_of_pos ht h2n
  constructor
  · intro hx
    obtain ⟨k, hk, u, hu, heq⟩ := (mem_subgroupAB_iff n t ht _).mp hx
    have htk : t * k < 2 * n := by
      calc t * k < t * (2 * n / t) := Nat.mul_lt_mul_of_pos_left hk ht0
        _ = 2 * n := Nat.mul_div_cancel' ht
    have hmod : (a n) ^ (r % (2 * n)) * (b n) ^ (s % 3) = (a n) ^ (t * k) * (b n) ^ u := by
      rw [← canonical_mod, heq]
    obtain ⟨hr_eq, _⟩ :=
      (canonical_eq_iff n (Nat.mod_lt r h2n) htk (Nat.mod_lt s (by decide)) hu).mp hmod
    rw [← Nat.div_add_mod r (2 * n), hr_eq]
    exact dvd_add (dvd_mul_of_dvd_left ht _) (dvd_mul_right t k)
  · rintro ⟨q, rfl⟩
    rw [pow_mul]
    exact mul_mem (pow_mem (pow_a_mem_subgroupAB n t) q) (pow_mem (b_mem_subgroupAB n t) s)

/-- Order of $\langle a^t \rangle$ when $t \mid 2n$: $|\langle a^t \rangle| = 2n / t$. -/
theorem natCard_subgroupA (n t : ℕ) [NeZero n] (ht : t ∣ 2 * n) :
    Nat.card (subgroupA n t) = 2 * n / t := by
  have h2n : 0 < 2 * n := Nat.mul_pos two_pos (NeZero.pos n)
  have ht0 : 0 < t := Nat.pos_of_dvd_of_pos ht h2n
  let e : Fin (2 * n / t) ≃ subgroupA n t :=
    { toFun := fun k ↦
        ⟨(a n) ^ (t * k.1), (mem_subgroupA_iff n t ht _).mpr ⟨k.1, k.2, rfl⟩⟩
      invFun := fun x ↦
        ⟨Classical.choose ((mem_subgroupA_iff n t ht x.1).mp x.2),
         (Classical.choose_spec ((mem_subgroupA_iff n t ht x.1).mp x.2)).1⟩
      left_inv := fun k ↦ by
        ext
        set m := Classical.choose
          ((mem_subgroupA_iff n t ht ((a n) ^ (t * k.1))).mp
            ((mem_subgroupA_iff n t ht _).mpr ⟨k.1, k.2, rfl⟩))
        have hm := Classical.choose_spec
          ((mem_subgroupA_iff n t ht ((a n) ^ (t * k.1))).mp
            ((mem_subgroupA_iff n t ht _).mpr ⟨k.1, k.2, rfl⟩))
        have hm_lt : t * m < 2 * n := by
          calc t * m < t * (2 * n / t) := Nat.mul_lt_mul_of_pos_left hm.1 ht0
            _ = 2 * n := Nat.mul_div_cancel' ht
        have hk_lt : t * k.1 < 2 * n := by
          calc t * k.1 < t * (2 * n / t) := Nat.mul_lt_mul_of_pos_left k.2 ht0
            _ = 2 * n := Nat.mul_div_cancel' ht
        have hcan : (a n) ^ (t * k.1) * (b n) ^ 0 = (a n) ^ (t * m) * (b n) ^ 0 := by
          simpa using hm.2
        have htm : t * k.1 = t * m :=
          ((canonical_eq_iff n hk_lt hm_lt (by decide) (by decide)).mp hcan).1
        exact (Nat.eq_of_mul_eq_mul_left ht0 htm).symm
      right_inv := fun x ↦ by
        refine Subtype.ext ?_
        exact (Classical.choose_spec ((mem_subgroupA_iff n t ht x.1).mp x.2)).2.symm }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Order of $\langle a^t, b \rangle$ when $t \mid 2n$:
$|\langle a^t, b \rangle| = 3 \cdot (2n / t)$. -/
theorem natCard_subgroupAB (n t : ℕ) [NeZero n] (ht : t ∣ 2 * n) :
    Nat.card (subgroupAB n t) = 3 * (2 * n / t) := by
  have h2n : 0 < 2 * n := Nat.mul_pos two_pos (NeZero.pos n)
  have ht0 : 0 < t := Nat.pos_of_dvd_of_pos ht h2n
  let e : Fin (2 * n / t) × Fin 3 ≃ subgroupAB n t :=
    { toFun := fun p ↦
        ⟨(a n) ^ (t * p.1.1) * (b n) ^ p.2.1,
         (mem_subgroupAB_iff n t ht _).mpr ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩
      invFun := fun x ↦
        let h := (mem_subgroupAB_iff n t ht x.1).mp x.2
        (⟨Classical.choose h, (Classical.choose_spec h).1⟩,
         ⟨Classical.choose (Classical.choose_spec h).2,
          (Classical.choose_spec (Classical.choose_spec h).2).1⟩)
      left_inv := fun ⟨k, u⟩ ↦ by
        set h := (mem_subgroupAB_iff n t ht ((a n) ^ (t * k.1) * (b n) ^ u.1)).mp
          ((mem_subgroupAB_iff n t ht _).mpr ⟨k.1, k.2, u.1, u.2, rfl⟩)
        set m := Classical.choose h
        set v := Classical.choose (Classical.choose_spec h).2
        have hm_lt : t * m < 2 * n := by
          calc t * m < t * (2 * n / t) :=
              Nat.mul_lt_mul_of_pos_left (Classical.choose_spec h).1 ht0
            _ = 2 * n := Nat.mul_div_cancel' ht
        have hk_lt : t * k.1 < 2 * n := by
          calc t * k.1 < t * (2 * n / t) := Nat.mul_lt_mul_of_pos_left k.2 ht0
            _ = 2 * n := Nat.mul_div_cancel' ht
        have hv_lt : v < 3 := (Classical.choose_spec (Classical.choose_spec h).2).1
        have heq : (a n) ^ (t * k.1) * (b n) ^ u.1 = (a n) ^ (t * m) * (b n) ^ v :=
          (Classical.choose_spec (Classical.choose_spec h).2).2
        obtain ⟨htm, huv⟩ := (canonical_eq_iff n hk_lt hm_lt u.2 hv_lt).mp heq
        ext
        · exact (Nat.eq_of_mul_eq_mul_left ht0 htm).symm
        · exact huv.symm
      right_inv := fun x ↦ by
        refine Subtype.ext ?_
        set h := (mem_subgroupAB_iff n t ht x.1).mp x.2
        exact (Classical.choose_spec (Classical.choose_spec h).2).2.symm }
  rw [Nat.card_congr e.symm, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- Membership and power characterization of $\langle a^t b^s \rangle$ when $t \mid 2n$ and
$t$ is odd: `x ∈ subgroupABPow n t s` iff `∃ k < 2 * n / t, ((a n)^t * (b n)^s)^k = x`. -/
theorem mem_subgroupABPow_of_odd (n t s : ℕ) [NeZero n] (ht : t ∣ 2 * n) (htodd : Odd t)
    (x : U6n n) :
    x ∈ subgroupABPow n t s ↔
      ∃ k < 2 * n / t, ((a n) ^ t * (b n) ^ s) ^ k = x := by
  have h2n : 0 < 2 * n := Nat.mul_pos two_pos (NeZero.pos n)
  have ht0 : 0 < t := Nat.pos_of_dvd_of_pos ht h2n
  have hq_even : Even (2 * n / t) := by
    have h2 : 2 ∣ 2 * n := dvd_mul_right 2 n
    rw [← Nat.mul_div_cancel' ht] at h2
    exact even_iff_two_dvd.mpr ((Nat.Coprime.dvd_of_dvd_mul_left
      (by simpa [Nat.coprime_two_left] using htodd) h2))
  have hpow_period : ((a n) ^ t * (b n) ^ s) ^ (2 * n / t) = 1 := by
    rw [canonical_pow_of_odd_even n t s (2 * n / t) htodd hq_even, Nat.mul_div_cancel' ht,
      Nat.mod_self, pow_zero]
  rw [subgroupABPow_def, mem_zpowers_eq_pow_of_finite]
  constructor
  · rintro ⟨m, rfl⟩
    have hq0 : 0 < 2 * n / t := Nat.div_pos (Nat.le_of_dvd h2n ht) ht0
    refine ⟨m % (2 * n / t), Nat.mod_lt m hq0, ?_⟩
    conv_rhs =>
      rw [← Nat.div_add_mod m (2 * n / t), pow_add, pow_mul, hpow_period, one_pow, one_mul]
  · rintro ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩

/-- Order of $\langle a^t b^s \rangle$ when $t \mid 2n$ and $t$ is odd:
$|\langle a^t b^s \rangle| = 2n / t$. -/
theorem natCard_subgroupABPow_of_odd (n t s : ℕ) [NeZero n] (ht : t ∣ 2 * n)
    (htodd : Odd t) :
    Nat.card (subgroupABPow n t s) = 2 * n / t := by
  have h2n : 0 < 2 * n := Nat.mul_pos two_pos (NeZero.pos n)
  let e : Fin (2 * n / t) ≃ subgroupABPow n t s :=
    { toFun := fun k ↦
        ⟨((a n) ^ t * (b n) ^ s) ^ k.1,
         (mem_subgroupABPow_of_odd n t s ht htodd _).mpr ⟨k.1, k.2, rfl⟩⟩
      invFun := fun x ↦
        ⟨Classical.choose ((mem_subgroupABPow_of_odd n t s ht htodd x.1).mp x.2),
         (Classical.choose_spec ((mem_subgroupABPow_of_odd n t s ht htodd x.1).mp x.2)).1⟩
      left_inv := fun k ↦ by
        ext
        set m := Classical.choose
          ((mem_subgroupABPow_of_odd n t s ht htodd (((a n) ^ t * (b n) ^ s) ^ k.1)).mp
            ((mem_subgroupABPow_of_odd n t s ht htodd _).mpr ⟨k.1, k.2, rfl⟩))
        have hm := Classical.choose_spec
          ((mem_subgroupABPow_of_odd n t s ht htodd (((a n) ^ t * (b n) ^ s) ^ k.1)).mp
            ((mem_subgroupABPow_of_odd n t s ht htodd _).mpr ⟨k.1, k.2, rfl⟩))
        have hp :
            projA n (((a n) ^ t * (b n) ^ s) ^ m) = projA n (((a n) ^ t * (b n) ^ s) ^ k.1) :=
          congrArg (projA n) hm.2
        simp only [map_pow, projA_canonical] at hp
        have hadd : (m : ℕ) • (t : ZMod (2 * n)) = (k.1 : ℕ) • (t : ZMod (2 * n)) :=
          Multiplicative.ofAdd.injective hp
        simp only [nsmul_eq_mul, ← Nat.cast_mul, mul_comm _ t] at hadd
        exact (zmod_mul_eq_iff_of_dvd h2n ht hm.1 k.2).mp hadd
      right_inv := fun x ↦ by
        refine Subtype.ext ?_
        exact (Classical.choose_spec
          ((mem_subgroupABPow_of_odd n t s ht htodd x.1).mp x.2)).2 }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Membership characterization of $\langle a^t b^s \rangle$ when $t \mid 2n$, $t$ is even, and
$3 \mid (2n / t)$: `x ∈ subgroupABPow n t s` iff `∃ k < 2 * n / t, ((a n)^t * (b n)^s)^k = x`. -/
theorem mem_subgroupABPow_of_even_dvd (n t s : ℕ) [NeZero n] (ht : t ∣ 2 * n)
    (hteven : Even t) (hdvd3 : 3 ∣ 2 * n / t) (x : U6n n) :
    x ∈ subgroupABPow n t s ↔
      ∃ k < 2 * n / t, ((a n) ^ t * (b n) ^ s) ^ k = x := by
  have h2n : 0 < 2 * n := Nat.mul_pos two_pos (NeZero.pos n)
  have ht0 : 0 < t := Nat.pos_of_dvd_of_pos ht h2n
  have hpow_period : ((a n) ^ t * (b n) ^ s) ^ (2 * n / t) = 1 := by
    rw [canonical_pow_of_even n t s (2 * n / t) hteven, Nat.mul_div_cancel' ht, Nat.mod_self,
      pow_zero, one_mul, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd3 s), pow_zero]
  rw [subgroupABPow_def, mem_zpowers_eq_pow_of_finite]
  constructor
  · rintro ⟨m, rfl⟩
    have hq0 : 0 < 2 * n / t := Nat.div_pos (Nat.le_of_dvd h2n ht) ht0
    refine ⟨m % (2 * n / t), Nat.mod_lt m hq0, ?_⟩
    conv_rhs =>
      rw [← Nat.div_add_mod m (2 * n / t), pow_add, pow_mul, hpow_period, one_pow, one_mul]
  · rintro ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩

/-- Order of $\langle a^t b^s \rangle$ when $t \mid 2n$, $t$ is even, and $3 \mid (2n / t)$:
$|\langle a^t b^s \rangle| = 2n / t$. -/
theorem natCard_subgroupABPow_of_even_dvd (n t s : ℕ) [NeZero n] (ht : t ∣ 2 * n)
    (hteven : Even t) (hdvd3 : 3 ∣ 2 * n / t) :
    Nat.card (subgroupABPow n t s) = 2 * n / t := by
  have h2n : 0 < 2 * n := Nat.mul_pos two_pos (NeZero.pos n)
  let e : Fin (2 * n / t) ≃ subgroupABPow n t s :=
    { toFun := fun k ↦
        ⟨((a n) ^ t * (b n) ^ s) ^ k.1,
         (mem_subgroupABPow_of_even_dvd n t s ht hteven hdvd3 _).mpr ⟨k.1, k.2, rfl⟩⟩
      invFun := fun x ↦
        ⟨Classical.choose ((mem_subgroupABPow_of_even_dvd n t s ht hteven hdvd3 x.1).mp x.2),
         (Classical.choose_spec
           ((mem_subgroupABPow_of_even_dvd n t s ht hteven hdvd3 x.1).mp x.2)).1⟩
      left_inv := fun k ↦ by
        ext
        set m := Classical.choose
          ((mem_subgroupABPow_of_even_dvd n t s ht hteven hdvd3
            (((a n) ^ t * (b n) ^ s) ^ k.1)).mp
            ((mem_subgroupABPow_of_even_dvd n t s ht hteven hdvd3 _).mpr ⟨k.1, k.2, rfl⟩))
        have hm := Classical.choose_spec
          ((mem_subgroupABPow_of_even_dvd n t s ht hteven hdvd3
            (((a n) ^ t * (b n) ^ s) ^ k.1)).mp
            ((mem_subgroupABPow_of_even_dvd n t s ht hteven hdvd3 _).mpr ⟨k.1, k.2, rfl⟩))
        have hp :
            projA n (((a n) ^ t * (b n) ^ s) ^ m) = projA n (((a n) ^ t * (b n) ^ s) ^ k.1) :=
          congrArg (projA n) hm.2
        simp only [map_pow, projA_canonical] at hp
        have hadd : (m : ℕ) • (t : ZMod (2 * n)) = (k.1 : ℕ) • (t : ZMod (2 * n)) :=
          Multiplicative.ofAdd.injective hp
        simp only [nsmul_eq_mul, ← Nat.cast_mul, mul_comm _ t] at hadd
        exact (zmod_mul_eq_iff_of_dvd h2n ht hm.1 k.2).mp hadd
      right_inv := fun x ↦ by
        refine Subtype.ext ?_
        exact (Classical.choose_spec
          ((mem_subgroupABPow_of_even_dvd n t s ht hteven hdvd3 x.1).mp x.2)).2 }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Degenerate collapse of $\langle a^t b^s \rangle$: when $s \in \{1, 2\}$, $t \mid 2n$, $t$ is
even, and $3 \nmid (2n / t)$, we have $\langle a^t b^s \rangle = \langle a^t, b \rangle$. -/
theorem subgroupABPow_eq_subgroupAB_of_even_not_dvd (n t s : ℕ) (ht : t ∣ 2 * n)
    (hteven : Even t) (hs : s = 1 ∨ s = 2) (hndvd3 : ¬ (3 ∣ 2 * n / t)) :
    subgroupABPow n t s = subgroupAB n t := by
  refine le_antisymm (subgroupABPow_le_subgroupAB n t s) ?_
  have hb : b n ∈ subgroupABPow n t s := by
    have hpow : ((a n) ^ t * (b n) ^ s) ^ (2 * n / t) =
        (b n) ^ ((s * (2 * n / t)) % 3) := by
      rw [canonical_pow_of_even n t s (2 * n / t) hteven, Nat.mul_div_cancel' ht, Nat.mod_self,
        pow_zero, one_mul]
    have hmem_pow : (b n) ^ ((s * (2 * n / t)) % 3) ∈ subgroupABPow n t s := by
      rw [← hpow]
      exact pow_mem (gen_mem_subgroupABPow n t s) (2 * n / t)
    have hndvd_prod : ¬ (3 ∣ s * (2 * n / t)) := by
      intro h3
      have hcop : Nat.Coprime 3 s := by rcases hs with rfl | rfl <;> decide
      exact hndvd3 (hcop.dvd_of_dvd_mul_left h3)
    have hmod_lt : (s * (2 * n / t)) % 3 < 3 := Nat.mod_lt _ (by decide)
    have hmod_ne : (s * (2 * n / t)) % 3 ≠ 0 := fun h0 ↦
      hndvd_prod (Nat.dvd_of_mod_eq_zero h0)
    set d := (s * (2 * n / t)) % 3
    interval_cases d
    · exact absurd rfl hmod_ne
    · simpa using hmem_pow
    · have hsq : ((b n) ^ 2) ^ 2 = b n := by
        rw [← pow_mul, (by decide : 2 * 2 = 3 + 1), pow_add, b_pow_three, one_mul, pow_one]
      simpa [hsq] using pow_mem hmem_pow 2
  have ha : (a n) ^ t ∈ subgroupABPow n t s := by
    have hmul : ((a n) ^ t * (b n) ^ s) * ((b n) ^ s)⁻¹ = (a n) ^ t := by group
    rw [← hmul]
    exact mul_mem (gen_mem_subgroupABPow n t s) (inv_mem (pow_mem hb s))
  rw [subgroupAB_def, Subgroup.closure_le]
  intro y hy
  rcases hy with rfl | rfl
  · exact ha
  · exact hb

/-- Trivial subgroup $\langle a^{2n} \rangle = \bot$ in $U_{6n}$. -/
@[simp] theorem subgroupA_two_mul (n : ℕ) : subgroupA n (2 * n) = ⊥ := by
  simp [subgroupA]

/-- Whole group $\langle a^1, b \rangle = \top$ in $U_{6n}$. -/
@[simp] theorem subgroupAB_one (n : ℕ) [NeZero n] : subgroupAB n 1 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨⟨⟨r, _⟩, ⟨s, _⟩⟩, rfl, _⟩ := exists_unique_canonical n x
  exact (canonical_mem_subgroupAB_iff n 1 r s (one_dvd (2 * n))).mpr (one_dvd r)

/-! ### 2. Subgroup Non-Inclusion and Sharp Inclusion Criteria -/

/-- First non-inclusion law: for any $t \in \mathbb{N}$ and divisor $t' \mid 2n$ ($n \ge 1$),
$\langle a^t, b \rangle$ is not a subgroup of $\langle a^{t'} \rangle$. -/
theorem subgroupNonInclusion_AB_A (n t t' : ℕ) [NeZero n] (ht' : t' ∣ 2 * n) :
    ¬ (subgroupAB n t ≤ subgroupA n t') := fun hle ↦
  b_not_mem_subgroupA n t' ht' (hle (b_mem_subgroupAB n t))

/-- Second non-inclusion law: for $t_1 \mid 2n$ and $t_2 \in \mathbb{N}$ ($n \ge 1$), if
$t_1 \nmid t_2$, then $\langle a^{t_2} \rangle \not\le \langle a^{t_1} \rangle$ and
$\langle a^{t_2}, b \rangle \not\le \langle a^{t_1}, b \rangle$. -/
theorem subgroupNonInclusion_divisibility (n t₁ t₂ : ℕ) [NeZero n]
    (ht₁ : t₁ ∣ 2 * n) (hndvd : ¬ (t₁ ∣ t₂)) :
    ¬ (subgroupA n t₂ ≤ subgroupA n t₁) ∧ ¬ (subgroupAB n t₂ ≤ subgroupAB n t₁) := by
  have hab : ¬ (subgroupAB n t₂ ≤ subgroupAB n t₁) := by
    intro hle
    have hmem : (a n) ^ t₂ * (b n) ^ 0 ∈ subgroupAB n t₁ := by
      simpa using hle (pow_a_mem_subgroupAB n t₂)
    exact hndvd ((canonical_mem_subgroupAB_iff n t₁ t₂ 0 ht₁).mp hmem)
  refine ⟨fun hle ↦ hab ?_, hab⟩
  rw [subgroupAB_def, Subgroup.closure_le]
  intro y hy
  rcases hy with rfl | rfl
  · exact subgroupA_le_subgroupAB n t₁ (hle (pow_a_mem_subgroupA n t₂))
  · exact b_mem_subgroupAB n t₁

/-- Counterexample on $U_{12}$ ($n = 2$) to the unrestricted third non-inclusion statement in
`arXiv:2402.12543v1`: for $t_1 = 2$, $t_2 = 4$, $s = 1$, $r = t_2 / t_1 = 2$, all divisibility
hypotheses hold and $(a^2 b)^2 \neq a^4 b$, yet $(a^2 b)^4 = a^4 b \in \langle a^2 b \rangle$ and
$\langle a^4 b \rangle \le \langle a^2 b \rangle$. -/
theorem subgroupABPow_inclusion_counterexample :
    2 ∣ 2 * 2 ∧ 4 ∣ 2 * 2 ∧ 2 ∣ 4 ∧
      ((a 2) ^ 2 * (b 2) ^ 1) ^ (4 / 2) ≠ (a 2) ^ 4 * (b 2) ^ 1 ∧
      ((a 2) ^ 4 * (b 2) ^ 1) ∈ subgroupABPow 2 2 1 ∧
      subgroupABPow 2 4 1 ≤ subgroupABPow 2 2 1 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · have hsq : ((a 2) ^ 2 * (b 2) ^ 1) ^ (4 / 2) = (a 2) ^ 0 * (b 2) ^ 2 := by
      rw [canonical_pow_of_even 2 2 1 (4 / 2) (by decide)]
    have hrhs : (a 2) ^ 4 * (b 2) ^ 1 = (a 2) ^ 0 * (b 2) ^ 1 := by
      rw [canonical_mod 2 4 1]
    rw [hsq, hrhs]
    intro h
    have h21 := ((canonical_eq_iff 2 (by decide) (by decide) (by decide) (by decide)).mp h).2
    omega
  · have hfour : ((a 2) ^ 4 * (b 2) ^ 1) = ((a 2) ^ 2 * (b 2) ^ 1) ^ 4 := by
      rw [canonical_pow_of_even 2 2 1 4 (by decide), canonical_mod 2 4 1]
    rw [hfour]
    exact pow_mem (gen_mem_subgroupABPow 2 2 1) 4
  · rw [subgroupABPow_def, Subgroup.closure_le, Set.singleton_subset_iff]
    have hfour : ((a 2) ^ 4 * (b 2) ^ 1) = ((a 2) ^ 2 * (b 2) ^ 1) ^ 4 := by
      rw [canonical_pow_of_even 2 2 1 4 (by decide), canonical_mod 2 4 1]
    rw [hfour]
    exact pow_mem (gen_mem_subgroupABPow 2 2 1) 4

/-- Exact necessary and sufficient condition for $\langle a^{t_2} b^s \rangle \le
\langle a^{t_1} b^s \rangle$ when $t_1 \mid 2n$ ($n \ge 1$), $t_2 \in \mathbb{N}$, and
$s \in \{0, 1, 2\}$. -/
theorem subgroupABPow_le_iff (n t₁ t₂ s : ℕ) [NeZero n]
    (ht₁ : t₁ ∣ 2 * n) (hs : s < 3) :
    subgroupABPow n t₂ s ≤ subgroupABPow n t₁ s ↔
      t₁ ∣ t₂ ∧
        (((a n) ^ t₁ * (b n) ^ s) ^ (t₂ / t₁) = (a n) ^ t₂ * (b n) ^ s ∨
          (s ≠ 0 ∧ Even t₁ ∧ ¬ (3 ∣ 2 * n / t₁))) := by
  have h2n : 0 < 2 * n := Nat.mul_pos two_pos (NeZero.pos n)
  have ht₁0 : 0 < t₁ := Nat.pos_of_dvd_of_pos ht₁ h2n
  rw [subgroupABPow_def n t₂ s, Subgroup.closure_le, Set.singleton_subset_iff]
  constructor
  · intro hmem
    have hp : projA n ((a n) ^ t₂ * (b n) ^ s) ∈
        (subgroupABPow n t₁ s).map (projA n) :=
      Subgroup.mem_map_of_mem (projA n) hmem
    rw [subgroupABPow_def, MonoidHom.map_closure, Set.image_singleton, projA_canonical,
      projA_canonical, ← Subgroup.zpowers_eq_closure, Subgroup.mem_zpowers_iff] at hp
    have hdvd : t₁ ∣ t₂ := by
      obtain ⟨z, hz⟩ := hp
      have hadd : (t₂ : ZMod (2 * n)) = z * (t₁ : ZMod (2 * n)) := by
        have h1 := Multiplicative.ofAdd.injective hz
        simpa [zsmul_eq_mul] using h1.symm
      obtain ⟨k, _, hk⟩ := exists_lt_div_of_zmod_mul_eq h2n ht₁ ⟨z, hadd⟩
      have hzdvd : ((2 * n : ℕ) : ℤ) ∣ (t₂ : ℤ) - (t₁ * k : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [← Nat.cast_mul, hk, sub_self]
      obtain ⟨c, hc⟩ := hzdvd
      obtain ⟨q, hq⟩ := ht₁
      have h1 : (t₂ : ℤ) = (t₁ : ℤ) * ((q : ℤ) * c + (k : ℤ)) := by
        calc (t₂ : ℤ) = ((t₂ : ℤ) - (t₁ * k : ℤ)) + (t₁ * k : ℤ) := by ring
          _ = ((2 * n : ℕ) : ℤ) * c + (t₁ * k : ℤ) := by rw [hc]
          _ = ((t₁ * q : ℕ) : ℤ) * c + (t₁ * k : ℤ) := by rw [hq]
          _ = (t₁ : ℤ) * ((q : ℤ) * c + (k : ℤ)) := by push_cast; ring
      exact Int.ofNat_dvd.mp ⟨_, h1⟩
    refine ⟨hdvd, ?_⟩
    by_cases hdeg : s ≠ 0 ∧ Even t₁ ∧ ¬ (3 ∣ 2 * n / t₁)
    · exact Or.inr hdeg
    · left
      have hq_period : ((a n) ^ t₁ * (b n) ^ s) ^ (2 * n / t₁) = 1 := by
        interval_cases s
        · rw [pow_zero, mul_one, ← pow_mul, Nat.mul_div_cancel' ht₁, a_pow_two_mul]
        · rcases Nat.even_or_odd t₁ with hteven | htodd
          · have hdvd3 : 3 ∣ 2 * n / t₁ := by tauto
            rw [canonical_pow_of_even n t₁ 1 (2 * n / t₁) hteven, Nat.mul_div_cancel' ht₁,
              Nat.mod_self, pow_zero, one_mul, one_mul, Nat.mod_eq_zero_of_dvd hdvd3, pow_zero]
          · have hq_even : Even (2 * n / t₁) := by
              have h2 : 2 ∣ 2 * n := dvd_mul_right 2 n
              rw [← Nat.mul_div_cancel' ht₁] at h2
              exact even_iff_two_dvd.mpr ((Nat.Coprime.dvd_of_dvd_mul_left
                (by simpa [Nat.coprime_two_left] using htodd) h2))
            rw [canonical_pow_of_odd_even n t₁ 1 (2 * n / t₁) htodd hq_even,
              Nat.mul_div_cancel' ht₁, Nat.mod_self, pow_zero]
        · rcases Nat.even_or_odd t₁ with hteven | htodd
          · have hdvd3 : 3 ∣ 2 * n / t₁ := by tauto
            rw [canonical_pow_of_even n t₁ 2 (2 * n / t₁) hteven, Nat.mul_div_cancel' ht₁,
              Nat.mod_self, pow_zero, one_mul,
              Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd3 2), pow_zero]
          · have hq_even : Even (2 * n / t₁) := by
              have h2 : 2 ∣ 2 * n := dvd_mul_right 2 n
              rw [← Nat.mul_div_cancel' ht₁] at h2
              exact even_iff_two_dvd.mpr ((Nat.Coprime.dvd_of_dvd_mul_left
                (by simpa [Nat.coprime_two_left] using htodd) h2))
            rw [canonical_pow_of_odd_even n t₁ 2 (2 * n / t₁) htodd hq_even,
              Nat.mul_div_cancel' ht₁, Nat.mod_self, pow_zero]
      obtain ⟨m, hm⟩ := (mem_zpowers_eq_pow_of_finite _ _).mp hmem
      set q := 2 * n / t₁
      have hq0 : 0 < q := Nat.div_pos (Nat.le_of_dvd h2n ht₁) ht₁0
      set k := m % q
      have hk_lt : k < q := Nat.mod_lt m hq0
      have hgk : ((a n) ^ t₁ * (b n) ^ s) ^ k = (a n) ^ t₂ * (b n) ^ s := by
        rw [← hm, ← Nat.div_add_mod m q, pow_add, pow_mul, hq_period, one_pow, one_mul]
      set r := t₂ / t₁
      have htr : t₁ * r = t₂ := Nat.mul_div_cancel' hdvd
      have hp_eq : ((t₁ * k : ℕ) : ZMod (2 * n)) = ((t₁ * (r % q) : ℕ) : ZMod (2 * n)) := by
        have hp' := congrArg (projA n) hgk
        simp only [map_pow, projA_canonical] at hp'
        have h1 := Multiplicative.ofAdd.injective hp'
        have hkr : ((t₁ * k : ℕ) : ZMod (2 * n)) = ((t₁ * r : ℕ) : ZMod (2 * n)) := by
          simpa [nsmul_eq_mul, mul_comm _ (t₁ : ZMod (2 * n)), htr] using h1
        rw [hkr]
        have hr_eq : t₁ * r = (2 * n) * (r / q) + t₁ * (r % q) := by
          calc t₁ * r = t₁ * (q * (r / q) + r % q) := by rw [Nat.div_add_mod]
            _ = (t₁ * q) * (r / q) + t₁ * (r % q) := by ring
            _ = (2 * n) * (r / q) + t₁ * (r % q) := by rw [Nat.mul_div_cancel' ht₁]
        rw [hr_eq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
      have hkr_eq : k = r % q :=
        (zmod_mul_eq_iff_of_dvd h2n ht₁ hk_lt (Nat.mod_lt r hq0)).mp hp_eq
      conv_lhs =>
        rw [← Nat.div_add_mod r q, ← hkr_eq, pow_add, pow_mul, hq_period, one_pow, one_mul]
      exact hgk
  · rintro ⟨hdvd, hpow | ⟨hs0, hteven, hndvd3⟩⟩
    · rw [← hpow]
      exact pow_mem (gen_mem_subgroupABPow n t₁ s) (t₂ / t₁)
    · have hs12 : s = 1 ∨ s = 2 := by omega
      rw [subgroupABPow_eq_subgroupAB_of_even_not_dvd n t₁ s ht₁ hteven hs12 hndvd3]
      obtain ⟨r, hr⟩ := hdvd
      rw [hr, pow_mul]
      exact mul_mem (pow_mem (pow_a_mem_subgroupAB n t₁) r) (pow_mem (b_mem_subgroupAB n t₁) s)

/-- Repaired third subgroup non-inclusion law: for $t_1 \mid 2n$,
$t_2 \in \mathbb{N}$ ($n \ge 1$), and $s \in \{0, 1, 2\}$, if
$(a^{t_1} b^s)^{t_2/t_1} \neq a^{t_2} b^s$ and additionally either $s = 0$, $t_1$ is odd, or
$3 \mid (2n/t_1)$ (which holds for every canonical generator in the classification), then
$\langle a^{t_2} b^s \rangle \not\le \langle a^{t_1} b^s \rangle$. -/
theorem subgroupABPow_nonInclusion_repaired (n t₁ t₂ s : ℕ) [NeZero n]
    (ht₁ : t₁ ∣ 2 * n) (hs : s < 3)
    (hvalid : s = 0 ∨ Odd t₁ ∨ (Even t₁ ∧ (2 * n / t₁) % 3 = 0))
    (hneq : ((a n) ^ t₁ * (b n) ^ s) ^ (t₂ / t₁) ≠ (a n) ^ t₂ * (b n) ^ s) :
    ¬ (subgroupABPow n t₂ s ≤ subgroupABPow n t₁ s) := by
  rw [subgroupABPow_le_iff n t₁ t₂ s ht₁ hs]
  rintro ⟨_, hpow | ⟨hs0, hteven, hndvd3⟩⟩
  · exact hneq hpow
  · rcases hvalid with rfl | htodd | ⟨_, hdvd3⟩
    · exact hs0 rfl
    · exact (Nat.not_even_iff_odd.mpr htodd) hteven
    · exact hndvd3 (Nat.dvd_of_mod_eq_zero hdvd3)

/-! ### 3. Complete Subgroup Classification and Mutual Exclusivity -/

private lemma exists_canon_generator_for_subgroup (n : ℕ) [NeZero n] (H : Subgroup (U6n n)) :
    ∃ t u : ℕ, 1 ≤ t ∧ t ≤ 2 * n ∧ t ∣ 2 * n ∧ u < 3 ∧
      (∀ x ∈ H, ∃ r s : ℕ, r < 2 * n ∧ s < 3 ∧ t ∣ r ∧ x = (a n) ^ r * (b n) ^ s) ∧
      ((a n) ^ t * (b n) ^ u) ∈ H := by
  classical
  have h2n : 0 < 2 * n := Nat.mul_pos two_pos (NeZero.pos n)
  let S : Finset ℕ := (Finset.Icc 1 (2 * n)).filter
    (fun s ↦ ∃ w < 3, (a n) ^ s * (b n) ^ w ∈ H)
  have h2n_mem : 2 * n ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨h2n, le_rfl⟩, ⟨0, by decide, by simp [H.one_mem]⟩⟩
  let t : ℕ := S.min' ⟨2 * n, h2n_mem⟩
  have ht_mem : t ∈ S := Finset.min'_mem S ⟨2 * n, h2n_mem⟩
  have ht_min : ∀ s ∈ S, t ≤ s := fun s hs ↦ Finset.min'_le S s hs
  rcases Finset.mem_filter.mp ht_mem with ⟨ht_icc, u, hu, hg0⟩
  rcases Finset.mem_Icc.mp ht_icc with ⟨ht1, ht2n⟩
  let g₀ : U6n n := (a n) ^ t * (b n) ^ u
  have hg₀_mem : g₀ ∈ H := hg0
  have hdvd_of_mem : ∀ r w : ℕ, (a n) ^ r * (b n) ^ w ∈ H → t ∣ r := by
    intro r w hrw
    by_contra hndvd
    set rem := r % t
    have hrem_pos : 0 < rem := Nat.pos_of_ne_zero (fun h0 ↦
      hndvd (Nat.dvd_of_mod_eq_zero h0))
    have hrem_lt : rem < t := Nat.mod_lt r ht1
    have hrem_lt_2n : rem < 2 * n := lt_of_lt_of_le hrem_lt ht2n
    set q := r / t
    have hprod : ((a n) ^ r * (b n) ^ w) * (g₀ ^ q)⁻¹ ∈ H :=
      mul_mem hrw (inv_mem (pow_mem hg₀_mem q))
    obtain ⟨⟨⟨r', hr'⟩, ⟨w', hw'⟩⟩, hcan, _⟩ :=
      exists_unique_canonical n (((a n) ^ r * (b n) ^ w) * (g₀ ^ q)⁻¹)
    have hr'_eq : r' = rem := by
      have hp := congrArg (projA n) hcan
      rw [map_mul, map_inv, map_pow, projA_canonical, projA_canonical, projA_canonical] at hp
      have hadd : ((r : ZMod (2 * n)) - (q : ℕ) • (t : ZMod (2 * n))) =
          (r' : ZMod (2 * n)) := by
        have h1 := Multiplicative.ofAdd.injective hp
        simpa [sub_eq_add_neg] using h1
      rw [nsmul_eq_mul, ← Nat.cast_mul, mul_comm q t] at hadd
      have hr_eq : r = t * q + rem := (Nat.div_add_mod r t).symm
      have hrem_zmod : (rem : ZMod (2 * n)) = (r' : ZMod (2 * n)) := by
        rw [← hadd]
        conv_rhs => rw [hr_eq]
        push_cast
        ring
      have hv := congrArg ZMod.val hrem_zmod
      rw [ZMod.val_natCast_of_lt hrem_lt_2n, ZMod.val_natCast_of_lt hr'] at hv
      exact hv.symm
    have hrem_mem_S : rem ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hrem_pos, le_of_lt hrem_lt_2n⟩,
       ⟨w', hw', by rw [← hr'_eq, ← hcan]; exact hprod⟩⟩
    exact absurd (ht_min rem hrem_mem_S) (not_le_of_gt hrem_lt)
  have ht_dvd : t ∣ 2 * n := hdvd_of_mem (2 * n) 0 (by simp [H.one_mem])
  refine ⟨t, u, ht1, ht2n, ht_dvd, hu, ?_, hg₀_mem⟩
  intro x hx
  obtain ⟨⟨⟨r, hr⟩, ⟨s, hs⟩⟩, hcan, _⟩ := exists_unique_canonical n x
  exact ⟨r, s, hr, hs, hdvd_of_mem r s (by rw [← hcan]; exact hx), hcan⟩

private lemma eq_of_canonical_mem_subgroup_of_b_not_mem (n : ℕ) (H : Subgroup (U6n n))
    (hb : b n ∉ H) (hb2 : (b n) ^ 2 ∉ H) (r s₁ s₂ : ℕ) (hs₁ : s₁ < 3) (hs₂ : s₂ < 3)
    (h₁ : (a n) ^ r * (b n) ^ s₁ ∈ H) (h₂ : (a n) ^ r * (b n) ^ s₂ ∈ H) : s₁ = s₂ := by
  have hprod : ((a n) ^ r * (b n) ^ s₁)⁻¹ * ((a n) ^ r * (b n) ^ s₂) ∈ H :=
    mul_mem (inv_mem h₁) h₂
  have hsimp : ((a n) ^ r * (b n) ^ s₁)⁻¹ * ((a n) ^ r * (b n) ^ s₂) =
      (b n) ^ ((3 - s₁ + s₂) % 3) := by
    have hb3 : (b n) ^ s₁ * (b n) ^ (3 - s₁) = 1 := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hs₁), b_pow_three]
    have hinv : ((a n) ^ r * (b n) ^ s₁)⁻¹ = (b n) ^ (3 - s₁) * ((a n) ^ r)⁻¹ := by
      rw [inv_eq_iff_mul_eq_one]
      calc ((a n) ^ r * (b n) ^ s₁) * ((b n) ^ (3 - s₁) * ((a n) ^ r)⁻¹)
          = (a n) ^ r * ((b n) ^ s₁ * (b n) ^ (3 - s₁)) * ((a n) ^ r)⁻¹ := by group
        _ = (a n) ^ r * 1 * ((a n) ^ r)⁻¹ := by rw [hb3]
        _ = 1 := by group
    rw [hinv]
    calc ((b n) ^ (3 - s₁) * ((a n) ^ r)⁻¹) * ((a n) ^ r * (b n) ^ s₂)
        = (b n) ^ (3 - s₁) * (((a n) ^ r)⁻¹ * (a n) ^ r) * (b n) ^ s₂ := by group
      _ = (b n) ^ (3 - s₁ + s₂) := by rw [inv_mul_cancel, mul_one, ← pow_add]
      _ = (b n) ^ ((3 - s₁ + s₂) % 3) := b_pow_mod n (3 - s₁ + s₂)
  rw [hsimp] at hprod
  have hd_cases : (3 - s₁ + s₂) % 3 = 0 ∨ (3 - s₁ + s₂) % 3 = 1 ∨
      (3 - s₁ + s₂) % 3 = 2 := by
    omega
  rcases hd_cases with hd | hd | hd <;> rw [hd] at hprod
  · have h3 : 3 ∣ 3 - s₁ + s₂ := Nat.dvd_of_mod_eq_zero hd
    omega
  · exact absurd (by simpa using hprod) hb
  · exact absurd hprod hb2

/-- Every subgroup $H \le U_{6n}$ ($n \ge 1$) belongs to one of the four canonical families of
`U6n`. -/
theorem exists_subgroup_classification (n : ℕ) [NeZero n] (H : Subgroup (U6n n)) :
    (∃ t, 1 ≤ t ∧ t ≤ 2 * n ∧ t ∣ 2 * n ∧ H = subgroupA n t) ∨
    (∃ t, 1 ≤ t ∧ t ≤ 2 * n ∧ t ∣ 2 * n ∧ H = subgroupAB n t) ∨
    (∃ t, 1 ≤ t ∧ t ≤ 2 * n ∧ t ∣ 2 * n ∧
      (Odd t ∨ (Even t ∧ (2 * n / t) % 3 = 0)) ∧ H = subgroupAB1 n t) ∨
    (∃ t, 1 ≤ t ∧ t ≤ 2 * n ∧ t ∣ 2 * n ∧
      (Odd t ∨ (Even t ∧ (2 * n / t) % 3 = 0)) ∧ H = subgroupAB2 n t) := by
  have h2n : 0 < 2 * n := Nat.mul_pos two_pos (NeZero.pos n)
  obtain ⟨t, u, ht1, ht2n, ht_dvd, hu, hdecomp, hg₀⟩ :=
    exists_canon_generator_for_subgroup n H
  by_cases hb : b n ∈ H
  · right; left
    refine ⟨t, ht1, ht2n, ht_dvd, le_antisymm ?_ ?_⟩
    · intro x hx
      obtain ⟨r, s, _, _, htr, rfl⟩ := hdecomp x hx
      exact (canonical_mem_subgroupAB_iff n t r s ht_dvd).mpr htr
    · rw [subgroupAB_def, Subgroup.closure_le]
      intro y hy
      rcases hy with rfl | rfl
      · have ha : (a n) ^ t = ((a n) ^ t * (b n) ^ u) * ((b n) ^ u)⁻¹ := by group
        rw [ha]
        exact mul_mem hg₀ (inv_mem (pow_mem hb u))
      · exact hb
  · have hb2 : (b n) ^ 2 ∉ H := by
      intro hb2
      have hsq : ((b n) ^ 2) ^ 2 = b n := by
        rw [← pow_mul, (by decide : 2 * 2 = 3 + 1), pow_add, b_pow_three, one_mul, pow_one]
      exact hb (hsq ▸ pow_mem hb2 2)
    have hsame_b := eq_of_canonical_mem_subgroup_of_b_not_mem n H hb hb2
    rcases eq_or_lt_of_le ht2n with rfl | htlt
    · have hu0 : u = 0 := by
        interval_cases u
        · rfl
        · exact absurd (by simpa using hg₀) hb
        · exact absurd (by simpa using hg₀) hb2
      subst hu0
      left
      refine ⟨2 * n, h2n, le_rfl, dvd_refl (2 * n), le_antisymm ?_ (by simp)⟩
      intro x hx
      obtain ⟨r, s, hr, hs, h2nr, rfl⟩ := hdecomp x hx
      have hr0 : r = 0 := Nat.eq_zero_of_dvd_of_lt h2nr hr
      subst hr0
      have hs0 : s = 0 := hsame_b 0 s 0 hs (by decide) hx (by simp [H.one_mem])
      subst hs0
      simp
    · rcases Nat.eq_zero_or_pos u with rfl | hupos
      · left
        refine ⟨t, ht1, ht2n, ht_dvd, le_antisymm ?_ ?_⟩
        · intro x hx
          obtain ⟨r, s, hr, hs, htr, rfl⟩ := hdecomp x hx
          obtain ⟨k, rfl⟩ := htr
          have ha_mem : (a n) ^ (t * k) * (b n) ^ 0 ∈ H := by
            rw [pow_zero, mul_one, pow_mul]
            exact pow_mem (by simpa using hg₀) k
          have hs0 : s = 0 := hsame_b (t * k) s 0 hs (by decide) hx ha_mem
          subst hs0
          rw [pow_zero, mul_one, pow_mul]
          exact pow_mem (pow_a_mem_subgroupA n t) k
        · rw [subgroupA_def, Subgroup.closure_le, Set.singleton_subset_iff]
          simpa using hg₀
      · have hu12 : u = 1 ∨ u = 2 := by omega
        have hsub_pow : H = subgroupABPow n t u := by
          refine le_antisymm ?_ ?_
          · intro x hx
            obtain ⟨r, s, hr, hs, htr, rfl⟩ := hdecomp x hx
            obtain ⟨k, rfl⟩ := htr
            rcases Nat.even_or_odd t with hteven | htodd
            · have hdvd3 : 3 ∣ 2 * n / t := by
                by_contra hndvd3
                have hmem_ab : b n ∈ subgroupABPow n t u := by
                  rw [subgroupABPow_eq_subgroupAB_of_even_not_dvd n t u ht_dvd hteven hu12
                    hndvd3]
                  exact b_mem_subgroupAB n t
                have hle_H : subgroupABPow n t u ≤ H := by
                  rw [subgroupABPow_def, Subgroup.closure_le, Set.singleton_subset_iff]
                  exact hg₀
                exact absurd (hle_H hmem_ab) hb
              have hmem_pow : ((a n) ^ t * (b n) ^ u) ^ k ∈ H := pow_mem hg₀ k
              rw [canonical_pow_of_even n t u k hteven, Nat.mod_eq_of_lt hr] at hmem_pow
              have hs_eq : s = (u * k) % 3 :=
                hsame_b (t * k) s ((u * k) % 3) hs (Nat.mod_lt _ (by decide)) hx hmem_pow
              have hgen : ((a n) ^ t * (b n) ^ u) ^ k =
                  (a n) ^ (t * k) * (b n) ^ ((u * k) % 3) := by
                rw [canonical_pow_of_even n t u k hteven, Nat.mod_eq_of_lt hr]
              rw [hs_eq, ← hgen]
              exact pow_mem (gen_mem_subgroupABPow n t u) k
            · have hmem_pow : ((a n) ^ t * (b n) ^ u) ^ k ∈ H := pow_mem hg₀ k
              rcases Nat.even_or_odd k with hkeven | hkodd
              · rw [canonical_pow_of_odd_even n t u k htodd hkeven, Nat.mod_eq_of_lt hr] at hmem_pow
                have hs_eq : s = 0 :=
                  hsame_b (t * k) s 0 hs (by decide) hx (by simpa using hmem_pow)
                have hgen : ((a n) ^ t * (b n) ^ u) ^ k = (a n) ^ (t * k) * (b n) ^ 0 := by
                  rw [canonical_pow_of_odd_even n t u k htodd hkeven, Nat.mod_eq_of_lt hr,
                    pow_zero, mul_one]
                rw [hs_eq, ← hgen]
                exact pow_mem (gen_mem_subgroupABPow n t u) k
              · rw [canonical_pow_of_odd_odd n t u k htodd hkodd, Nat.mod_eq_of_lt hr] at hmem_pow
                have hs_eq : s = u := hsame_b (t * k) s u hs hu hx hmem_pow
                have hgen : ((a n) ^ t * (b n) ^ u) ^ k = (a n) ^ (t * k) * (b n) ^ u := by
                  rw [canonical_pow_of_odd_odd n t u k htodd hkodd, Nat.mod_eq_of_lt hr]
                rw [hs_eq, ← hgen]
                exact pow_mem (gen_mem_subgroupABPow n t u) k
          · rw [subgroupABPow_def, Subgroup.closure_le, Set.singleton_subset_iff]
            exact hg₀
        rcases hu12 with rfl | rfl
        · right; right; left
          rcases Nat.even_or_odd t with hteven | htodd
          · have hdvd3 : 3 ∣ 2 * n / t := by
              by_contra hndvd3
              have hb_mem : b n ∈ H := by
                rw [hsub_pow, subgroupABPow_eq_subgroupAB_of_even_not_dvd n t 1 ht_dvd hteven
                  (Or.inl rfl) hndvd3]
                exact b_mem_subgroupAB n t
              exact hb hb_mem
            exact ⟨t, ht1, ht2n, ht_dvd, Or.inr ⟨hteven, Nat.mod_eq_zero_of_dvd hdvd3⟩,
              by simpa using hsub_pow⟩
          · exact ⟨t, ht1, ht2n, ht_dvd, Or.inl htodd, by simpa using hsub_pow⟩
        · right; right; right
          rcases Nat.even_or_odd t with hteven | htodd
          · have hdvd3 : 3 ∣ 2 * n / t := by
              by_contra hndvd3
              have hb_mem : b n ∈ H := by
                rw [hsub_pow, subgroupABPow_eq_subgroupAB_of_even_not_dvd n t 2 ht_dvd hteven
                  (Or.inr rfl) hndvd3]
                exact b_mem_subgroupAB n t
              exact hb hb_mem
            exact ⟨t, ht1, ht2n, ht_dvd, Or.inr ⟨hteven, Nat.mod_eq_zero_of_dvd hdvd3⟩,
              by simpa using hsub_pow⟩
          · exact ⟨t, ht1, ht2n, ht_dvd, Or.inl htodd, by simpa using hsub_pow⟩

lemma div_eq_div_imp_eq {m t₁ t₂ : ℕ} (hm : 0 < m) (ht₁ : t₁ ∣ m) (ht₂ : t₂ ∣ m)
    (hdiv : m / t₁ = m / t₂) : t₁ = t₂ := by
  have h₁ : t₁ * (m / t₁) = m := Nat.mul_div_cancel' ht₁
  have h₂ : t₂ * (m / t₂) = m := Nat.mul_div_cancel' ht₂
  have hpos : 0 < m / t₁ := Nat.div_pos (Nat.le_of_dvd hm ht₁) (Nat.pos_of_dvd_of_pos ht₁ hm)
  rw [← hdiv] at h₂
  exact Nat.eq_of_mul_eq_mul_right hpos (h₁.trans h₂.symm)

lemma natCard_subgroupABPow_valid (n t s : ℕ) [NeZero n] (ht : t ∣ 2 * n)
    (hvalid : Odd t ∨ (Even t ∧ (2 * n / t) % 3 = 0)) :
    Nat.card (subgroupABPow n t s) = 2 * n / t := by
  rcases hvalid with htodd | ⟨hteven, hdvd3⟩
  · exact natCard_subgroupABPow_of_odd n t s ht htodd
  · exact natCard_subgroupABPow_of_even_dvd n t s ht hteven (Nat.dvd_of_mod_eq_zero hdvd3)

lemma mem_subgroupABPow_valid (n t s : ℕ) [NeZero n] (ht : t ∣ 2 * n)
    (hvalid : Odd t ∨ (Even t ∧ (2 * n / t) % 3 = 0)) (x : U6n n) :
    x ∈ subgroupABPow n t s ↔ ∃ k < 2 * n / t, ((a n) ^ t * (b n) ^ s) ^ k = x := by
  rcases hvalid with htodd | ⟨hteven, hdvd3⟩
  · exact mem_subgroupABPow_of_odd n t s ht htodd x
  · exact mem_subgroupABPow_of_even_dvd n t s ht hteven (Nat.dvd_of_mod_eq_zero hdvd3) x

lemma b_not_mem_subgroupABPow_valid (n t s : ℕ) [NeZero n] (ht : t ∣ 2 * n)
    (hvalid : Odd t ∨ (Even t ∧ (2 * n / t) % 3 = 0)) :
    b n ∉ subgroupABPow n t s := by
  have h2n : 0 < 2 * n := Nat.mul_pos two_pos (NeZero.pos n)
  have ht0 : 0 < t := Nat.pos_of_dvd_of_pos ht h2n
  have hq0 : 0 < 2 * n / t := Nat.div_pos (Nat.le_of_dvd h2n ht) ht0
  rw [mem_subgroupABPow_valid n t s ht hvalid]
  rintro ⟨k, hk, heq⟩
  have hp := congrArg (projA n) heq
  simp only [map_pow, projA_canonical, projA_b] at hp
  have hadd : ((t * k : ℕ) : ZMod (2 * n)) = ((t * 0 : ℕ) : ZMod (2 * n)) := by
    have h1 := Multiplicative.ofAdd.injective hp
    simpa [nsmul_eq_mul, mul_comm _ (t : ZMod (2 * n))] using h1
  have hk0 : k = 0 := (zmod_mul_eq_iff_of_dvd h2n ht hk hq0).mp hadd
  subst hk0
  simp only [pow_zero] at heq
  exact b_ne_one n heq.symm

lemma subgroupAB1_ne_subgroupAB2_valid (n t : ℕ) [NeZero n] (ht : t ∣ 2 * n)
    (hvalid : Odd t ∨ (Even t ∧ (2 * n / t) % 3 = 0)) :
    subgroupAB1 n t ≠ subgroupAB2 n t := by
  have h2n : 0 < 2 * n := Nat.mul_pos two_pos (NeZero.pos n)
  have htlt : t < 2 * n := by
    by_contra hge
    have hteq : t = 2 * n := le_antisymm (Nat.le_of_dvd h2n ht) (not_lt.mp hge)
    rcases hvalid with htodd | ⟨_, hdvd3⟩
    · have heven : Even (2 * n) := even_iff_two_dvd.mpr (dvd_mul_right 2 n)
      exact (Nat.not_even_iff_odd.mpr htodd) (hteq ▸ heven)
    · rw [hteq, Nat.div_self h2n] at hdvd3
      omega
  have hq1 : 1 < 2 * n / t := by
    by_contra hle
    push Not at hle
    have h2 : 2 * n ≤ t := by
      calc 2 * n = t * (2 * n / t) := (Nat.mul_div_cancel' ht).symm
        _ ≤ t * 1 := Nat.mul_le_mul_left t hle
        _ = t := mul_one t
    omega
  intro heq
  have hmem : (a n) ^ t * (b n) ^ 2 ∈ subgroupABPow n t 1 := by
    rw [subgroupABPow_one, heq, ← subgroupABPow_two]
    exact gen_mem_subgroupABPow n t 2
  obtain ⟨k, hk, hpow⟩ := (mem_subgroupABPow_valid n t 1 ht hvalid _).mp hmem
  have hp := congrArg (projA n) hpow
  simp only [map_pow, projA_canonical] at hp
  have hadd : ((t * k : ℕ) : ZMod (2 * n)) = ((t * 1 : ℕ) : ZMod (2 * n)) := by
    have h1 := Multiplicative.ofAdd.injective hp
    simpa [nsmul_eq_mul, mul_comm _ (t : ZMod (2 * n))] using h1
  have hk1 : k = 1 := (zmod_mul_eq_iff_of_dvd h2n ht hk hq1).mp hadd
  subst hk1
  have hcanon : (a n) ^ t * (b n) ^ 1 = (a n) ^ t * (b n) ^ 2 := by simpa using hpow
  have h12 := ((canonical_eq_iff n htlt htlt (by decide) (by decide)).mp hcanon).2
  omega

/-- Canonical index type for the mutually exclusive subgroups of $U_{6n}$:
1. `cyclicA t` representing $\langle a^t \rangle$ for $1 \le t \le 2n$, $t \mid 2n$,
2. `semidirectAB t` representing $\langle a^t, b \rangle$ for $1 \le t \le 2n$, $t \mid 2n$,
3. `cyclicAB1 t` representing $\langle a^t b \rangle$ for $1 \le t \le 2n$, $t \mid 2n$ with
   $t$ odd or ($t$ even and $3 \mid (2n/t)$),
4. `cyclicAB2 t` representing $\langle a^t b^2 \rangle$ under the same condition on $t$. -/
inductive SubgroupTag (n : ℕ) : Type
  | cyclicA (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * n) (hdvd : t ∣ 2 * n)
  | semidirectAB (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * n) (hdvd : t ∣ 2 * n)
  | cyclicAB1 (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * n) (hdvd : t ∣ 2 * n)
      (hvalid : Odd t ∨ (Even t ∧ (2 * n / t) % 3 = 0))
  | cyclicAB2 (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ 2 * n) (hdvd : t ∣ 2 * n)
      (hvalid : Odd t ∨ (Even t ∧ (2 * n / t) % 3 = 0))

/-- Map from canonical subgroup indices `SubgroupTag n` to genuine subgroups of `U6n n`. -/
@[expose] def SubgroupTag.toSubgroup {n : ℕ} : SubgroupTag n → Subgroup (U6n n)
  | .cyclicA t _ _ _ => subgroupA n t
  | .semidirectAB t _ _ _ => subgroupAB n t
  | .cyclicAB1 t _ _ _ _ => subgroupAB1 n t
  | .cyclicAB2 t _ _ _ _ => subgroupAB2 n t

/-- Injectivity (mutual exclusivity) of `SubgroupTag.toSubgroup` on `U6n n` ($n \ge 1$). -/
theorem SubgroupTag.toSubgroup_injective (n : ℕ) [NeZero n] :
    Function.Injective (SubgroupTag.toSubgroup (n := n)) := by
  have h2n : 0 < 2 * n := Nat.mul_pos two_pos (NeZero.pos n)
  have hA_ne_ABPow : ∀ t₁ t₂ s : ℕ, t₁ ∣ 2 * n → t₂ ∣ 2 * n →
      (Odd t₂ ∨ (Even t₂ ∧ (2 * n / t₂) % 3 = 0)) → (s = 1 ∨ s = 2) →
      subgroupA n t₁ ≠ subgroupABPow n t₂ s := by
    intro t₁ t₂ s ht₁ ht₂ hvalid hs heq
    have ht₂lt : t₂ < 2 * n := by
      by_contra hge
      have hteq : t₂ = 2 * n := le_antisymm (Nat.le_of_dvd h2n ht₂) (not_lt.mp hge)
      rcases hvalid with htodd | ⟨_, hdvd3⟩
      · exact (Nat.not_even_iff_odd.mpr htodd)
          (hteq ▸ even_iff_two_dvd.mpr (dvd_mul_right 2 n))
      · rw [hteq, Nat.div_self h2n] at hdvd3
        omega
    have hmem : (a n) ^ t₂ * (b n) ^ s ∈ subgroupA n t₁ := by
      rw [heq]
      exact gen_mem_subgroupABPow n t₂ s
    have hs0 := ((canonical_mem_subgroupA_iff n t₁ t₂ s ht₁ (by omega)).mp hmem).2
    omega
  rintro (⟨t₁, ht₁1, ht₁2, hdvd₁⟩ | ⟨t₁, ht₁1, ht₁2, hdvd₁⟩ |
      ⟨t₁, ht₁1, ht₁2, hdvd₁, hv₁⟩ | ⟨t₁, ht₁1, ht₁2, hdvd₁, hv₁⟩)
    (⟨t₂, ht₂1, ht₂2, hdvd₂⟩ | ⟨t₂, ht₂1, ht₂2, hdvd₂⟩ |
      ⟨t₂, ht₂1, ht₂2, hdvd₂, hv₂⟩ | ⟨t₂, ht₂1, ht₂2, hdvd₂, hv₂⟩) h
  · have hcard : Nat.card (subgroupA n t₁) = Nat.card (subgroupA n t₂) := by
      change Nat.card (SubgroupTag.cyclicA t₁ ht₁1 ht₁2 hdvd₁).toSubgroup =
        Nat.card (SubgroupTag.cyclicA t₂ ht₂1 ht₂2 hdvd₂).toSubgroup
      rw [h]
    rw [natCard_subgroupA n t₁ hdvd₁, natCard_subgroupA n t₂ hdvd₂] at hcard
    obtain rfl := div_eq_div_imp_eq h2n hdvd₁ hdvd₂ hcard
    rfl
  · exact absurd (le_of_eq h.symm) (subgroupNonInclusion_AB_A n t₂ t₁ hdvd₁)
  · exact absurd (by simpa [SubgroupTag.toSubgroup] using h)
      (hA_ne_ABPow t₁ t₂ 1 hdvd₁ hdvd₂ hv₂ (Or.inl rfl))
  · exact absurd (by simpa [SubgroupTag.toSubgroup] using h)
      (hA_ne_ABPow t₁ t₂ 2 hdvd₁ hdvd₂ hv₂ (Or.inr rfl))
  · exact absurd (le_of_eq h) (subgroupNonInclusion_AB_A n t₁ t₂ hdvd₂)
  · have hcard : Nat.card (subgroupAB n t₁) = Nat.card (subgroupAB n t₂) := by
      change Nat.card (SubgroupTag.semidirectAB t₁ ht₁1 ht₁2 hdvd₁).toSubgroup =
        Nat.card (SubgroupTag.semidirectAB t₂ ht₂1 ht₂2 hdvd₂).toSubgroup
      rw [h]
    rw [natCard_subgroupAB n t₁ hdvd₁, natCard_subgroupAB n t₂ hdvd₂] at hcard
    have hdiv : 2 * n / t₁ = 2 * n / t₂ := by omega
    obtain rfl := div_eq_div_imp_eq h2n hdvd₁ hdvd₂ hdiv
    rfl
  · have heq' : subgroupAB n t₁ = subgroupABPow n t₂ 1 := by
      simpa [SubgroupTag.toSubgroup] using h
    have hb : b n ∈ subgroupABPow n t₂ 1 := by
      rw [← heq']
      exact b_mem_subgroupAB n t₁
    exact absurd hb (b_not_mem_subgroupABPow_valid n t₂ 1 hdvd₂ hv₂)
  · have heq' : subgroupAB n t₁ = subgroupABPow n t₂ 2 := by
      simpa [SubgroupTag.toSubgroup] using h
    have hb : b n ∈ subgroupABPow n t₂ 2 := by
      rw [← heq']
      exact b_mem_subgroupAB n t₁
    exact absurd hb (b_not_mem_subgroupABPow_valid n t₂ 2 hdvd₂ hv₂)
  · exact absurd (by simpa [SubgroupTag.toSubgroup] using h.symm)
      (hA_ne_ABPow t₂ t₁ 1 hdvd₂ hdvd₁ hv₁ (Or.inl rfl))
  · have heq' : subgroupABPow n t₁ 1 = subgroupAB n t₂ := by
      simpa [SubgroupTag.toSubgroup] using h
    have hb : b n ∈ subgroupABPow n t₁ 1 := by
      rw [heq']
      exact b_mem_subgroupAB n t₂
    exact absurd hb (b_not_mem_subgroupABPow_valid n t₁ 1 hdvd₁ hv₁)
  · have heq' : subgroupABPow n t₁ 1 = subgroupABPow n t₂ 1 := by
      simpa [SubgroupTag.toSubgroup] using h
    have hcard : Nat.card (subgroupABPow n t₁ 1) = Nat.card (subgroupABPow n t₂ 1) := by
      rw [heq']
    rw [natCard_subgroupABPow_valid n t₁ 1 hdvd₁ hv₁,
      natCard_subgroupABPow_valid n t₂ 1 hdvd₂ hv₂] at hcard
    obtain rfl := div_eq_div_imp_eq h2n hdvd₁ hdvd₂ hcard
    rfl
  · have heq' : subgroupABPow n t₁ 1 = subgroupABPow n t₂ 2 := by
      simpa [SubgroupTag.toSubgroup] using h
    have hcard : Nat.card (subgroupABPow n t₁ 1) = Nat.card (subgroupABPow n t₂ 2) := by
      rw [heq']
    rw [natCard_subgroupABPow_valid n t₁ 1 hdvd₁ hv₁,
      natCard_subgroupABPow_valid n t₂ 2 hdvd₂ hv₂] at hcard
    obtain rfl := div_eq_div_imp_eq h2n hdvd₁ hdvd₂ hcard
    exact absurd (by simpa [SubgroupTag.toSubgroup] using h)
      (subgroupAB1_ne_subgroupAB2_valid n t₁ hdvd₁ hv₁)
  · exact absurd (by simpa [SubgroupTag.toSubgroup] using h.symm)
      (hA_ne_ABPow t₂ t₁ 2 hdvd₂ hdvd₁ hv₁ (Or.inr rfl))
  · have heq' : subgroupABPow n t₁ 2 = subgroupAB n t₂ := by
      simpa [SubgroupTag.toSubgroup] using h
    have hb : b n ∈ subgroupABPow n t₁ 2 := by
      rw [heq']
      exact b_mem_subgroupAB n t₂
    exact absurd hb (b_not_mem_subgroupABPow_valid n t₁ 2 hdvd₁ hv₁)
  · have heq' : subgroupABPow n t₁ 2 = subgroupABPow n t₂ 1 := by
      simpa [SubgroupTag.toSubgroup] using h
    have hcard : Nat.card (subgroupABPow n t₁ 2) = Nat.card (subgroupABPow n t₂ 1) := by
      rw [heq']
    rw [natCard_subgroupABPow_valid n t₁ 2 hdvd₁ hv₁,
      natCard_subgroupABPow_valid n t₂ 1 hdvd₂ hv₂] at hcard
    obtain rfl := div_eq_div_imp_eq h2n hdvd₁ hdvd₂ hcard
    exact absurd (by simpa [SubgroupTag.toSubgroup] using h.symm)
      (subgroupAB1_ne_subgroupAB2_valid n t₁ hdvd₁ hv₁)
  · have heq' : subgroupABPow n t₁ 2 = subgroupABPow n t₂ 2 := by
      simpa [SubgroupTag.toSubgroup] using h
    have hcard : Nat.card (subgroupABPow n t₁ 2) = Nat.card (subgroupABPow n t₂ 2) := by
      rw [heq']
    rw [natCard_subgroupABPow_valid n t₁ 2 hdvd₁ hv₁,
      natCard_subgroupABPow_valid n t₂ 2 hdvd₂ hv₂] at hcard
    obtain rfl := div_eq_div_imp_eq h2n hdvd₁ hdvd₂ hcard
    rfl

/-- Complete classification of all subgroups of $U_{6n}$: every
subgroup $H \le U_{6n}$ ($n \ge 1$) is uniquely represented by an index `s : SubgroupTag n`, i.e.,
`∃! s : SubgroupTag n, s.toSubgroup = H`. -/
theorem allSubgroups_classification (n : ℕ) [NeZero n] (H : Subgroup (U6n n)) :
    ∃! s : SubgroupTag n, s.toSubgroup = H := by
  rcases exists_subgroup_classification n H with
    ⟨t, ht1, ht2, hdvd, rfl⟩ | ⟨t, ht1, ht2, hdvd, rfl⟩ |
    ⟨t, ht1, ht2, hdvd, hv, rfl⟩ | ⟨t, ht1, ht2, hdvd, hv, rfl⟩
  · exact ⟨.cyclicA t ht1 ht2 hdvd, rfl,
      fun s hs ↦ SubgroupTag.toSubgroup_injective n hs⟩
  · exact ⟨.semidirectAB t ht1 ht2 hdvd, rfl,
      fun s hs ↦ SubgroupTag.toSubgroup_injective n hs⟩
  · exact ⟨.cyclicAB1 t ht1 ht2 hdvd hv, rfl,
      fun s hs ↦ SubgroupTag.toSubgroup_injective n hs⟩
  · exact ⟨.cyclicAB2 t ht1 ht2 hdvd hv, rfl,
      fun s hs ↦ SubgroupTag.toSubgroup_injective n hs⟩

/-- Explicit bijection `SubgroupTag n ≃ Subgroup (U6n n)` between canonical subgroup indices and
all subgroups of $U_{6n}$ ($n \ge 1$). -/
@[expose] noncomputable def subgroupEquiv (n : ℕ) [NeZero n] :
    SubgroupTag n ≃ Subgroup (U6n n) :=
  Equiv.ofBijective SubgroupTag.toSubgroup
    ⟨SubgroupTag.toSubgroup_injective n, fun H ↦
      let ⟨s, hs, _⟩ := allSubgroups_classification n H
      ⟨s, hs⟩⟩

@[simp] lemma subgroupEquiv_apply {n : ℕ} [NeZero n] (s : SubgroupTag n) :
    subgroupEquiv n s = s.toSubgroup :=
  rfl

end U6n

end Papers.arxiv_2402_12543

end
