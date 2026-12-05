module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Błażej Żmija, "$M$-ary partition
   polynomials", arXiv:2403.07477, https://arxiv.org/abs/2403.07477. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Instances.Int
public import Papers.arxiv_2403_07477.NearDiag

import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow

/-!
# $s_M$-Partitions and Near-Diagonal Stabilization

This module formalizes the $s_M$-partition theory from the end of Section 6 of Błażej Żmija,
"$M$-ary partition polynomials" (`arXiv:2403.07477`): partitions into parts of the form
$M_j - 1$ ($j \ge 1$), their generating series $S_M(x)$ and Euler infinite product, the
stabilization identity $a_M(n - k, n) = s_M(k)$ for $n \ge \frac{k m_1}{m_1 - 1}$, the explicit
sum formula for $s_M(k)$, and the disproof of the printed corollary's misstated index and
shifted sequence $s_{M'}(n)$.

## Main declarations

- `Papers.«arxiv-2403.07477».isSMaryPartition`,
  `Papers.«arxiv-2403.07477».sMaryPartitions`,
  `Papers.«arxiv-2403.07477».sMaryPartCount`: combinatorial $s_M$-partitions of $n$ into parts
  $M_j - 1$ ($j \ge 1$) and their count $s_M(n)$.
- `Papers.«arxiv-2403.07477».sMaryGenFun`, `Papers.«arxiv-2403.07477».sMaryEulerFactor`,
  `Papers.«arxiv-2403.07477».one_sub_mul_sMaryEulerFactor`,
  `Papers.«arxiv-2403.07477».hasProd_sMaryGenFun`: generating series $S_M(x)$ and its Euler
  infinite product $\prod_{j=0}^{\infty} (1 - x^{M_{j+1} - 1})^{-1} = S_M(x)$.
- `Papers.«arxiv-2403.07477».sMaryPartCount_eq_sum`,
  `Papers.«arxiv-2403.07477».maryPartCount_sub_eq_sMaryPartCount`: explicit $M'$-ary sum
  formula for $s_M(k)$ and the corrected stabilization identity $a_M(n - k, n) = s_M(k)$ for
  $k m_1 \le n (m_1 - 1)$.
- `Papers.«arxiv-2403.07477».sMaryCor_counterexample_var_n`, `Papers.«arxiv-2403.07477».M_232`,
  `Papers.«arxiv-2403.07477».sMaryCor_counterexample_tail_seq`: counterexamples refuting both
  parts of the printed corollary $a_M(n - k, n) = s_{M'}(n)$.

## Source correspondence

Source file: `M-ary_partition_polynomials_arxiv.tex`
(`arXiv:2403.07477`, Section 6, lines 1219–1246; `%`-commented lines 1251–1360 are uncompiled):

- $s_M$-partitions and Euler product $S_M(x)$: `isSMaryPartition`, `sMaryPartitions`,
  `sMaryPartCount`, `sMaryGenFun`, `sMaryEulerFactor`, `one_sub_mul_sMaryEulerFactor`,
  `hasProd_sMaryGenFun`.
- Corollary after `\label{Thma(n-k,n)}` (corrected): `sMaryPartCount_eq_sum`,
  `maryPartCount_sub_eq_sMaryPartCount`.

## Formalization notes

In `arXiv:2403.07477` (Section 6, lines 1227–1246), Corollary 6.9 (after Theorem 6.8) states
$a_M(n - k, n) = s_{M'}(n)$ for $n \ge \frac{k m_1}{m_1 - 1}$, and its proof writes
$S_{M'}(x) = F_{M'}(1/x, x^{m_1})$ and
$s_{M'}(n) = \sum_{k / m_1 \le j \le k / (m_1 - 1)} a_{M'}(m_1 j - k, j)$. In fact, substituting
$(t, q) = (1/x, x^{m_1})$ into the Euler product of $F_{M'}(q, t)$ gives
$\prod_{j=0}^{\infty} (1 - x^{m_1 M'_j - 1})^{-1} = \prod_{j=1}^{\infty} (1 - x^{M_j - 1})^{-1}
= S_M(x)$, whose $x^k$ coefficient is $s_M(k)$ rather than $s_{M'}(n)$ or $s_{M'}(k)$. Both
discrepancies are refuted by `sMaryCor_counterexample_var_n` ($M = (1, 2, 2, \dots)$, $k = 1$,
$n = 3$: $a_2(2, 3) = 1 \ne 2 = s_2(3)$) and `sMaryCor_counterexample_tail_seq` ($M_{232} =
(1, 2, 3, 2, \dots)$, $k = 1$, $n = 2$: $a_{M_{232}}(1, 2) = 1 \ne 0 = s_{M_{232}'}(1)$),
and repaired in `maryPartCount_sub_eq_sMaryPartCount` and `sMaryPartCount_eq_sum`.
-/

public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2403_07477

/-! ### $s_M$-Partitions and Their Generating Series -/

/-- A partition `p` of `n` is an $s_M$-partition if every part of `p` has the form $M_j - 1$ for
some $j \ge 1$. -/
def isSMaryPartition (M : MarySeq) {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∀ x ∈ p.parts, ∃ j ≥ 1, M.prod j - 1 = x

/-- Definitional unfolding of `isSMaryPartition`. -/
theorem isSMaryPartition_def (M : MarySeq) {n : ℕ} (p : Nat.Partition n) :
    isSMaryPartition M p ↔ ∀ x ∈ p.parts, ∃ j ≥ 1, M.prod j - 1 = x :=
  Iff.rfl

/-- The finite set of all $s_M$-partitions of $n$. -/
noncomputable def sMaryPartitions (M : MarySeq) (n : ℕ) : Finset (Nat.Partition n) := by
  classical
  exact Finset.univ.filter (isSMaryPartition M)

/-- Membership in `sMaryPartitions M n` is equivalent to `isSMaryPartition M`. -/
@[simp, grind =]
theorem mem_sMaryPartitions_iff (M : MarySeq) {n : ℕ} {p : Nat.Partition n} :
    p ∈ sMaryPartitions M n ↔ isSMaryPartition M p := by
  classical
  simp [sMaryPartitions]

/-- The number $s_M(n)$ of partitions of $n$ into parts of the form $M_j - 1$ ($j \ge 1$). -/
noncomputable def sMaryPartCount (M : MarySeq) (n : ℕ) : ℕ :=
  #(sMaryPartitions M n)

/-- Definitional unfolding of `sMaryPartCount`. -/
theorem sMaryPartCount_def (M : MarySeq) (n : ℕ) :
    sMaryPartCount M n = #(sMaryPartitions M n) :=
  (rfl)

/-- The generating series
$S_M(x) = \sum_{n=0}^{\infty} s_M(n) x^n \in \mathbb{Z}\llbracket x \rrbracket$. -/
noncomputable def sMaryGenFun (M : MarySeq) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (sMaryPartCount M n : ℤ)

/-- Definitional unfolding of `sMaryGenFun`. -/
theorem sMaryGenFun_def (M : MarySeq) :
    sMaryGenFun M = PowerSeries.mk fun n ↦ (sMaryPartCount M n : ℤ) :=
  (rfl)

/-- The $n$-th coefficient of `sMaryGenFun M` is $s_M(n)$. -/
@[simp, grind =]
theorem coeff_sMaryGenFun (M : MarySeq) (n : ℕ) :
    (sMaryGenFun M).coeff n = (sMaryPartCount M n : ℤ) :=
  PowerSeries.coeff_mk n _

/-- For every $j \ge 1$, the $j$-th partial product $M_j$ is at least $2$. -/
theorem two_le_prod_of_ge_one (M : MarySeq) {j : ℕ} (hj : 1 ≤ j) : 2 ≤ M.prod j := by
  have h1 : M.prod 1 ≤ M.prod j := M.prod_strictMono.monotone hj
  rw [M.prod_one] at h1
  exact M.two_le_seq_one.trans h1

/-- The $j$-th Euler factor $(1 - x^{M_{j+1} - 1})^{-1}$ of `sMaryGenFun M`. -/
noncomputable def sMaryEulerFactor (M : MarySeq) (j : ℕ) : PowerSeries ℤ :=
  PowerSeries.expand (M.prod (j + 1) - 1)
    (Nat.sub_ne_zero_of_lt (two_le_prod_of_ge_one M (Nat.succ_pos j)))
    (PowerSeries.mk 1 : PowerSeries ℤ)

/-- Definitional unfolding of `sMaryEulerFactor`. -/
theorem sMaryEulerFactor_def (M : MarySeq) (j : ℕ) :
    sMaryEulerFactor M j =
      PowerSeries.expand (M.prod (j + 1) - 1)
        (Nat.sub_ne_zero_of_lt (two_le_prod_of_ge_one M (Nat.succ_pos j)))
        (PowerSeries.mk 1 : PowerSeries ℤ) :=
  (rfl)

/-- Each Euler factor `sMaryEulerFactor M j` is the formal power series inverse of
$1 - x^{M_{j+1} - 1}$. -/
theorem one_sub_mul_sMaryEulerFactor (M : MarySeq) (j : ℕ) :
    (1 - PowerSeries.X ^ (M.prod (j + 1) - 1)) * sMaryEulerFactor M j = 1 := by
  rw [sMaryEulerFactor_def, mul_comm]
  exact PowerSeries.expand_mk_one_mul_one_sub_X_pow (M.prod (j + 1) - 1) _

/-- **Euler infinite product** for $s_M$-partitions: in `PowerSeries.WithPiTopology` over `ℤ`,
$\prod_{j=0}^{\infty} (1 - x^{M_{j+1} - 1})^{-1} = S_M(x)$. -/
theorem hasProd_sMaryGenFun (M : MarySeq) :
    HasProd (sMaryEulerFactor M) (sMaryGenFun M) := by
  let w : ℕ → ℕ+ := fun j ↦
    ⟨M.prod (j + 1) - 1,
      Nat.sub_pos_of_lt (two_le_prod_of_ge_one M (Nat.succ_pos j))⟩
  have hw_val : ∀ j : ℕ, (w j : ℕ) = M.prod (j + 1) - 1 := fun _ ↦ rfl
  have hw_inj : Function.Injective fun j ↦ (w j : ℕ) := by
    intro a b hab
    dsimp only at hab
    have ha : 2 ≤ M.prod (a + 1) := two_le_prod_of_ge_one M (Nat.succ_pos a)
    have hb : 2 ≤ M.prod (b + 1) := two_le_prod_of_ge_one M (Nat.succ_pos b)
    have hwa : (w a : ℕ) = M.prod (a + 1) - 1 := rfl
    have hwb : (w b : ℕ) = M.prod (b + 1) - 1 := rfl
    rw [hwa, hwb] at hab
    have hprod : M.prod (a + 1) = M.prod (b + 1) := by omega
    exact Nat.succ_injective (M.prod_injective hprod)
  have hj_le_w : ∀ j : ℕ, j + 1 ≤ (w j : ℕ) := fun j ↦ by
    have h1 := M.two_pow_le_prod (j + 1)
    have h2 : j + 1 < 2 ^ (j + 1) := Nat.lt_two_pow_self
    exact Nat.le_sub_one_of_lt (lt_of_lt_of_le h2 h1)
  have hm : ∀ n : ℕ, {j : ℕ | (w j : ℕ) ≤ n}.Finite := fun n ↦
    (Set.finite_lt_nat n).subset fun j hj ↦ by
      have hj' : (w j : ℕ) ≤ n := hj
      have := hj_le_w j
      change j < n
      omega
  have hprod_exp := PowerSeries.hasProd_expand (R := ℤ) hm
    (f := fun _ ↦ (PowerSeries.mk 1 : PowerSeries ℤ)) (fun _ ↦ by simp)
  have heq_fun :
      (fun j ↦ PowerSeries.expand (w j) (w j).ne_zero (PowerSeries.mk 1 : PowerSeries ℤ)) =
        sMaryEulerFactor M := by
    funext j
    rfl
  have hcoeff_eq : ∀ n : ℕ,
      PowerSeries.coeff n
          (∏ j ∈ (hm n).toFinset, PowerSeries.expand (w j) (w j).ne_zero
            (PowerSeries.mk 1 : PowerSeries ℤ)) =
        (sMaryPartCount M n : ℤ) := by
    intro n
    rw [PowerSeries.coeff_prod_expand_mk_one]
    have hsub : (hm n).toFinset ⊆ Finset.range n := fun j hj ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hj
      rw [Finset.mem_range]
      have := hj_le_w j
      omega
    have hdiag_eq :
        (hm n).toFinset.weightedFinsuppAntidiag w n =
          (Finset.range n).weightedFinsuppAntidiag w n := by
      ext l
      simp only [Finset.mem_weightedFinsuppAntidiag]
      constructor
      · rintro ⟨hsupp, hsum⟩
        refine ⟨hsupp.trans hsub, ?_⟩
        conv_rhs => rw [← hsum]
        symm
        refine Finset.sum_subset hsub fun j _ hj_not ↦ ?_
        rw [Finsupp.notMem_support_iff.mp fun h ↦ hj_not (hsupp h), mul_zero]
      · rintro ⟨hsupp, hsum⟩
        have hsupp' : l.support ⊆ (hm n).toFinset := fun j hj ↦ by
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          have hpos_l : 1 ≤ l j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
          have hle_sum : (w j : ℕ) * l j ≤ ∑ c ∈ Finset.range n, (w c : ℕ) * l c :=
            Finset.single_le_sum (f := fun c ↦ (w c : ℕ) * l c) (fun _ _ ↦ Nat.zero_le _)
              (hsupp hj)
          nlinarith
        refine ⟨hsupp', ?_⟩
        conv_rhs => rw [← hsum]
        refine Finset.sum_subset hsub fun j _ hj_not ↦ ?_
        rw [Finsupp.notMem_support_iff.mp fun h ↦ hj_not (hsupp' h), mul_zero]
    have hcount_zero : ∀ {p : Nat.Partition n}, isSMaryPartition M p →
        ∀ {x : ℕ}, (¬ ∃ j ∈ Finset.range n, (w j : ℕ) = x) → p.parts.count x = 0 := by
      intro p hp x hx
      rw [Multiset.count_eq_zero]
      intro hmem
      obtain ⟨j, hj1, hj_eq⟩ := hp x hmem
      obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj1
      have hle : (w j' : ℕ) ≤ n := by
        have hle_sum := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) x hmem
        rw [p.parts_sum, ← hj_eq, ← hw_val] at hle_sum
        exact hle_sum
      have hj'_lt : j' < n := by have := hj_le_w j'; omega
      exact hx ⟨j', Finset.mem_range.mpr hj'_lt, by rw [hw_val, hj_eq]⟩
    rw [hdiag_eq, sMaryPartCount_def]
    congr 1
    symm
    refine Finset.card_bij
      (fun p _ ↦ Finsupp.onFinset (Finset.range n) (fun j ↦ p.parts.count (w j : ℕ))
        fun j hj ↦ Finset.mem_range.mpr (by
          have hmem : (w j : ℕ) ∈ p.parts := Multiset.count_pos.mp (Nat.pos_of_ne_zero hj)
          have hle : (w j : ℕ) ≤ p.parts.sum :=
            Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ hmem
          rw [p.parts_sum] at hle
          have := hj_le_w j
          omega)) ?_ ?_ ?_
    · intro p hp
      rw [mem_sMaryPartitions_iff] at hp
      rw [Finset.mem_weightedFinsuppAntidiag]
      refine ⟨Finsupp.support_onFinset_subset, ?_⟩
      have hparts : p.parts =
          ∑ j ∈ Finset.range n,
            Multiset.replicate (p.parts.count (w j : ℕ)) (w j : ℕ) := by
        ext x
        rw [Multiset.count_sum']
        simp only [Multiset.count_replicate]
        by_cases hx : ∃ j ∈ Finset.range n, (w j : ℕ) = x
        · obtain ⟨j, hj, rfl⟩ := hx
          rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hbj
            exact ite_eq_right_iff.mpr fun h ↦ absurd (hw_inj h) hbj
          · intro hnot
            exact absurd hj hnot
        · rw [Finset.sum_eq_zero]
          · exact hcount_zero hp hx
          · intro b hb
            split_ifs with heq
            · exact absurd ⟨b, hb, heq⟩ hx
            · rfl
      have hsum_eq : p.parts.sum =
          ∑ j ∈ Finset.range n, (w j : ℕ) * p.parts.count (w j : ℕ) := by
        conv_lhs => rw [hparts]
        rw [Multiset.sum_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
      simp_rw [Finsupp.onFinset_apply]
      rw [← hsum_eq, p.parts_sum]
    · intro p₁ hp₁ p₂ hp₂ h
      rw [mem_sMaryPartitions_iff] at hp₁ hp₂
      ext : 1
      refine Multiset.ext.mpr fun x ↦ ?_
      by_cases hx : ∃ j ∈ Finset.range n, (w j : ℕ) = x
      · obtain ⟨j, _, rfl⟩ := hx
        exact DFunLike.congr_fun h j
      · rw [hcount_zero hp₁ hx, hcount_zero hp₂ hx]
    · intro l hl
      rw [Finset.mem_weightedFinsuppAntidiag] at hl
      let parts := ∑ j ∈ Finset.range n, Multiset.replicate (l j) (w j : ℕ)
      let p : Nat.Partition n :=
        { parts := parts
          parts_pos := by
            intro x hx
            rw [Multiset.mem_sum] at hx
            obtain ⟨j, _, hj⟩ := hx
            rw [Multiset.eq_of_mem_replicate hj]
            exact (w j).pos
          parts_sum := by
            rw [Multiset.sum_sum]
            have hterm : ∀ j ∈ Finset.range n,
                (Multiset.replicate (l j) (w j : ℕ)).sum = (w j : ℕ) * l j := fun j _ ↦ by
              rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
            rw [Finset.sum_congr rfl hterm, hl.2] }
      refine ⟨p, ?_, ?_⟩
      · rw [mem_sMaryPartitions_iff, isSMaryPartition_def]
        intro x hx
        rw [Multiset.mem_sum] at hx
        obtain ⟨j, _, hj⟩ := hx
        exact ⟨j + 1, Nat.succ_pos j, (Multiset.eq_of_mem_replicate hj).symm⟩
      · ext j
        simp only [Finsupp.onFinset_apply]
        by_cases hj : j ∈ Finset.range n
        · change parts.count (w j : ℕ) = l j
          rw [Multiset.count_sum', Finset.sum_eq_single j]
          · simp
          · intro b _ hbj
            rw [Multiset.count_replicate,
              ite_eq_right_iff.mpr fun h ↦ absurd (hw_inj h) hbj]
          · intro hnot
            exact absurd hj hnot
        · have hc : parts.count (w j : ℕ) = 0 := by
            rw [Multiset.count_sum']
            refine Finset.sum_eq_zero fun b hb ↦ ?_
            rw [Multiset.count_replicate, ite_eq_right_iff.mpr]
            intro h
            have heq := hw_inj h
            subst heq
            exact absurd hb hj
          have hl0 : l j = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hj (hl.1 h)
          change parts.count (w j : ℕ) = l j
          rw [hc, hl0]
  have hmk_eq :
      PowerSeries.mk (fun n ↦ PowerSeries.coeff n (∏ j ∈ (hm n).toFinset,
          PowerSeries.expand (w j) (w j).ne_zero (PowerSeries.mk 1 : PowerSeries ℤ))) =
        sMaryGenFun M := by
    rw [sMaryGenFun_def]
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, hcoeff_eq n]
  rw [hmk_eq, heq_fun] at hprod_exp
  exact hprod_exp

/-! ### Sum Formula for $s_M(k)$ and Stabilization $a_M(n - k, n) = s_M(k)$ -/

private theorem sum_map_sub_one_add_card {s : Multiset ℕ} (hs : ∀ x ∈ s, 1 ≤ x) :
    (s.map (· - 1)).sum + s.card = s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha : 1 ≤ a := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ x ∈ s, 1 ≤ x := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.sum_cons,
      ← ih hs']
    omega

private theorem sum_map_add_one {s : Multiset ℕ} :
    (s.map (· + 1)).sum = s.sum + s.card := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.sum_cons, ih]
    ring

private theorem dvd_sum_of_forall_dvd {d : ℕ} {s : Multiset ℕ} (h : ∀ x ∈ s, d ∣ x) :
    d ∣ s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact dvd_add (h a (Multiset.mem_cons_self a s))
      (ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))

private theorem card_le_sum_of_one_le {s : Multiset ℕ} (hs : ∀ x ∈ s, 1 ≤ x) :
    s.card ≤ s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha : 1 ≤ a := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ x ∈ s, 1 ≤ x := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    have hle := ih hs'
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

private theorem sigma_partition_ext {a b : ℕ} {p : Nat.Partition a} {q : Nat.Partition b}
    (hab : a = b) (hpq : p.parts = q.parts) :
    (⟨a, p⟩ : Σ n, Nat.Partition n) = ⟨b, q⟩ := by
  subst hab
  exact congrArg (Sigma.mk a) (Nat.Partition.ext hpq)

private theorem sMary_dvd_add_one {M : MarySeq} {k : ℕ} {r : Nat.Partition k}
    (hr : isSMaryPartition M r) {x : ℕ} (hx : x ∈ r.parts.map (· + 1)) :
    M.seq 1 ∣ x := by
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨j, hj1, hj_eq⟩ := hr y hy
  have h2 := two_le_prod_of_ge_one M hj1
  have hy1 : y + 1 = M.prod j := by omega
  rw [hy1]
  exact M.seq_one_dvd_prod hj1

private theorem sMary_scale_div_cancel {M : MarySeq} {k : ℕ} {r : Nat.Partition k}
    (hr : isSMaryPartition M r) :
    ((r.parts.map (· + 1)).map (· / M.seq 1)).map (M.seq 1 * ·) = r.parts.map (· + 1) := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id' (r.parts.map (· + 1))]
  exact Multiset.map_congr rfl fun x hx ↦ Nat.mul_div_cancel' (sMary_dvd_add_one hr hx)

private theorem sMary_div_part_mem {M : MarySeq} {k : ℕ} {r : Nat.Partition k}
    (hr : isSMaryPartition M r) {z : ℕ}
    (hz : z ∈ (r.parts.map (· + 1)).map (· / M.seq 1)) :
    ∃ i, M.tail.prod i = z := by
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨i, hi1, hi_eq⟩ := hr y hy
  have h2 := two_le_prod_of_ge_one M hi1
  obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le' hi1
  have hy1 : y + 1 = M.seq 1 * M.tail.prod i' := by
    rw [← M.prod_succ_eq_seq_one_mul_tail_prod]
    omega
  exact ⟨i', by rw [hy1, Nat.mul_div_cancel_left _ (M.seq_pos 1)]⟩

/-- Formula for $s_M(k)$ in terms of $M'$-ary partition counts:
$s_M(k) = \sum_{k / m_1 \le j \le k / (m_1 - 1)} a_{M'}(m_1 j - k, j)$. -/
theorem sMaryPartCount_eq_sum (M : MarySeq) (k : ℕ) :
    sMaryPartCount M k =
      ∑ j ∈ (Finset.range (k + 1)).filter
          (fun j ↦ k ≤ M.seq 1 * j ∧ j * (M.seq 1 - 1) ≤ k),
        maryPartCount M.tail (M.seq 1 * j - k) j := by
  classical
  have hm1 : 2 ≤ M.seq 1 := M.two_le_seq_one
  set S :=
    (Finset.range (k + 1)).filter (fun j ↦ k ≤ M.seq 1 * j ∧ j * (M.seq 1 - 1) ≤ k)
  rw [sMaryPartCount_def]
  have hrhs :
      ∑ j ∈ S, maryPartCount M.tail (M.seq 1 * j - k) j =
        #(S.sigma fun j ↦
          {q ∈ maryPartitions M.tail j | q.parts.card = M.seq 1 * j - k}) := by
    rw [Finset.card_sigma]
    simp only [maryPartCount_def]
  rw [hrhs]
  refine Finset.card_bij
    (fun r hr ↦
      ⟨(r.parts.map (· + 1)).sum / M.seq 1,
        { parts := (r.parts.map (· + 1)).map (· / M.seq 1)
          parts_pos := by
            intro z hz
            rw [mem_sMaryPartitions_iff] at hr
            obtain ⟨i, rfl⟩ := sMary_div_part_mem hr hz
            exact M.tail.prod_pos i
          parts_sum := by
            rw [mem_sMaryPartitions_iff] at hr
            have hsum_eq := congrArg Multiset.sum (sMary_scale_div_cancel hr)
            rw [Multiset.sum_map_mul_left, Multiset.map_id'] at hsum_eq
            exact Nat.eq_div_of_mul_eq_right M.seq_one_ne_zero hsum_eq }⟩)
    ?_ ?_ ?_
  · intro r hr
    rw [mem_sMaryPartitions_iff] at hr
    have hdvd_sum : M.seq 1 ∣ (r.parts.map (· + 1)).sum :=
      dvd_sum_of_forall_dvd fun _ hx ↦ sMary_dvd_add_one hr hx
    set j := (r.parts.map (· + 1)).sum / M.seq 1
    have hj_mul : M.seq 1 * j = k + r.parts.card := by
      have hdiv := Nat.mul_div_cancel' hdvd_sum
      change M.seq 1 * j = (r.parts.map (· + 1)).sum at hdiv
      rw [sum_map_add_one, r.parts_sum] at hdiv
      exact hdiv
    have hr_card_le : r.parts.card ≤ j := by
      have hpart_le : ∀ z ∈ (r.parts.map (· + 1)).map (· / M.seq 1), 1 ≤ z := fun z hz ↦ by
        obtain ⟨i, rfl⟩ := sMary_div_part_mem hr hz
        exact M.tail.prod_pos i
      have hle := card_le_sum_of_one_le hpart_le
      have hs := congrArg Multiset.sum (sMary_scale_div_cancel hr)
      rw [Multiset.sum_map_mul_left, Multiset.map_id'] at hs
      have hsum_q : ((r.parts.map (· + 1)).map (· / M.seq 1)).sum = j :=
        Nat.eq_div_of_mul_eq_right M.seq_one_ne_zero hs
      rw [Multiset.card_map, Multiset.card_map, hsum_q] at hle
      exact hle
    have hj_mem : j ∈ S := by
      rw [Finset.mem_filter, Finset.mem_range]
      have hsplit : j * (M.seq 1 - 1) + j = M.seq 1 * j := by
        rw [Nat.mul_sub_left_distrib, mul_one, mul_comm j (M.seq 1)]
        have : j ≤ M.seq 1 * j := Nat.le_mul_of_pos_left j (M.seq_pos 1)
        omega
      refine ⟨?_, by omega, by omega⟩
      have hj_le_k : j ≤ k := by
        have : j ≤ j * (M.seq 1 - 1) := Nat.le_mul_of_pos_right j (by omega)
        omega
      omega
    rw [Finset.mem_sigma]
    refine ⟨hj_mem, ?_⟩
    rw [Finset.mem_filter, mem_maryPartitions_iff, isMaryPartition_def]
    refine ⟨fun _ hz ↦ sMary_div_part_mem hr hz, ?_⟩
    change ((r.parts.map (· + 1)).map (· / M.seq 1)).card = M.seq 1 * j - k
    rw [Multiset.card_map, Multiset.card_map]
    omega
  · intro r₁ hr₁ r₂ hr₂ heq
    rw [mem_sMaryPartitions_iff] at hr₁ hr₂
    have hparts_eq : ((r₁.parts.map (· + 1)).map (· / M.seq 1)) =
        ((r₂.parts.map (· + 1)).map (· / M.seq 1)) :=
      congrArg (fun x : Σ j, Nat.Partition j ↦ x.2.parts) heq
    have hscale : ∀ {r : Nat.Partition k}, isSMaryPartition M r →
        (((r.parts.map (· + 1)).map (· / M.seq 1)).map (M.seq 1 * ·)).map (· - 1) =
          r.parts := fun hr ↦ by
      rw [sMary_scale_div_cancel hr, Multiset.map_map]
      simp
    exact Nat.Partition.ext (by rw [← hscale hr₁, hparts_eq, hscale hr₂])
  · rintro ⟨j, q⟩ hmem
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_filter,
      mem_maryPartitions_iff, isMaryPartition_def] at hmem
    obtain ⟨⟨_, hk_le, _⟩, ⟨hq_mem, hq_card⟩⟩ := hmem
    dsimp only at hk_le hq_mem hq_card
    let r : Nat.Partition k :=
      { parts := (q.parts.map (M.seq 1 * ·)).map (· - 1)
        parts_pos := by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
          obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
          have hz_pos := q.parts_pos hz
          have : 2 ≤ M.seq 1 * z := by nlinarith
          omega
        parts_sum := by
          have hge : ∀ x ∈ q.parts.map (M.seq 1 * ·), 1 ≤ x := by
            intro x hx
            obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
            have := q.parts_pos hz
            nlinarith
          have hsub := sum_map_sub_one_add_card hge
          have hsum_q : (q.parts.map (M.seq 1 * ·)).sum = M.seq 1 * j := by
            rw [Multiset.sum_map_mul_left, Multiset.map_id', q.parts_sum]
          rw [Multiset.card_map, hq_card, hsum_q] at hsub
          omega }
    refine ⟨r, ?_, ?_⟩
    · rw [mem_sMaryPartitions_iff, isSMaryPartition_def]
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
      obtain ⟨i, rfl⟩ := hq_mem z hz
      exact ⟨i + 1, Nat.succ_pos i, by rw [M.prod_succ_eq_seq_one_mul_tail_prod]⟩
    · have hadd1 : r.parts.map (· + 1) = q.parts.map (M.seq 1 * ·) := by
        change ((q.parts.map (M.seq 1 * ·)).map (· - 1)).map (· + 1) =
          q.parts.map (M.seq 1 * ·)
        rw [Multiset.map_map]
        conv_rhs => rw [← Multiset.map_id' (q.parts.map (M.seq 1 * ·))]
        refine Multiset.map_congr rfl fun x hx ↦ ?_
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
        have hz_pos := q.parts_pos hz
        have : 1 ≤ M.seq 1 * z := by nlinarith
        simp only [Function.comp_apply]
        omega
      have hdiv : (r.parts.map (· + 1)).map (· / M.seq 1) = q.parts := by
        rw [hadd1, Multiset.map_map]
        conv_rhs => rw [← Multiset.map_id' q.parts]
        refine Multiset.map_congr rfl fun z _ ↦ ?_
        simp only [Function.comp_apply]
        exact Nat.mul_div_cancel_left z (M.seq_pos 1)
      have hj_eq : (r.parts.map (· + 1)).sum / M.seq 1 = j := by
        rw [hadd1, Multiset.sum_map_mul_left, Multiset.map_id', q.parts_sum,
          Nat.mul_div_cancel_left _ (M.seq_pos 1)]
      exact sigma_partition_ext hj_eq hdiv

/-- Corrected corollary of `\label{Thma(n-k,n)}`: for every $M$, $k \in \mathbb{N}$, and
$n \in \mathbb{N}$ satisfying $k m_1 \le n (m_1 - 1)$, we have $a_M(n - k, n) = s_M(k)$. -/
theorem maryPartCount_sub_eq_sMaryPartCount (M : MarySeq) (k : ℕ) {n : ℕ}
    (hn : k * M.seq 1 ≤ n * (M.seq 1 - 1)) :
    maryPartCount M (n - k) n = sMaryPartCount M k :=
  (maryPartCount_sub_eq_sum M k hn).trans (sMaryPartCount_eq_sum M k).symm

/-! ### Counterexamples to the Printed $s_{M'}(n)$ Corollary -/

private theorem sMaryPartCount_const_two_three :
    sMaryPartCount (MarySeq.const 2 le_rfl) 3 = 2 := by
  rw [sMaryPartCount_eq_sum]
  have hset :
      (Finset.range 4).filter
          (fun j ↦ 3 ≤ (MarySeq.const 2 le_rfl).seq 1 * j ∧
            j * ((MarySeq.const 2 le_rfl).seq 1 - 1) ≤ 3) = {2, 3} := by
    ext j
    simp only [MarySeq.const_seq_succ, Finset.mem_filter, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hset, Finset.sum_pair (by decide)]
  simp only [MarySeq.const_tail, MarySeq.const_seq_succ]
  have h1 : maryPartCount (MarySeq.const 2 le_rfl) (2 * 2 - 3) 2 = 1 := by
    rw [show 2 * 2 - 3 = 1 by decide, ← mryPartCount_def]
    have h21 := mryPartCount_succ_mul 2 le_rfl 0 (n := 1) le_rfl
    simpa [mryPartCount_zero_of_pos 2 le_rfl one_pos] using h21
  have h2 : maryPartCount (MarySeq.const 2 le_rfl) (2 * 3 - 3) 3 = 1 := by
    rw [show 2 * 3 - 3 = 3 by decide, maryPartCount_self]
  rw [h1, h2]

/-- First counterexample to the printed corollary $a_M(n - k, n) = s_{M'}(n)$:
on $M = (1, 2, 2, \dots)$, $k = 1$, and $n = 3$ (where $1 \cdot 2 \le 3 \cdot (2 - 1)$),
$a_2(2, 3) = 1 \ne 2 = s_2(3)$. -/
theorem sMaryCor_counterexample_var_n :
    maryPartCount (MarySeq.const 2 le_rfl) (3 - 1) 3 ≠
      sMaryPartCount (MarySeq.const 2 le_rfl).tail 3 := by
  have hlhs : maryPartCount (MarySeq.const 2 le_rfl) (3 - 1) 3 = 1 := by
    have h3 : maryPartCount (MarySeq.const 2 le_rfl) (3 - 1) 3 = mryPartCount 2 le_rfl 2 3 := by
      rw [mryPartCount_def]
    have h21 := mryPartCount_succ_mul 2 le_rfl 0 (n := 1) le_rfl
    have h2 : mryPartCount 2 le_rfl 1 2 = 1 := by
      simpa [mryPartCount_zero_of_pos 2 le_rfl one_pos] using h21
    rw [h3, mryPartCount_succ_of_not_dvd 2 le_rfl 1 (by decide), h2]
  have hrhs : sMaryPartCount (MarySeq.const 2 le_rfl).tail 3 = 2 := by
    rw [MarySeq.const_tail, sMaryPartCount_const_two_three]
  rw [hlhs, hrhs]
  decide

/-- Concrete multiplier sequence $M_{232} = (1, 2, 3, 2, 2, \dots)$. -/
def M_232 : MarySeq where
  seq
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | _ + 3 => 2
  zero_eq := rfl
  two_le := by
    intro i hi
    rcases i with _ | _ | _ | i <;> dsimp <;> omega

/-- Definitional unfolding of `M_232`. -/
theorem M_232_def :
    M_232 =
      { seq := fun
          | 0 => 1
          | 1 => 2
          | 2 => 3
          | _ + 3 => 2
        zero_eq := rfl
        two_le := fun {i} hi ↦ by rcases i with _ | _ | _ | i <;> dsimp <;> omega } :=
  (rfl)

/-- Evaluation `M_232.seq 0 = 1`. -/
@[simp]
theorem M_232_seq_zero : M_232.seq 0 = 1 :=
  (rfl)

/-- Evaluation `M_232.seq 1 = 2`. -/
@[simp]
theorem M_232_seq_one : M_232.seq 1 = 2 :=
  (rfl)

/-- Evaluation `M_232.seq 2 = 3`. -/
@[simp]
theorem M_232_seq_two : M_232.seq 2 = 3 :=
  (rfl)

/-- Evaluation `M_232.seq (i + 3) = 2`. -/
@[simp]
theorem M_232_seq_add_three (i : ℕ) : M_232.seq (i + 3) = 2 :=
  (rfl)

/-- Second counterexample to the printed corollary $a_M(n - k, n) = s_{M'}(k)$:
on $M_{232} = (1, 2, 3, 2, 2, \dots)$, $k = 1$, and $n = 2$ (where $1 \cdot 2 \le 2 \cdot (2 - 1)$),
$a_{M_{232}}(1, 2) = 1 \ne 0 = s_{M_{232}'}(1)$. -/
theorem sMaryCor_counterexample_tail_seq :
    maryPartCount M_232 (2 - 1) 2 ≠ sMaryPartCount M_232.tail 1 := by
  have hlhs : maryPartCount M_232 (2 - 1) 2 = 1 := by
    rw [maryPartCount_sub_eq_sum M_232 1 (by simp)]
    have hset :
        (Finset.range 2).filter
            (fun j ↦ 1 ≤ M_232.seq 1 * j ∧ j * (M_232.seq 1 - 1) ≤ 1) = {1} := by
      ext j
      simp only [M_232_seq_one, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      omega
    rw [hset, Finset.sum_singleton, M_232_seq_one]
    simp
  have hrhs : sMaryPartCount M_232.tail 1 = 0 := by
    rw [sMaryPartCount_eq_sum]
    have htail1 : M_232.tail.seq 1 = 3 := by simp
    have hset :
        (Finset.range 2).filter
            (fun j ↦ 1 ≤ M_232.tail.seq 1 * j ∧ j * (M_232.tail.seq 1 - 1) ≤ 1) = ∅ := by
      ext j
      simp only [htail1, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      omega
    rw [hset, Finset.sum_empty]
  rw [hlhs, hrhs]
  decide

/-! ### Concrete Non-Vacuity Computations -/

/-- For the binary sequence $M = (1, 2, 2, \dots)$, $s_2(3) = 2$ (from $3 = 2^2 - 1$ and
$1 + 1 + 1$). -/
example : sMaryPartCount (MarySeq.const 2 le_rfl) 3 = 2 :=
  sMaryPartCount_const_two_three

/-- For $M = (1, 2, 2, \dots)$, $k = 3$, and $n = 6$, the corrected corollary evaluates
$a_2(6 - 3, 6) = s_2(3) = 2$. -/
example :
    maryPartCount (MarySeq.const 2 le_rfl) (6 - 3) 6 =
      sMaryPartCount (MarySeq.const 2 le_rfl) 3 :=
  maryPartCount_sub_eq_sMaryPartCount (MarySeq.const 2 le_rfl) 3 (by simp)

/-- For $M_{232} = (1, 2, 3, 2, \dots)$, $k = 2$, and $n = 4$, we have
$a_{M_{232}}(4 - 2, 4) = s_{M_{232}}(2) = 1$. -/
example : maryPartCount M_232 (4 - 2) 4 = 1 := by
  rw [maryPartCount_sub_eq_sMaryPartCount M_232 2 (by simp), sMaryPartCount_eq_sum]
  have hset :
      (Finset.range 3).filter
          (fun j ↦ 2 ≤ M_232.seq 1 * j ∧ j * (M_232.seq 1 - 1) ≤ 2) = {1, 2} := by
    ext j
    simp only [M_232_seq_one, Finset.mem_filter, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hset, Finset.sum_pair (by decide), M_232_seq_one]
  have h0 : maryPartCount M_232.tail (2 * 1 - 2) 1 = 0 := by
    rw [show 2 * 1 - 2 = 0 by decide, maryPartCount_zero_of_pos M_232.tail one_pos]
  have h2 : maryPartCount M_232.tail (2 * 2 - 2) 2 = 1 := by
    rw [show 2 * 2 - 2 = 2 by decide, maryPartCount_self]
  rw [h0, h2]

end Papers.arxiv_2403_07477
