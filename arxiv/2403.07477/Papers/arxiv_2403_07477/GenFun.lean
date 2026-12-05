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
public import Papers.arxiv_2403_07477.Basic

/-!
# $M$-ary Partition Polynomials: Generating Series and Euler Infinite Product

This module formalizes the generating series functional equation and Euler infinite product
for $M$-ary partition polynomials from Sections 1 and 2 of Błażej Żmija, "$M$-ary partition
polynomials" (`arXiv:2403.07477`).

## Main declarations

- `Papers.«arxiv-2403.07477».one_sub_mul_maryEulerFactor`: Euler factor inversion
  $(1 - t q^{M_j}) \cdot \mathrm{maryEulerFactor}\,M\,j = 1$.
- `Papers.«arxiv-2403.07477».one_sub_mul_maryGenFun`: functional equation
  $(1 - t q) F_M(q, t) = F_{M'}(q^{m_1}, t)$ in $\mathbb{Z}[t]\llbracket q \rrbracket$.
- `Papers.«arxiv-2403.07477».hasProd_maryGenFun`: infinite Euler product convergence
  $\prod_{j=0}^{\infty} (1 - t q^{M_j})^{-1} = F_M(q, t)$ in `PowerSeries.WithPiTopology`.

## Source correspondence

Source file: `M-ary_partition_polynomials_arxiv.tex`
(`arXiv:2403.07477`, Sections 1–2):

- Euler product definition of $F_M(q, t)$: `one_sub_mul_maryEulerFactor`, `hasProd_maryGenFun`.
- Functional equation $(1 - t q) F_M(q, t) = F_{M'}(q^{m_1}, t)$: `one_sub_mul_maryGenFun`.
-/

public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2403_07477

private theorem one_sub_mul_geom_series :
    (1 - PowerSeries.C (Polynomial.X : Polynomial ℤ) * PowerSeries.X) *
      PowerSeries.mk (fun k ↦ (Polynomial.X : Polynomial ℤ) ^ k) = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one, mul_assoc,
    PowerSeries.coeff_C_mul]
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, ← pow_succ']
    simp

/-- Each Euler factor `maryEulerFactor M j` is the formal power series inverse of
$1 - t q^{M_j}$ in $\mathbb{Z}[t]\llbracket q \rrbracket$. -/
theorem one_sub_mul_maryEulerFactor (M : MarySeq) (j : ℕ) :
    (1 - PowerSeries.C (Polynomial.X : Polynomial ℤ) * PowerSeries.X ^ M.prod j) *
      maryEulerFactor M j = 1 := by
  have h := congrArg (PowerSeries.expand (M.prod j) (M.prod_pos j).ne') one_sub_mul_geom_series
  simpa [maryEulerFactor_def, PowerSeries.expand_C] using h

/-- Functional equation $(1 - t q) F_M(q, t) = F_{M'}(q^{m_1}, t)$ in
$\mathbb{Z}[t]\llbracket q \rrbracket$. -/
theorem one_sub_mul_maryGenFun (M : MarySeq) :
    (1 - PowerSeries.C (Polynomial.X : Polynomial ℤ) * PowerSeries.X) * maryGenFun M =
      PowerSeries.expand (M.seq 1) M.seq_one_ne_zero (maryGenFun M.tail) := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_maryGenFun, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_expand]
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_maryGenFun]
    split_ifs with hdvd
    · obtain ⟨k, hk⟩ := hdvd
      have hk1 : 1 ≤ k := by
        cases k with
        | zero => simp at hk
        | succ _ => exact Nat.succ_pos _
      rw [hk, Nat.mul_div_cancel_left _ (M.seq_pos 1), coeff_maryGenFun, maryPoly_mul M hk1]
      have hsub : M.seq 1 * k - 1 = n := by omega
      rw [hsub]
      simp [add_sub_cancel_left]
    · rw [maryPoly_succ_of_not_dvd M hdvd, sub_self]

private theorem expand_congr {R : Type*} [CommRing R] {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : p = q) (f : PowerSeries R) :
    PowerSeries.expand p hp f = PowerSeries.expand q hq f := by
  subst h
  rfl

private theorem expand_maryEulerFactor_tail (M : MarySeq) (j : ℕ) :
    PowerSeries.expand (M.seq 1) M.seq_one_ne_zero (maryEulerFactor M.tail j) =
      maryEulerFactor M (j + 1) := by
  rw [maryEulerFactor_def, maryEulerFactor_def,
    ← PowerSeries.expand_mul (M.seq 1) M.seq_one_ne_zero (M.tail.prod j) (M.tail.prod_pos j).ne']
  exact expand_congr _ _ (M.prod_succ_eq_seq_one_mul_tail_prod j).symm _

private theorem maryGenFun_eq_eulerFactor_zero_mul (M : MarySeq) :
    maryGenFun M =
      maryEulerFactor M 0 *
        PowerSeries.expand (M.seq 1) M.seq_one_ne_zero (maryGenFun M.tail) := by
  rw [← one_sub_mul_maryGenFun M, ← mul_assoc, mul_comm (maryEulerFactor M 0)]
  have hinv := one_sub_mul_maryEulerFactor M 0
  simp only [MarySeq.prod_zero, pow_one] at hinv
  rw [hinv, one_mul]

private theorem maryGenFun_eq_prod_mul_expand (M : MarySeq) (k : ℕ) :
    maryGenFun M =
      (∏ j ∈ Finset.range k, maryEulerFactor M j) *
        PowerSeries.expand (M.prod k) (M.prod_pos k).ne' (maryGenFun (M.iterTail k)) := by
  induction k generalizing M with
  | zero =>
    simp
  | succ k ih =>
    rw [maryGenFun_eq_eulerFactor_zero_mul M, ih M.tail, map_mul, map_prod]
    have hprod :
        ∏ j ∈ Finset.range k,
          PowerSeries.expand (M.seq 1) M.seq_one_ne_zero (maryEulerFactor M.tail j) =
          ∏ j ∈ Finset.range k, maryEulerFactor M (j + 1) :=
      Finset.prod_congr rfl fun j _ ↦ expand_maryEulerFactor_tail M j
    rw [hprod, ← mul_assoc, Finset.prod_range_succ', mul_comm (maryEulerFactor M 0)]
    congr 1
    rw [← PowerSeries.expand_mul (M.seq 1) M.seq_one_ne_zero
      (M.tail.prod k) (M.tail.prod_pos k).ne', MarySeq.iterTail_succ_eq_tail_iterTail]
    exact expand_congr _ _ (M.prod_succ_eq_seq_one_mul_tail_prod k).symm _

private theorem coeff_mul_eq_of_coeff_eq_zero {R : Type*} [CommRing R] (f g : PowerSeries R)
    {d : ℕ} (hg0 : g.coeff 0 = 1) (hgz : ∀ r, 1 ≤ r → r ≤ d → g.coeff r = 0) :
    (f * g).coeff d = f.coeff d := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_eq_single d]
  · simp [hg0]
  · intro b hb hbd
    rw [Finset.mem_range] at hb
    rw [hgz (d - b) (by omega) (by omega), mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot

private theorem coeff_expand_eq_zero_of_lt {R : Type*} [CommRing R] (p : ℕ) (hp : p ≠ 0)
    (g : PowerSeries R) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < p) :
    (PowerSeries.expand p hp g).coeff r = 0 :=
  PowerSeries.coeff_expand_of_not_dvd p hp g (Nat.not_dvd_of_pos_of_lt hr1 hr2)

private theorem coeff_maryEulerFactor_zero (M : MarySeq) (j : ℕ) :
    (maryEulerFactor M j).coeff 0 = 1 := by
  rw [maryEulerFactor_def, PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.constantCoeff_expand, ← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_mk, pow_zero]

private theorem coeff_prod_maryEulerFactor_eq (M : MarySeq) {d : ℕ} {s : Finset ℕ}
    (hs : Finset.range (d + 1) ⊆ s) :
    (∏ j ∈ s, maryEulerFactor M j).coeff d = maryPoly M d := by
  have hsplit :
      ∏ j ∈ s, maryEulerFactor M j =
        (∏ j ∈ Finset.range (d + 1), maryEulerFactor M j) *
          ∏ j ∈ s \ Finset.range (d + 1), maryEulerFactor M j := by
    rw [mul_comm, Finset.prod_sdiff hs]
  have htail_coeff :
      ∀ (t : Finset ℕ), (∀ j ∈ t, d < M.prod j) →
        ((∏ j ∈ t, maryEulerFactor M j).coeff 0 = 1 ∧
          ∀ r, 1 ≤ r → r ≤ d → (∏ j ∈ t, maryEulerFactor M j).coeff r = 0) := by
    intro t ht
    classical
    induction t using Finset.induction with
    | empty =>
      refine ⟨by simp, fun r hr1 _ ↦ ?_⟩
      simp [PowerSeries.coeff_one, Nat.ne_of_gt hr1]
    | @insert a t ha ih =>
      have ha_gt : d < M.prod a := ht a (Finset.mem_insert_self a t)
      have ⟨ht0, htz⟩ := ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj)
      rw [Finset.prod_insert ha]
      refine ⟨?_, ?_⟩
      · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
          ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_maryEulerFactor_zero, ht0, one_mul]
      · intro r hr1 hrd
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        rw [Finset.mem_range] at hb
        rcases eq_or_ne b 0 with rfl | hb0
        · rw [Nat.sub_zero, htz r hr1 hrd, mul_zero]
        · rw [maryEulerFactor_def,
            coeff_expand_eq_zero_of_lt _ _ _ (Nat.pos_of_ne_zero hb0) (by omega), zero_mul]
  have hgt_sdiff : ∀ j ∈ s \ Finset.range (d + 1), d < M.prod j := by
    intro j hj
    rw [Finset.mem_sdiff, Finset.mem_range] at hj
    have hpow := M.two_pow_le_prod j
    have hlt : j < 2 ^ j := Nat.lt_two_pow_self
    omega
  have ⟨hs0, hsz⟩ := htail_coeff (s \ Finset.range (d + 1)) hgt_sdiff
  rw [hsplit, coeff_mul_eq_of_coeff_eq_zero _ _ hs0 hsz]
  have hgen := congrArg (PowerSeries.coeff d) (maryGenFun_eq_prod_mul_expand M (d + 1))
  rw [coeff_maryGenFun] at hgen
  rw [hgen]
  symm
  refine coeff_mul_eq_of_coeff_eq_zero _ _ ?_ ?_
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_expand,
      ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_maryGenFun, maryPoly_zero]
  · intro r hr1 hrd
    have hpow := M.two_pow_le_prod (d + 1)
    have hlt : d + 1 < 2 ^ (d + 1) := Nat.lt_two_pow_self
    exact coeff_expand_eq_zero_of_lt _ _ _ hr1 (by omega)

/-- Scoped discrete topology on `Polynomial ℤ` for formal power series convergence in
`PowerSeries.WithPiTopology`. -/
scoped instance instTopologicalSpacePolynomialInt : TopologicalSpace (Polynomial ℤ) :=
  ⊥

/-- `Polynomial ℤ` carries the discrete topology under `instTopologicalSpacePolynomialInt`. -/
scoped instance instDiscreteTopologyPolynomialInt : DiscreteTopology (Polynomial ℤ) :=
  ⟨rfl⟩

/-- **Euler infinite product for $M$-ary partition polynomials**: in `PowerSeries.WithPiTopology`
over the discrete topology on `Polynomial ℤ`, the product
$\prod_{j=0}^{\infty} (1 - t q^{M_j})^{-1}$ converges to `maryGenFun M`. -/
theorem hasProd_maryGenFun (M : MarySeq) :
    HasProd (maryEulerFactor M) (maryGenFun M) := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  refine tendsto_atTop_of_eventually_const fun s (hs : Finset.range (d + 1) ⊆ s) ↦ ?_
  rw [coeff_maryGenFun]
  exact coeff_prod_maryEulerFactor_eq M hs

end Papers.arxiv_2403_07477
