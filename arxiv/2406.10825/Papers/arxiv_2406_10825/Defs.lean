module

public import PaperLib.InformationTheory.Coding.SubspaceComplement

/-!
# Optimality Predicates and Griesmer Defect Identities for `arXiv:2406.10825`

Provides shared coding-theoretic optimality predicates, nonzero weight counters, Condition 2
bounds, and exact Griesmer defect identities for Hao Chen, *Griesmer and Optimal Linear Codes from
the Affine Solomon-Stiffler Construction* (`main.tex`).

## Main declarations

* `Papers.arxiv_2406_10825.IsOptimalCodeParams`,
  `Papers.arxiv_2406_10825.IsAlmostOptimalCodeParams`,
  `Papers.arxiv_2406_10825.IsNearOptimalCodeParams`,
  `Papers.arxiv_2406_10825.nonzeroWeightCount`.
* `Papers.arxiv_2406_10825.sum_pow_sub_one_lt_of_cond2`,
  `Papers.arxiv_2406_10825.griesmerDefect_ss_add`,
  `Papers.arxiv_2406_10825.griesmerDefect_ss_eq_zero_of_strictMono`,
  `Papers.arxiv_2406_10825.griesmerDefect_ss_le_of_const`,
  `Papers.arxiv_2406_10825.griesmerDefect_ss_le_of_blocks`,
  `Papers.arxiv_2406_10825.griesmerDefect_ss_le_one_of_unique_two`,
  `Papers.arxiv_2406_10825.isOptimalCodeParams_of_griesmerDefect_lt_of_pow_dvd`.

## Source correspondence

Supports Sections 1–8 of `main.tex`:
* `Papers.arxiv_2406_10825.IsOptimalCodeParams`,
  `Papers.arxiv_2406_10825.IsAlmostOptimalCodeParams`,
  `Papers.arxiv_2406_10825.IsNearOptimalCodeParams` encode the optimality definitions of
  Section 1.1 (`main.tex:93`).
* `Papers.arxiv_2406_10825.griesmerDefect_ss_add` and its corollaries implement the defect
  calculations of Theorems 2 and 6 and Corollaries 1 and 2 (`main.tex:178–219, 381`).

## Formalization Notes

See `README.md#formalization-notes` for gaps repaired in `griesmerDefect_ss_le_of_blocks` and
`griesmerDefect_ss_le_one_of_unique_two`.
-/

@[expose] public section

open Finset Function TauCeti CodingTheory

namespace Papers.arxiv_2406_10825

/-! ### Optimality, almost-optimality, near-optimality, and nonzero weight counts -/

section OptimalityDefs

/-- Linear parameters `[n, k, d]` over `F` are *optimal* if a linear `[n, k, ≥ d]` code exists
while no linear `[n, k, ≥ d + 1]` code exists (`main.tex:93`). -/
def IsOptimalCodeParams (F : Type*) [Field F] [DecidableEq F] (n k d : ℕ) : Prop :=
  HasLinearCodeParams F n k d ∧ ¬ HasLinearCodeParams F n k (d + 1)

/-- Linear parameters `[n, k, d]` over `F` are *almost optimal* if linear `[n, k, ≥ d]` and
`[n, k, ≥ d + 1]` codes exist while no linear `[n, k, ≥ d + 2]` code exists (`main.tex:93`). -/
def IsAlmostOptimalCodeParams (F : Type*) [Field F] [DecidableEq F] (n k d : ℕ) : Prop :=
  HasLinearCodeParams F n k d ∧
    HasLinearCodeParams F n k (d + 1) ∧ ¬ HasLinearCodeParams F n k (d + 2)

/-- Linear parameters `[n, k, d]` over `F` are *near optimal* if linear `[n, k, ≥ d]` and
`[n, k, ≥ d + 2]` codes exist while no linear `[n, k, ≥ d + 3]` code exists (`main.tex:93`). -/
def IsNearOptimalCodeParams (F : Type*) [Field F] [DecidableEq F] (n k d : ℕ) : Prop :=
  HasLinearCodeParams F n k d ∧
    HasLinearCodeParams F n k (d + 2) ∧ ¬ HasLinearCodeParams F n k (d + 3)

variable {F : Type*} [Field F] [DecidableEq F]

theorem isOptimalCodeParams_def (n k d : ℕ) :
    IsOptimalCodeParams F n k d =
      (HasLinearCodeParams F n k d ∧ ¬ HasLinearCodeParams F n k (d + 1)) := rfl

@[simp, grind =]
theorem isOptimalCodeParams_iff {n k d : ℕ} :
    IsOptimalCodeParams F n k d ↔
      HasLinearCodeParams F n k d ∧ ¬ HasLinearCodeParams F n k (d + 1) := Iff.rfl

theorem isAlmostOptimalCodeParams_def (n k d : ℕ) :
    IsAlmostOptimalCodeParams F n k d =
      (HasLinearCodeParams F n k d ∧
        HasLinearCodeParams F n k (d + 1) ∧ ¬ HasLinearCodeParams F n k (d + 2)) := rfl

@[simp, grind =]
theorem isAlmostOptimalCodeParams_iff {n k d : ℕ} :
    IsAlmostOptimalCodeParams F n k d ↔
      HasLinearCodeParams F n k d ∧
        HasLinearCodeParams F n k (d + 1) ∧ ¬ HasLinearCodeParams F n k (d + 2) := Iff.rfl

theorem isNearOptimalCodeParams_def (n k d : ℕ) :
    IsNearOptimalCodeParams F n k d =
      (HasLinearCodeParams F n k d ∧
        HasLinearCodeParams F n k (d + 2) ∧ ¬ HasLinearCodeParams F n k (d + 3)) := rfl

@[simp, grind =]
theorem isNearOptimalCodeParams_iff {n k d : ℕ} :
    IsNearOptimalCodeParams F n k d ↔
      HasLinearCodeParams F n k d ∧
        HasLinearCodeParams F n k (d + 2) ∧ ¬ HasLinearCodeParams F n k (d + 3) := Iff.rfl

theorem IsOptimalCodeParams.hasLinearCodeParams {n k d : ℕ} (h : IsOptimalCodeParams F n k d) :
    HasLinearCodeParams F n k d := h.1

theorem IsAlmostOptimalCodeParams.of_optimal_succ {n k d : ℕ}
    (hopt : IsOptimalCodeParams F n k (d + 1)) : IsAlmostOptimalCodeParams F n k d :=
  ⟨hopt.1.mono_dist (Nat.le_succ d), hopt.1, hopt.2⟩

theorem IsNearOptimalCodeParams.of_optimal_add_two {n k d : ℕ}
    (hopt : IsOptimalCodeParams F n k (d + 2)) : IsNearOptimalCodeParams F n k d :=
  ⟨hopt.1.mono_dist (by omega), hopt.1, hopt.2⟩

theorem isOptimalCodeParams_iff_forall {n k d : ℕ} :
    IsOptimalCodeParams F n k d ↔
      HasLinearCodeParams F n k d ∧ ∀ d', HasLinearCodeParams F n k d' → d' ≤ d := by
  rw [isOptimalCodeParams_iff]
  refine and_congr_right fun _ ↦ ⟨fun hno d' hd' ↦ by_contra fun hgt ↦ ?_,
    fun hall h ↦ absurd (hall (d + 1) h) (by omega)⟩
  exact hno (hd'.mono_dist (by omega))

theorem griesmerBound_lt_griesmerBound_succ (q : ℕ) {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    griesmerBound q k d < griesmerBound q k (d + 1) := by
  rw [griesmerBound_def, griesmerBound_def]
  have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr hk
  rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h0]
  have hrest : ∑ j ∈ (Finset.range k).erase 0, (d + q ^ j - 1) / q ^ j ≤
      ∑ j ∈ (Finset.range k).erase 0, (d + 1 + q ^ j - 1) / q ^ j :=
    Finset.sum_le_sum fun j _ ↦ Nat.div_le_div_right (by omega)
  simp only [pow_zero, Nat.add_sub_cancel, Nat.div_one] at hrest ⊢
  omega

theorem isOptimalCodeParams_of_lt_griesmerBound [Fintype F] {n k d : ℕ} (hk : 1 ≤ k)
    (h : HasLinearCodeParams F n k d)
    (hlt : n < griesmerBound (Fintype.card F) k (d + 1)) :
    IsOptimalCodeParams F n k d :=
  ⟨h, not_hasLinearCodeParams_of_lt_griesmerBound hk hlt⟩

theorem isOptimalCodeParams_of_griesmer [Fintype F] {k d : ℕ} (hk : 1 ≤ k)
    (h : HasLinearCodeParams F (griesmerBound (Fintype.card F) k d) k d) :
    IsOptimalCodeParams F (griesmerBound (Fintype.card F) k d) k d :=
  isOptimalCodeParams_of_lt_griesmerBound hk h
    (griesmerBound_lt_griesmerBound_succ (Fintype.card F) hk d)

end OptimalityDefs

section NonzeroWeightCount

variable {F ι : Type*} [Semiring F] [Fintype ι] [DecidableEq F]

/-- Number of distinct positive Hamming weights occurring with nonzero count in `C`. -/
noncomputable def nonzeroWeightCount (C : LinearCode F ι) : ℕ :=
  {w : ℕ | 0 < w ∧ (C : Set (ι → F)).weightDistribution w ≠ 0}.ncard

theorem nonzeroWeightCount_def (C : LinearCode F ι) :
    nonzeroWeightCount C =
      {w : ℕ | 0 < w ∧ (C : Set (ι → F)).weightDistribution w ≠ 0}.ncard := rfl

/-- Monomially equivalent codes have the same number of nonzero weights. -/
theorem nonzeroWeightCount_eq_of_isMonomialEquivalent {κ R : Type*} [CommSemiring R]
    [Fintype κ] [DecidableEq R] {C : LinearCode R ι} {D : LinearCode R κ}
    (h : IsMonomialEquivalent C D) :
    nonzeroWeightCount C = nonzeroWeightCount D := by
  simp_rw [nonzeroWeightCount_def, h.weightDistribution_eq]

/-- If the positive weights occurring with nonzero count in `C` form `W : Finset ℕ`, then
`nonzeroWeightCount C = W.card`. -/
theorem nonzeroWeightCount_eq_card_finset (C : LinearCode F ι) (W : Finset ℕ)
    (hiff : ∀ w : ℕ, 0 < w ∧ (C : Set (ι → F)).weightDistribution w ≠ 0 ↔ w ∈ W) :
    nonzeroWeightCount C = W.card := by
  have hset : {w : ℕ | 0 < w ∧ (C : Set (ι → F)).weightDistribution w ≠ 0} = (W : Set ℕ) := by
    ext w; exact hiff w
  rw [nonzeroWeightCount_def, hset, Set.ncard_coe_finset]

end NonzeroWeightCount

/-! ### Condition 2 bounds and exact Griesmer defect formula -/

section ArithmeticGuards

/-- **Condition 2 guards**: if `2 ≤ q` and `∑ i : Fin h, (q ^ u i - 1) < q ^ k - q ^ (k - 1)`,
then `1 ≤ k`, every `u i ≤ k - 1`, and (when `∀ i, 1 ≤ u i`)
`∑ i, q ^ (u i - 1) < q ^ (k - 1)` and `∑ i, qarySimplexLength q (u i) < qarySimplexLength q k`. -/
theorem sum_pow_sub_one_lt_of_cond2 {q k h : ℕ} (hq : 2 ≤ q) {u : Fin h → ℕ}
    (hcond2 : ∑ i : Fin h, (q ^ u i - 1) < q ^ k - q ^ (k - 1)) :
    1 ≤ k ∧ (∀ i : Fin h, u i ≤ k - 1) ∧
      ((∀ i : Fin h, 1 ≤ u i) →
        ∑ i : Fin h, q ^ (u i - 1) < q ^ (k - 1) ∧
          ∑ i : Fin h, qarySimplexLength q (u i) < qarySimplexLength q k) := by
  have hk : 1 ≤ k := by
    by_contra hk0
    have h0 : k = 0 := by omega
    subst h0
    simp at hcond2
  have hu_le : ∀ i : Fin h, u i ≤ k - 1 := by
    intro i
    by_contra hgt
    have hle : k ≤ u i := by omega
    have hpow : q ^ k - 1 ≤ q ^ u i - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hle) 1
    have hsingle := Finset.single_le_sum (f := fun j : Fin h ↦ q ^ u j - 1)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hppos : 1 ≤ q ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  refine ⟨hk, hu_le, fun hpos ↦ ?_⟩
  have h1 : q - 1 ≥ 1 := by omega
  have hterm : ∀ i : Fin h, (q - 1) * q ^ (u i - 1) ≤ q ^ u i - 1 := fun i ↦ by
    have hpow_pos : 1 ≤ q ^ (u i - 1) := Nat.one_le_pow _ _ (by omega)
    calc (q - 1) * q ^ (u i - 1) = q * q ^ (u i - 1) - q ^ (u i - 1) := by
          rw [Nat.sub_one_mul]
      _ = q ^ u i - q ^ (u i - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (hpos i)]
      _ ≤ q ^ u i - 1 := Nat.sub_le_sub_left hpow_pos _
  have hmul : (q - 1) * ∑ i : Fin h, q ^ (u i - 1) < (q - 1) * q ^ (k - 1) := by
    calc (q - 1) * ∑ i : Fin h, q ^ (u i - 1)
        = ∑ i : Fin h, (q - 1) * q ^ (u i - 1) := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin h, (q ^ u i - 1) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ < q ^ k - q ^ (k - 1) := hcond2
      _ = q * q ^ (k - 1) - q ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
      _ = (q - 1) * q ^ (k - 1) := by rw [Nat.sub_one_mul]
  have hsum_lt : ∑ i : Fin h, q ^ (u i - 1) < q ^ (k - 1) :=
    Nat.lt_of_mul_lt_mul_left hmul
  have hsum_s : (q - 1) * ∑ i : Fin h, qarySimplexLength q (u i) <
      (q - 1) * qarySimplexLength q k := by
    have hs_eq : ∀ m : ℕ, (q - 1) * qarySimplexLength q m = q ^ m - 1 := fun m ↦ by
      have h := sub_one_mul_qarySimplexLength_add_one (by omega : 1 ≤ q) m; omega
    calc (q - 1) * ∑ i : Fin h, qarySimplexLength q (u i)
        = ∑ i : Fin h, (q - 1) * qarySimplexLength q (u i) := Finset.mul_sum _ _ _
      _ = ∑ i : Fin h, (q ^ u i - 1) := Finset.sum_congr rfl fun i _ ↦ hs_eq (u i)
      _ < q ^ k - q ^ (k - 1) := hcond2
      _ ≤ q ^ k - 1 := Nat.sub_le_sub_left (Nat.one_le_pow _ _ (by omega)) _
      _ = (q - 1) * qarySimplexLength q k := (hs_eq k).symm
  exact ⟨hsum_lt, Nat.lt_of_mul_lt_mul_left hsum_s⟩

private lemma ceil_sub_mul_div {Q M A : ℕ} (hM : 0 < M) (hA : A ≤ Q * M) :
    (Q * M - A + M - 1) / M + A / M = Q := by
  set Aq := A / M
  set Ar := A % M
  have hdm : Aq * M + Ar = A := by
    dsimp [Aq, Ar]; rw [Nat.mul_comm]; exact Nat.div_add_mod A M
  have hlt : Ar < M := Nat.mod_lt A hM
  have hAQ : Aq * M ≤ Q * M := by omega
  have hq_le : Aq ≤ Q := Nat.le_of_mul_le_mul_right hAQ hM
  rcases Nat.eq_zero_or_pos Ar with h0 | hpos
  · have hmul : (Q - Aq) * M + Aq * M = Q * M := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hq_le]
    have hsub : Q * M - A + M - 1 = (M - 1) + (Q - Aq) * M := by omega
    rw [hsub, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt (by omega), zero_add]
    omega
  · have hq_lt : Aq + 1 ≤ Q := by
      by_contra hnot
      have hQle : Q ≤ Aq := by omega
      have hqm : Q * M ≤ Aq * M := Nat.mul_le_mul_right M hQle
      omega
    have hmul : (Q - Aq - 1) * M + M + Aq * M = Q * M := by
      have h1 : (Q - Aq - 1) * M + M = (Q - Aq) * M := by
        calc (Q - Aq - 1) * M + M = (Q - Aq - 1) * M + 1 * M := by rw [one_mul]
          _ = (Q - Aq - 1 + 1) * M := by rw [Nat.add_mul]
          _ = (Q - Aq) * M := by rw [Nat.sub_add_cancel (by omega : 1 ≤ Q - Aq)]
      rw [h1, ← Nat.add_mul, Nat.sub_add_cancel hq_le]
    have hmul2 : (Q - Aq) * M + Aq * M = Q * M := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hq_le]
    have hsub : Q * M - A + M - 1 = (M - 1 - Ar) + (Q - Aq) * M := by omega
    rw [hsub, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt (by omega), zero_add]
    omega

/-- **Exact Griesmer defect identity** for `(e, k, u)` with `2 ≤ q`, `1 ≤ k`, `∀ i, 1 ≤ u i ≤ k`,
and `∑ i, q ^ (u i - 1) ≤ q ^ (k - 1)`:
$$g_q(k, d) + \sum_{j \in [1, k)} \left\lfloor \frac{e \sum_{u_i \le j} q^{u_i - 1}}{q^j}
\right\rfloor = n$$
where $n = e [k]_q - e \sum_i [u_i]_q$ and $d = e(q^{k-1} - \sum_i q^{u_i - 1})$. -/
theorem griesmerDefect_ss_add {q e k h : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    {u : Fin h → ℕ} (hu1 : ∀ i : Fin h, 1 ≤ u i) (huk : ∀ i : Fin h, u i ≤ k)
    (hle : ∑ i : Fin h, q ^ (u i - 1) ≤ q ^ (k - 1)) :
    griesmerBound q k (e * (q ^ (k - 1) - ∑ i : Fin h, q ^ (u i - 1))) +
        ∑ j ∈ Finset.Ico 1 k,
          (e * ∑ i ∈ Finset.univ.filter (fun i ↦ u i ≤ j), q ^ (u i - 1)) / q ^ j =
      e * qarySimplexLength q k - e * ∑ i : Fin h, qarySimplexLength q (u i) := by
  have hq0 : 0 < q := by omega
  set d := e * (q ^ (k - 1) - ∑ i : Fin h, q ^ (u i - 1))
  have hsum_term : ∀ j ∈ Finset.range k,
      (d + q ^ j - 1) / q ^ j +
          (e * ∑ i ∈ Finset.univ.filter (fun i ↦ u i ≤ j), q ^ (u i - 1)) / q ^ j =
        e * q ^ (k - 1 - j) -
          e * ∑ i ∈ Finset.univ.filter (fun i ↦ j < u i), q ^ (u i - 1 - j) := by
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    have hjp : 0 < q ^ j := Nat.pow_pos hq0
    set Slo := ∑ i ∈ Finset.univ.filter (fun i ↦ u i ≤ j), q ^ (u i - 1)
    set Shi := ∑ i ∈ Finset.univ.filter (fun i ↦ j < u i), q ^ (u i - 1)
    have hsplit : ∑ i : Fin h, q ^ (u i - 1) = Slo + Shi := by
      have hp := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin h))
        (fun i ↦ u i ≤ j) (fun i ↦ q ^ (u i - 1))
      simpa only [not_le] using hp.symm
    have hshi_eq :
        Shi = q ^ j * ∑ i ∈ Finset.univ.filter (fun i ↦ j < u i), q ^ (u i - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : j < u i := (Finset.mem_filter.mp hi).2
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hqk_eq : q ^ (k - 1) = q ^ j * q ^ (k - 1 - j) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hshi_le : ∑ i ∈ Finset.univ.filter (fun i ↦ j < u i), q ^ (u i - 1 - j) ≤
        q ^ (k - 1 - j) := by
      have h1 : Shi ≤ q ^ (k - 1) := by rw [hsplit] at hle; omega
      rw [hshi_eq, hqk_eq] at h1
      exact Nat.le_of_mul_le_mul_left h1 hjp
    set Q := e * (q ^ (k - 1 - j) -
      ∑ i ∈ Finset.univ.filter (fun i ↦ j < u i), q ^ (u i - 1 - j))
    have hQ_eq : Q = e * q ^ (k - 1 - j) -
        e * ∑ i ∈ Finset.univ.filter (fun i ↦ j < u i), q ^ (u i - 1 - j) := by
      dsimp [Q]; rw [Nat.mul_sub]
    have hd_eq : d + e * Slo = Q * q ^ j := by
      calc d + e * Slo = e * (q ^ (k - 1) - (Slo + Shi) + Slo) := by
            dsimp [d]; rw [← hsplit, Nat.mul_add]
        _ = e * (q ^ (k - 1) - Shi) := by congr 1; omega
        _ = e * (q ^ j * (q ^ (k - 1 - j) -
              ∑ i ∈ Finset.filter (fun i ↦ j < u i) Finset.univ, q ^ (u i - 1 - j))) := by
            congr 1; rw [Nat.mul_sub, ← hqk_eq, ← hshi_eq]
        _ = Q * q ^ j := by dsimp [Q]; ring
    have hle_A : e * Slo ≤ Q * q ^ j := by omega
    have hd_sub : d = Q * q ^ j - e * Slo := by omega
    rw [← hQ_eq, hd_sub]
    exact ceil_sub_mul_div hjp hle_A
  have hQ_sum : ∀ j ∈ Finset.range k,
      e * ∑ i ∈ Finset.univ.filter (fun i ↦ j < u i), q ^ (u i - 1 - j) ≤
        e * q ^ (k - 1 - j) := fun j hj ↦ by
    have hjk : j < k := Finset.mem_range.mp hj
    have hjp : 0 < q ^ j := Nat.pow_pos hq0
    have h1 : ∑ i ∈ Finset.univ.filter (fun i ↦ j < u i), q ^ (u i - 1) ≤ q ^ (k - 1) :=
      le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) hle
    have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ j < u i), q ^ (u i - 1) =
        q ^ j * ∑ i ∈ Finset.univ.filter (fun i ↦ j < u i), q ^ (u i - 1 - j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← pow_add, Nat.add_sub_of_le (by have := (Finset.mem_filter.mp hi).2; omega)]
    have h3 : q ^ (k - 1) = q ^ j * q ^ (k - 1 - j) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [h2, h3] at h1
    exact Nat.mul_le_mul_left e (Nat.le_of_mul_le_mul_left h1 hjp)
  have htot := Finset.sum_congr rfl hsum_term
  rw [Finset.sum_add_distrib, ← griesmerBound_def] at htot
  have hico : ∑ j ∈ Finset.range k,
        (e * ∑ i ∈ Finset.univ.filter (fun i ↦ u i ≤ j), q ^ (u i - 1)) / q ^ j =
      ∑ j ∈ Finset.Ico 1 k,
        (e * ∑ i ∈ Finset.univ.filter (fun i ↦ u i ≤ j), q ^ (u i - 1)) / q ^ j := by
    have hsplit : Finset.range k = insert 0 (Finset.Ico 1 k) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hflt0 : (Finset.univ.filter fun i : Fin h ↦ u i ≤ 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ ↦ by have := hu1 i; omega
    have hzero0 :
        (e * ∑ i ∈ Finset.univ.filter (fun i ↦ u i ≤ 0), q ^ (u i - 1)) / q ^ 0 = 0 := by
      rw [hflt0]; simp
    rw [hsplit, Finset.sum_insert (by simp), hzero0, zero_add]
  have hsimp_rhs : ∑ j ∈ Finset.range k,
        (e * q ^ (k - 1 - j) -
          e * ∑ i ∈ Finset.univ.filter (fun i ↦ j < u i), q ^ (u i - 1 - j)) =
      e * qarySimplexLength q k - e * ∑ i : Fin h, qarySimplexLength q (u i) := by
    have hsum1 : ∑ j ∈ Finset.range k, e * q ^ (k - 1 - j) = e * qarySimplexLength q k := by
      rw [← Finset.mul_sum, qarySimplexLength_def, ← Finset.sum_range_reflect (fun j ↦ q ^ j) k]
    have hsum2 : ∑ j ∈ Finset.range k,
          e * ∑ i ∈ Finset.univ.filter (fun i ↦ j < u i), q ^ (u i - 1 - j) =
        e * ∑ i : Fin h, qarySimplexLength q (u i) := by
      rw [← Finset.mul_sum]
      congr 1
      have hite : ∑ j ∈ Finset.range k,
            ∑ i ∈ Finset.univ.filter (fun i ↦ j < u i), q ^ (u i - 1 - j) =
          ∑ j ∈ Finset.range k, ∑ i : Fin h, if j < u i then q ^ (u i - 1 - j) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_filter]
      rw [hite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter]
      have hflt : (Finset.range k).filter (fun j ↦ j < u i) = Finset.range (u i) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]
        have := huk i; omega
      rw [hflt, qarySimplexLength_def, ← Finset.sum_range_reflect (fun j ↦ q ^ j) (u i)]
    have hsub_sum :
        ∑ j ∈ Finset.range k,
            (e * q ^ (k - 1 - j) -
              e * ∑ i ∈ Finset.univ.filter (fun i ↦ j < u i), q ^ (u i - 1 - j)) +
          ∑ j ∈ Finset.range k,
            e * ∑ i ∈ Finset.univ.filter (fun i ↦ j < u i), q ^ (u i - 1 - j) =
        ∑ j ∈ Finset.range k, e * q ^ (k - 1 - j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j hj ↦ Nat.sub_add_cancel (hQ_sum j hj)
    omega
  rw [hico, hsimp_rhs] at htot
  exact htot

/-- Strictly increasing dimensions (`StrictMono u`) with `e ≤ q - 1` have Griesmer defect `0`. -/
theorem griesmerDefect_ss_eq_zero_of_strictMono {q e k h : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (he : e ≤ q - 1) {u : Fin h → ℕ} (hstrict : StrictMono u) (hu1 : ∀ i : Fin h, 1 ≤ u i)
    (huk : ∀ i : Fin h, u i ≤ k) (hle : ∑ i : Fin h, q ^ (u i - 1) ≤ q ^ (k - 1)) :
    griesmerDefect q k (e * (q ^ (k - 1) - ∑ i : Fin h, q ^ (u i - 1)))
      (e * qarySimplexLength q k - e * ∑ i : Fin h, qarySimplexLength q (u i)) = 0 := by
  have hdef := griesmerDefect_ss_add (e := e) hq hk hu1 huk hle
  rw [griesmerDefect_def]
  have hsum0 : ∑ j ∈ Finset.Ico 1 k,
      (e * ∑ i ∈ Finset.univ.filter (fun i ↦ u i ≤ j), q ^ (u i - 1)) / q ^ j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    apply Nat.div_eq_of_lt
    have hinj : Function.Injective fun i : Fin h ↦ u i - 1 := fun a b hab ↦ by
      dsimp only at hab
      have ha := hu1 a; have hb := hu1 b
      exact hstrict.injective (by omega)
    have himg : (Finset.univ.filter fun i : Fin h ↦ u i ≤ j).image (fun i ↦ u i - 1) ⊆
        Finset.range j := by
      intro m hm
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
      have hij : u i ≤ j := (Finset.mem_filter.mp hi).2
      have := hu1 i
      exact Finset.mem_range.mpr (by omega)
    have hsum_le : ∑ i ∈ Finset.univ.filter (fun i ↦ u i ≤ j), q ^ (u i - 1) ≤
        ∑ m ∈ Finset.range j, q ^ m := by
      rw [← Finset.sum_image (f := fun m ↦ q ^ m) (by intro a _ b _ h; exact hinj h)]
      exact Finset.sum_le_sum_of_subset himg
    have hsimplex := sub_one_mul_qarySimplexLength_add_one (by omega : 1 ≤ q) j
    rw [qarySimplexLength_def] at hsimplex
    calc e * ∑ i ∈ Finset.univ.filter (fun i ↦ u i ≤ j), q ^ (u i - 1)
        ≤ (q - 1) * ∑ m ∈ Finset.range j, q ^ m := Nat.mul_le_mul he hsum_le
      _ = q ^ j - 1 := by omega
      _ < q ^ j := Nat.sub_lt (Nat.pow_pos (by omega)) one_pos
  omega

/-- Constant-dimension defect bound: when all `u i = u₀` with `1 ≤ h ≤ q` and `e ≤ q - 1`,
the Griesmer defect is at most `h - 1`. -/
theorem griesmerDefect_ss_le_of_const {q e k h u₀ : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (he : e ≤ q - 1)
    (hhpos : 1 ≤ h) (hhq : h ≤ q) (hu₀1 : 1 ≤ u₀) (hu₀k : u₀ ≤ k)
    (hle : h * q ^ (u₀ - 1) ≤ q ^ (k - 1)) :
    griesmerDefect q k (e * (q ^ (k - 1) - h * q ^ (u₀ - 1)))
        (e * qarySimplexLength q k - e * (h * qarySimplexLength q u₀)) ≤
      h - 1 := by
  let u : Fin h → ℕ := fun _ ↦ u₀
  have hsu1 : ∑ i : Fin h, q ^ (u i - 1) = h * q ^ (u₀ - 1) := by simp [u]
  have hss : ∑ i : Fin h, qarySimplexLength q (u i) = h * qarySimplexLength q u₀ := by simp [u]
  have hdef := griesmerDefect_ss_add (e := e) hq hk (u := u) (fun _ ↦ hu₀1) (fun _ ↦ hu₀k)
    (hsu1 ▸ hle)
  rw [hsu1, hss] at hdef
  rw [griesmerDefect_def, ← hdef, Nat.add_sub_cancel_left]
  by_cases hlt : k ≤ u₀
  · have h0 : ∑ j ∈ Finset.Ico 1 k,
        (e * ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ u i ≤ j), q ^ (u i - 1)) / q ^ j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hju : j < u₀ := by have := Finset.mem_Ico.mp hj; omega
      have hflt : (Finset.univ.filter fun i : Fin h ↦ u i ≤ j) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i _ ↦ by dsimp [u]; omega
      simp [hflt]
    omega
  · have hsplit : Finset.Ico 1 k = Finset.Ico 1 u₀ ∪ insert u₀ (Finset.Ico (u₀ + 1) k) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert]; omega
    have hdisj : Disjoint (Finset.Ico 1 u₀) (insert u₀ (Finset.Ico (u₀ + 1) k)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_Ico, Finset.mem_insert] at hj1 hj2; omega
    have hlow : ∑ j ∈ Finset.Ico 1 u₀,
        (e * ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ u i ≤ j), q ^ (u i - 1)) / q ^ j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hju : j < u₀ := (Finset.mem_Ico.mp hj).2
      have hflt : (Finset.univ.filter fun i : Fin h ↦ u i ≤ j) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i _ ↦ by dsimp [u]; omega
      simp [hflt]
    have hhigh : ∑ j ∈ Finset.Ico (u₀ + 1) k,
        (e * ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ u i ≤ j), q ^ (u i - 1)) / q ^ j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hju : u₀ + 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hflt : (Finset.univ.filter fun i : Fin h ↦ u i ≤ j) = Finset.univ :=
        Finset.filter_eq_self.mpr fun i _ ↦ by dsimp [u]; omega
      rw [hflt, hsu1]
      apply Nat.div_eq_of_lt
      have hqpow : q ^ j = q ^ 2 * q ^ (j - 2) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hsub : q ^ (u₀ - 1) ≤ q ^ (j - 2) := Nat.pow_le_pow_right (by omega) (by omega)
      calc e * (h * q ^ (u₀ - 1)) ≤ (q - 1) * (q * q ^ (j - 2)) :=
            Nat.mul_le_mul he (Nat.mul_le_mul hhq hsub)
        _ = (q * (q - 1)) * q ^ (j - 2) := by ring
        _ < (q * q) * q ^ (j - 2) := by
            have hpowpos := Nat.pow_pos (by omega : 0 < q) (n := j - 2)
            have hqq : q * (q - 1) < q * q := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
            exact Nat.mul_lt_mul_of_pos_right hqq hpowpos
        _ = q ^ j := by rw [← pow_two, ← hqpow]
    have hmid : (e * ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ u i ≤ u₀),
        q ^ (u i - 1)) / q ^ u₀ ≤ h - 1 := by
      have hflt : (Finset.univ.filter fun i : Fin h ↦ u i ≤ u₀) = Finset.univ :=
        Finset.filter_eq_self.mpr fun i _ ↦ le_rfl
      rw [hflt, hsu1]
      have hqu : q ^ u₀ = q * q ^ (u₀ - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hu₀1]
      have hpos_qu : 0 < q ^ u₀ := Nat.pow_pos (by omega)
      rw [Nat.div_le_iff_le_mul_add_pred hpos_qu]
      have h_split : (q - 1) * (h * q ^ (u₀ - 1)) =
          (h - 1) * (q * q ^ (u₀ - 1)) + (q - h) * q ^ (u₀ - 1) := by
        calc (q - 1) * (h * q ^ (u₀ - 1))
            = ((q - 1) * h) * q ^ (u₀ - 1) := by ring
          _ = ((h - 1) * q + (q - h)) * q ^ (u₀ - 1) := by
              congr 1
              zify [show 1 ≤ q by omega, show 1 ≤ h by omega, hhq]
              ring
          _ = (h - 1) * (q * q ^ (u₀ - 1)) + (q - h) * q ^ (u₀ - 1) := by ring
      calc e * (h * q ^ (u₀ - 1)) ≤ (q - 1) * (h * q ^ (u₀ - 1)) := Nat.mul_le_mul_right _ he
        _ = (h - 1) * q ^ u₀ + (q - h) * q ^ (u₀ - 1) := by rw [h_split, hqu]
        _ ≤ q ^ u₀ * (h - 1) + (q ^ u₀ - 1) := by
            have h1 : (q - h) * q ^ (u₀ - 1) ≤ (q - 1) * q ^ (u₀ - 1) :=
              Nat.mul_le_mul_right _ (by omega)
            have h2 : (q - 1) * q ^ (u₀ - 1) = q ^ u₀ - q ^ (u₀ - 1) := by
              rw [Nat.sub_one_mul, ← hqu]
            have h3 : 1 ≤ q ^ (u₀ - 1) := Nat.one_le_pow _ _ (by omega)
            rw [mul_comm (h - 1) (q ^ u₀)]
            omega
    rw [hsplit, Finset.sum_union hdisj, hlow, zero_add,
      Finset.sum_insert (by simp), hhigh, add_zero]
    exact hmid

private lemma prefix_sum_blocks_step {q e t : ℕ} (hq : 2 ≤ q) (he : e ≤ q - 1)
    {v s : Fin t → ℕ} (hv1 : ∀ r : Fin t, 1 ≤ v r)
    (hs : ∀ r : Fin t, s r ≤ q) (r₀ : Fin t)
    (hpref : (∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ i.1 < r₀.1),
        e * (s i * q ^ (v i - 1))) < q ^ (v r₀ - 1)) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ i.1 ≤ r₀.1),
        e * (s i * q ^ (v i - 1))) < q ^ (v r₀ + 1) := by
  have hflt : Finset.univ.filter (fun i : Fin t ↦ i.1 ≤ r₀.1) =
      insert r₀ (Finset.univ.filter (fun i : Fin t ↦ i.1 < r₀.1)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun h ↦ (eq_or_lt_of_le h).elim (fun heq ↦ Or.inl (Fin.ext heq)) Or.inr,
      fun h ↦ h.elim (fun h ↦ h ▸ le_rfl) le_of_lt⟩
  rw [hflt, Finset.sum_insert (by simp)]
  have hterm : e * (s r₀ * q ^ (v r₀ - 1)) ≤ (q ^ 2 - q) * q ^ (v r₀ - 1) := by
    have h1 : e * s r₀ ≤ (q - 1) * q := Nat.mul_le_mul he (hs r₀)
    have h2 : (q - 1) * q = q ^ 2 - q := by rw [Nat.sub_one_mul, sq]
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (h2 ▸ h1)
  have hstep : q ^ (v r₀ - 1) + (q ^ 2 - q) * q ^ (v r₀ - 1) ≤ q ^ (v r₀ + 1) := by
    have hq1 : q ≤ q ^ 2 := by nlinarith
    have hadd : q ^ (v r₀ - 1) + (q ^ 2 - q) * q ^ (v r₀ - 1) =
        (1 + (q ^ 2 - q)) * q ^ (v r₀ - 1) := by ring
    have hle2 : 1 + (q ^ 2 - q) ≤ q ^ 2 := by omega
    have hmul := Nat.mul_le_mul_right (q ^ (v r₀ - 1)) hle2
    have hpow2 : q ^ 2 * q ^ (v r₀ - 1) = q ^ (v r₀ + 1) := by
      rw [← pow_add, show 2 + (v r₀ - 1) = v r₀ + 1 by have := hv1 r₀; omega]
    omega
  omega

private lemma prefix_sum_blocks_lt {q e t : ℕ} (hq : 2 ≤ q) (he : e ≤ q - 1)
    {v s : Fin t → ℕ} (hv1 : ∀ r : Fin t, 1 ≤ v r)
    (hgap : ∀ r : Fin t, ∀ hr : r.1 + 1 < t, v r + 2 ≤ v ⟨r.1 + 1, hr⟩)
    (hs : ∀ r : Fin t, s r ≤ q) :
    ∀ r : ℕ, (hr : r < t) →
      (∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ i.1 < r), e * (s i * q ^ (v i - 1))) <
        q ^ (v ⟨r, hr⟩ - 1) := by
  intro r
  induction r with
  | zero =>
    intro hr
    have hflt : (Finset.univ.filter fun i : Fin t ↦ i.1 < 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ ↦ by omega
    rw [hflt, Finset.sum_empty]
    exact Nat.pow_pos (by omega)
  | succ r ih =>
    intro hr
    let ir : Fin t := ⟨r + 1, hr⟩
    let ir0 : Fin t := ⟨r, by omega⟩
    have hlt_eq : Finset.univ.filter (fun i : Fin t ↦ i.1 < r + 1) =
        Finset.univ.filter (fun i : Fin t ↦ i.1 ≤ ir0.1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ir0]; omega
    rw [hlt_eq]
    have hgap_ir := hgap ir0 hr
    have hpow_le : q ^ (v ir0 + 1) ≤ q ^ (v ir - 1) := by
      refine Nat.pow_le_pow_right (by omega) ?_
      change v ir0 + 2 ≤ v ir at hgap_ir
      omega
    exact (prefix_sum_blocks_step hq he hv1 hs ir0 (ih (by omega))).trans_le hpow_le

/-- **Gap-2 block Griesmer defect bound** (Repaired Theorem 2(3) and Theorem 6(3)):
given `t` dimension levels `v : Fin t → ℕ` with multiplicities `s : Fin t → ℕ` such that
`1 ≤ v r`, `1 ≤ s r ≤ q`, gaps `v r + 2 ≤ v (r + 1)`, and `e ≤ q - 1`, the Griesmer
defect of `(e, k, u)` is at most `∑ r, (s r - 1)`. -/
theorem griesmerDefect_ss_le_of_blocks {q e k t h : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (he : e ≤ q - 1)
    {v s : Fin t → ℕ} (hv1 : ∀ r : Fin t, 1 ≤ v r)
    (hs1 : ∀ r : Fin t, 1 ≤ s r) (hsq : ∀ r : Fin t, s r ≤ q)
    (hgap : ∀ r : Fin t, ∀ hr : r.1 + 1 < t, v r + 2 ≤ v ⟨r.1 + 1, hr⟩)
    {u : Fin h → ℕ}
    (hsum_pow : ∑ i : Fin h, q ^ (u i - 1) = ∑ r : Fin t, s r * q ^ (v r - 1))
    (hsum_len : ∑ i : Fin h, qarySimplexLength q (u i) =
      ∑ r : Fin t, s r * qarySimplexLength q (v r))
    (hfilter_pow : ∀ j : ℕ,
      ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ u i ≤ j), q ^ (u i - 1) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v r ≤ j), s r * q ^ (v r - 1))
    (hu1 : ∀ i : Fin h, 1 ≤ u i) (huk : ∀ i : Fin h, u i ≤ k)
    (hle : ∑ i : Fin h, q ^ (u i - 1) ≤ q ^ (k - 1)) :
    griesmerDefect q k (e * (q ^ (k - 1) - ∑ r : Fin t, s r * q ^ (v r - 1)))
        (e * qarySimplexLength q k - e * ∑ r : Fin t, s r * qarySimplexLength q (v r)) ≤
      ∑ r : Fin t, (s r - 1) := by
  have hdef := griesmerDefect_ss_add (e := e) hq hk hu1 huk hle
  rw [hsum_pow, hsum_len] at hdef
  rw [griesmerDefect_def, ← hdef, Nat.add_sub_cancel_left]
  simp_rw [hfilter_pow]
  have hv_step : ∀ {a : Fin t} (ha : a.1 + 1 < t), v a < v ⟨a.1 + 1, ha⟩ := fun ha ↦ by
    have := hgap _ ha; omega
  have hv_strict : StrictMono v := by
    intro a b hab
    have hnat : ∀ d : ℕ, ∀ x y : Fin t, y.1 = x.1 + 1 + d → v x < v y := by
      intro d
      induction d with
      | zero =>
        intro x y hxy
        have hlt : x.1 + 1 < t := by have := y.2; omega
        have hy : y = ⟨x.1 + 1, hlt⟩ := Fin.ext (by omega)
        rw [hy]
        exact hv_step hlt
      | succ d ih =>
        intro x y hxy
        have hpre : x.1 + 1 + d < t := by have := y.2; omega
        let pre : Fin t := ⟨x.1 + 1 + d, hpre⟩
        have hlt2 : pre.1 + 1 < t := by dsimp [pre]; have := y.2; omega
        have hy : y = ⟨pre.1 + 1, hlt2⟩ := Fin.ext (by dsimp [pre]; omega)
        rw [hy]
        exact (ih x pre rfl).trans (hv_step hlt2)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
    exact hnat m a b (by omega)
  have hterm_le : ∀ j ∈ Finset.Ico 1 k,
      (e * ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v r ≤ j), s r * q ^ (v r - 1)) / q ^ j ≤
        ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v r = j), (s r - 1) := by
    intro j hj
    have hjp : 0 < q ^ j := Nat.pow_pos (by omega)
    by_cases hex : ∃ r : Fin t, v r = j
    · obtain ⟨r₀, hr₀⟩ := hex
      have hflt_eq : (Finset.univ.filter fun r : Fin t ↦ v r = j) = {r₀} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hv ↦ hv_strict.injective (hv.trans hr₀.symm), fun h ↦ h ▸ hr₀⟩
      rw [hflt_eq, Finset.sum_singleton]
      have hsplit_le : Finset.univ.filter (fun r : Fin t ↦ v r ≤ j) =
          insert r₀ (Finset.univ.filter (fun r : Fin t ↦ r.1 < r₀.1)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hvr
          rcases Nat.lt_trichotomy r.1 r₀.1 with hlt | heq | hgt
          · exact Or.inr hlt
          · exact Or.inl (Fin.ext heq)
          · have : v r₀ < v r := hv_strict hgt
            omega
        · rintro (rfl | hlt)
          · exact hr₀.le
          · exact (hv_strict hlt).le.trans hr₀.le
      rw [hsplit_le, Finset.sum_insert (by simp), Nat.mul_add]
      have hpref := prefix_sum_blocks_lt hq he hv1 hgap hsq r₀.1 r₀.2
      rw [← Finset.mul_sum] at hpref
      have hlt_all :
          e * (s r₀ * q ^ (v r₀ - 1)) +
            e * ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ r.1 < r₀.1),
              s r * q ^ (v r - 1) <
            s r₀ * q ^ j := by
        have h1 : e * (s r₀ * q ^ (v r₀ - 1)) ≤ (q - 1) * (s r₀ * q ^ (v r₀ - 1)) :=
          Nat.mul_le_mul_right _ he
        have hq_eq : q ^ j = q * q ^ (v r₀ - 1) := by
          rw [← hr₀, ← pow_succ', Nat.sub_add_cancel (hv1 r₀)]
        have hmul_le : q ^ (v r₀ - 1) ≤ s r₀ * q ^ (v r₀ - 1) := by
          simpa using Nat.mul_le_mul_right (q ^ (v r₀ - 1)) (hs1 r₀)
        have hsub : (q - 1) * (s r₀ * q ^ (v r₀ - 1)) + q ^ (v r₀ - 1) ≤ s r₀ * q ^ j := by
          rw [hq_eq, Nat.sub_one_mul]
          have hq_pos_mul : s r₀ * q ^ (v r₀ - 1) ≤ q * (s r₀ * q ^ (v r₀ - 1)) :=
            Nat.le_mul_of_pos_left _ (by omega)
          have hring : q * (s r₀ * q ^ (v r₀ - 1)) = s r₀ * (q * q ^ (v r₀ - 1)) := by ring
          omega
        exact (Nat.add_lt_add_of_le_of_lt h1 hpref).trans_le hsub
      have hdiv_lt : (e * (s r₀ * q ^ (v r₀ - 1)) +
          e * ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ r.1 < r₀.1),
            s r * q ^ (v r - 1)) / q ^ j < s r₀ :=
        Nat.div_lt_of_lt_mul (hlt_all.trans_eq (mul_comm _ _))
      omega
    · have hflt0 : (Finset.univ.filter fun r : Fin t ↦ v r = j) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun r _ hr ↦ hex ⟨r, hr⟩
      rw [hflt0, Finset.sum_empty]
      refine Nat.le_zero.mpr (Nat.div_eq_of_lt ?_)
      by_cases hex_gt : ∃ r : Fin t, j < v r
      · let S := Finset.univ.filter (fun r : Fin t ↦ j < v r)
        have hSne : S.Nonempty := by
          obtain ⟨r, hr⟩ := hex_gt
          exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
        obtain ⟨r₀, hr₀S, hr₀_min⟩ := S.exists_min_image (fun r : Fin t ↦ r.1) hSne
        have hj_lt_r₀ : j < v r₀ := (Finset.mem_filter.mp hr₀S).2
        have hflt_lt : Finset.univ.filter (fun r : Fin t ↦ v r ≤ j) =
            Finset.univ.filter (fun r : Fin t ↦ r.1 < r₀.1) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hvr
            by_contra hnot
            have hle_r : r₀.1 ≤ r.1 := by omega
            have hle_v : v r₀ ≤ v r := hv_strict.monotone hle_r
            omega
          · intro hrlt
            by_contra hgt
            have hmem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, by omega⟩
            have := hr₀_min r hmem
            omega
        rcases eq_or_ne r₀.1 0 with hr0 | hrpos
        · have hflt_empty : (Finset.univ.filter fun r : Fin t ↦ r.1 < r₀.1) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun r _ ↦ by omega
          rw [hflt_lt, hflt_empty, Finset.sum_empty, mul_zero]
          exact hjp
        · let r₁ : Fin t := ⟨r₀.1 - 1, by omega⟩
          have hr₁_lt : Finset.univ.filter (fun r : Fin t ↦ r.1 < r₀.1) =
              Finset.univ.filter (fun r : Fin t ↦ r.1 ≤ r₁.1) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, r₁]; omega
          have hr₁_not : r₁ ∉ S := fun hm ↦ by
            have := hr₀_min r₁ hm
            dsimp [r₁] at this
            omega
          have hr₁_le : v r₁ ≤ j := by
            by_contra hlt
            exact hr₁_not (Finset.mem_filter.mpr ⟨Finset.mem_univ r₁, not_le.mp hlt⟩)
          have hr₁_ne : v r₁ ≠ j := fun heq ↦ hex ⟨r₁, heq⟩
          rw [hflt_lt, hr₁_lt, Finset.mul_sum]
          have hpref := prefix_sum_blocks_lt hq he hv1 hgap hsq r₁.1 r₁.2
          have hstep := prefix_sum_blocks_step hq he hv1 hsq r₁ hpref
          exact hstep.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
      · have hall_le : ∀ r : Fin t, v r < j := fun r ↦ by
          have h1 : ¬ j < v r := fun hlt ↦ hex_gt ⟨r, hlt⟩
          have h2 : v r ≠ j := fun heq ↦ hex ⟨r, heq⟩
          omega
        have hflt_all : Finset.univ.filter (fun r : Fin t ↦ v r ≤ j) = Finset.univ :=
          Finset.filter_eq_self.mpr fun r _ ↦ (hall_le r).le
        rw [hflt_all]
        rcases eq_or_ne t 0 with rfl | ht
        · simp [hjp]
        · let rL : Fin t := ⟨t - 1, Nat.sub_lt (Nat.pos_of_ne_zero ht) one_pos⟩
          have hflt_rL : (Finset.univ : Finset (Fin t)) =
              Finset.univ.filter (fun r : Fin t ↦ r.1 ≤ rL.1) := by
            ext r; simp only [Finset.mem_univ, Finset.mem_filter, true_and, rL]
            exact iff_of_true trivial (Nat.le_sub_one_of_lt r.2)
          rw [hflt_rL, Finset.mul_sum]
          have hpref := prefix_sum_blocks_lt hq he hv1 hgap hsq rL.1 rL.2
          have hstep := prefix_sum_blocks_step hq he hv1 hsq rL hpref
          exact hstep.trans_le (Nat.pow_le_pow_right (by omega) (Nat.succ_le_of_lt (hall_le rL)))
  calc ∑ j ∈ Finset.Ico 1 k,
        (e * ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v r ≤ j), s r * q ^ (v r - 1)) / q ^ j
      ≤ ∑ j ∈ Finset.Ico 1 k, ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v r = j), (s r - 1) :=
          Finset.sum_le_sum hterm_le
    _ = ∑ r : Fin t, ∑ j ∈ Finset.Ico 1 k, if v r = j then s r - 1 else 0 := by
          simp_rw [Finset.sum_filter]; exact Finset.sum_comm
    _ ≤ ∑ r : Fin t, (s r - 1) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          by_cases hr : v r ∈ Finset.Ico 1 k
          · simp [hr]
          · simp [hr]

private lemma mul_sum_Ico_qpow {q a b : ℕ} (hq : 1 ≤ q) (hab : a ≤ b) :
    (q - 1) * ∑ m ∈ Finset.Ico a b, q ^ m = q ^ b - q ^ a := by
  have ha := sub_one_mul_qarySimplexLength_add_one hq a
  have hb := sub_one_mul_qarySimplexLength_add_one hq b
  rw [qarySimplexLength_def] at ha hb
  have hpart := Finset.sum_range_add_sum_Ico (fun m ↦ q ^ m) hab
  rw [← hpart, Nat.mul_add] at hb
  omega

/-- **Unique-pair Griesmer defect bound** (Repaired Corollary 2): if `v : Fin t → ℕ` is
strictly increasing with `1 ≤ v r`, exactly one `j₀ : Fin t` has `s j₀ = 2` (all other
`r ≠ j₀` have `s r = 1`), and `v j₀ + 2 ≤ v (j₀ + 1)` whenever `j₀ + 1 < t`, then the Griesmer
defect of `(e, k, u)` (`e ≤ q - 1`, `2 ≤ q`) is at most `1`. -/
theorem griesmerDefect_ss_le_one_of_unique_two {q e k t h : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (he : e ≤ q - 1) {v s : Fin t → ℕ} (hv1 : ∀ r : Fin t, 1 ≤ v r)
    (hv_strict : StrictMono v) (j₀ : Fin t) (hsj₀ : s j₀ = 2)
    (hs_other : ∀ r : Fin t, r ≠ j₀ → s r = 1)
    (hgap : ∀ hr : j₀.1 + 1 < t, v j₀ + 2 ≤ v ⟨j₀.1 + 1, hr⟩)
    {u : Fin h → ℕ}
    (hsum_pow : ∑ i : Fin h, q ^ (u i - 1) = ∑ r : Fin t, s r * q ^ (v r - 1))
    (hsum_len : ∑ i : Fin h, qarySimplexLength q (u i) =
      ∑ r : Fin t, s r * qarySimplexLength q (v r))
    (hfilter_pow : ∀ j : ℕ,
      ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ u i ≤ j), q ^ (u i - 1) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v r ≤ j), s r * q ^ (v r - 1))
    (hu1 : ∀ i : Fin h, 1 ≤ u i) (huk : ∀ i : Fin h, u i ≤ k)
    (hle : ∑ i : Fin h, q ^ (u i - 1) ≤ q ^ (k - 1)) :
    griesmerDefect q k (e * (q ^ (k - 1) - ∑ r : Fin t, s r * q ^ (v r - 1)))
        (e * qarySimplexLength q k - e * ∑ r : Fin t, s r * qarySimplexLength q (v r)) ≤ 1 := by
  have hdef := griesmerDefect_ss_add (e := e) hq hk hu1 huk hle
  rw [hsum_pow, hsum_len] at hdef
  rw [griesmerDefect_def, ← hdef, Nat.add_sub_cancel_left]
  simp_rw [hfilter_pow]
  have hq1 : 1 ≤ q := by omega
  have hinj : Function.Injective (fun r : Fin t ↦ v r - 1) := fun a b hab ↦ by
    dsimp only at hab
    have h1 := hv1 a; have h2 := hv1 b
    exact hv_strict.injective (by omega)
  have hprefix_lt : ∀ b : ℕ, b ≤ v j₀ →
      (q - 1) * ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v r < b),
          s r * q ^ (v r - 1) ≤ q ^ (b - 1) - 1 := by
    intro b hb
    have hflt_eq : ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v r < b), s r * q ^ (v r - 1) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v r < b), q ^ (v r - 1) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrb := (Finset.mem_filter.mp hr).2
      have hne : r ≠ j₀ := fun h ↦ by subst h; omega
      rw [hs_other r hne, one_mul]
    rw [hflt_eq]
    have himg : (Finset.univ.filter fun r : Fin t ↦ v r < b).image (fun r ↦ v r - 1) ⊆
        Finset.range (b - 1) := by
      intro m hm
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm
      have h1 := hv1 r
      have h2 := (Finset.mem_filter.mp hr).2
      exact Finset.mem_range.mpr (by omega)
    have hsum_le : ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v r < b), q ^ (v r - 1) ≤
        ∑ m ∈ Finset.range (b - 1), q ^ m := by
      rw [← Finset.sum_image (f := fun m ↦ q ^ m) (by intro x _ y _ h; exact hinj h)]
      exact Finset.sum_le_sum_of_subset himg
    have hsimp := sub_one_mul_qarySimplexLength_add_one hq1 (b - 1)
    rw [qarySimplexLength_def] at hsimp
    calc (q - 1) * ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v r < b), q ^ (v r - 1)
        ≤ (q - 1) * ∑ m ∈ Finset.range (b - 1), q ^ m := Nat.mul_le_mul_left _ hsum_le
      _ = q ^ (b - 1) - 1 := by omega
  have hzero_other : ∀ j ∈ Finset.Ico 1 k, j ≠ v j₀ →
      (e * ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v r ≤ j),
        s r * q ^ (v r - 1)) / q ^ j = 0 := by
    intro j hj hne
    apply Nat.div_eq_of_lt
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hflt_eq : Finset.univ.filter (fun r : Fin t ↦ v r ≤ j) =
          Finset.univ.filter (fun r : Fin t ↦ v r < j + 1) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hflt_eq]
      have hle_pre := hprefix_lt (j + 1) hlt
      rw [Nat.add_sub_cancel] at hle_pre
      calc e * ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v r < j + 1), s r * q ^ (v r - 1)
          ≤ (q - 1) * _ := Nat.mul_le_mul_right _ he
        _ ≤ q ^ j - 1 := hle_pre
        _ < q ^ j := Nat.sub_lt (Nat.pow_pos (by omega)) one_pos
    · have hsplit1 : Finset.univ.filter (fun r : Fin t ↦ v r ≤ j) =
          insert j₀ (Finset.univ.filter (fun r : Fin t ↦ v r < v j₀) ∪
            Finset.univ.filter (fun r : Fin t ↦ v j₀ < v r ∧ v r ≤ j)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_union]
        constructor
        · intro hvr
          rcases lt_trichotomy r j₀ with h1 | rfl | h2
          · exact Or.inr (Or.inl (hv_strict h1))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨hv_strict h2, hvr⟩)
        · rintro (rfl | hlt | ⟨_, hle'⟩) <;> omega
      have hj₀_not : j₀ ∉ Finset.univ.filter (fun r : Fin t ↦ v r < v j₀) ∪
          Finset.univ.filter (fun r : Fin t ↦ v j₀ < v r ∧ v r ≤ j) := by
        simp
      have hdisj_lh : Disjoint (Finset.univ.filter (fun r : Fin t ↦ v r < v j₀))
          (Finset.univ.filter (fun r : Fin t ↦ v j₀ < v r ∧ v r ≤ j)) := by
        rw [Finset.disjoint_left]; intro r hr1 hr2
        simp only [Finset.mem_filter] at hr1 hr2; omega
      have htail : (q - 1) *
          ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v j₀ < v r ∧ v r ≤ j),
            s r * q ^ (v r - 1) ≤ q ^ j - q ^ (v j₀ + 1) := by
        have hflt_eq : ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v j₀ < v r ∧ v r ≤ j),
              s r * q ^ (v r - 1) =
            ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v j₀ < v r ∧ v r ≤ j), q ^ (v r - 1) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hgt' := (Finset.mem_filter.mp hr).2.1
          rw [hs_other r (fun h ↦ by subst h; omega), one_mul]
        rw [hflt_eq]
        have himg : (Finset.univ.filter fun r : Fin t ↦ v j₀ < v r ∧ v r ≤ j).image
            (fun r ↦ v r - 1) ⊆ Finset.Ico (v j₀ + 1) j := by
          intro m hm
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hr).2
          have hj₀_lt_r : j₀ < r := by
            by_contra hnot
            have : r ≤ j₀ := not_lt.mp hnot
            have := hv_strict.monotone this
            omega
          have hnext : j₀.1 + 1 < t := by omega
          have hge_next : v ⟨j₀.1 + 1, hnext⟩ ≤ v r := hv_strict.monotone (by
            change j₀.1 + 1 ≤ r.1; exact hj₀_lt_r)
          have hge2 := hgap hnext
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hsum_le : ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v j₀ < v r ∧ v r ≤ j),
              q ^ (v r - 1) ≤ ∑ m ∈ Finset.Ico (v j₀ + 1) j, q ^ m := by
          rw [← Finset.sum_image (f := fun m ↦ q ^ m) (by intro x _ y _ h; exact hinj h)]
          exact Finset.sum_le_sum_of_subset himg
        exact (Nat.mul_le_mul_left (q - 1) hsum_le).trans_eq (mul_sum_Ico_qpow hq1 hgt)
      have hlow := hprefix_lt (v j₀) le_rfl
      have hpow_succ : q ^ v j₀ = q * q ^ (v j₀ - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (hv1 j₀)]
      have hpow_succ2 : q ^ (v j₀ + 1) = q * q ^ v j₀ := by rw [pow_succ']
      have hp_pos : 1 ≤ q ^ (v j₀ - 1) := Nat.one_le_pow _ _ (by omega)
      have hqpow_le : q ^ (v j₀ + 1) ≤ q ^ j := Nat.pow_le_pow_right hq1 hgt
      have hmid : (q - 1) * (2 * q ^ (v j₀ - 1)) + (q ^ (v j₀ - 1) - 1) < q ^ (v j₀ + 1) := by
        have h1 : (q - 1) * (2 * q ^ (v j₀ - 1)) = 2 * (q * q ^ (v j₀ - 1) - q ^ (v j₀ - 1)) := by
          rw [← mul_assoc, mul_comm (q - 1) 2, mul_assoc, Nat.sub_one_mul]
        have h2 : q ^ (v j₀ - 1) ≤ q * q ^ (v j₀ - 1) := Nat.le_mul_of_pos_left _ (by omega)
        have h3 : 2 * q ^ v j₀ ≤ q * q ^ v j₀ := Nat.mul_le_mul_right _ hq
        rw [hpow_succ2, h1, ← hpow_succ]
        omega
      calc e * ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v r ≤ j), s r * q ^ (v r - 1)
          ≤ (q - 1) * ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v r ≤ j),
              s r * q ^ (v r - 1) := Nat.mul_le_mul_right _ he
        _ = (q - 1) * (s j₀ * q ^ (v j₀ - 1)) +
              (q - 1) * ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v r < v j₀),
                s r * q ^ (v r - 1) +
              (q - 1) * ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v j₀ < v r ∧ v r ≤ j),
                s r * q ^ (v r - 1) := by
            rw [hsplit1, Finset.sum_insert hj₀_not, Finset.sum_union hdisj_lh, Nat.mul_add,
              Nat.mul_add, add_assoc]
        _ ≤ (q - 1) * (2 * q ^ (v j₀ - 1)) + (q ^ (v j₀ - 1) - 1) + (q ^ j - q ^ (v j₀ + 1)) := by
            rw [hsj₀]
            exact Nat.add_le_add (Nat.add_le_add_left hlow _) htail
        _ < q ^ (v j₀ + 1) + (q ^ j - q ^ (v j₀ + 1)) := by omega
        _ = q ^ j := Nat.add_sub_cancel' hqpow_le
  have hone_j₀ : (e * ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v r ≤ v j₀),
      s r * q ^ (v r - 1)) / q ^ v j₀ ≤ 1 := by
    have hsplit : Finset.univ.filter (fun r : Fin t ↦ v r ≤ v j₀) =
        insert j₀ (Finset.univ.filter (fun r : Fin t ↦ v r < v j₀)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h ↦ (eq_or_lt_of_le h).elim (fun heq ↦ Or.inl (hv_strict.injective heq)) Or.inr,
        fun h ↦ h.elim (fun h ↦ h ▸ le_rfl) le_of_lt⟩
    have hlow := hprefix_lt (v j₀) le_rfl
    have hpow_succ : q ^ v j₀ = q * q ^ (v j₀ - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (hv1 j₀)]
    have hlt2 : e * ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v r ≤ v j₀),
        s r * q ^ (v r - 1) < 2 * q ^ v j₀ := by
      have h1 : (q - 1) * (2 * q ^ (v j₀ - 1)) = 2 * (q * q ^ (v j₀ - 1) - q ^ (v j₀ - 1)) := by
        rw [← mul_assoc, mul_comm (q - 1) 2, mul_assoc, Nat.sub_one_mul]
      have hp_pos : 1 ≤ q ^ (v j₀ - 1) := Nat.one_le_pow _ _ (by omega)
      have h2 : q ^ (v j₀ - 1) ≤ q * q ^ (v j₀ - 1) := Nat.le_mul_of_pos_left _ (by omega)
      calc e * ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v r ≤ v j₀), s r * q ^ (v r - 1)
          ≤ (q - 1) * ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v r ≤ v j₀),
              s r * q ^ (v r - 1) := Nat.mul_le_mul_right _ he
        _ = (q - 1) * (2 * q ^ (v j₀ - 1)) +
              (q - 1) * ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v r < v j₀),
                s r * q ^ (v r - 1) := by
            rw [hsplit, Finset.sum_insert (by simp), hsj₀, Nat.mul_add]
        _ ≤ (q - 1) * (2 * q ^ (v j₀ - 1)) + (q ^ (v j₀ - 1) - 1) := Nat.add_le_add_left hlow _
        _ < 2 * q ^ v j₀ := by rw [h1, ← hpow_succ]; omega
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (hlt2.trans_eq (mul_comm _ _)))
  by_cases hj₀_mem : v j₀ ∈ Finset.Ico 1 k
  · rw [← Finset.add_sum_erase _ _ hj₀_mem]
    have hrest : ∑ j ∈ (Finset.Ico 1 k).erase (v j₀),
        (e * ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v r ≤ j),
          s r * q ^ (v r - 1)) / q ^ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦
        hzero_other j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
    rw [hrest, add_zero]
    exact hone_j₀
  · have hzero : ∑ j ∈ Finset.Ico 1 k,
        (e * ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v r ≤ j),
          s r * q ^ (v r - 1)) / q ^ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hzero_other j hj fun h ↦ hj₀_mem (h ▸ hj)
    omega

/-- **Divisibility-plus-defect optimality criterion**: if a `[n, k, d]_q` linear code satisfies
`q ^ (m - 1) ∣ d` (`1 ≤ m ≤ k`) and has Griesmer defect `< m`, then `[n, k, d]_q` is optimal. -/
theorem isOptimalCodeParams_of_griesmerDefect_lt_of_pow_dvd {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n k m d : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k)
    (hdvd : Fintype.card F ^ (m - 1) ∣ d) (h : HasLinearCodeParams F n k d)
    (hdef : griesmerDefect (Fintype.card F) k d n < m) :
    IsOptimalCodeParams F n k d := by
  have hk1 : 1 ≤ k := hm.trans hmk
  have hge := (griesmerBound_le_minLinearCodeLength (F := F) hk1).trans
    (minLinearCodeLength_le_of_exists h)
  have hstep := griesmerBound_add_one_ge_of_pow_dvd
    (Fintype.one_lt_card : 2 ≤ Fintype.card F) hmk hdvd
  rw [griesmerDefect_def] at hdef
  exact isOptimalCodeParams_of_lt_griesmerBound hk1 h (by omega)

end ArithmeticGuards

end Papers.arxiv_2406_10825
