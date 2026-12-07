module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guangping Liang, Yu Zhang, and Haode Zuo, "Additive and subtractive bases of Z_m in average",
arXiv:2407.02344 (v1, 2024-07-02), https://arxiv.org/abs/2407.02344. Original paper copyright (c)
2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_02344.Defs

/-!
# Statement Discrepancies and Sharp Repairs for `arXiv:2407.02344v2`

This module formalizes compiling counterexamples on genuine `ZMod`, `ℕ`, and `ℝ` carriers together
with sharp repaired statements for the three source-text discrepancies in
`main.tex` (`arXiv:2407.02344v2`):

1. **Section 1 representation formulas (lines 125 and 152)**: the displayed formulas literally
   range over $x, y \in \mathbb{Z}_m$ instead of $x, y \in A$, giving constant value $m$ and
   total sum $m^2$ rather than $|A|^2$.
2. **Proof of Lemma 3.3 (line 438)**: the second-case congruence writes
   $n - r \equiv \widetilde{a_1} - \widetilde{a_2} \pmod{m}$ instead of $\pmod{p^2 + p + 1}$, and
   after reducing to the two exact integer cases, the first case yields
   $n \equiv (\widetilde{a_1} + r) - \widetilde{a_2} \pmod{m}$ while the second yields
   $n \equiv \widetilde{a_1} - \widetilde{a_2} \pmod{m}$.
3. **Proof of Theorem 1.2 (line 479)**: the claimed bound
   $\frac{4(p+1)^2}{(2-\varepsilon)(p^2+p+1)} \le \frac{4}{2 - \varepsilon/2}$ is strictly false
   for all $0 < \varepsilon < 2$ and all $p > 0$; replacing the right-hand denominator by
   $2 - 2\varepsilon$ gives a valid upper bound for all $p \ge 2 / \varepsilon$ when
   $0 < \varepsilon < 1$.

## Main declarations

* `Papers.arxiv_2407_02344.literalAddRepCount`, `Papers.arxiv_2407_02344.literalAddRepCount_def`,
  `Papers.arxiv_2407_02344.literalDiffRepCount`, `Papers.arxiv_2407_02344.literalDiffRepCount_def`,
  `Papers.arxiv_2407_02344.literalAddRepCount_eq_self`,
  `Papers.arxiv_2407_02344.literalDiffRepCount_eq_self`,
  `Papers.arxiv_2407_02344.sum_literalAddRepCount`,
  `Papers.arxiv_2407_02344.sum_literalDiffRepCount`,
  `Papers.arxiv_2407_02344.erratum_sec1_literal_repCount_counterexample`,
  `Papers.arxiv_2407_02344.literalAddRepCount_sum_ne_card_sq_of_ssubset`,
  `Papers.arxiv_2407_02344.literalDiffRepCount_sum_ne_card_sq_of_ssubset`: literal Section 1
  counts, evaluation, `m = 3` counterexample, and general proper-subset failure contrasting with
  `Papers.arxiv_2407_02344.sum_addConvolution_self_eq_card_sq` and
  `Papers.arxiv_2407_02344.sum_addDiffCount_self_eq_card_sq`.
* `Papers.arxiv_2407_02344.erratum_lem3_3_congruence_counterexample`,
  `Papers.arxiv_2407_02344.lem3_3_congruence_repaired`,
  `Papers.arxiv_2407_02344.lem3_3_repaired`,
  `Papers.arxiv_2407_02344.lem3_3_first_branch_necessary`: `m = 10` (`p = 2`)
  counterexample to the literal $\pmod{m}$ congruence, sharp $\pmod{p^2+p+1}$ repair with
  exact $\pmod{m}$ dichotomy, full covering lemma for $(p^2+p+1) < m < 2(p^2+p+1)$, and `m = 12`
  branch-necessity witness.
* `Papers.arxiv_2407_02344.erratum_thm2_ineq_false_real`,
  `Papers.arxiv_2407_02344.erratum_thm2_ineq_counterexample`,
  `Papers.arxiv_2407_02344.erratum_thm2_ineq_repaired`: strict failure for all
  $0 < \varepsilon < 2$ and $p > 0$, arbitrarily large prime counterexamples, and repaired bound
  with $2 - 2\varepsilon$ for $p \ge 2 / \varepsilon$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.02344v2`):

* Section 1, displayed $\sigma_A(n)$ and $\delta_A(n)$ (lines 125 and 152):
  `Papers.arxiv_2407_02344.literalAddRepCount`, `Papers.arxiv_2407_02344.literalDiffRepCount`,
  `Papers.arxiv_2407_02344.erratum_sec1_literal_repCount_counterexample`,
  `Papers.arxiv_2407_02344.literalAddRepCount_sum_ne_card_sq_of_ssubset`,
  `Papers.arxiv_2407_02344.literalDiffRepCount_sum_ne_card_sq_of_ssubset`.
* Section 3, Lemma 3.3 (lines 402–449, especially line 438):
  `Papers.arxiv_2407_02344.erratum_lem3_3_congruence_counterexample`,
  `Papers.arxiv_2407_02344.lem3_3_congruence_repaired`,
  `Papers.arxiv_2407_02344.lem3_3_repaired`,
  `Papers.arxiv_2407_02344.lem3_3_first_branch_necessary`.
* Section 3, Theorem 1.2 (lines 451–490, especially line 479):
  `Papers.arxiv_2407_02344.erratum_thm2_ineq_false_real`,
  `Papers.arxiv_2407_02344.erratum_thm2_ineq_counterexample`,
  `Papers.arxiv_2407_02344.erratum_thm2_ineq_repaired`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2407_02344

/-! ### 1. Section 1 Literal Representation Formulas -/

section LiteralRepCount

/-- The literal Section 1 additive representation count ranging over all pairs
`(x, y) ∈ Finset.univ ×ˢ Finset.univ` in `ZMod m` with `x + y = n`. -/
def literalAddRepCount (m : ℕ) [NeZero m] (n : ZMod m) : ℕ :=
  #((Finset.univ ×ˢ Finset.univ : Finset (ZMod m × ZMod m)).filter fun p ↦ p.1 + p.2 = n)

/-- Definitional unfolding of `ZMod.literalAddRepCount`. -/
theorem literalAddRepCount_def (m : ℕ) [NeZero m] (n : ZMod m) :
    literalAddRepCount m n =
      #((Finset.univ ×ˢ Finset.univ : Finset (ZMod m × ZMod m)).filter fun p ↦ p.1 + p.2 = n) :=
  rfl

/-- The literal Section 1 difference representation count ranging over all pairs
`(x, y) ∈ Finset.univ ×ˢ Finset.univ` in `ZMod m` with `x - y = n`. -/
def literalDiffRepCount (m : ℕ) [NeZero m] (n : ZMod m) : ℕ :=
  #((Finset.univ ×ˢ Finset.univ : Finset (ZMod m × ZMod m)).filter fun p ↦ p.1 - p.2 = n)

/-- Definitional unfolding of `ZMod.literalDiffRepCount`. -/
theorem literalDiffRepCount_def (m : ℕ) [NeZero m] (n : ZMod m) :
    literalDiffRepCount m n =
      #((Finset.univ ×ˢ Finset.univ : Finset (ZMod m × ZMod m)).filter fun p ↦ p.1 - p.2 = n) :=
  rfl

/-- Every residue `n : ZMod m` has exactly `m` representations as `x + y = n` with
`x, y : ZMod m`. -/
@[simp, grind =]
theorem literalAddRepCount_eq_self (m : ℕ) [NeZero m] (n : ZMod m) :
    literalAddRepCount m n = m := by
  rw [literalAddRepCount_def]
  calc
    #((Finset.univ ×ˢ Finset.univ : Finset (ZMod m × ZMod m)).filter fun p ↦ p.1 + p.2 = n)
      = #(Finset.univ : Finset (ZMod m)) := by
        refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        · intro p₁ hp₁ p₂ hp₂ hfst
          rw [Finset.mem_filter] at hp₁ hp₂
          have hsnd : p₁.2 = p₂.2 := add_left_cancel (hp₁.2.trans (by rw [hfst, hp₂.2]))
          exact Prod.ext hfst hsnd
        · intro x _
          exact ⟨(x, n - x),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              add_sub_cancel x n⟩, rfl⟩
    _ = m := by rw [Finset.card_univ, ZMod.card]

/-- Every residue `n : ZMod m` has exactly `m` representations as `x - y = n` with
`x, y : ZMod m`. -/
@[simp, grind =]
theorem literalDiffRepCount_eq_self (m : ℕ) [NeZero m] (n : ZMod m) :
    literalDiffRepCount m n = m := by
  rw [literalDiffRepCount_def]
  calc
    #((Finset.univ ×ˢ Finset.univ : Finset (ZMod m × ZMod m)).filter fun p ↦ p.1 - p.2 = n)
      = #(Finset.univ : Finset (ZMod m)) := by
        refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        · intro p₁ hp₁ p₂ hp₂ hfst
          rw [Finset.mem_filter] at hp₁ hp₂
          have hsnd : p₁.2 = p₂.2 := by
            have h1 : p₁.1 - p₁.2 = p₁.1 - p₂.2 := hp₁.2.trans (by rw [hfst, hp₂.2])
            exact sub_right_inj.mp h1
          exact Prod.ext hfst hsnd
        · intro x _
          exact ⟨(x, x - n),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              sub_sub_cancel x n⟩, rfl⟩
    _ = m := by rw [Finset.card_univ, ZMod.card]

/-- Summing `ZMod.literalAddRepCount m n` over all `n : ZMod m` yields `m ^ 2`. -/
theorem sum_literalAddRepCount (m : ℕ) [NeZero m] :
    ∑ n : ZMod m, literalAddRepCount m n = m ^ 2 := by
  simp [ZMod.card, sq]

/-- Summing `ZMod.literalDiffRepCount m n` over all `n : ZMod m` yields `m ^ 2`. -/
theorem sum_literalDiffRepCount (m : ℕ) [NeZero m] :
    ∑ n : ZMod m, literalDiffRepCount m n = m ^ 2 := by
  simp [ZMod.card, sq]

/-- Counterexample on `ZMod 3` with `A = {0, 1}`: `A` is both an additive and a subtractive basis,
yet the literal `ZMod 3`-wide counts sum to `9 ≠ 4 = (#A) ^ 2`. -/
theorem erratum_sec1_literal_repCount_counterexample :
    let A : Finset (ZMod 3) := {0, 1}
    A ∈ addBasisFinsets 3 ∧ A ∈ subBasisFinsets 3 ∧
      ∑ n : ZMod 3, literalAddRepCount 3 n = 9 ∧
      ∑ n : ZMod 3, literalDiffRepCount 3 n = 9 ∧
      (#A) ^ 2 = 4 ∧
      ∑ n : ZMod 3, literalAddRepCount 3 n ≠ (#A) ^ 2 ∧
      ∑ n : ZMod 3, literalDiffRepCount 3 n ≠ (#A) ^ 2 := by
  dsimp only
  have hadd : ({0, 1} : Finset (ZMod 3)) ∈ addBasisFinsets 3 := by
    rw [mem_addBasisFinsets]
    decide
  have hsub : ({0, 1} : Finset (ZMod 3)) ∈ subBasisFinsets 3 := by
    rw [mem_subBasisFinsets]
    decide
  have hsum_add : ∑ n : ZMod 3, literalAddRepCount 3 n = 9 := by
    rw [sum_literalAddRepCount]
    norm_num
  have hsum_diff : ∑ n : ZMod 3, literalDiffRepCount 3 n = 9 := by
    rw [sum_literalDiffRepCount]
    norm_num
  have hcard : (#({0, 1} : Finset (ZMod 3))) ^ 2 = 4 := by decide
  refine ⟨hadd, hsub, hsum_add, hsum_diff, hcard, ?_, ?_⟩ <;> omega

/-- For any `m ≥ 1` and proper subset `A ⊂ Finset.univ` of `ZMod m`, the sum of
`ZMod.literalAddRepCount m n` over `ZMod m` differs from `(#A) ^ 2` (in contrast to
`ZMod.sum_addConvolution_self_eq_card_sq`). -/
theorem literalAddRepCount_sum_ne_card_sq_of_ssubset {m : ℕ} [NeZero m]
    {A : Finset (ZMod m)} (hA : A ⊂ Finset.univ) :
    ∑ n : ZMod m, literalAddRepCount m n ≠ (#A) ^ 2 := by
  rw [sum_literalAddRepCount]
  have hlt : #A < m := by
    simpa [Finset.card_univ, ZMod.card] using Finset.card_lt_card hA
  have hsq : (#A) ^ 2 < m ^ 2 := by nlinarith
  exact hsq.ne'

/-- For any `m ≥ 1` and proper subset `A ⊂ Finset.univ` of `ZMod m`, the sum of
`ZMod.literalDiffRepCount m n` over `ZMod m` differs from `(#A) ^ 2` (in contrast to
`ZMod.sum_addDiffCount_self_eq_card_sq`). -/
theorem literalDiffRepCount_sum_ne_card_sq_of_ssubset {m : ℕ} [NeZero m]
    {A : Finset (ZMod m)} (hA : A ⊂ Finset.univ) :
    ∑ n : ZMod m, literalDiffRepCount m n ≠ (#A) ^ 2 := by
  rw [sum_literalDiffRepCount]
  have hlt : #A < m := by
    simpa [Finset.card_univ, ZMod.card] using Finset.card_lt_card hA
  have hsq : (#A) ^ 2 < m ^ 2 := by nlinarith
  exact hsq.ne'

end LiteralRepCount

/-! ### 2. Modular Congruence in the Second Case of the Subtractive Covering Step -/

section SubtractiveCongruence

/-- Counterexample with `p = 2`, `ε = 3 / 4`, `m = 10`, `A = {0, 1, 3} ⊆ ZMod 7`, `r = 3`, and
`n = 9`: all standing assumptions hold, yet `n - r = 6` is not congruent modulo `m = 10` to any
difference `a₁.val - a₂.val` with `a₁, a₂ ∈ A`. -/
theorem erratum_lem3_3_congruence_counterexample :
    let p : ℕ := 2
    let ε : ℝ := 3 / 4
    let m : ℕ := 10
    let A : Finset (ZMod (p ^ 2 + p + 1)) := ({0, 1, 3} : Finset (ZMod 7))
    let r : ℕ := m - (p ^ 2 + p + 1)
    let n : ℕ := 9
    Nat.Prime p ∧ 0 < ε ∧ (2 - ε) * ((p ^ 2 + p + 1 : ℕ) : ℝ) < (m : ℝ) ∧
      m < 2 * (p ^ 2 + p + 1) ∧ A ∈ subBasisFinsets (p ^ 2 + p + 1) ∧
      p ^ 2 + p + 1 ≤ n ∧ n ≤ m - 1 ∧
      ¬ ∃ a₁ ∈ A, ∃ a₂ ∈ A,
        (n : ℤ) - (r : ℤ) ≡ (a₁.val : ℤ) - (a₂.val : ℤ) [ZMOD (m : ℤ)] := by
  dsimp only
  refine ⟨by decide, by norm_num, by norm_num, by decide, ?_, by decide, by decide, ?_⟩
  · rw [mem_subBasisFinsets]
    decide
  · decide

/-- Sharp repair of the second-case congruence in the subtractive covering construction: for
`p ^ 2 + p + 1 < m < 2 * (p ^ 2 + p + 1)`, `A ∈ ZMod.subBasisFinsets (p ^ 2 + p + 1)`,
`r = m - (p ^ 2 + p + 1)`, and `p ^ 2 + p + 1 ≤ n ≤ m - 1`, there exist `a₁, a₂ ∈ A` with
`(n : ℤ) - (r : ℤ) ≡ (a₁.val : ℤ) - (a₂.val : ℤ) [ZMOD ((p ^ 2 + p + 1 : ℕ) : ℤ)]`, and
consequently either `(n : ℤ) ≡ ((a₁.val : ℤ) + (r : ℤ)) - (a₂.val : ℤ) [ZMOD (m : ℤ)]` or
`(n : ℤ) ≡ (a₁.val : ℤ) - (a₂.val : ℤ) [ZMOD (m : ℤ)]`. -/
theorem lem3_3_congruence_repaired {p m n : ℕ}
    (hm_gt : p ^ 2 + p + 1 < m) (hm_lt : m < 2 * (p ^ 2 + p + 1))
    {A : Finset (ZMod (p ^ 2 + p + 1))} (hA : A ∈ subBasisFinsets (p ^ 2 + p + 1))
    (hn_lo : p ^ 2 + p + 1 ≤ n) (hn_hi : n ≤ m - 1) :
    let r : ℕ := m - (p ^ 2 + p + 1)
    ∃ a₁ ∈ A, ∃ a₂ ∈ A,
      (n : ℤ) - (r : ℤ) ≡ (a₁.val : ℤ) - (a₂.val : ℤ) [ZMOD ((p ^ 2 + p + 1 : ℕ) : ℤ)] ∧
      ((n : ℤ) ≡ ((a₁.val : ℤ) + (r : ℤ)) - (a₂.val : ℤ) [ZMOD (m : ℤ)] ∨
        (n : ℤ) ≡ (a₁.val : ℤ) - (a₂.val : ℤ) [ZMOD (m : ℤ)]) := by
  intro r
  let q : ℕ := p ^ 2 + p + 1
  have hm_eq : q + r = m := Nat.add_sub_of_le hm_gt.le
  have hr_lt : r < q := by omega
  have hnr_pos : 0 < (n : ℤ) - (r : ℤ) := by omega
  have hnr_le : (n : ℤ) - (r : ℤ) ≤ (q : ℤ) - 1 := by omega
  rw [mem_subBasisFinsets] at hA
  obtain ⟨a₁, ha₁, a₂, ha₂, hdiff⟩ :=
    Finset.addDiffCount_pos_iff.mp
      (Nat.lt_of_lt_of_le Nat.zero_lt_one (hA (((n : ℤ) - (r : ℤ) : ℤ))))
  rw [← sub_eq_add_neg] at hdiff
  have ha₁_lt : a₁.val < q := ZMod.val_lt a₁
  have ha₂_lt : a₂.val < q := ZMod.val_lt a₂
  have hmod_q : (n : ℤ) - (r : ℤ) ≡ (a₁.val : ℤ) - (a₂.val : ℤ) [ZMOD (q : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    simpa [ZMod.natCast_zmod_val] using hdiff.symm
  refine ⟨a₁, ha₁, a₂, ha₂, hmod_q, ?_⟩
  have hdvd : ((q : ℤ) ∣ (n : ℤ) - (r : ℤ) - ((a₁.val : ℤ) - (a₂.val : ℤ))) := by
    exact (Int.modEq_iff_dvd.mp hmod_q.symm)
  rcases hdvd with ⟨k, hk⟩
  have hk_bound : -1 < k ∧ k < 2 := by
    have hlo : -((q : ℤ) * 1) < (n : ℤ) - (r : ℤ) - ((a₁.val : ℤ) - (a₂.val : ℤ)) := by
      omega
    have hhi : (n : ℤ) - (r : ℤ) - ((a₁.val : ℤ) - (a₂.val : ℤ)) < (q : ℤ) * 2 := by
      omega
    rw [hk] at hlo hhi
    exact ⟨by nlinarith, by nlinarith⟩
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · left
    have heq : (n : ℤ) - (r : ℤ) = (a₁.val : ℤ) - (a₂.val : ℤ) := by linarith
    have heq' : (n : ℤ) = ((a₁.val : ℤ) + (r : ℤ)) - (a₂.val : ℤ) := by linarith
    rw [heq']
  · right
    have heq : (n : ℤ) - (r : ℤ) = (a₁.val : ℤ) - (a₂.val : ℤ) + (q : ℤ) := by linarith
    have hm_int : (m : ℤ) = (q : ℤ) + (r : ℤ) := by exact_mod_cast hm_eq.symm
    have heq' : (n : ℤ) - ((a₁.val : ℤ) - (a₂.val : ℤ)) = (m : ℤ) := by linarith
    exact (Int.modEq_iff_dvd.mpr ⟨-1, by linarith⟩)

/-- Full repaired subtractive covering lemma for `p ^ 2 + p + 1 < m < 2 * (p ^ 2 + p + 1)`: any
subtractive basis `A ∈ ZMod.subBasisFinsets (p ^ 2 + p + 1)` lifts to
`B ∈ ZMod.subBasisFinsets m` with `#B ≤ 2 * #A`. -/
theorem lem3_3_repaired {p m : ℕ} [NeZero m]
    (hm_gt : p ^ 2 + p + 1 < m) (hm_lt : m < 2 * (p ^ 2 + p + 1))
    {A : Finset (ZMod (p ^ 2 + p + 1))} (hA : A ∈ subBasisFinsets (p ^ 2 + p + 1)) :
    ∃ B : Finset (ZMod m), B ∈ subBasisFinsets m ∧ #B ≤ 2 * #A := by
  let q : ℕ := p ^ 2 + p + 1
  let r : ℕ := m - q
  have hm_eq : q + r = m := Nat.add_sub_of_le hm_gt.le
  let B : Finset (ZMod m) :=
    A.image (fun a ↦ (a.val : ZMod m)) ∪ A.image (fun a ↦ ((a.val + r : ℕ) : ZMod m))
  refine ⟨B, ?_, ?_⟩
  · rw [mem_subBasisFinsets]
    intro x
    have hx_lt : x.val < m := ZMod.val_lt x
    by_cases hx_q : x.val < q
    · have hA_x := mem_subBasisFinsets.mp hA (x.val : ZMod q)
      obtain ⟨a₁, ha₁, a₂, ha₂, hdiff⟩ :=
        Finset.addDiffCount_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hA_x)
      rw [← sub_eq_add_neg] at hdiff
      have hmod_q : (x.val : ℤ) ≡ (a₁.val : ℤ) - (a₂.val : ℤ) [ZMOD (q : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        push_cast
        simpa [ZMod.natCast_zmod_val] using hdiff.symm
      rcases Int.modEq_iff_dvd.mp hmod_q.symm with ⟨k, hk⟩
      have ha₁_lt : a₁.val < q := ZMod.val_lt a₁
      have ha₂_lt : a₂.val < q := ZMod.val_lt a₂
      have hk_bound : -1 < k ∧ k < 2 := by
        have hlo : -((q : ℤ) * 1) < (x.val : ℤ) - ((a₁.val : ℤ) - (a₂.val : ℤ)) := by omega
        have hhi : (x.val : ℤ) - ((a₁.val : ℤ) - (a₂.val : ℤ)) < (q : ℤ) * 2 := by omega
        rw [hk] at hlo hhi
        exact ⟨by nlinarith, by nlinarith⟩
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · refine Nat.succ_le_of_lt (Finset.addDiffCount_pos_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha₁))
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha₂)) ?_)
        have heq_int : (x.val : ℤ) = (a₁.val : ℤ) - (a₂.val : ℤ) := by linarith
        have hcast := congrArg ((↑) : ℤ → ZMod m) heq_int
        push_cast at hcast
        rw [← sub_eq_add_neg]
        simpa [ZMod.natCast_zmod_val] using hcast.symm
      · refine Nat.succ_le_of_lt (Finset.addDiffCount_pos_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha₁))
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha₂)) ?_)
        have hm_int : (m : ℤ) = (q : ℤ) + (r : ℤ) := by exact_mod_cast hm_eq.symm
        have heq_int : (x.val : ℤ) - (m : ℤ) = (a₁.val : ℤ) - ((a₂.val : ℤ) + (r : ℤ)) := by
          linarith
        have hcast := congrArg ((↑) : ℤ → ZMod m) heq_int
        push_cast at hcast
        rw [← sub_eq_add_neg]
        simpa [ZMod.natCast_zmod_val] using hcast.symm
    · have hx_lo : q ≤ x.val := Nat.le_of_not_lt hx_q
      have hx_hi : x.val ≤ m - 1 := Nat.le_pred_of_lt hx_lt
      obtain ⟨a₁, ha₁, a₂, ha₂, _, hcases⟩ :=
        lem3_3_congruence_repaired hm_gt hm_lt hA hx_lo hx_hi
      rcases hcases with h1 | h2
      · refine Nat.succ_le_of_lt (Finset.addDiffCount_pos_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha₁))
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha₂)) ?_)
        have hcast := (ZMod.intCast_eq_intCast_iff _ _ m).mpr h1
        push_cast at hcast
        rw [← sub_eq_add_neg]
        simpa [ZMod.natCast_zmod_val] using hcast.symm
      · refine Nat.succ_le_of_lt (Finset.addDiffCount_pos_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha₁))
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha₂)) ?_)
        have hcast := (ZMod.intCast_eq_intCast_iff _ _ m).mpr h2
        push_cast at hcast
        rw [← sub_eq_add_neg]
        simpa [ZMod.natCast_zmod_val] using hcast.symm
  · calc
      #B ≤ #(A.image (fun a ↦ (a.val : ZMod m))) +
            #(A.image (fun a ↦ ((a.val + r : ℕ) : ZMod m))) := Finset.card_union_le _ _
      _ ≤ #A + #A := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * #A := (two_mul #A).symm

/-- Sharpness witness for the two-branch conclusion of `ZMod.lem3_3_congruence_repaired`:
at `p = 2`, `m = 12`, `A = {0, 1, 3} ⊆ ZMod 7`, `r = 5`, and `n = 7`, all standing assumptions
hold, yet `n` is not congruent modulo `12` to any unshifted difference `a₁.val - a₂.val` with
`a₁, a₂ ∈ A` (so the shifted `a₁.val + r - a₂.val` branch is genuinely required). -/
theorem lem3_3_first_branch_necessary :
    let p : ℕ := 2
    let m : ℕ := 12
    let A : Finset (ZMod (p ^ 2 + p + 1)) := ({0, 1, 3} : Finset (ZMod 7))
    let r : ℕ := m - (p ^ 2 + p + 1)
    let n : ℕ := 7
    p ^ 2 + p + 1 < m ∧ m < 2 * (p ^ 2 + p + 1) ∧ A ∈ subBasisFinsets (p ^ 2 + p + 1) ∧
      p ^ 2 + p + 1 ≤ n ∧ n ≤ m - 1 ∧
      (∃ a₁ ∈ A, ∃ a₂ ∈ A,
        (n : ℤ) - (r : ℤ) ≡ (a₁.val : ℤ) - (a₂.val : ℤ) [ZMOD ((p ^ 2 + p + 1 : ℕ) : ℤ)] ∧
        (n : ℤ) ≡ ((a₁.val : ℤ) + (r : ℤ)) - (a₂.val : ℤ) [ZMOD (m : ℤ)]) ∧
      ¬ ∃ a₁ ∈ A, ∃ a₂ ∈ A,
        (n : ℤ) ≡ (a₁.val : ℤ) - (a₂.val : ℤ) [ZMOD (m : ℤ)] := by
  dsimp only
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide, by decide⟩
  rw [mem_subBasisFinsets]
  decide

end SubtractiveCongruence

/-! ### 3. Reverse Inequality in the Asymptotic Subtractive Upper Bound -/

section SubtractiveInequality

/-- For every `0 < ε < 2` and every `0 < p` over `ℝ`, the strict reverse inequality holds:
`4 / (2 - ε / 2) < 4 * (p + 1) ^ 2 / ((2 - ε) * (p ^ 2 + p + 1))`. -/
theorem erratum_thm2_ineq_false_real {ε p : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (hp : 0 < p) :
    4 / (2 - ε / 2) < 4 * (p + 1) ^ 2 / ((2 - ε) * (p ^ 2 + p + 1)) := by
  have h1 : 0 < 2 - ε / 2 := by linarith
  have h2 : 0 < 2 - ε := by linarith
  have h3 : 0 < p ^ 2 + p + 1 := by positivity
  rw [div_lt_div_iff₀ h1 (mul_pos h2 h3)]
  have hdiff :
      4 * (p + 1) ^ 2 * (2 - ε / 2) - 4 * ((2 - ε) * (p ^ 2 + p + 1)) =
        8 * p + 2 * ε * p ^ 2 + 2 * ε := by
    ring
  have hpos : 0 < 8 * p + 2 * ε * p ^ 2 + 2 * ε := by positivity
  linarith

/-- For every `0 < ε < 2` and every bound `P₀ : ℕ`, there exists a prime `p ≥ P₀` violating the
claimed inequality `4 * (p + 1) ^ 2 / ((2 - ε) * (p ^ 2 + p + 1)) ≤ 4 / (2 - ε / 2)`. -/
theorem erratum_thm2_ineq_counterexample {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) (P₀ : ℕ) :
    ∃ p : ℕ, Nat.Prime p ∧ P₀ ≤ p ∧
      4 / (2 - ε / 2) < 4 * ((p : ℝ) + 1) ^ 2 / ((2 - ε) * ((p : ℝ) ^ 2 + p + 1)) := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes P₀
  exact ⟨p, hp_prime, hp_ge,
    erratum_thm2_ineq_false_real hε0 hε2 (Nat.cast_pos.mpr hp_prime.pos)⟩

/-- Sharp repaired inequality: for every `0 < ε < 1`, setting `P₀ = 2 / ε`, every `p ≥ P₀`
satisfies `4 * (p + 1) ^ 2 / ((2 - ε) * (p ^ 2 + p + 1)) ≤ 4 / (2 - 2 * ε)`. -/
theorem erratum_thm2_ineq_repaired {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ P₀ : ℝ, 0 < P₀ ∧ ∀ p : ℝ, P₀ ≤ p →
      4 * (p + 1) ^ 2 / ((2 - ε) * (p ^ 2 + p + 1)) ≤ 4 / (2 - 2 * ε) := by
  refine ⟨2 / ε, by positivity, fun p hp ↦ ?_⟩
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hep : 2 ≤ ε * p := by
    have hmul : 2 / ε * ε ≤ p * ε := mul_le_mul_of_nonneg_right hp hε0.le
    rw [div_mul_cancel₀ _ hε0.ne', mul_comm] at hmul
    exact hmul
  have h1 : 0 < 2 - ε := by linarith
  have h2 : 0 < p ^ 2 + p + 1 := by positivity
  have h3 : 0 < 2 - 2 * ε := by linarith
  rw [div_le_div_iff₀ (mul_pos h1 h2) h3]
  have hdiff :
      4 * ((2 - ε) * (p ^ 2 + p + 1)) - 4 * (p + 1) ^ 2 * (2 - 2 * ε) =
        4 * (p * (ε * p - 2) + 3 * ε * p + ε) := by
    ring
  have hnonneg : 0 ≤ p * (ε * p - 2) + 3 * ε * p + ε := by
    have hsub : 0 ≤ ε * p - 2 := sub_nonneg.mpr hep
    positivity
  linarith

end SubtractiveInequality

end Papers.arxiv_2407_02344
