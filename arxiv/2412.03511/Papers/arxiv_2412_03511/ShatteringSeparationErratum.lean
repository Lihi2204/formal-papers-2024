module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed El Alaoui, "Near-optimal shattering
   in the Ising pure p -spin and rarity of solutions returned by stable algorithms",
   arXiv:2412.03511, https://arxiv.org/abs/2412.03511, DOI:
   https://doi.org/10.1016/j.spa.2025.104792. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03511.ShatteringClusters

import Mathlib.Tactic.FinCases

/-!
# Counterexample to Printed Cluster-Separation Implication in Remark 4.1 (`rmk:separation`)

Genuine-carrier disproof (under standard Lean axioms) of the claim in Remark 4.1
(`rmk:separation`, `main.tex` lines 473–474) of Ahmed El Alaoui, *Near-optimal shattering in the
Ising pure $p$-spin and rarity of solutions returned by stable algorithms* (`arXiv:2412.03511`),
that $r < R$ alone suffices for $d_N(\mathcal{C}_i, \mathcal{C}_j) \le R \implies
d_N(\sigma_1, \sigma_2) < 3r$ for all $\sigma_1 \in \mathcal{C}_i$ and
$\sigma_2 \in \mathcal{C}_j$.

On the concrete finite $2$-spin model $N = 100$, $P = 2$, $\gamma = \mathrm{purePSpinWeights}\ 2$,
$\beta = 1$, $\varepsilon = 1/10$, $r = 7/100$, and $R = 11/100$ (so $0 < r < R < 2r$ and
$3r < 1/2$), we construct an explicit disorder vector `ceDisorder : DisorderSpace 100 2` whose
Hamiltonian reduces to a $6$-block nonnegative polynomial with $12$ ground states forming two
disjoint clusters $\mathcal{C}_i = C(\tau_1)$ and $\mathcal{C}_j = C(\tau_2)$ that satisfy
$d_H(\mathcal{C}_i, \mathcal{C}_j) = 6 \le 11 = RN$ yet contain points
$\sigma_1 \in \mathcal{C}_i$ and $\sigma_2 \in \mathcal{C}_j$ at distance
$d_N(\sigma_1, \sigma_2) = 30/100 \ge 21/100 = 3r$.

## Main declarations

- `Papers.arxiv_2412_03511.not_cluster_separation_lt_three_mul_of_lt`:
  explicit genuine-carrier counterexample refuting the $r < R$ claim for both `shatteringCluster`
  and distinct disjoint `shatteringClusterAt` clusters.

## Source correspondence

- `main.tex` (`arXiv:2412.03511`):
  - Section 4, Remark 4.1 (`rmk:separation`), lines 473–474: disproved by
    `not_cluster_separation_lt_three_mul_of_lt`.

## Formalization Notes

Remark 4.1 (`main.tex` lines 473–474) asserts that $r < R$ alone implies
$d_N(\sigma_1, \sigma_2) < 3r$ whenever $d_N(\mathcal{C}_i, \mathcal{C}_j) \le R$.
`not_cluster_separation_lt_three_mul_of_lt` disproves this whenever $r < R < 2r$ (while
`cluster_separation_lt_three_mul` and `cluster_separation_lt_five_mul` in
`ShatteringSeparation.lean` show that $< 3r$ requires $2r \le R$ and $r < R$ only yields $< 5r$).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_03511

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

/-! ### Block partition, explicit 6-block polynomial, and disorder construction -/

private def blockOf (i : Fin 100) : Fin 6 :=
  if i.1 < 6 then 0
  else if i.1 < 12 then 1
  else if i.1 < 18 then 2
  else if i.1 < 24 then 3
  else if i.1 < 30 then 4
  else 5

private def blockSize : Fin 6 → ℕ := ![6, 6, 6, 6, 6, 70]

private def blkSign : Fin 6 → Bool := ![false, false, false, true, false, true]

private def blkSignVal (m : Fin 6) : ℝ := if blkSign m then 1 else -1

private lemma blkSignVal_sq (m : Fin 6) : blkSignVal m ^ 2 = 1 := by
  fin_cases m <;> norm_num [blkSignVal, blkSign]

private lemma blockCard_eq (m : Fin 6) :
    (Finset.univ.filter fun i : Fin 100 ↦ blockOf i = m).card = blockSize m := by
  fin_cases m <;> decide

private lemma blockSize_pos (m : Fin 6) : 0 < blockSize m := by
  fin_cases m <;> norm_num [blockSize]

private def polyA (a b c : ℝ) : ℝ := 1 - (a + b) * c + a * b

private def polyB (a b c : ℝ) : ℝ := 1 + (a - b) * c - a * b

private lemma polyA_nonneg {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    0 ≤ polyA a b c := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hc' := abs_le.mp hc
  have hid : polyA a b c =
      (1 + c) / 2 * (1 - a) * (1 - b) + (1 - c) / 2 * (1 + a) * (1 + b) := by
    dsimp [polyA]; ring
  rw [hid]
  exact add_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))

private lemma polyB_nonneg {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    0 ≤ polyB a b c := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hc' := abs_le.mp hc
  have hid : polyB a b c =
      (1 + c) / 2 * (1 + a) * (1 - b) + (1 - c) / 2 * (1 - a) * (1 + b) := by
    dsimp [polyB]; ring
  rw [hid]
  exact add_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))

private def cePairs : Finset (Fin 6 × Fin 6) :=
  Finset.univ.filter fun p : Fin 6 × Fin 6 ↦ 1 ≤ p.1.1 ∧ p.1.1 < p.2.1 ∧ p.2.1 ≤ 4

private def cePoly (u : Fin 6 → ℝ) : ℝ :=
  (∑ j ∈ ({1, 2, 3, 4} : Finset (Fin 6)), polyA (u 0) (u j) (u 5)) +
    (∑ p ∈ cePairs, polyB (u p.1) (u p.2) (u 5)) +
    10 * ∑ j : Fin 6, (1 - u j ^ 2)

private def polyBil (u v : Fin 6 → ℝ) : ℝ :=
  (∑ j ∈ ({1, 2, 3, 4} : Finset (Fin 6)), (-((u 0 + u j) * v 5) + u 0 * v j)) +
    (∑ p ∈ cePairs, ((u p.1 - u p.2) * v 5 - u p.1 * v p.2)) -
    10 * ∑ j : Fin 6, u j * v j

private lemma cePoly_eq_seventy_add_polyBil (u : Fin 6 → ℝ) :
    cePoly u = 70 + polyBil u u := by
  have h1 : ({1, 2, 3, 4} : Finset (Fin 6)).card = 4 := by decide
  have h2 : cePairs.card = 6 := by decide
  dsimp [cePoly, polyBil, polyA, polyB]
  have hs1 : (∑ j ∈ ({1, 2, 3, 4} : Finset (Fin 6)),
      (1 - (u 0 + u j) * u 5 + u 0 * u j)) =
      4 + ∑ j ∈ ({1, 2, 3, 4} : Finset (Fin 6)), (-((u 0 + u j) * u 5) + u 0 * u j) := by
    simp only [sub_eq_add_neg, add_assoc]
    rw [Finset.sum_add_distrib, Finset.sum_const, h1]
    norm_num
  have hs2 : (∑ p ∈ cePairs, (1 + (u p.1 - u p.2) * u 5 - u p.1 * u p.2)) =
      6 + ∑ p ∈ cePairs, ((u p.1 - u p.2) * u 5 - u p.1 * u p.2) := by
    simp only [sub_eq_add_neg, add_assoc]
    rw [Finset.sum_add_distrib, Finset.sum_const, h2]
    norm_num
  have hs3 : 10 * ∑ j : Fin 6, (1 - u j ^ 2) = 60 - 10 * ∑ j : Fin 6, u j * u j := by
    simp_rw [sq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
    ring
  linarith

private lemma polyBil_add_left (u₁ u₂ v : Fin 6 → ℝ) :
    polyBil (u₁ + u₂) v = polyBil u₁ v + polyBil u₂ v := by
  dsimp [polyBil]
  have h1 : ∑ j ∈ ({1, 2, 3, 4} : Finset (Fin 6)),
      (-((u₁ 0 + u₂ 0 + (u₁ j + u₂ j)) * v 5) + (u₁ 0 + u₂ 0) * v j) =
      (∑ j ∈ ({1, 2, 3, 4} : Finset (Fin 6)), (-((u₁ 0 + u₁ j) * v 5) + u₁ 0 * v j)) +
      (∑ j ∈ ({1, 2, 3, 4} : Finset (Fin 6)), (-((u₂ 0 + u₂ j) * v 5) + u₂ 0 * v j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ p ∈ cePairs, ((u₁ p.1 + u₂ p.1 - (u₁ p.2 + u₂ p.2)) * v 5 -
      (u₁ p.1 + u₂ p.1) * v p.2) =
      (∑ p ∈ cePairs, ((u₁ p.1 - u₁ p.2) * v 5 - u₁ p.1 * v p.2)) +
      (∑ p ∈ cePairs, ((u₂ p.1 - u₂ p.2) * v 5 - u₂ p.1 * v p.2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  have h3 : ∑ j : Fin 6, (u₁ j + u₂ j) * v j =
      (∑ j : Fin 6, u₁ j * v j) + ∑ j : Fin 6, u₂ j * v j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

private lemma polyBil_add_right (u v₁ v₂ : Fin 6 → ℝ) :
    polyBil u (v₁ + v₂) = polyBil u v₁ + polyBil u v₂ := by
  dsimp [polyBil]
  have h1 : ∑ j ∈ ({1, 2, 3, 4} : Finset (Fin 6)),
      (-((u 0 + u j) * (v₁ 5 + v₂ 5)) + u 0 * (v₁ j + v₂ j)) =
      (∑ j ∈ ({1, 2, 3, 4} : Finset (Fin 6)), (-((u 0 + u j) * v₁ 5) + u 0 * v₁ j)) +
      (∑ j ∈ ({1, 2, 3, 4} : Finset (Fin 6)), (-((u 0 + u j) * v₂ 5) + u 0 * v₂ j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ p ∈ cePairs, ((u p.1 - u p.2) * (v₁ 5 + v₂ 5) - u p.1 * (v₁ p.2 + v₂ p.2)) =
      (∑ p ∈ cePairs, ((u p.1 - u p.2) * v₁ 5 - u p.1 * v₁ p.2)) +
      (∑ p ∈ cePairs, ((u p.1 - u p.2) * v₂ 5 - u p.1 * v₂ p.2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  have h3 : ∑ j : Fin 6, u j * (v₁ j + v₂ j) =
      (∑ j : Fin 6, u j * v₁ j) + ∑ j : Fin 6, u j * v₂ j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

private lemma polyBil_smul_left (c : ℝ) (u v : Fin 6 → ℝ) :
    polyBil (c • u) v = c * polyBil u v := by
  dsimp [polyBil]
  have h1 : ∑ j ∈ ({1, 2, 3, 4} : Finset (Fin 6)),
      (-((c * u 0 + c * u j) * v 5) + c * u 0 * v j) =
      c * ∑ j ∈ ({1, 2, 3, 4} : Finset (Fin 6)), (-((u 0 + u j) * v 5) + u 0 * v j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ p ∈ cePairs, ((c * u p.1 - c * u p.2) * v 5 - c * u p.1 * v p.2) =
      c * ∑ p ∈ cePairs, ((u p.1 - u p.2) * v 5 - u p.1 * v p.2) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring
  have h3 : ∑ j : Fin 6, (c * u j) * v j = c * ∑ j : Fin 6, u j * v j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

private lemma polyBil_smul_right (c : ℝ) (u v : Fin 6 → ℝ) :
    polyBil u (c • v) = c * polyBil u v := by
  dsimp [polyBil]
  have h1 : ∑ j ∈ ({1, 2, 3, 4} : Finset (Fin 6)),
      (-((u 0 + u j) * (c * v 5)) + u 0 * (c * v j)) =
      c * ∑ j ∈ ({1, 2, 3, 4} : Finset (Fin 6)), (-((u 0 + u j) * v 5) + u 0 * v j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ p ∈ cePairs, ((u p.1 - u p.2) * (c * v 5) - u p.1 * (c * v p.2)) =
      c * ∑ p ∈ cePairs, ((u p.1 - u p.2) * v 5 - u p.1 * v p.2) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring
  have h3 : ∑ j : Fin 6, u j * (c * v j) = c * ∑ j : Fin 6, u j * v j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

private lemma polyBil_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin 6 → ℝ) (v : Fin 6 → ℝ) :
    polyBil (∑ i ∈ s, f i) v = ∑ i ∈ s, polyBil (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [zero_smul] using polyBil_smul_left 0 0 v
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, polyBil_add_left, ih]

private lemma polyBil_sum_right {ι : Type*} (s : Finset ι) (u : Fin 6 → ℝ) (f : ι → Fin 6 → ℝ) :
    polyBil u (∑ i ∈ s, f i) = ∑ i ∈ s, polyBil u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [zero_smul] using polyBil_smul_right 0 u 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, polyBil_add_right, ih]

private lemma fin6_eq_sum_single (u : Fin 6 → ℝ) :
    u = ∑ m : Fin 6, u m • Pi.single m (1 : ℝ) := by
  ext n
  simp [Finset.sum_apply, Pi.single_apply]

private lemma polyBil_self_eq_sum (u : Fin 6 → ℝ) :
    polyBil u u = ∑ m : Fin 6, ∑ n : Fin 6,
      polyBil (Pi.single m 1) (Pi.single n 1) * (u m * u n) := by
  conv_lhs => rw [fin6_eq_sum_single u]
  rw [polyBil_sum_left]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [polyBil_smul_left, polyBil_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [polyBil_smul_right]; ring

private def ceDisorder : DisorderSpace 100 2 :=
  WithLp.toLp 2 fun c : DisorderIndex 100 2 ↦
    let a := c.2 ⟨0, by simp⟩
    let b := c.2 ⟨1, by simp⟩
    let m := blockOf a
    let n := blockOf b
    let diagTerm : ℝ := if a = b then -60 else 0
    let quadTerm : ℝ :=
      -100 * (polyBil (Pi.single m 1) (Pi.single n 1) /
        ((blockSize m : ℝ) * (blockSize n : ℝ))) * blkSignVal m * blkSignVal n
    diagTerm + quadTerm

private def blkAvg (σ : Fin 100 → Bool) (m : Fin 6) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin 100 ↦ blockOf i = m),
    blkSignVal m * isingSpin (σ i)) / (blockSize m : ℝ)

private lemma hamiltonian_ceDisorder_eq (σ : Fin 100 → Bool) :
    hamiltonian (purePSpinWeights 2) ceDisorder σ = 100 - 10 * cePoly (blkAvg σ) := by
  rw [hamiltonian_def, pSpinPartialSum_def]
  simp only [Nat.reduceSub, Finset.sum_range_one, zero_add, pSpinTerm_def, purePSpinWeights_self]
  have hpow : ((100 : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) / 2) = 10 := by
    rw [Nat.cast_ofNat, Nat.cast_one, ← Real.sqrt_eq_rpow,
      show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hpow]
  have hsum_idx :
      (∑ idx : Fin (0 + 2) → Fin 100,
        extendDisorder ceDisorder ⟨0, idx⟩ () * ∏ r : Fin (0 + 2), isingSpin (σ (idx r))) =
      ∑ a : Fin 100, ∑ b : Fin 100,
        ceDisorder ⟨⟨0, by simp⟩, ![a, b]⟩ * (isingSpin (σ a) * isingSpin (σ b)) := by
    let e : (Fin (0 + 2) → Fin 100) ≃ Fin 100 × Fin 100 :=
      { toFun := fun idx ↦ (idx ⟨0, by simp⟩, idx ⟨1, by simp⟩)
        invFun := fun p ↦ ![p.1, p.2]
        left_inv := fun idx ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun p ↦ by ext <;> rfl }
    refine (Fintype.sum_equiv e _ (fun p : Fin 100 × Fin 100 ↦
      ceDisorder ⟨⟨0, by simp⟩, ![p.1, p.2]⟩ * (isingSpin (σ p.1) * isingSpin (σ p.2)))
      fun idx ↦ by
        rw [extendDisorder_of_lt _ (by simp : 0 < 1), Fin.prod_univ_two]
        have heq : idx = ![(e idx).1, (e idx).2] := by ext i; fin_cases i <;> rfl
        exact congrArg (fun f ↦ ceDisorder ⟨⟨0, by simp⟩, f⟩ *
          (isingSpin (σ (idx 0)) * isingSpin (σ (idx 1)))) heq).trans
            (Fintype.sum_prod_type _)
  rw [hsum_idx]
  have hce_apply (a b : Fin 100) :
      ceDisorder ⟨⟨0, by simp⟩, ![a, b]⟩ =
        (if a = b then (-60 : ℝ) else 0) +
          (-100 * (polyBil (Pi.single (blockOf a) 1) (Pi.single (blockOf b) 1) /
            ((blockSize (blockOf a) : ℝ) * (blockSize (blockOf b) : ℝ))) *
            blkSignVal (blockOf a) * blkSignVal (blockOf b)) := by
    dsimp [ceDisorder]; rfl
  simp_rw [hce_apply, add_mul, Finset.sum_add_distrib]
  have hdiag : (∑ a : Fin 100, ∑ b : Fin 100,
      (if a = b then (-60 : ℝ) else 0) * (isingSpin (σ a) * isingSpin (σ b))) = -6000 := by
    have hinner (a : Fin 100) : (∑ b : Fin 100,
        (if a = b then (-60 : ℝ) else 0) * (isingSpin (σ a) * isingSpin (σ b))) = -60 := by
      rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [← sq, isingSpin_sq]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hquad :
      (∑ a : Fin 100, ∑ b : Fin 100,
        (-100 * (polyBil (Pi.single (blockOf a) 1) (Pi.single (blockOf b) 1) /
          ((blockSize (blockOf a) : ℝ) * (blockSize (blockOf b) : ℝ))) *
          blkSignVal (blockOf a) * blkSignVal (blockOf b)) *
          (isingSpin (σ a) * isingSpin (σ b))) =
      -100 * polyBil (blkAvg σ) (blkAvg σ) := by
    have hfib : ∀ f : Fin 100 → Fin 100 → ℝ,
        (∑ a : Fin 100, ∑ b : Fin 100, f a b) =
        ∑ m : Fin 6, ∑ n : Fin 6,
          ∑ a ∈ Finset.univ.filter (fun i : Fin 100 ↦ blockOf i = m),
            ∑ b ∈ Finset.univ.filter (fun i : Fin 100 ↦ blockOf i = n), f a b := by
      intro f
      have h1 : ∀ g : Fin 100 → ℝ, (∑ a : Fin 100, g a) =
          ∑ m : Fin 6, ∑ a ∈ Finset.univ.filter (fun i : Fin 100 ↦ blockOf i = m), g a := by
        intro g
        exact (Finset.sum_fiberwise Finset.univ blockOf g).symm
      rw [h1]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hfib]
    rw [polyBil_self_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hbm_ne : (blockSize m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (blockSize_pos m)).ne'
    have hbn_ne : (blockSize n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (blockSize_pos n)).ne'
    have hterm_eq :
        (∑ a ∈ Finset.univ.filter (fun i : Fin 100 ↦ blockOf i = m),
          ∑ b ∈ Finset.univ.filter (fun i : Fin 100 ↦ blockOf i = n),
            (-100 * (polyBil (Pi.single (blockOf a) 1) (Pi.single (blockOf b) 1) /
              ((blockSize (blockOf a) : ℝ) * (blockSize (blockOf b) : ℝ))) *
              blkSignVal (blockOf a) * blkSignVal (blockOf b)) *
              (isingSpin (σ a) * isingSpin (σ b))) =
        (-100 * (polyBil (Pi.single m 1) (Pi.single n 1) /
          ((blockSize m : ℝ) * (blockSize n : ℝ)))) *
          ((∑ a ∈ Finset.univ.filter (fun i : Fin 100 ↦ blockOf i = m),
              blkSignVal m * isingSpin (σ a)) *
            (∑ b ∈ Finset.univ.filter (fun i : Fin 100 ↦ blockOf i = n),
              blkSignVal n * isingSpin (σ b))) := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
      rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
      ring
    rw [hterm_eq]
    dsimp [blkAvg]
    field_simp [hbm_ne, hbn_ne]
  rw [hdiag, hquad, cePoly_eq_seventy_add_polyBil]
  ring

/-! ### Nonnegativity, exact ground-state patterns, and cluster-separation disproof -/

private lemma abs_blkAvg_le_one (σ : Fin 100 → Bool) (m : Fin 6) : |blkAvg σ m| ≤ 1 := by
  dsimp [blkAvg]
  have hbm_pos : (0 : ℝ) < blockSize m := Nat.cast_pos.mpr (blockSize_pos m)
  rw [abs_div, abs_of_pos hbm_pos, div_le_one hbm_pos]
  calc |∑ i ∈ Finset.univ.filter (fun i : Fin 100 ↦ blockOf i = m),
          blkSignVal m * isingSpin (σ i)|
      ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 100 ↦ blockOf i = m),
          |blkSignVal m * isingSpin (σ i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _i ∈ Finset.univ.filter (fun i : Fin 100 ↦ blockOf i = m), (1 : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, ← Real.sqrt_sq (abs_nonneg _), sq_abs, blkSignVal_sq, Real.sqrt_one, one_mul,
          ← Real.sqrt_sq (abs_nonneg _), sq_abs, isingSpin_sq, Real.sqrt_one]
    _ = (blockSize m : ℝ) := by simp [blockCard_eq]

private lemma cePoly_nonneg_of_abs_le_one {u : Fin 6 → ℝ} (hu : ∀ m : Fin 6, |u m| ≤ 1) :
    0 ≤ cePoly u := by
  dsimp [cePoly]
  have h1 : 0 ≤ ∑ j ∈ ({1, 2, 3, 4} : Finset (Fin 6)), polyA (u 0) (u j) (u 5) :=
    Finset.sum_nonneg fun j _ ↦ polyA_nonneg (hu 0) (hu j) (hu 5)
  have h2 : 0 ≤ ∑ p ∈ cePairs, polyB (u p.1) (u p.2) (u 5) :=
    Finset.sum_nonneg fun p _ ↦ polyB_nonneg (hu p.1) (hu p.2) (hu 5)
  have h3 : 0 ≤ 10 * ∑ j : Fin 6, (1 - u j ^ 2) := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ ?_)
    have hj := hu j
    rw [← sq_abs (u j)]
    nlinarith [abs_nonneg (u j)]
  linarith

private lemma cePoly_ge_ten_one_sub_sq {u : Fin 6 → ℝ} (hu : ∀ m : Fin 6, |u m| ≤ 1)
    (m : Fin 6) : 10 * (1 - u m ^ 2) ≤ cePoly u := by
  dsimp [cePoly]
  have h1 : 0 ≤ ∑ j ∈ ({1, 2, 3, 4} : Finset (Fin 6)), polyA (u 0) (u j) (u 5) :=
    Finset.sum_nonneg fun j _ ↦ polyA_nonneg (hu 0) (hu j) (hu 5)
  have h2 : 0 ≤ ∑ p ∈ cePairs, polyB (u p.1) (u p.2) (u 5) :=
    Finset.sum_nonneg fun p _ ↦ polyB_nonneg (hu p.1) (hu p.2) (hu 5)
  have h3 : 1 - u m ^ 2 ≤ ∑ j : Fin 6, (1 - u j ^ 2) :=
    Finset.single_le_sum (f := fun j ↦ 1 - u j ^ 2) (fun j _ ↦ by
      rw [← sq_abs (u j)]; nlinarith [hu j, abs_nonneg (u j)]) (Finset.mem_univ m)
  linarith

private def patTau1 : Fin 6 → Bool := ![false, false, false, true, false, true]
private def patSigma1 : Fin 6 → Bool := ![true, false, false, true, false, true]
private def patX : Fin 6 → Bool := ![false, true, false, true, false, true]
private def patY : Fin 6 → Bool := ![false, true, true, true, false, true]
private def patTau2 : Fin 6 → Bool := ![false, true, true, false, false, true]
private def patSigma2 : Fin 6 → Bool := ![false, true, true, false, true, true]

private def isGoodPat6 (b0 b1 b2 b3 b4 b5 : Bool) : Bool :=
  let t := (b0, b1, b2, b3, b4, b5)
  t == (false, false, false, true, false, true) ||
  t == (true, false, false, true, false, true) ||
  t == (false, true, false, true, false, true) ||
  t == (false, true, true, true, false, true) ||
  t == (false, true, true, false, false, true) ||
  t == (false, true, true, false, true, true) ||
  t == (true, true, true, false, true, false) ||
  t == (false, true, true, false, true, false) ||
  t == (true, false, true, false, true, false) ||
  t == (true, false, false, false, true, false) ||
  t == (true, false, false, true, true, false) ||
  t == (true, false, false, true, false, false)

private def goodPatTupleList : List (Bool × Bool × Bool × Bool × Bool × Bool) :=
  [ (false, false, false, true, false, true),
    (true, false, false, true, false, true),
    (false, true, false, true, false, true),
    (false, true, true, true, false, true),
    (false, true, true, false, false, true),
    (false, true, true, false, true, true),
    (true, true, true, false, true, false),
    (false, true, true, false, true, false),
    (true, false, true, false, true, false),
    (true, false, false, false, true, false),
    (true, false, false, true, true, false),
    (true, false, false, true, false, false) ]

private def liftPat (p : Fin 6 → Bool) : Fin 100 → Bool := fun i ↦ p (blockOf i)

private def sgnZ (b : Bool) : ℤ := if b then 1 else -1

private def polyAZ (a b c : ℤ) : ℤ := 1 - (a + b) * c + a * b

private def polyBZ (a b c : ℤ) : ℤ := 1 + (a - b) * c - a * b

private def patPolyZ (b0 b1 b2 b3 b4 b5 : Bool) : ℤ :=
  let v0 := -sgnZ b0
  let v1 := -sgnZ b1
  let v2 := -sgnZ b2
  let v3 := sgnZ b3
  let v4 := -sgnZ b4
  let v5 := sgnZ b5
  polyAZ v0 v1 v5 + polyAZ v0 v2 v5 + polyAZ v0 v3 v5 + polyAZ v0 v4 v5 +
    (polyBZ v1 v2 v5 + polyBZ v1 v3 v5 + polyBZ v1 v4 v5 +
      polyBZ v2 v3 v5 + polyBZ v2 v4 v5 + polyBZ v3 v4 v5) +
    10 * ((1 - v0 ^ 2) + (1 - v1 ^ 2) + (1 - v2 ^ 2) +
      (1 - v3 ^ 2) + (1 - v4 ^ 2) + (1 - v5 ^ 2))

private def patHamming6 (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Bool) : ℕ :=
  (if a0 != b0 then 6 else 0) + (if a1 != b1 then 6 else 0) +
  (if a2 != b2 then 6 else 0) + (if a3 != b3 then 6 else 0) +
  (if a4 != b4 then 6 else 0) + (if a5 != b5 then 70 else 0)

private lemma cePairs_eq :
    cePairs =
      ({(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)} : Finset (Fin 6 × Fin 6)) := by
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

private lemma blkAvg_liftPat (p : Fin 6 → Bool) (m : Fin 6) :
    blkAvg (liftPat p) m =
      ((if blkSign m then (1 : ℤ) else -1) * (if p m then 1 else -1) : ℤ) := by
  dsimp only [blkAvg, liftPat, blkSignVal]
  simp_rw [isingSpin_def]
  have hconst : ∑ i ∈ Finset.univ.filter (fun i : Fin 100 ↦ blockOf i = m),
      (if blkSign m then (1 : ℝ) else -1) * (if p (blockOf i) then 1 else -1) =
      (blockSize m : ℝ) * ((if blkSign m then (1 : ℝ) else -1) * (if p m then 1 else -1)) := by
    have h1 : ∀ i ∈ Finset.univ.filter (fun i : Fin 100 ↦ blockOf i = m),
        (if blkSign m then (1 : ℝ) else -1) * (if p (blockOf i) then 1 else -1) =
          (if blkSign m then (1 : ℝ) else -1) * (if p m then 1 else -1) := fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, blockCard_eq m, nsmul_eq_mul]
  rw [hconst]
  have hm_ne : (blockSize m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (blockSize_pos m)).ne'
  rw [mul_div_cancel_left₀ _ hm_ne]
  cases blkSign m <;> cases p m <;> norm_num

private lemma sum_ceFour (f : Fin 6 → ℝ) :
    ∑ j ∈ ({1, 2, 3, 4} : Finset (Fin 6)), f j = f 1 + f 2 + f 3 + f 4 := by
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

private lemma sum_cePairs (f : Fin 6 × Fin 6 → ℝ) :
    ∑ pr ∈ cePairs, f pr = f (1, 2) + f (1, 3) + f (1, 4) + f (2, 3) + f (2, 4) + f (3, 4) := by
  rw [cePairs_eq]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

private lemma cePoly_blkAvg_liftPat (p : Fin 6 → Bool) :
    cePoly (blkAvg (liftPat p)) = (patPolyZ (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) : ℝ) := by
  have hv0 : blkAvg (liftPat p) 0 = (-sgnZ (p 0) : ℤ) := by
    rw [blkAvg_liftPat]; simp only [blkSign, sgnZ]; cases p 0 <;> norm_num
  have hv1 : blkAvg (liftPat p) 1 = (-sgnZ (p 1) : ℤ) := by
    rw [blkAvg_liftPat]; simp only [blkSign, sgnZ]; cases p 1 <;> norm_num
  have hv2 : blkAvg (liftPat p) 2 = (-sgnZ (p 2) : ℤ) := by
    rw [blkAvg_liftPat]; simp only [blkSign, sgnZ]; cases p 2 <;> norm_num
  have hv3 : blkAvg (liftPat p) 3 = (sgnZ (p 3) : ℤ) := by
    rw [blkAvg_liftPat]; simp only [blkSign, sgnZ]; cases p 3 <;> norm_num
  have hv4 : blkAvg (liftPat p) 4 = (-sgnZ (p 4) : ℤ) := by
    rw [blkAvg_liftPat]; simp only [blkSign, sgnZ]; cases p 4 <;> norm_num
  have hv5 : blkAvg (liftPat p) 5 = (sgnZ (p 5) : ℤ) := by
    rw [blkAvg_liftPat]; simp only [blkSign, sgnZ]; cases p 5 <;> norm_num
  rw [cePoly, sum_ceFour, sum_cePairs, Fin.sum_univ_six, hv0, hv1, hv2, hv3, hv4, hv5]
  dsimp [patPolyZ, polyA, polyB, polyAZ, polyBZ]
  push_cast
  ring

private lemma patPolyZ_eq_zero_of_good :
    ∀ b0 b1 b2 b3 b4 b5 : Bool,
      isGoodPat6 b0 b1 b2 b3 b4 b5 = true → patPolyZ b0 b1 b2 b3 b4 b5 = 0 := by
  decide

private lemma one_le_patPolyZ_of_bad :
    ∀ b0 b1 b2 b3 b4 b5 : Bool,
      isGoodPat6 b0 b1 b2 b3 b4 b5 = false → 1 ≤ patPolyZ b0 b1 b2 b3 b4 b5 := by
  decide

private lemma isGoodPat6_iff_mem_list :
    ∀ b0 b1 b2 b3 b4 b5 : Bool,
      isGoodPat6 b0 b1 b2 b3 b4 b5 = true → (b0, b1, b2, b3, b4, b5) ∈ goodPatTupleList := by
  decide

private lemma goodPatTupleList_gap :
    ∀ a ∈ goodPatTupleList, ∀ b ∈ goodPatTupleList,
      patHamming6 a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2
        b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2 < 7 ∨
      11 < patHamming6 a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2
        b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2 := by
  decide

private lemma blk_nonconst_gt_half {σ : Fin 100 → Bool} {m : Fin 6}
    (hm_lt : (Finset.univ.filter (fun i : Fin 100 ↦
      blockOf i = m ∧ blkSignVal m * isingSpin (σ i) = 1)).card ≠ 0)
    (hm_full : (Finset.univ.filter (fun i : Fin 100 ↦
      blockOf i = m ∧ blkSignVal m * isingSpin (σ i) = 1)).card ≠ blockSize m) :
    (1 / 2 : ℝ) < cePoly (blkAvg σ) := by
  let S := Finset.univ.filter (fun i : Fin 100 ↦ blockOf i = m)
  let S₁ := Finset.univ.filter (fun i : Fin 100 ↦
    blockOf i = m ∧ blkSignVal m * isingSpin (σ i) = 1)
  let S₂ := Finset.univ.filter (fun i : Fin 100 ↦
    blockOf i = m ∧ blkSignVal m * isingSpin (σ i) ≠ 1)
  have hS1_sub : S₁ ⊆ S := by
    intro i hi
    simp only [S, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.1
  have hS_split : S.card = S₁.card + S₂.card := by
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 h1.2
    have hun : S₁ ∪ S₂ = S := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S, S₁, S₂]
      tauto
    rw [← hun, Finset.card_union_of_disjoint hdisj]
  have hS_card : S.card = blockSize m := blockCard_eq m
  have hS1_ge : 1 ≤ S₁.card := Nat.pos_of_ne_zero hm_lt
  have hS1_lt : S₁.card < blockSize m :=
    lt_of_le_of_ne (by rw [← hS_card]; exact Finset.card_le_card hS1_sub) hm_full
  have hsum_eq :
      (∑ i ∈ S, blkSignVal m * isingSpin (σ i)) =
        2 * (S₁.card : ℝ) - (blockSize m : ℝ) := by
    have hfun : ∀ i ∈ S, blkSignVal m * isingSpin (σ i) =
        if blkSignVal m * isingSpin (σ i) = 1 then (1 : ℝ) else -1 := by
      intro i _
      have hsq : (blkSignVal m * isingSpin (σ i)) ^ 2 = 1 := by
        rw [mul_pow, blkSignVal_sq, isingSpin_sq, one_mul]
      rcases sq_eq_one_iff.mp hsq with h | h
      · simp [h]
      · simp [h]
    rw [Finset.sum_congr rfl hfun]
    have hsplit_sum :
        (∑ i ∈ S, if blkSignVal m * isingSpin (σ i) = 1 then (1 : ℝ) else -1) =
          (∑ _i ∈ S₁, (1 : ℝ)) + ∑ _i ∈ S₂, (-1 : ℝ) := by
      have hun : S = S₁ ∪ S₂ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S, S₁, S₂]
        tauto
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 h1.2
      rw [hun, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2.2]
      · refine Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2.2]
    rw [hsplit_sum, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
      mul_neg_one]
    have hS2 : (S₂.card : ℝ) = (blockSize m : ℝ) - (S₁.card : ℝ) := by
      have hsub : S₂.card = blockSize m - S₁.card := by omega
      rw [hsub, Nat.cast_sub (by omega)]
    rw [hS2]; ring
  have h10_gt : (1 / 2 : ℝ) < 10 * (1 - blkAvg σ m ^ 2) := by
    dsimp [blkAvg]
    change (1 / 2 : ℝ) < 10 * (1 - ((∑ i ∈ S, blkSignVal m * isingSpin (σ i)) /
      (blockSize m : ℝ)) ^ 2)
    rw [hsum_eq]
    have hS1_lo : (1 : ℝ) ≤ (S₁.card : ℝ) := by exact_mod_cast hS1_ge
    have hS1_hi : (S₁.card : ℝ) ≤ (blockSize m : ℝ) - 1 := by
      have h1 : (S₁.card : ℝ) ≤ ((blockSize m - 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by omega)
      rwa [Nat.cast_sub (blockSize_pos m), Nat.cast_one] at h1
    have hbm_pos : (0 : ℝ) < blockSize m := Nat.cast_pos.mpr (blockSize_pos m)
    have hnum_lt : ((2 * (S₁.card : ℝ) - (blockSize m : ℝ)) ^ 2) ≤ ((blockSize m : ℝ) - 2) ^ 2 := by
      rw [← sq_abs (2 * (S₁.card : ℝ) - (blockSize m : ℝ)),
        ← sq_abs ((blockSize m : ℝ) - 2)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have hbm2 : (0 : ℝ) ≤ (blockSize m : ℝ) - 2 := by fin_cases m <;> norm_num [blockSize]
      rw [abs_of_nonneg hbm2, abs_le]
      exact ⟨by linarith, by linarith⟩
    have hdiv_le : ((2 * (S₁.card : ℝ) - (blockSize m : ℝ)) / (blockSize m : ℝ)) ^ 2 ≤
        ((blockSize m : ℝ) - 2) ^ 2 / (blockSize m : ℝ) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right hnum_lt (sq_nonneg _)
    have hbm_gt : (1 / 2 : ℝ) < 10 * (1 - ((blockSize m : ℝ) - 2) ^ 2 / (blockSize m : ℝ) ^ 2) := by
      fin_cases m <;> norm_num [blockSize]
    linarith
  exact h10_gt.trans_le (cePoly_ge_ten_one_sub_sq (abs_blkAvg_le_one σ) m)

private lemma exists_goodPat_of_mem_superLevel {σ : Fin 100 → Bool}
    (hσ : σ ∈ energySuperLevelSet (purePSpinWeights 2) (19 / 20) ceDisorder) :
    ∃ p : Fin 6 → Bool, isGoodPat6 (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) = true ∧
      σ = liftPat p := by
  rw [mem_energySuperLevelSet_iff, pSpinCovSeries_purePSpinWeights (by norm_num), one_pow,
    mul_one, hamiltonian_ceDisorder_eq] at hσ
  have hpoly_le : cePoly (blkAvg σ) ≤ 1 / 2 := by norm_num at hσ; linarith
  have hconst_blk : ∀ m : Fin 6,
      (Finset.univ.filter (fun i : Fin 100 ↦
        blockOf i = m ∧ blkSignVal m * isingSpin (σ i) = 1)).card = 0 ∨
      (Finset.univ.filter (fun i : Fin 100 ↦
        blockOf i = m ∧ blkSignVal m * isingSpin (σ i) = 1)).card = blockSize m := by
    intro m
    by_contra hcon; push Not at hcon
    exact absurd (blk_nonconst_gt_half hcon.1 hcon.2) (not_lt.mpr hpoly_le)
  let p : Fin 6 → Bool := fun m ↦
    if (Finset.univ.filter (fun i : Fin 100 ↦
        blockOf i = m ∧ blkSignVal m * isingSpin (σ i) = 1)).card = blockSize m
    then blkSign m else !(blkSign m)
  have hσ_eq : σ = liftPat p := by
    funext i
    set m := blockOf i
    have hm_card : (Finset.univ.filter (fun j : Fin 100 ↦ blockOf j = m)).card = blockSize m :=
      blockCard_eq m
    have hi_mem : i ∈ Finset.univ.filter (fun j : Fin 100 ↦ blockOf j = m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rcases hconst_blk m with h0 | hfull
    · have hneq : blkSignVal m * isingSpin (σ i) ≠ 1 := fun h1 ↦ by
        have hpos : 0 < (Finset.univ.filter (fun j : Fin 100 ↦
            blockOf j = m ∧ blkSignVal m * isingSpin (σ j) = 1)).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, h1⟩⟩
        omega
      have hp_eq : p m = !(blkSign m) := by
        dsimp [p]
        have hne : 0 ≠ blockSize m := (blockSize_pos m).ne
        simp [h0, hne]
      rw [liftPat]; change σ i = p m; rw [hp_eq]
      cases hm : blkSign m <;> cases hσi : σ i <;>
        simp [hm, hσi, blkSignVal, isingSpin_def] at hneq ⊢
    · have hsub : Finset.univ.filter (fun j : Fin 100 ↦
          blockOf j = m ∧ blkSignVal m * isingSpin (σ j) = 1) ⊆
          Finset.univ.filter (fun j : Fin 100 ↦ blockOf j = m) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.1
      have heq_set := Finset.eq_of_subset_of_card_le hsub (by rw [hfull, hm_card])
      have hi_1 : blkSignVal m * isingSpin (σ i) = 1 :=
        (Finset.mem_filter.mp (heq_set ▸ hi_mem)).2.2
      have hp_eq : p m = blkSign m := by dsimp [p]; simp [hfull]
      rw [liftPat]; change σ i = p m; rw [hp_eq]
      cases hm : blkSign m <;> cases hσi : σ i <;>
        simp [hm, hσi, blkSignVal, isingSpin_def] at hi_1 ⊢ <;> norm_num at hi_1
  have hp_mem : isGoodPat6 (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) = true := by
    by_contra hp_not
    have hfalse : isGoodPat6 (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) = false :=
      Bool.eq_false_iff.mpr hp_not
    have hlt := one_le_patPolyZ_of_bad _ _ _ _ _ _ hfalse
    have h1R : (1 : ℝ) ≤ (patPolyZ (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) : ℝ) := by
      exact_mod_cast hlt
    rw [← cePoly_blkAvg_liftPat, ← hσ_eq] at h1R
    linarith
  exact ⟨p, hp_mem, hσ_eq⟩

private def patHamming (p₁ p₂ : Fin 6 → Bool) : ℕ :=
  ∑ m : Fin 6, if p₁ m ≠ p₂ m then blockSize m else 0

private lemma patHamming_eq_patHamming6 (p₁ p₂ : Fin 6 → Bool) :
    patHamming p₁ p₂ =
      patHamming6 (p₁ 0) (p₁ 1) (p₁ 2) (p₁ 3) (p₁ 4) (p₁ 5)
        (p₂ 0) (p₂ 1) (p₂ 2) (p₂ 3) (p₂ 4) (p₂ 5) := by
  rw [patHamming, Fin.sum_univ_six, patHamming6]
  simp only [blockSize, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp [bne_iff_ne]

private lemma hammingDist_liftPat (p₁ p₂ : Fin 6 → Bool) :
    hammingDist (liftPat p₁) (liftPat p₂) = patHamming p₁ p₂ := by
  rw [hammingDist, patHamming]
  have hfib : (Finset.univ.filter fun i : Fin 100 ↦ liftPat p₁ i ≠ liftPat p₂ i).card =
      ∑ m : Fin 6, ((Finset.univ.filter fun i : Fin 100 ↦ liftPat p₁ i ≠ liftPat p₂ i).filter
        fun i : Fin 100 ↦ blockOf i = m).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
  rw [hfib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : p₁ m = p₂ m
  · simp only [hm, ne_eq, not_true_eq_false, ↓reduceIte, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro i hi him
    rw [Finset.mem_filter] at hi
    exact hi.2 (by dsimp only [liftPat]; rw [him, hm])
  · simp only [hm, ne_eq, not_false_eq_true, ↓reduceIte, ← blockCard_eq m]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [liftPat]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h]; exact hm, h⟩⟩

private lemma goodPats_gap {p₁ p₂ : Fin 6 → Bool}
    (hp₁ : isGoodPat6 (p₁ 0) (p₁ 1) (p₁ 2) (p₁ 3) (p₁ 4) (p₁ 5) = true)
    (hp₂ : isGoodPat6 (p₂ 0) (p₂ 1) (p₂ 2) (p₂ 3) (p₂ 4) (p₂ 5) = true) :
    patHamming p₁ p₂ < 7 ∨ 11 < patHamming p₁ p₂ := by
  rw [patHamming_eq_patHamming6]
  exact goodPatTupleList_gap _ (isGoodPat6_iff_mem_list _ _ _ _ _ _ hp₁)
    _ (isGoodPat6_iff_mem_list _ _ _ _ _ _ hp₂)

private lemma mem_shatteringRegularSet_liftPat {p : Fin 6 → Bool}
    (hp : isGoodPat6 (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) = true) :
    liftPat p ∈ shatteringRegularSet (purePSpinWeights 2) 1 (1 / 10) (7 / 100) (11 / 100)
      ceDisorder := by
  rw [mem_shatteringRegularSet_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_energyNearLevelSet_iff, pSpinCovSeries_purePSpinWeights (by norm_num), one_pow,
      hamiltonian_ceDisorder_eq, cePoly_blkAvg_liftPat,
      patPolyZ_eq_zero_of_good _ _ _ _ _ _ hp]
    norm_num
  · rintro ⟨σ', hσ', hr, hR⟩
    rw [show (1 - (1 / 10 : ℝ) / 2) * 1 = (19 / 20 : ℝ) by norm_num] at hσ'
    obtain ⟨q, hq, rfl⟩ := exists_goodPat_of_mem_superLevel hσ'
    rw [normHammingDist_def, hammingDist_liftPat] at hr hR
    have hr_num : (7 / 100 : ℝ) ≤ (patHamming p q : ℝ) / 100 := by simpa using hr
    have hR_num : (patHamming p q : ℝ) / 100 ≤ 11 / 100 := by simpa using hR
    have hr' : 7 ≤ patHamming p q := by
      have : (7 : ℝ) ≤ (patHamming p q : ℝ) := by linarith
      exact_mod_cast this
    have hR' : patHamming p q ≤ 11 := by
      have : (patHamming p q : ℝ) ≤ 11 := by linarith
      exact_mod_cast this
    rcases goodPats_gap hp hq with hlt | hgt <;> omega

private lemma patTau1_le_of_dist_le_aux :
    ∀ b0 b1 b2 b3 b4 b5 : Bool,
      isGoodPat6 b0 b1 b2 b3 b4 b5 = true →
      patHamming6 false false false true false true b0 b1 b2 b3 b4 b5 ≤ 7 →
      (false ≤ b0 ∧ false ≤ b1 ∧ false ≤ b2 ∧ true ≤ b3 ∧ false ≤ b4 ∧ true ≤ b5) := by
  decide

private lemma patTau2_le_of_dist_le_aux :
    ∀ b0 b1 b2 b3 b4 b5 : Bool,
      isGoodPat6 b0 b1 b2 b3 b4 b5 = true →
      patHamming6 false true true false false true b0 b1 b2 b3 b4 b5 ≤ 7 →
      (false ≤ b0 ∧ true ≤ b1 ∧ true ≤ b2 ∧ false ≤ b3 ∧ false ≤ b4 ∧ true ≤ b5) := by
  decide

private lemma patTau1_le_of_dist_le {q : Fin 6 → Bool}
    (hq : isGoodPat6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) = true)
    (hd : patHamming patTau1 q ≤ 7) (m : Fin 6) : patTau1 m ≤ q m := by
  rw [patHamming_eq_patHamming6] at hd
  have h := patTau1_le_of_dist_le_aux (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) hq hd
  fin_cases m <;> simp [patTau1] at h ⊢ <;> tauto

private lemma patTau2_le_of_dist_le {q : Fin 6 → Bool}
    (hq : isGoodPat6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) = true)
    (hd : patHamming patTau2 q ≤ 7) (m : Fin 6) : patTau2 m ≤ q m := by
  rw [patHamming_eq_patHamming6] at hd
  have h := patTau2_le_of_dist_le_aux (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) hq hd
  fin_cases m <;> simp [patTau2] at h ⊢ <;> tauto

private lemma ite_pow_le_of_bool_le {a b : Bool} (k : ℕ) (h : a ≤ b) :
    (if a then 2 ^ k else 0) ≤ (if b then 2 ^ k else 0) := by
  rcases Bool.dichotomy a with rfl | rfl <;> rcases Bool.dichotomy b with rfl | rfl
  · exact le_rfl
  · exact Nat.zero_le _
  · exact absurd h (by decide)
  · exact le_rfl

private lemma patTau1_rep_min (τ : Fin 100 → Bool)
    (hτ : τ ∈ shatteringRegularSet (purePSpinWeights 2) 1 (1 / 10) (7 / 100) (11 / 100)
      ceDisorder)
    (hd : normHammingDist (liftPat patTau1) τ ≤ 7 / 100) :
    (∑ j : Fin 100, if liftPat patTau1 j then 2 ^ j.1 else 0) ≤
      ∑ j : Fin 100, if τ j then 2 ^ j.1 else 0 := by
  have hsup := shatteringRegularSet_subset_energySuperLevelSet_half (N := 100) (by norm_num)
    (by simp : 0 < pSpinCovSeries (purePSpinWeights 2) 1) zero_lt_one (1 / 10) (7 / 100)
    (11 / 100) ceDisorder hτ
  rw [show (1 - (1 / 10 : ℝ) / 2) * 1 = (19 / 20 : ℝ) by norm_num] at hsup
  obtain ⟨q, hq, rfl⟩ := exists_goodPat_of_mem_superLevel hsup
  rw [normHammingDist_def, hammingDist_liftPat] at hd
  have hd_num : (patHamming patTau1 q : ℝ) / 100 ≤ 7 / 100 := by simpa using hd
  have hq7 : patHamming patTau1 q ≤ 7 := by
    have : (patHamming patTau1 q : ℝ) ≤ 7 := by linarith
    exact_mod_cast this
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact ite_pow_le_of_bool_le j.1 (patTau1_le_of_dist_le hq hq7 (blockOf j))

private lemma patTau2_rep_min (τ : Fin 100 → Bool)
    (hτ : τ ∈ shatteringRegularSet (purePSpinWeights 2) 1 (1 / 10) (7 / 100) (11 / 100)
      ceDisorder)
    (hd : normHammingDist (liftPat patTau2) τ ≤ 7 / 100) :
    (∑ j : Fin 100, if liftPat patTau2 j then 2 ^ j.1 else 0) ≤
      ∑ j : Fin 100, if τ j then 2 ^ j.1 else 0 := by
  have hsup := shatteringRegularSet_subset_energySuperLevelSet_half (N := 100) (by norm_num)
    (by simp : 0 < pSpinCovSeries (purePSpinWeights 2) 1) zero_lt_one (1 / 10) (7 / 100)
    (11 / 100) ceDisorder hτ
  rw [show (1 - (1 / 10 : ℝ) / 2) * 1 = (19 / 20 : ℝ) by norm_num] at hsup
  obtain ⟨q, hq, rfl⟩ := exists_goodPat_of_mem_superLevel hsup
  rw [normHammingDist_def, hammingDist_liftPat] at hd
  have hd_num : (patHamming patTau2 q : ℝ) / 100 ≤ 7 / 100 := by simpa using hd
  have hq7 : patHamming patTau2 q ≤ 7 := by
    have : (patHamming patTau2 q : ℝ) ≤ 7 := by linarith
    exact_mod_cast this
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact ite_pow_le_of_bool_le j.1 (patTau2_le_of_dist_le hq hq7 (blockOf j))

private lemma setHammingDist_le_of_mem {N : ℕ} {C₁ C₂ : Set (Fin N → Bool)} {x y : Fin N → Bool}
    (hx : x ∈ C₁) (hy : y ∈ C₂) : setHammingDist C₁ C₂ ≤ (hammingDist x y : ℝ) := by
  rw [setHammingDist_def]
  refine csInf_le ⟨(0 : ℝ), by rintro _ ⟨p, -, rfl⟩; exact Nat.cast_nonneg _⟩ ?_
  exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩

/-- Explicit genuine-carrier counterexample disproving the Remark 4.1 (`rmk:separation`) claim
that $r < R$ alone yields $d_N(\mathcal{C}_i, \mathcal{C}_j) \le R \implies
d_N(\sigma_1, \sigma_2) < 3r$ for all $\sigma_1 \in \mathcal{C}_i$ and
$\sigma_2 \in \mathcal{C}_j$. On the $2$-spin model with $N = 100$, $\beta = 1$,
$\varepsilon = 1/10$, $r = 7/100$, and $R = 11/100$ (so $0 < r < R < 2r$ and $3r < 1/2$), two
distinct disjoint clusters in `shatteringCluster` and `shatteringClusterAt` have
$d_H(\mathcal{C}_i, \mathcal{C}_j) \le RN$ yet contain points at distance
$d_N(\sigma_1, \sigma_2) = 30/100 \ge 3r$. -/
theorem not_cluster_separation_lt_three_mul_of_lt :
    ∃ (N P : ℕ) (γ : ℕ → ℝ) (β ε r R : ℝ) (G : DisorderSpace N P),
      1 ≤ N ∧ IsFiniteMixture P γ ∧ 0 < β ∧ 0 < ε ∧ ε < 1 ∧
        0 < r ∧ r < R ∧ R < 2 * r ∧ 3 * r < 1 / 2 ∧
        (∃ σ₀ τ₀ σ₁ σ₂ : Fin N → Bool,
          σ₀ ∈ shatteringRegularSet γ β ε r R G ∧
          τ₀ ∈ shatteringRegularSet γ β ε r R G ∧
          shatteringCluster γ β ε r R G σ₀ ≠ shatteringCluster γ β ε r R G τ₀ ∧
          setHammingDist (shatteringCluster γ β ε r R G σ₀)
            (shatteringCluster γ β ε r R G τ₀) ≤ R * (N : ℝ) ∧
          σ₁ ∈ shatteringCluster γ β ε r R G σ₀ ∧
          σ₂ ∈ shatteringCluster γ β ε r R G τ₀ ∧
          3 * r ≤ normHammingDist σ₁ σ₂) ∧
        (∃ i j : ℕ, i < j ∧ j < shatteringClusterCount γ β ε r R G ∧
          Disjoint (shatteringClusterAt γ β ε r R G i)
            (shatteringClusterAt γ β ε r R G j) ∧
          setHammingDist (shatteringClusterAt γ β ε r R G i)
            (shatteringClusterAt γ β ε r R G j) ≤ R * (N : ℝ) ∧
          ∃ σ₁ ∈ shatteringClusterAt γ β ε r R G i,
            ∃ σ₂ ∈ shatteringClusterAt γ β ε r R G j,
              3 * r ≤ normHammingDist σ₁ σ₂) := by
  let γ : ℕ → ℝ := purePSpinWeights 2
  refine ⟨100, 2, γ, 1, 1 / 10, 7 / 100, 11 / 100, ceDisorder,
    by norm_num, isFiniteMixture_purePSpinWeights (by norm_num),
    zero_lt_one, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_⟩
  · have hτ₁_reg := mem_shatteringRegularSet_liftPat (p := patTau1) (by decide)
    have hτ₂_reg := mem_shatteringRegularSet_liftPat (p := patTau2) (by decide)
    have hσ₁_reg := mem_shatteringRegularSet_liftPat (p := patSigma1) (by decide)
    have hσ₂_reg := mem_shatteringRegularSet_liftPat (p := patSigma2) (by decide)
    have hx_reg := mem_shatteringRegularSet_liftPat (p := patX) (by decide)
    have hy_reg := mem_shatteringRegularSet_liftPat (p := patY) (by decide)
    have hx_mem : liftPat patX ∈ shatteringCluster γ 1 (1 / 10) (7 / 100) (11 / 100)
        ceDisorder (liftPat patTau1) := by
      rw [mem_shatteringCluster_iff, normHammingDist_def, hammingDist_liftPat]
      exact ⟨hx_reg, by
        have : patHamming patTau1 patX = 6 := by decide
        rw [this]; norm_num⟩
    have hy_mem : liftPat patY ∈ shatteringCluster γ 1 (1 / 10) (7 / 100) (11 / 100)
        ceDisorder (liftPat patTau2) := by
      rw [mem_shatteringCluster_iff, normHammingDist_def, hammingDist_liftPat]
      exact ⟨hy_reg, by
        have : patHamming patTau2 patY = 6 := by decide
        rw [this]; norm_num⟩
    have hσ₁_mem : liftPat patSigma1 ∈ shatteringCluster γ 1 (1 / 10) (7 / 100) (11 / 100)
        ceDisorder (liftPat patTau1) := by
      rw [mem_shatteringCluster_iff, normHammingDist_def, hammingDist_liftPat]
      exact ⟨hσ₁_reg, by
        have : patHamming patTau1 patSigma1 = 6 := by decide
        rw [this]; norm_num⟩
    have hσ₂_mem : liftPat patSigma2 ∈ shatteringCluster γ 1 (1 / 10) (7 / 100) (11 / 100)
        ceDisorder (liftPat patTau2) := by
      rw [mem_shatteringCluster_iff, normHammingDist_def, hammingDist_liftPat]
      exact ⟨hσ₂_reg, by
        have : patHamming patTau2 patSigma2 = 6 := by decide
        rw [this]; norm_num⟩
    have hC_ne : shatteringCluster γ 1 (1 / 10) (7 / 100) (11 / 100)
          ceDisorder (liftPat patTau1) ≠
        shatteringCluster γ 1 (1 / 10) (7 / 100) (11 / 100) ceDisorder (liftPat patTau2) := by
      intro heq
      have hmem := heq ▸ mem_shatteringCluster_self (hr := by norm_num) hτ₁_reg
      rw [mem_shatteringCluster_iff, normHammingDist_def, hammingDist_liftPat] at hmem
      have hd : patHamming patTau2 patTau1 = 18 := by decide
      rw [hd] at hmem; norm_num at hmem
    have hset_le : setHammingDist
        (shatteringCluster γ 1 (1 / 10) (7 / 100) (11 / 100) ceDisorder (liftPat patTau1))
        (shatteringCluster γ 1 (1 / 10) (7 / 100) (11 / 100) ceDisorder (liftPat patTau2)) ≤
        (11 / 100 : ℝ) * (100 : ℕ) := by
      refine (setHammingDist_le_of_mem hx_mem hy_mem).trans ?_
      rw [hammingDist_liftPat]
      have hd : patHamming patX patY = 6 := by decide
      rw [hd]; norm_num
    have hdist_ge :
        3 * (7 / 100 : ℝ) ≤ normHammingDist (liftPat patSigma1) (liftPat patSigma2) := by
      rw [normHammingDist_def, hammingDist_liftPat]
      have hd : patHamming patSigma1 patSigma2 = 30 := by decide
      rw [hd]; norm_num
    exact ⟨liftPat patTau1, liftPat patTau2, liftPat patSigma1, liftPat patSigma2,
      hτ₁_reg, hτ₂_reg, hC_ne, hset_le, hσ₁_mem, hσ₂_mem, hdist_ge⟩
  · have hτ₁_reg := mem_shatteringRegularSet_liftPat (p := patTau1) (by decide)
    have hτ₂_reg := mem_shatteringRegularSet_liftPat (p := patTau2) (by decide)
    have hσ₁_reg := mem_shatteringRegularSet_liftPat (p := patSigma1) (by decide)
    have hσ₂_reg := mem_shatteringRegularSet_liftPat (p := patSigma2) (by decide)
    have hx_reg := mem_shatteringRegularSet_liftPat (p := patX) (by decide)
    have hy_reg := mem_shatteringRegularSet_liftPat (p := patY) (by decide)
    obtain ⟨i₁, hi₁, hC₁⟩ := exists_shatteringClusterAt_of_rep ceDisorder hτ₁_reg patTau1_rep_min
    obtain ⟨i₂, hi₂, hC₂⟩ := exists_shatteringClusterAt_of_rep ceDisorder hτ₂_reg patTau2_rep_min
    have hx_mem : liftPat patX ∈ shatteringCluster γ 1 (1 / 10) (7 / 100) (11 / 100)
        ceDisorder (liftPat patTau1) := by
      rw [mem_shatteringCluster_iff, normHammingDist_def, hammingDist_liftPat]
      exact ⟨hx_reg, by
        have : patHamming patTau1 patX = 6 := by decide
        rw [this]; norm_num⟩
    have hy_mem : liftPat patY ∈ shatteringCluster γ 1 (1 / 10) (7 / 100) (11 / 100)
        ceDisorder (liftPat patTau2) := by
      rw [mem_shatteringCluster_iff, normHammingDist_def, hammingDist_liftPat]
      exact ⟨hy_reg, by
        have : patHamming patTau2 patY = 6 := by decide
        rw [this]; norm_num⟩
    have hσ₁_mem : liftPat patSigma1 ∈ shatteringCluster γ 1 (1 / 10) (7 / 100) (11 / 100)
        ceDisorder (liftPat patTau1) := by
      rw [mem_shatteringCluster_iff, normHammingDist_def, hammingDist_liftPat]
      exact ⟨hσ₁_reg, by
        have : patHamming patTau1 patSigma1 = 6 := by decide
        rw [this]; norm_num⟩
    have hσ₂_mem : liftPat patSigma2 ∈ shatteringCluster γ 1 (1 / 10) (7 / 100) (11 / 100)
        ceDisorder (liftPat patTau2) := by
      rw [mem_shatteringCluster_iff, normHammingDist_def, hammingDist_liftPat]
      exact ⟨hσ₂_reg, by
        have : patHamming patTau2 patSigma2 = 6 := by decide
        rw [this]; norm_num⟩
    have hdisj_C : Disjoint
        (shatteringCluster γ 1 (1 / 10) (7 / 100) (11 / 100) ceDisorder (liftPat patTau1))
        (shatteringCluster γ 1 (1 / 10) (7 / 100) (11 / 100) ceDisorder (liftPat patTau2)) := by
      rw [Set.disjoint_left]
      intro σ h₁ h₂
      rw [mem_shatteringCluster_iff] at h₁ h₂
      have htri : normHammingDist (liftPat patTau1) (liftPat patTau2) ≤ 7 / 100 + 7 / 100 := by
        calc normHammingDist (liftPat patTau1) (liftPat patTau2)
            ≤ normHammingDist (liftPat patTau1) σ + normHammingDist σ (liftPat patTau2) :=
              normHammingDist_triangle _ _ _
          _ ≤ 7 / 100 + 7 / 100 := by
              rw [normHammingDist_comm σ (liftPat patTau2)]; exact add_le_add h₁.2 h₂.2
      rw [normHammingDist_def, hammingDist_liftPat] at htri
      have hd : patHamming patTau1 patTau2 = 18 := by decide
      rw [hd] at htri; norm_num at htri
    have hne : i₁ ≠ i₂ := by
      intro heq; subst heq
      rw [hC₁] at hC₂
      have hmem := hC₂ ▸ mem_shatteringCluster_self (hr := by norm_num) hτ₁_reg
      rw [mem_shatteringCluster_iff, normHammingDist_def, hammingDist_liftPat] at hmem
      have hd : patHamming patTau2 patTau1 = 18 := by decide
      rw [hd] at hmem; norm_num at hmem
    have hset_C : setHammingDist
        (shatteringCluster γ 1 (1 / 10) (7 / 100) (11 / 100) ceDisorder (liftPat patTau1))
        (shatteringCluster γ 1 (1 / 10) (7 / 100) (11 / 100) ceDisorder (liftPat patTau2)) ≤
        (11 / 100 : ℝ) * (100 : ℕ) := by
      refine (setHammingDist_le_of_mem hx_mem hy_mem).trans ?_
      rw [hammingDist_liftPat]
      have hd : patHamming patX patY = 6 := by decide
      rw [hd]; norm_num
    have hdist_ge :
        3 * (7 / 100 : ℝ) ≤ normHammingDist (liftPat patSigma1) (liftPat patSigma2) := by
      rw [normHammingDist_def, hammingDist_liftPat]
      have hd : patHamming patSigma1 patSigma2 = 30 := by decide
      rw [hd]; norm_num
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i₁, i₂, hlt, hi₂, by rw [hC₁, hC₂]; exact hdisj_C,
        by rw [hC₁, hC₂]; exact hset_C,
        liftPat patSigma1, hC₁ ▸ hσ₁_mem, liftPat patSigma2, hC₂ ▸ hσ₂_mem, hdist_ge⟩
    · have hset_C' : setHammingDist
          (shatteringCluster γ 1 (1 / 10) (7 / 100) (11 / 100) ceDisorder (liftPat patTau2))
          (shatteringCluster γ 1 (1 / 10) (7 / 100) (11 / 100) ceDisorder (liftPat patTau1)) ≤
          (11 / 100 : ℝ) * (100 : ℕ) := by
        refine (setHammingDist_le_of_mem hy_mem hx_mem).trans ?_
        rw [hammingDist_liftPat]
        have hd : patHamming patY patX = 6 := by decide
        rw [hd]; norm_num
      have hdist_ge' :
          3 * (7 / 100 : ℝ) ≤ normHammingDist (liftPat patSigma2) (liftPat patSigma1) := by
        rwa [normHammingDist_comm]
      exact ⟨i₂, i₁, hgt, hi₁, by rw [hC₁, hC₂]; exact hdisj_C.symm,
        by rw [hC₁, hC₂]; exact hset_C',
        liftPat patSigma2, hC₂ ▸ hσ₂_mem, liftPat patSigma1, hC₁ ▸ hσ₁_mem, hdist_ge'⟩

end Papers.arxiv_2412_03511
