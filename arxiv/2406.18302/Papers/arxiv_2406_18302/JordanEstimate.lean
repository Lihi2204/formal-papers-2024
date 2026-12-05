module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran Duc Anh, "Rank of the derivative of
   the projection to symmetrized polydisc", arXiv:2406.18302 (v1),
   https://arxiv.org/abs/2406.18302v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2406_18302.ConfluentVandermonde
public import Papers.arxiv_2406_18302.SortedJordanForm

import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
import PaperLib.LinearAlgebra.JordanNormalForm.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Characteristic Polynomial Derivatives, Thomas–Trao Estimate, and Rank Upper Bound

Formalizes the analytic-combinatorial estimate of Section 2.3 and the rank upper bound
`rank(π'(B)) ≤ m` of Section 2.4.1 in Tran Duc Anh, *Rank of the derivative of the projection to
symmetrized polydisc* (`arXiv:2406.18302v1`, lines 171–208):

1. **Characteristic polynomial derivatives and the Thomas–Trao estimate**:
   the exact derivative formula `iteratedDeriv_eval_polyOfVector_symmetrizationMap`
   (`P_{[π(M)]}^{(k)}(λ) = k! σ_{n - k}(λ I - M)` for `k ≤ n`), zero-column counting on order
   `n - k` principal submatrices of `groupedJordanMatrix`, and the asymptotic bounds
   `isBigO_iteratedDeriv_polyOfVector_comp`, `thomasTrao_estimate_of_holomorphic`, and
   `thomasTrao_estimate_of_isSimilar` (generalizing `eq:Trao` at line 171 by not requiring `Φ` to
   take values in `spectralBall n` and extending directly to any matrix `B` similar to a sorted
   `groupedJordanMatrix`).
2. **Homogeneous nullspace equations and the upper bound `rank(π'(B)) ≤ deg(minpoly ℂ B)`**:
   the vanishing of `v^{(k)}(λ_p) ⬝ᵥ w` on `range(π'(B))` for `0 ≤ k < m_{λ_p} - s_{λ_p}`
   (`dotProduct_iteratedDeriv_derivVec_fderiv_eq_zero` and
   `dotProduct_iteratedDeriv_derivVec_fderiv_eq_zero_of_isSimilar`, `eq:nullspace` at line 187),
   combined with confluent Vandermonde linear independence to establish
   `finrank_range_fderiv_symmetrizationMap_le`.

## Main declarations

* `Papers.arxiv_2406_18302.det_add_smul_one_eq_sum_sigmaCoeff`,
  `Papers.arxiv_2406_18302.iteratedDeriv_eval_polyOfVector_symmetrizationMap`.
* `Papers.arxiv_2406_18302.isBigO_iteratedDeriv_polyOfVector_comp`,
  `Papers.arxiv_2406_18302.thomasTrao_estimate_of_holomorphic`,
  `Papers.arxiv_2406_18302.thomasTrao_estimate_of_isSimilar`.
* `Papers.arxiv_2406_18302.dotProduct_iteratedDeriv_derivVec_fderiv_eq_zero`,
  `Papers.arxiv_2406_18302.dotProduct_iteratedDeriv_derivVec_fderiv_eq_zero_of_isSimilar`,
  `Papers.arxiv_2406_18302.finrank_range_fderiv_symmetrizationMap_le`.

## Source correspondence

* Section 2.3 (`main.tex`, line 171, `eq:Trao`):
  `iteratedDeriv_eval_polyOfVector_symmetrizationMap`,
  `isBigO_iteratedDeriv_polyOfVector_comp`, `thomasTrao_estimate_of_holomorphic`,
  `thomasTrao_estimate_of_isSimilar`.
* Section 2.4.1 (`main.tex`, lines 181–208, `eq:nullspace`):
  `dotProduct_iteratedDeriv_derivVec_fderiv_eq_zero`,
  `dotProduct_iteratedDeriv_derivVec_fderiv_eq_zero_of_isSimilar`,
  `finrank_range_fderiv_symmetrizationMap_le`.

## Formalization Notes

* Line 171 writes `k! σ_k(λ I - Φ(ζ))` instead of `k! σ_{n - k}(λ I - Φ(ζ))`;
  `iteratedDeriv_eval_polyOfVector_symmetrizationMap` proves the exact index `n - k`.
* Line 187 writes `P^{(k)}_{[φ(ζ)]}(λ) = v^{(k)}(λ) · φ(ζ)`, omitting the `ζ`-independent
  `(t^n)^{(k)}(λ)` term which vanishes upon differentiation with respect to `ζ`.
-/

public section

namespace Papers.arxiv_2406_18302

open scoped Matrix Matrix.Norms.Operator ContDiff Topology BigOperators

/-! ### 1. Characteristic polynomial derivatives and the Thomas–Trao estimate -/

section ThomasTraoEstimate

private lemma sigmaCoeff_neg {n j : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    sigmaCoeff n j (-A) = (-1 : ℂ) ^ j * sigmaCoeff n j A := by
  rw [sigmaCoeff_def, sigmaCoeff_def, Matrix.principalMinorSum_def, Matrix.principalMinorSum_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Matrix.principalMinor_def, Matrix.principalMinor_def]
  have hneg : (-A).submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n) =
      -(A.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)) := by ext; simp
  rw [hneg, Matrix.det_neg, Fintype.card_coe, (Finset.mem_powersetCard.mp hs).2]

/-- Polynomial expansion `det (s • 1 + A) = ∑_{k=0}^n σ_{n - k}(A) s^k` for any `n × n` complex
matrix `A`. -/
theorem det_add_smul_one_eq_sum_sigmaCoeff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) :
    (s • (1 : Matrix (Fin n) (Fin n) ℂ) + A).det =
      ∑ k ∈ Finset.range (n + 1), sigmaCoeff n (n - k) A * s ^ k := by
  have heq : (s • (1 : Matrix (Fin n) (Fin n) ℂ) + A) =
      s • (1 : Matrix (Fin n) (Fin n) ℂ) - (-A) := by rw [sub_neg_eq_add]
  rw [heq, ← eval_polyOfVector_symmetrizationMap, eval_polyOfVector]
  have hsum_neg :
      (∑ j : Fin n, (-1 : ℂ) ^ (j.1 + 1) * symmetrizationMap n (-A) j * s ^ (n - (j.1 + 1))) =
        ∑ k ∈ Finset.range n, sigmaCoeff n (n - k) A * s ^ k := by
    refine Finset.sum_bij (fun j _ ↦ n - (j.1 + 1)) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_range.mpr (by omega)
    · intro j₁ _ j₂ _ h; exact Fin.ext (by omega)
    · intro k hk
      have hkn : k < n := Finset.mem_range.mp hk
      exact ⟨⟨n - 1 - k, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro j _
      rw [symmetrizationMap_apply, sigmaCoeff_neg]
      have hsub : n - (n - (j.1 + 1)) = j.1 + 1 := by omega
      rw [hsub, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hsum_neg, Finset.sum_range_succ, Nat.sub_self, sigmaCoeff_zero, one_mul, add_comm]

/-- Exact `k`-th derivative formula for the characteristic polynomial reconstructed from
`symmetrizationMap`: for `k ≤ n`, `P_{[π(M)]}^{(k)}(lam) = k! * σ_{n - k}(lam • 1 - M)`. -/
theorem iteratedDeriv_eval_polyOfVector_symmetrizationMap {n k : ℕ} (hk : k ≤ n)
    (M : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    iteratedDeriv k (fun t : ℂ ↦ (polyOfVector (symmetrizationMap n M)).eval t) lam =
      (k.factorial : ℂ) * sigmaCoeff n (n - k) (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - M) := by
  let f : ℂ → ℂ := fun t ↦ (polyOfVector (symmetrizationMap n M)).eval t
  have hf_cd : ContDiff ℂ ⊤ f := by
    have hf_eq : f = fun t ↦ t ^ n +
        ∑ j : Fin n, (-1 : ℂ) ^ (j.1 + 1) * symmetrizationMap n M j *
          t ^ (n - (j.1 + 1)) := funext fun t ↦ eval_polyOfVector _ t
    rw [hf_eq]
    exact (contDiff_id.pow n).add
      (ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_id.pow _))
  have hshift : ∀ r : ℕ, ∀ t u : ℂ,
      iteratedDeriv r (fun s : ℂ ↦ f (s + t)) u = iteratedDeriv r f (u + t) := by
    intro r
    induction r with
    | zero => intro t u; simp
    | succ r ihr =>
      intro t u
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hfun : iteratedDeriv r (fun s ↦ f (s + t)) = fun y ↦ iteratedDeriv r f (y + t) :=
        funext (ihr t)
      rw [hfun]
      have hd : HasDerivAt (iteratedDeriv r f) (deriv (iteratedDeriv r f) (u + t)) (u + t) :=
        (hf_cd.differentiable_iteratedDeriv r (by simp) (u + t)).hasDerivAt
      have hadd : HasDerivAt (fun y : ℂ ↦ y + t) 1 u := by
        simpa using (hasDerivAt_id u).add_const t
      simpa [Function.comp_def] using (hd.comp u hadd).deriv
  have h0 : iteratedDeriv k f lam = iteratedDeriv k (fun s : ℂ ↦ f (s + lam)) 0 := by
    simpa [zero_add] using (hshift k lam 0).symm
  change iteratedDeriv k f lam = _
  rw [h0]
  have hpoly_s : (fun s : ℂ ↦ f (s + lam)) =
      fun s : ℂ ↦ ∑ r ∈ Finset.range (n + 1),
        sigmaCoeff n (n - r) (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - M) * s ^ r := by
    ext s
    dsimp only [f]
    rw [eval_polyOfVector_symmetrizationMap]
    have hmat : (s + lam) • (1 : Matrix (Fin n) (Fin n) ℂ) - M =
        s • (1 : Matrix (Fin n) (Fin n) ℂ) + (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - M) := by
      rw [add_smul, add_sub_assoc]
    rw [hmat, det_add_smul_one_eq_sum_sigmaCoeff]
  rw [hpoly_s,
    iteratedDeriv_fun_sum (fun r _ ↦ (contDiff_const.mul (contDiff_id.pow r)).contDiffAt),
    Finset.sum_eq_single k]
  · rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self,
      pow_zero, mul_one, mul_comm]
  · intro r _ hne
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]; simp
    · rw [zero_pow (by omega), mul_zero, mul_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))

private lemma sum_le_sum_last_of_monotone {s : ℕ} {blk : Fin s → ℕ} (hmono : Monotone blk)
    (H : Finset (Fin s)) :
    ∑ u ∈ H, blk u ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin s ↦ s - H.card ≤ u.1), blk u := by
  classical
  let c := H.card
  let lastSet := Finset.univ.filter (fun u : Fin s ↦ s - c ≤ u.1)
  have hcard_last : lastSet.card = c := by
    have hbij : Finset.card lastSet = (Finset.Ico (s - c) s).card := by
      refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
      · intro u hu
        simp only [lastSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact Finset.mem_Ico.mpr ⟨hu, u.isLt⟩
      · intro _ _ _ _ h; exact Fin.ext h
      · intro x hx
        rcases Finset.mem_Ico.mp hx with ⟨h1, h2⟩
        exact ⟨⟨x, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
    have hcs : c ≤ s := H.card_le_univ.trans_eq (Fintype.card_fin s)
    omega
  let isoH := H.orderIsoOfFin rfl
  let isoL := lastSet.orderIsoOfFin hcard_last
  let embH : Fin c → Fin s := fun i ↦ (isoH i).1
  let embL : Fin c → Fin s := fun i ↦ (isoL i).1
  have hle_emb : ∀ i : Fin c, embH i ≤ embL i := by
    intro i
    have hi_L : (embL i).1 = s - c + i.1 := by
      have hcard_lt : (lastSet.filter (· < embL i)).card = i.1 := by
        have hbij : (lastSet.filter (· < embL i)).card =
            (Finset.univ.filter (· < i)).card := by
          refine Finset.card_bij (fun a ha ↦ isoL.symm ⟨a, (Finset.mem_filter.mp ha).1⟩)
            ?_ ?_ ?_
          · intro a ha
            rcases Finset.mem_filter.mp ha with ⟨_, halt⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rwa [← isoL.lt_iff_lt, isoL.apply_symm_apply]
          · intro a₁ _ a₂ _ heq; exact congrArg Subtype.val (isoL.symm.injective heq)
          · intro j hj
            have hj_lt : embL j < embL i := isoL.strictMono (Finset.mem_filter.mp hj).2
            exact ⟨embL j, Finset.mem_filter.mpr ⟨(isoL j).2, hj_lt⟩, isoL.symm_apply_apply j⟩
        rw [hbij]
        have hfil : Finset.univ.filter (· < i) = Finset.Iio i := by ext x; simp
        rw [hfil, Fin.card_Iio]
      have hset_eq : lastSet.filter (· < embL i) =
          Finset.univ.filter (fun u : Fin s ↦ s - c ≤ u.1 ∧ u.1 < (embL i).1) := by
        ext u; simp only [lastSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      rw [hset_eq] at hcard_lt
      have hge : s - c ≤ (embL i).1 := (Finset.mem_filter.mp (isoL i).2).2
      have hico :
          (Finset.univ.filter (fun u : Fin s ↦ s - c ≤ u.1 ∧ u.1 < (embL i).1)).card =
            (embL i).1 - (s - c) := by
        have hbij :
            (Finset.univ.filter (fun u : Fin s ↦ s - c ≤ u.1 ∧ u.1 < (embL i).1)).card =
              (Finset.Ico (s - c) (embL i).1).card := by
          refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
          · intro u hu
            rcases (Finset.mem_filter.mp hu).2 with ⟨h1, h2⟩
            exact Finset.mem_Ico.mpr ⟨h1, h2⟩
          · intro _ _ _ _ h; exact Fin.ext h
          · intro x hx
            rcases Finset.mem_Ico.mp hx with ⟨h1, h2⟩
            exact ⟨⟨x, h2.trans (embL i).isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
        rw [hbij, Nat.card_Ico]
      omega
    have hstrict : ∀ k : Fin c, i ≤ k → i.1 + (embH k).1 ≥ k.1 + (embH i).1 := by
      intro k hik
      have hstep : ∀ d : ℕ, ∀ hk : i.1 + d < c,
          (embH ⟨i.1 + d, hk⟩).1 ≥ (embH i).1 + d := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hk
          have hk' : i.1 + d < c := by omega
          have hlt : embH ⟨i.1 + d, hk'⟩ < embH ⟨i.1 + (d + 1), hk⟩ :=
            isoH.strictMono (Fin.lt_def.mpr (by dsimp; omega) :
              (⟨i.1 + d, hk'⟩ : Fin c) < ⟨i.1 + (d + 1), hk⟩)
          have ih' := ih hk'
          have hlt' : (embH ⟨i.1 + d, hk'⟩).1 < (embH ⟨i.1 + (d + 1), hk⟩).1 :=
            Fin.lt_def.mp hlt
          omega
      have hk' := hstep (k.1 - i.1) (by omega)
      have hfin : (⟨i.1 + (k.1 - i.1), by omega⟩ : Fin c) = k := Fin.ext (by dsimp; omega)
      rw [hfin] at hk'; omega
    by_cases hci : i.1 < c
    · have hlast := hstrict ⟨c - 1, by omega⟩ (Fin.le_def.mpr (by dsimp; omega))
      have hlt_s : (embH ⟨c - 1, by omega⟩).1 < s := (embH _).isLt
      rw [Fin.le_def, hi_L]; dsimp at hlast; omega
    · exact absurd i.isLt hci
  have hsumH : ∑ u ∈ H, blk u = ∑ i : Fin c, blk (embH i) := by
    symm
    refine Finset.sum_bij (fun i _ ↦ embH i) ?_ ?_ ?_ ?_
    · intro i _; exact (isoH i).2
    · intro i₁ _ i₂ _ h; exact isoH.injective (Subtype.ext h)
    · intro u hu
      exact ⟨isoH.symm ⟨u, hu⟩, Finset.mem_univ _,
        congrArg Subtype.val (isoH.apply_symm_apply ⟨u, hu⟩)⟩
    · intro _ _; rfl
  have hsumL : ∑ u ∈ lastSet, blk u = ∑ i : Fin c, blk (embL i) := by
    symm
    refine Finset.sum_bij (fun i _ ↦ embL i) ?_ ?_ ?_ ?_
    · intro i _; exact (isoL i).2
    · intro i₁ _ i₂ _ h; exact isoL.injective (Subtype.ext h)
    · intro u hu
      exact ⟨isoL.symm ⟨u, hu⟩, Finset.mem_univ _,
        congrArg Subtype.val (isoL.apply_symm_apply ⟨u, hu⟩)⟩
    · intro _ _; rfl
  change ∑ u ∈ H, blk u ≤ ∑ u ∈ lastSet, blk u
  rw [hsumH, hsumL]
  exact Finset.sum_le_sum fun i _ ↦ hmono (hle_emb i)

private lemma dLambda_le_card_hitBlocks {s : ℕ} {blk : Fin s → ℕ}
    (hs : 0 < s) (hpos : ∀ i, 0 < blk i) (hmono : Monotone blk)
    {k : ℕ} (hk : k < ∑ i : Fin s, blk i)
    (Sp : Finset (Fin (∑ i : Fin s, blk i))) (hSp_card : (∑ i : Fin s, blk i) - k ≤ Sp.card) :
    dLambda (∑ i, blk i) (F0Lambda blk) ((∑ i, blk i) - k) ≤
      (Finset.univ.filter fun u : Fin s ↦
        ∃ j : Fin (blk u), (finSigmaFinEquiv : (Σ u, Fin (blk u)) ≃ _) ⟨u, j⟩ ∈ Sp).card := by
  classical
  let mEig := ∑ i : Fin s, blk i
  let eInner : (Σ u : Fin s, Fin (blk u)) ≃ Fin mEig := finSigmaFinEquiv
  let hitBlocks : Finset (Fin s) :=
    Finset.univ.filter fun u ↦ ∃ j : Fin (blk u), eInner ⟨u, j⟩ ∈ Sp
  let c := hitBlocks.card
  have hm_le_sum : mEig - k ≤ ∑ u ∈ hitBlocks, blk u := by
    have hbij : Sp.card = ∑ u ∈ hitBlocks,
        (Finset.univ.filter (fun j : Fin (blk u) ↦ eInner ⟨u, j⟩ ∈ Sp)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun a _ ↦ ⟨(eInner.symm a).1, (eInner.symm a).2⟩) ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_sigma, hitBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨(eInner.symm a).2, ?_⟩, ?_⟩ <;> simpa using ha
      · intro a₁ _ a₂ _ h
        exact eInner.symm.injective (Sigma.ext (congrArg Sigma.fst h) (Sigma.ext_iff.mp h).2)
      · rintro ⟨u, j⟩ hj
        simp only [Finset.mem_sigma, hitBlocks, Finset.mem_filter, Finset.mem_univ,
          true_and] at hj
        exact ⟨eInner ⟨u, j⟩, hj.2, by simp⟩
    rw [hbij] at hSp_card
    exact hSp_card.trans (Finset.sum_le_sum fun u _ ↦
      (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _))
  have hc_pos : 0 < c := by
    by_contra hc0
    have hc_eq : c = 0 := by omega
    rw [Finset.card_eq_zero.mp hc_eq, Finset.sum_empty] at hm_le_sum
    omega
  have hc_le : c ≤ s := hitBlocks.card_le_univ.trans_eq (Fintype.card_fin s)
  have hm_le_last :
      mEig - k ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin s ↦ s - c ≤ u.1), blk u :=
    hm_le_sum.trans (sum_le_sum_last_of_monotone hmono hitBlocks)
  let u₀ : Fin s := ⟨s - c, Nat.sub_lt hs hc_pos⟩
  have htail_eq :
      ∑ u ∈ Finset.univ.filter (fun u : Fin s ↦ s - c ≤ u.1), blk u =
        mEig + 1 - blockStart blk u₀ := by
    have hfil : Finset.univ.filter (fun u : Fin s ↦ s - c ≤ u.1) =
        Finset.univ.filter (u₀ ≤ ·) := by
      ext u; simp only [u₀, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    rw [hfil, blockStart_def]
    have hadd := blockStart_add_tail blk u₀
    change _ + ∑ u ∈ Finset.univ.filter (u₀ ≤ ·), blk u = mEig at hadd
    have hb_le := blockStart_le_sum hpos u₀
    rw [blockStart_def] at hb_le
    omega
  rw [htail_eq] at hm_le_last
  have hb_le_k1 : blockStart blk u₀ ≤ k + 1 := by
    have hb_le := blockStart_le_sum hpos u₀; omega
  have hfilt_sub :
      (F0Lambda blk).filter
          (fun j : ℕ ↦ (mEig : ℤ) - ((mEig - k : ℕ) : ℤ) + 2 ≤ (j : ℤ) ∧
            (j : ℤ) ≤ (mEig : ℤ)) ⊆
        (Finset.univ.filter (fun u : Fin s ↦ s - c + 1 ≤ u.1)).image (blockStart blk) := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjF, hj1, _⟩
    rw [F0Lambda_def, Finset.mem_image] at hjF
    rcases hjF with ⟨u, _, rfl⟩
    have hbu : blockStart blk u₀ < blockStart blk u := by omega
    have hu : u₀ < u := by
      by_contra hle
      exact not_lt.mpr ((blockStart_strictMono hpos).monotone (not_lt.mp hle)) hbu
    exact Finset.mem_image.mpr
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mp hu⟩, rfl⟩
  have hcard_img :
      ((Finset.univ.filter (fun u : Fin s ↦ s - c + 1 ≤ u.1)).image
        (blockStart blk)).card ≤ c - 1 := by
    refine Finset.card_image_le.trans ?_
    have hbij : (Finset.univ.filter (fun u : Fin s ↦ s - c + 1 ≤ u.1)).card =
        (Finset.Ico (s - c + 1) s).card := by
      refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
      · intro u hu; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hu).2, u.isLt⟩
      · intro _ _ _ _ h; exact Fin.ext h
      · intro x hx
        rcases Finset.mem_Ico.mp hx with ⟨h1, h2⟩
        exact ⟨⟨x, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]; omega
  have hcard_le := (Finset.card_le_card hfilt_sub).trans hcard_img
  change dLambda mEig (F0Lambda blk) (mEig - k) ≤ c
  rw [dLambda_def]; omega

private lemma exists_zero_cols_submatrix_groupedJordanMatrix {q n : ℕ} {Λ : Fin q → ℂ}
    {s : Fin q → ℕ} {blk : ∀ p : Fin q, Fin (s p) → ℕ}
    (hsum : ∑ p : Fin q, ∑ i : Fin (s p), blk p i = n) (hs : ∀ p, 0 < s p)
    (hpos : ∀ p i, 0 < blk p i) (hmono : ∀ p, Monotone (blk p))
    (p : Fin q) {k : ℕ} (hk : k < ∑ i : Fin (s p), blk p i)
    (S : Finset (Fin n)) (hS : S.card = n - k) :
    ∃ Z : Finset S,
      dLambda (∑ i, blk p i) (F0Lambda (blk p)) ((∑ i, blk p i) - k) ≤ Z.card ∧
      ∀ a : S, ∀ j ∈ Z,
        ((Λ p • (1 : Matrix (Fin n) (Fin n) ℂ) - groupedJordanMatrix Λ blk hsum).submatrix
          (Subtype.val : S → Fin n) (Subtype.val : S → Fin n)) a j = 0 := by
  classical
  let mEig := ∑ i : Fin (s p), blk p i
  let eOuter : (Σ p' : Fin q, Fin (∑ i : Fin (s p'), blk p' i)) ≃ Fin n :=
    finSigmaFinEquiv.trans (finCongr hsum)
  let eInner : (Σ u : Fin (s p), Fin (blk p u)) ≃ Fin mEig := finSigmaFinEquiv
  let ιp : Fin mEig → Fin n := fun a ↦ eOuter ⟨p, a⟩
  have hιp_inj : Function.Injective ιp := fun a₁ a₂ h ↦
    eq_of_heq (Sigma.ext_iff.mp (eOuter.injective h)).2
  let Sp : Finset (Fin mEig) := Finset.univ.filter (fun a ↦ ιp a ∈ S)
  have hSp_card : mEig - k ≤ Sp.card := by
    have himg : Sp.image ιp = S.filter (fun x ↦ (eOuter.symm x).1 = p) := by
      ext x
      simp only [Sp, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, ιp]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨ha, by simp⟩
      · rintro ⟨hxS, hxp⟩
        rcases hx_eq : eOuter.symm x with ⟨px, ax⟩
        rw [hx_eq] at hxp; dsimp only at hxp; subst hxp
        have hx_app : eOuter ⟨px, ax⟩ = x := by rw [← hx_eq, eOuter.apply_symm_apply]
        exact ⟨ax, by rwa [hx_app], hx_app⟩
    have hcomp_le : (S.filter (fun x ↦ (eOuter.symm x).1 ≠ p)).card ≤ n - mEig := by
      have hsub : S.filter (fun x ↦ (eOuter.symm x).1 ≠ p) ⊆
          Finset.univ.filter (fun x ↦ (eOuter.symm x).1 ≠ p) :=
        Finset.filter_subset_filter _ (Finset.subset_univ S)
      have hcard_tot :
          (Finset.univ.filter (fun x : Fin n ↦ (eOuter.symm x).1 = p)).card +
            (Finset.univ.filter (fun x : Fin n ↦ (eOuter.symm x).1 ≠ p)).card = n := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
      have hcard_p :
          (Finset.univ.filter (fun x : Fin n ↦ (eOuter.symm x).1 = p)).card = mEig := by
        rw [← Fintype.card_fin mEig, ← Finset.card_univ]
        symm
        refine Finset.card_bij (fun a _ ↦ eOuter ⟨p, a⟩) ?_ ?_ ?_
        · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
        · intro a₁ _ a₂ _ h; exact hιp_inj h
        · intro x hx
          have hxp : (eOuter.symm x).1 = p := (Finset.mem_filter.mp hx).2
          rcases hx_eq : eOuter.symm x with ⟨px, ax⟩
          rw [hx_eq] at hxp; dsimp only at hxp; subst hxp
          exact ⟨ax, Finset.mem_univ _, by rw [← hx_eq, eOuter.apply_symm_apply]⟩
      have hle1 := Finset.card_le_card hsub
      omega
    have hsplit : S.card = (S.filter (fun x ↦ (eOuter.symm x).1 = p)).card +
        (S.filter (fun x ↦ (eOuter.symm x).1 ≠ p)).card := by
      rw [Finset.card_filter_add_card_filter_not]
    rw [← himg, Finset.card_image_of_injective Sp hιp_inj] at hsplit
    have hm_le : mEig ≤ n := by
      dsimp only [mEig]; rw [← hsum]
      exact Finset.single_le_sum (f := fun p' : Fin q ↦ ∑ i : Fin (s p'), blk p' i)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
    omega
  let hitBlocks : Finset (Fin (s p)) :=
    Finset.univ.filter (fun u ↦ ∃ j : Fin (blk p u), eInner ⟨u, j⟩ ∈ Sp)
  have hd_le_c : dLambda mEig (F0Lambda (blk p)) (mEig - k) ≤ hitBlocks.card :=
    dLambda_le_card_hitBlocks (hs p) (hpos p) (hmono p) hk Sp hSp_card
  have hu_ex : ∀ u : Fin (s p), u ∈ hitBlocks →
      ∃ j : Fin (blk p u), eInner ⟨u, j⟩ ∈ Sp := fun _ hu ↦ (Finset.mem_filter.mp hu).2
  let minIdx : ∀ u : Fin (s p), u ∈ hitBlocks → Fin (blk p u) := fun u hu ↦
    (Finset.univ.filter (fun j : Fin (blk p u) ↦ eInner ⟨u, j⟩ ∈ Sp)).min'
      ⟨(hu_ex u hu).choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hu_ex u hu).choose_spec⟩⟩
  let colMap : ∀ u : Fin (s p), u ∈ hitBlocks → S := fun u hu ↦
    ⟨ιp (eInner ⟨u, minIdx u hu⟩),
      (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.min'_mem _ _ : minIdx u hu ∈ _)).2).2⟩
  let Z : Finset S := hitBlocks.attach.image fun u ↦ colMap u.1 u.2
  refine ⟨Z, ?_, fun a j hjZ ↦ ?_⟩
  · have hinj : Function.Injective (fun u : hitBlocks ↦ colMap u.1 u.2) := by
      rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ hcol
      have hcol_val := hιp_inj (congrArg Subtype.val hcol)
      have he_eq := eInner.injective hcol_val
      exact Subtype.ext (congrArg Sigma.fst he_eq)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    exact hd_le_c
  · rw [Finset.mem_image] at hjZ
    rcases hjZ with ⟨⟨u, hu⟩, _, rfl⟩
    rw [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_ite, smul_eq_mul, mul_one, smul_zero]
    dsimp only [colMap]
    obtain ⟨⟨p', a'⟩, ha'⟩ := eOuter.surjective a.1
    change (if a.1 = ιp (eInner ⟨u, minIdx u hu⟩) then Λ p else 0) -
        groupedJordanMatrix Λ blk hsum a.1 (ιp (eInner ⟨u, minIdx u hu⟩)) = 0
    rw [← ha']
    dsimp only [ιp]
    by_cases hp : p' = p
    · subst hp
      obtain ⟨⟨u', j'⟩, hj'⟩ := eInner.surjective a'
      have ha_in : eOuter ⟨p', a'⟩ ∈ S := ha'.symm ▸ a.2
      rw [← hj'] at ha_in ⊢
      have ha_mem_Sp : eInner ⟨u', j'⟩ ∈ Sp :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_in⟩
      dsimp only [eOuter, eInner]
      rw [groupedJordanMatrix_apply_same]
      by_cases hu' : u' = u
      · subst hu'
        rw [bigJordanBlock_apply_same, Matrix.upperJordanBlock_apply]
        by_cases hj_eq : j' = minIdx u' hu
        · subst hj_eq
          simp
        · have hnot_succ : (minIdx u' hu : ℕ) ≠ j'.1 + 1 := by
            intro hsucc
            have hle_min : minIdx u' hu ≤ j' :=
              Finset.min'_le _ j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_mem_Sp⟩)
            have hlt : j' < minIdx u' hu := Fin.lt_def.mpr (by omega)
            exact not_lt.mpr hle_min hlt
          simp [hj_eq, hnot_succ]
      · have hne_outer :
            (finSigmaFinEquiv.trans (finCongr hsum)) ⟨p', finSigmaFinEquiv ⟨u', j'⟩⟩ ≠
              (finSigmaFinEquiv.trans (finCongr hsum))
                ⟨p', finSigmaFinEquiv ⟨u, minIdx u hu⟩⟩ := by
          intro h
          have h1 := (finSigmaFinEquiv.trans (finCongr hsum)).injective h
          have h2 := finSigmaFinEquiv.injective (eq_of_heq (Sigma.ext_iff.mp h1).2)
          exact hu' (congrArg Sigma.fst h2)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_outer),
          bigJordanBlock_apply_ne _ _ hu', sub_zero]
    · have hne_outer : eOuter ⟨p', a'⟩ ≠ eOuter ⟨p, eInner ⟨u, minIdx u hu⟩⟩ := by
        intro h
        exact hp (congrArg Sigma.fst (eOuter.injective h))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_outer)]
      dsimp only [eOuter]
      rw [groupedJordanMatrix_apply_ne _ _ _ hp, sub_zero]

private noncomputable def entryCLM (n : ℕ) (a b : Fin n) :
    Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M a b
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma isBigO_det_submatrix_of_zeroCols {n d : ℕ} (A0 : Matrix (Fin n) (Fin n) ℂ)
    {Φ : ℂ → Matrix (Fin n) (Fin n) ℂ} (hΦ0 : Φ 0 = A0) (hΦ_diff : DifferentiableAt ℂ Φ 0)
    (S : Finset (Fin n)) (Z : Finset S) (hd : d ≤ Z.card)
    (hzero : ∀ a : S, ∀ j ∈ Z, A0 a.1 j.1 = 0) :
    (fun ζ : ℂ ↦
        ((Φ ζ).submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n)).det) =O[𝓝 0]
      (fun ζ : ℂ ↦ ζ ^ d) := by
  have hfin_prod : ∀ (T : Finset S) (F G : S → ℂ → ℂ),
      (∀ j ∈ T, F j =O[𝓝 0] G j) →
      (fun ζ ↦ ∏ j ∈ T, F j ζ) =O[𝓝 0] (fun ζ ↦ ∏ j ∈ T, G j ζ) := by
    intro T F G
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.prod_empty]
      exact Asymptotics.isBigO_refl _ _
    | insert x s hx ih =>
      intro hFG
      simp only [Finset.prod_insert hx]
      exact (hFG x (Finset.mem_insert_self x s)).mul
        (ih fun y hy ↦ hFG y (Finset.mem_insert_of_mem hy))
  have hR_bigO : (fun ζ : ℂ ↦ Φ ζ - A0) =O[𝓝 0] (fun ζ : ℂ ↦ ζ) := by
    simpa [hΦ0] using hΦ_diff.isBigO_sub
  have hconst_bigO : ∀ a b : Fin n,
      (fun ζ : ℂ ↦ Φ ζ a b) =O[𝓝 0] (fun _ : ℂ ↦ (1 : ℂ)) := by
    intro a b
    have hcont : ContinuousAt (fun ζ : ℂ ↦ entryCLM n a b (Φ ζ)) 0 :=
      (entryCLM n a b).continuous.continuousAt.comp hΦ_diff.continuousAt
    change ContinuousAt (fun ζ : ℂ ↦ Φ ζ a b) 0 at hcont
    exact (Asymptotics.isBigO_one_iff ℂ).mpr hcont.norm.isBoundedUnder_le
  have hZ_bigO : ∀ a j : S, j ∈ Z →
      (fun ζ : ℂ ↦ Φ ζ a.1 j.1) =O[𝓝 0] (fun ζ : ℂ ↦ ζ) := by
    intro a j hj
    have heq : (fun ζ : ℂ ↦ Φ ζ a.1 j.1) =
        fun ζ : ℂ ↦ entryCLM n a.1 j.1 (Φ ζ - A0) := by
      ext ζ
      change Φ ζ a.1 j.1 = (Φ ζ - A0) a.1 j.1
      simp [hzero a j hj]
    rw [heq]
    exact ((entryCLM n a.1 j.1).isBigO_comp (f := fun ζ ↦ Φ ζ - A0) (l := 𝓝 0)).trans hR_bigO
  have hpow_le : (fun ζ : ℂ ↦ ζ ^ Z.card) =O[𝓝 0] (fun ζ : ℂ ↦ ζ ^ d) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with ζ hζ
    rw [Metric.mem_ball, dist_zero_right] at hζ
    simp only [one_mul, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg ζ) hζ.le hd
  have hperm_bigO : ∀ σ : Equiv.Perm S,
      (fun ζ : ℂ ↦ ∏ j : S, Φ ζ (σ j).1 j.1) =O[𝓝 0] (fun ζ : ℂ ↦ ζ ^ d) := by
    intro σ
    have hsplit : ∀ ζ : ℂ, (∏ j : S, Φ ζ (σ j).1 j.1) =
        (∏ j ∈ Z, Φ ζ (σ j).1 j.1) * (∏ j ∈ Finset.univ \ Z, Φ ζ (σ j).1 j.1) := fun ζ ↦ by
      rw [mul_comm, ← Finset.prod_union Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset (Finset.subset_univ Z)]
    simp_rw [hsplit]
    have hprodZ := hfin_prod Z (fun j ζ ↦ Φ ζ (σ j).1 j.1) (fun _ ζ ↦ ζ)
      (fun j hj ↦ hZ_bigO (σ j) j hj)
    have hZc : (fun ζ : ℂ ↦ ∏ _j ∈ Z, ζ) = fun ζ : ℂ ↦ ζ ^ Z.card := by
      ext ζ
      exact Finset.prod_const ζ
    rw [hZc] at hprodZ
    have hprodZ' := hprodZ.trans hpow_le
    have hprodC := hfin_prod (Finset.univ \ Z) (fun j ζ ↦ Φ ζ (σ j).1 j.1) (fun _ _ ↦ (1 : ℂ))
      (fun j _ ↦ hconst_bigO (σ j).1 j.1)
    have h1 : (fun ζ : ℂ ↦ ∏ _j ∈ Finset.univ \ Z, (1 : ℂ)) = fun _ : ℂ ↦ (1 : ℂ) := by
      ext ζ
      simp
    rw [h1] at hprodC
    have hmul := hprodZ'.mul hprodC
    simpa [mul_one] using hmul
  have hdet_eq :
      (fun ζ : ℂ ↦
          ((Φ ζ).submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n)).det) =
        ∑ σ : Equiv.Perm S, fun ζ : ℂ ↦ (Equiv.Perm.sign σ : ℂ) * ∏ j : S, Φ ζ (σ j).1 j.1 := by
    ext ζ
    rw [Matrix.det_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  exact Asymptotics.IsBigO.sum fun σ _ ↦
    (Asymptotics.isBigO_const_mul_self _ _ _).trans (hperm_bigO σ)

/-- **Thomas–Trao estimate** in `DifferentiableAt ℂ Φ 0` generality:
if `J = groupedJordanMatrix Λ blk hsum` has sorted elementary block sizes and `Φ 0 = J`, then for
`φ = π ∘ Φ`, `P_{[φ(ζ)]}^{(k)}(Λ p) = O(ζ^{d_{m_{Λ p} - k}^{Λ p}})` as `ζ → 0` for every
`0 ≤ k < m_{Λ p}`. -/
theorem isBigO_iteratedDeriv_polyOfVector_comp {q n : ℕ} {Λ : Fin q → ℂ}
    {s : Fin q → ℕ} {blk : ∀ p : Fin q, Fin (s p) → ℕ}
    (hsum : ∑ p : Fin q, ∑ i : Fin (s p), blk p i = n) (hs : ∀ p, 0 < s p)
    (hpos : ∀ p i, 0 < blk p i) (hmono : ∀ p, Monotone (blk p))
    {Φ : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hΦ0 : Φ 0 = groupedJordanMatrix Λ blk hsum) (hΦ_diff : DifferentiableAt ℂ Φ 0)
    (p : Fin q) {k : ℕ} (hk : k < ∑ i : Fin (s p), blk p i) :
    (fun ζ : ℂ ↦
        iteratedDeriv k (fun t : ℂ ↦ (polyOfVector (symmetrizationMap n (Φ ζ))).eval t) (Λ p))
      =O[𝓝 0]
      (fun ζ : ℂ ↦ ζ ^ dLambda (∑ i, blk p i) (F0Lambda (blk p)) ((∑ i, blk p i) - k)) := by
  let J := groupedJordanMatrix Λ blk hsum
  let mEig := ∑ i : Fin (s p), blk p i
  have hm_le_n : mEig ≤ n := by
    dsimp only [mEig]
    rw [← hsum]
    exact Finset.single_le_sum (f := fun p' : Fin q ↦ ∑ i : Fin (s p'), blk p' i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
  have hkn : k ≤ n := hk.le.trans hm_le_n
  have heq : ∀ ζ : ℂ,
      iteratedDeriv k (fun t : ℂ ↦ (polyOfVector (symmetrizationMap n (Φ ζ))).eval t) (Λ p) =
        (k.factorial : ℂ) *
          sigmaCoeff n (n - k) (Λ p • (1 : Matrix (Fin n) (Fin n) ℂ) - Φ ζ) :=
    fun ζ ↦ iteratedDeriv_eval_polyOfVector_symmetrizationMap hkn (Φ ζ) (Λ p)
  simp_rw [heq]
  refine Asymptotics.IsBigO.const_mul_left ?_ _
  have hsum_fn :
      (fun ζ : ℂ ↦ sigmaCoeff n (n - k) (Λ p • (1 : Matrix (Fin n) (Fin n) ℂ) - Φ ζ)) =
        ∑ S ∈ Finset.powersetCard (n - k) Finset.univ, fun ζ : ℂ ↦
          ((Λ p • (1 : Matrix (Fin n) (Fin n) ℂ) - Φ ζ).submatrix
            (Subtype.val : S → Fin n) (Subtype.val : S → Fin n)).det := by
    ext ζ
    simp [sigmaCoeff_def, Matrix.principalMinorSum_def, Matrix.principalMinor_def]
  rw [hsum_fn]
  refine Asymptotics.IsBigO.sum fun S hS ↦ ?_
  have hScard : S.card = n - k := (Finset.mem_powersetCard.mp hS).2
  obtain ⟨Z, hZd, hZ0⟩ :=
    exists_zero_cols_submatrix_groupedJordanMatrix hsum hs hpos hmono p hk S hScard
  have hzero' : ∀ a : S, ∀ j ∈ Z, (Λ p • (1 : Matrix (Fin n) (Fin n) ℂ) - J) a.1 j.1 = 0 := by
    intro a j hj
    simpa [Matrix.submatrix_apply] using hZ0 a j hj
  let Ψ : ℂ → Matrix (Fin n) (Fin n) ℂ := fun ζ ↦ Λ p • (1 : Matrix (Fin n) (Fin n) ℂ) - Φ ζ
  have hΨ0 : Ψ 0 = Λ p • (1 : Matrix (Fin n) (Fin n) ℂ) - J := by simp [Ψ, hΦ0, J]
  have hΨ_diff : DifferentiableAt ℂ Ψ 0 := (differentiableAt_const _).sub hΦ_diff
  exact isBigO_det_submatrix_of_zeroCols _ hΨ0 hΨ_diff S Z hZd hzero'

/-- Holomorphic-disc **Thomas–Trao estimate** at `groupedJordanMatrix Λ blk hsum`, valid for any
holomorphic map `Φ : ℂ → Matrix (Fin n) (Fin n) ℂ` on `Metric.ball 0 ε` without requiring `Φ` to
map into `spectralBall n`. -/
theorem thomasTrao_estimate_of_holomorphic {q n : ℕ} {Λ : Fin q → ℂ}
    {s : Fin q → ℕ} {blk : ∀ p : Fin q, Fin (s p) → ℕ}
    (hsum : ∑ p : Fin q, ∑ i : Fin (s p), blk p i = n) (hs : ∀ p, 0 < s p)
    (hpos : ∀ p i, 0 < blk p i) (hmono : ∀ p, Monotone (blk p))
    {ε : ℝ} (hε : 0 < ε) {Φ : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hΦ_hol : DifferentiableOn ℂ Φ (Metric.ball (0 : ℂ) ε))
    (hΦ0 : Φ 0 = groupedJordanMatrix Λ blk hsum)
    (p : Fin q) {k : ℕ} (hk : k < ∑ i : Fin (s p), blk p i) :
    (fun ζ : ℂ ↦
        iteratedDeriv k (fun t : ℂ ↦ (polyOfVector (symmetrizationMap n (Φ ζ))).eval t) (Λ p))
      =O[𝓝 0]
      (fun ζ : ℂ ↦ ζ ^ dLambda (∑ i, blk p i) (F0Lambda (blk p)) ((∑ i, blk p i) - k)) :=
  isBigO_iteratedDeriv_polyOfVector_comp hsum hs hpos hmono hΦ0
    (hΦ_hol.differentiableAt (Metric.ball_mem_nhds 0 hε)) p hk

private noncomputable def conjUnitsCLM {n : ℕ} (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦
        (P : Matrix (Fin n) (Fin n) ℂ) * M * (P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)
      map_add' := fun _ _ ↦ by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }

/-- Similarity-invariant **Thomas–Trao estimate**: for any `B : Matrix (Fin n) (Fin n) ℂ` similar
to `groupedJordanMatrix Λ blk hsum` with sorted block sizes and any holomorphic map
`Φ : ℂ → Matrix (Fin n) (Fin n) ℂ` on `Metric.ball 0 ε` with `Φ 0 = B` (without requiring `Φ` to
map into `spectralBall n`), `P_{[π(Φ(ζ))]}^{(k)}(Λ p) = O(ζ^{d_{m_{Λ p} - k}^{Λ p}})` as `ζ → 0`
for every `0 ≤ k < m_{Λ p}`. -/
theorem thomasTrao_estimate_of_isSimilar {q n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    {Λ : Fin q → ℂ} {s : Fin q → ℕ} {blk : ∀ p : Fin q, Fin (s p) → ℕ}
    (hsum : ∑ p : Fin q, ∑ i : Fin (s p), blk p i = n) (hs : ∀ p, 0 < s p)
    (hpos : ∀ p i, 0 < blk p i) (hmono : ∀ p, Monotone (blk p))
    (hsim : B.IsSimilar (groupedJordanMatrix Λ blk hsum))
    {ε : ℝ} (hε : 0 < ε) {Φ : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hΦ_hol : DifferentiableOn ℂ Φ (Metric.ball (0 : ℂ) ε)) (hΦ0 : Φ 0 = B)
    (p : Fin q) {k : ℕ} (hk : k < ∑ i : Fin (s p), blk p i) :
    (fun ζ : ℂ ↦
        iteratedDeriv k (fun t : ℂ ↦ (polyOfVector (symmetrizationMap n (Φ ζ))).eval t) (Λ p))
      =O[𝓝 0]
      (fun ζ : ℂ ↦ ζ ^ dLambda (∑ i, blk p i) (F0Lambda (blk p)) ((∑ i, blk p i) - k)) := by
  obtain ⟨P, hP⟩ := Matrix.isSimilar_iff.mp hsim
  change (P : Matrix (Fin n) (Fin n) ℂ) * B * (P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) =
      groupedJordanMatrix Λ blk hsum at hP
  let Ψ : ℂ → Matrix (Fin n) (Fin n) ℂ := fun ζ ↦ conjUnitsCLM P (Φ ζ)
  have hΨ_hol : DifferentiableOn ℂ Ψ (Metric.ball (0 : ℂ) ε) :=
    (conjUnitsCLM P).differentiable.comp_differentiableOn hΦ_hol
  have hΨ0 : Ψ 0 = groupedJordanMatrix Λ blk hsum := by
    change (P : Matrix (Fin n) (Fin n) ℂ) * Φ 0 * (P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) = _
    rw [hΦ0, hP]
  have hsym : ∀ ζ : ℂ, symmetrizationMap n (Φ ζ) = symmetrizationMap n (Ψ ζ) :=
    fun ζ ↦ (symmetrizationMap_units_conj P (Φ ζ)).symm
  simp_rw [hsym]
  exact thomasTrao_estimate_of_holomorphic hsum hs hpos hmono hε hΨ_hol hΨ0 p hk

end ThomasTraoEstimate

/-! ### 2. Homogeneous nullspace equations and the upper bound `rank(π'(B)) ≤ m` -/

section RankUpperBound

private lemma deriv_eq_zero_of_isBigO_pow {f : ℂ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' 0)
    {d : ℕ} (hd : 2 ≤ d) (hO : f =O[𝓝 0] (fun ζ : ℂ ↦ ζ ^ d)) : f' = 0 := by
  have hf0 : f 0 = 0 := by
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
    have h0 := hC.self_of_nhds
    rw [zero_pow (by omega), norm_zero, mul_zero] at h0
    exact norm_le_zero_iff.mp h0
  have hslope : Filter.Tendsto (fun ζ : ℂ ↦ ζ⁻¹ • (f ζ - f 0)) (𝓝[≠] (0 : ℂ)) (𝓝 f') := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hf
    have hfun : slope f 0 = fun ζ : ℂ ↦ ζ⁻¹ • (f ζ - f 0) := by
      ext ζ
      simp [slope_def_module]
    rwa [hfun] at hs
  have hO_slope :
      (fun ζ : ℂ ↦ ζ⁻¹ • (f ζ - f 0)) =O[𝓝[≠] (0 : ℂ)] (fun ζ : ℂ ↦ ζ ^ (d - 1)) := by
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
    refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with ζ hζ hζ0
    have hζ_ne : ζ ≠ 0 := hζ0
    rw [hf0, sub_zero, smul_eq_mul, norm_mul, norm_inv]
    have hpow : ζ ^ d = ζ * ζ ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ']
    rw [hpow, norm_mul] at hζ
    calc
      ‖ζ‖⁻¹ * ‖f ζ‖ ≤ ‖ζ‖⁻¹ * (C * (‖ζ‖ * ‖ζ ^ (d - 1)‖)) := by gcongr
      _ = C * ‖ζ ^ (d - 1)‖ := by
        have hnz : ‖ζ‖ ≠ 0 := norm_ne_zero_iff.mpr hζ_ne
        field_simp [hnz]
  have htend0 : Filter.Tendsto (fun ζ : ℂ ↦ ζ⁻¹ • (f ζ - f 0)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have hpow_tend : Filter.Tendsto (fun ζ : ℂ ↦ ζ ^ (d - 1)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      simpa [zero_pow (by omega : d - 1 ≠ 0)] using
        ((continuous_pow (d - 1)).tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    exact hO_slope.trans_tendsto hpow_tend
  exact tendsto_nhds_unique hslope htend0

/-- Homogeneous nullspace equation at `J = groupedJordanMatrix Λ blk hsum`: every vector
`w = π'(J) M` in the image of `π'(J)` satisfies `v^{(k)}(Λ p) ⬝ᵥ w = 0` for all
`0 ≤ k < m_{Λ p} - s_{Λ p}`. -/
theorem dotProduct_iteratedDeriv_derivVec_fderiv_eq_zero {q n : ℕ} {Λ : Fin q → ℂ}
    {s : Fin q → ℕ} {blk : ∀ p : Fin q, Fin (s p) → ℕ}
    (hsum : ∑ p : Fin q, ∑ i : Fin (s p), blk p i = n) (hs : ∀ p, 0 < s p)
    (hpos : ∀ p i, 0 < blk p i) (hmono : ∀ p, Monotone (blk p))
    (M : Matrix (Fin n) (Fin n) ℂ) (p : Fin q)
    {k : ℕ} (hk : k < (∑ i : Fin (s p), blk p i) -
      blk p ⟨s p - 1, Nat.sub_lt (hs p) zero_lt_one⟩) :
    iteratedDeriv k (derivVec n) (Λ p) ⬝ᵥ
        fderiv ℂ (symmetrizationMap n) (groupedJordanMatrix Λ blk hsum) M = 0 := by
  let J := groupedJordanMatrix Λ blk hsum
  let Φ : ℂ → Matrix (Fin n) (Fin n) ℂ := fun ζ ↦ J + ζ • M
  have hΦ_line : HasDerivAt Φ M 0 := by
    have hsmul : HasDerivAt (fun ζ : ℂ ↦ ζ • M) ((1 : ℂ) • M) 0 :=
      (hasDerivAt_id (0 : ℂ)).smul_const M
    have hadd := (hasDerivAt_const (0 : ℂ) J).add hsmul
    rwa [zero_add, one_smul] at hadd
  have hΦ0 : Φ 0 = J := by simp [Φ]
  have hφ_deriv :
      HasDerivAt (fun ζ ↦ symmetrizationMap n (Φ ζ))
        (fderiv ℂ (symmetrizationMap n) J M) 0 := by
    have hπ : HasFDerivAt (symmetrizationMap n) (fderiv ℂ (symmetrizationMap n) J) (Φ 0) := by
      rw [hΦ0]
      exact (differentiable_symmetrizationMap n J).hasFDerivAt
    exact hπ.comp_hasDerivAt 0 hΦ_line
  have hcomp_deriv :
      HasDerivAt
        (fun ζ ↦ iteratedDeriv k
          (fun t : ℂ ↦ (polyOfVector (symmetrizationMap n (Φ ζ))).eval t) (Λ p))
        (iteratedDeriv k (derivVec n) (Λ p) ⬝ᵥ fderiv ℂ (symmetrizationMap n) J M) 0 := by
    have heq :
        (fun ζ ↦ iteratedDeriv k
            (fun t : ℂ ↦ (polyOfVector (symmetrizationMap n (Φ ζ))).eval t) (Λ p)) =
          fun ζ ↦ iteratedDeriv k (fun s : ℂ ↦ s ^ n) (Λ p) +
            iteratedDeriv k (derivVec n) (Λ p) ⬝ᵥ symmetrizationMap n (Φ ζ) := by
      ext ζ
      exact iteratedDeriv_eval_polyOfVector _ k (Λ p)
    rw [heq]
    let fdot : (Fin n → ℂ) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ iteratedDeriv k (derivVec n) (Λ p) ⬝ᵥ w
          map_add' := fun w₁ w₂ ↦ dotProduct_add _ w₁ w₂
          map_smul' := fun c w ↦ dotProduct_smul c _ w }
    have hdot :
        HasDerivAt (fun ζ ↦ iteratedDeriv k (derivVec n) (Λ p) ⬝ᵥ symmetrizationMap n (Φ ζ))
          (iteratedDeriv k (derivVec n) (Λ p) ⬝ᵥ fderiv ℂ (symmetrizationMap n) J M) 0 :=
      fdot.hasFDerivAt.comp_hasDerivAt 0 hφ_deriv
    have hadd := (hasDerivAt_const (0 : ℂ) (iteratedDeriv k (fun s : ℂ ↦ s ^ n) (Λ p))).add hdot
    rwa [zero_add] at hadd
  have hk_lt : k < ∑ i : Fin (s p), blk p i := lt_of_lt_of_le hk (Nat.sub_le _ _)
  have hO := isBigO_iteratedDeriv_polyOfVector_comp hsum hs hpos hmono hΦ0
    hΦ_line.differentiableAt p hk_lt
  have hd2 : 2 ≤ dLambda (∑ i, blk p i) (F0Lambda (blk p)) ((∑ i, blk p i) - k) :=
    (dLambda_ge_two_iff (hs p) (hpos p) hk_lt).mpr hk
  exact deriv_eq_zero_of_isBigO_pow hcomp_deriv hd2 hO

/-- Similarity-invariant homogeneous nullspace equation: for any `B : Matrix (Fin n) (Fin n) ℂ`
similar to `groupedJordanMatrix Λ blk hsum`, every vector `w = π'(B) M` in the image of `π'(B)`
satisfies `v^{(k)}(Λ p) ⬝ᵥ w = 0` for all `0 ≤ k < m_{Λ p} - s_{Λ p}`. -/
theorem dotProduct_iteratedDeriv_derivVec_fderiv_eq_zero_of_isSimilar {q n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℂ} {Λ : Fin q → ℂ}
    {s : Fin q → ℕ} {blk : ∀ p : Fin q, Fin (s p) → ℕ}
    (hsum : ∑ p : Fin q, ∑ i : Fin (s p), blk p i = n) (hs : ∀ p, 0 < s p)
    (hpos : ∀ p i, 0 < blk p i) (hmono : ∀ p, Monotone (blk p))
    (hsim : B.IsSimilar (groupedJordanMatrix Λ blk hsum))
    (M : Matrix (Fin n) (Fin n) ℂ) (p : Fin q)
    {k : ℕ} (hk : k < (∑ i : Fin (s p), blk p i) -
      blk p ⟨s p - 1, Nat.sub_lt (hs p) zero_lt_one⟩) :
    iteratedDeriv k (derivVec n) (Λ p) ⬝ᵥ fderiv ℂ (symmetrizationMap n) B M = 0 := by
  obtain ⟨P, hP⟩ := Matrix.isSimilar_iff.mp hsim
  change (P : Matrix (Fin n) (Fin n) ℂ) * B * (P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) =
      groupedJordanMatrix Λ blk hsum at hP
  have hmem :
      fderiv ℂ (symmetrizationMap n) B M ∈
        LinearMap.range
          (fderiv ℂ (symmetrizationMap n) (groupedJordanMatrix Λ blk hsum)).toLinearMap := by
    rw [← hP, range_fderiv_symmetrizationMap_units_conj]
    exact ⟨M, rfl⟩
  rcases hmem with ⟨M', hM'⟩
  have hM'_eq :
      fderiv ℂ (symmetrizationMap n) (groupedJordanMatrix Λ blk hsum) M' =
        fderiv ℂ (symmetrizationMap n) B M := hM'
  rw [← hM'_eq]
  exact dotProduct_iteratedDeriv_derivVec_fderiv_eq_zero hsum hs hpos hmono M' p hk

/-- Upper bound `rank(π'(B)) ≤ deg(minpoly ℂ B)` for every `B : Matrix (Fin n) (Fin n) ℂ`. -/
theorem finrank_range_fderiv_symmetrizationMap_le {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    Module.finrank ℂ (LinearMap.range (fderiv ℂ (symmetrizationMap n) B).toLinearMap) ≤
      (minpoly ℂ B).natDegree := by
  obtain ⟨q, Λ, s, blk, hsum, hΛ_inj, hs_pos, hblk_pos, hblk_mono, hsim⟩ :=
    exists_sorted_jordan_form B
  let J := groupedJordanMatrix Λ blk hsum
  rw [finrank_range_fderiv_symmetrizationMap_isSimilar hsim,
    natDegree_minpoly_eq_sum_maxBlock hΛ_inj hsum hs_pos hblk_mono hsim]
  let c : Fin q → ℕ := fun p ↦
    (∑ i : Fin (s p), blk p i) - blk p ⟨s p - 1, Nat.sub_lt (hs_pos p) zero_lt_one⟩
  have hc_sum : ∑ p : Fin q, c p ≤ n := by
    rw [← hsum]
    exact Finset.sum_le_sum fun p _ ↦ Nat.sub_le _ _
  have hsum_add : ∑ p : Fin q, c p +
      ∑ p : Fin q, blk p ⟨s p - 1, Nat.sub_lt (hs_pos p) zero_lt_one⟩ = n := by
    rw [← Finset.sum_add_distrib, ← hsum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hle : blk p ⟨s p - 1, Nat.sub_lt (hs_pos p) zero_lt_one⟩ ≤ ∑ i : Fin (s p), blk p i :=
      Finset.single_le_sum (f := blk p) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    dsimp only [c]
    omega
  let Idx := Σ p : Fin q, Fin (c p)
  let Lmat : Matrix Idx (Fin n) ℂ := Matrix.of fun x j ↦
    iteratedDeriv x.2.1 (derivVec n) (Λ x.1) j
  have hrows_li : LinearIndependent ℂ Lmat.row := by
    have hrow : Lmat.row = fun (x : Σ p : Fin q, Fin (c p)) (j : Fin n) ↦
        iteratedDeriv x.2.1 (derivVec n) (Λ x.1) j := rfl
    dsimp only [Idx]
    rw [hrow]
    exact linearIndependent_iteratedDeriv_derivVec hΛ_inj c hc_sum
  have hrange_sub :
      LinearMap.range (fderiv ℂ (symmetrizationMap n) J).toLinearMap ≤
        LinearMap.ker Lmat.mulVecLin := by
    rintro w ⟨M, rfl⟩
    rw [LinearMap.mem_ker]
    ext ⟨p, k⟩
    change (Lmat *ᵥ fderiv ℂ (symmetrizationMap n) J M) ⟨p, k⟩ = 0
    rw [Matrix.mulVec, dotProduct]
    exact dotProduct_iteratedDeriv_derivVec_fderiv_eq_zero
      hsum hs_pos hblk_pos hblk_mono M p k.isLt
  have hfin_range_L :
      Module.finrank ℂ (LinearMap.range Lmat.mulVecLin) = Fintype.card Idx :=
    (Matrix.rank_eq_finrank_span_row Lmat).trans (finrank_span_eq_card hrows_li)
  have hfin_ker_L :
      Module.finrank ℂ (LinearMap.ker Lmat.mulVecLin) =
        ∑ p : Fin q, blk p ⟨s p - 1, Nat.sub_lt (hs_pos p) zero_lt_one⟩ := by
    have hrk := LinearMap.finrank_range_add_finrank_ker Lmat.mulVecLin
    rw [hfin_range_L, Module.finrank_fin_fun, Fintype.card_sigma] at hrk
    simp only [Fintype.card_fin] at hrk
    omega
  exact (Submodule.finrank_mono hrange_sub).trans_eq hfin_ker_L

end RankUpperBound

end Papers.arxiv_2406_18302
