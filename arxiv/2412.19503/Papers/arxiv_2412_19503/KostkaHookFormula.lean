module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taichiro Takagi, "A polynomial bosonic form
   of statistical configuration sums and the odd/even minimal excludant in integer partitions",
   arXiv:2412.19503 (v2), https://arxiv.org/abs/2412.19503, DOI:
   https://doi.org/10.1007/s00026-025-00792-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Localization.FractionRing
public import PaperLib.Combinatorics.SymmetricFunction.DualCauchy
public import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.CoinversionFormula
public import PaperLib.Combinatorics.SymmetricFunction.HookContent
public import PaperLib.Combinatorics.Young.DominanceKostka
public import Papers.arxiv_2412_19503.ModularMex

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Sort
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis

/-!
# Macdonald's Hook-Length Formula for $K_{\lambda, (1^L)}(q)$ and Two-Column Specialization

Formalization of Appendix A Part 1 (`\label{secA}`, lines 1646–1680) and Section 4.2 Remark
(lines 1143–1148) of Taichiro Takagi, *A polynomial bosonic form of statistical configuration sums
and the odd/even minimal excludant in integer partitions* (`arXiv:2412.19503v2`,
`takagi2024_2_revised_eps.tex`): hook-length polynomial $H_\lambda(q)$, Macdonald's formula
$K_{\lambda, (1^L)}(q) = q^{n(\lambda')} (q; q)_L H_\lambda(q)^{-1}$, and Warnaar's two-column
specialization $K_{(2^s 1^{L - 2s}), (1^L)}(q) = \binom{L}{s}_q - \binom{L}{s - 1}_q$.

## Main declarations

- `Papers.arxiv_2412_19503.rowWeight_transpose_eq_sum_choose_rowLen`,
  `Papers.arxiv_2412_19503.hookPoly`, `Papers.arxiv_2412_19503.kostkaFoulkes_ones_mul_hookPoly`,
  `Papers.arxiv_2412_19503.eval₂_kostkaFoulkes_ones_eq_mul_inv`,
  `Papers.arxiv_2412_19503.algebraMap_kostkaFoulkes_ones_eq_mul_inv`: $n(\lambda')$, $H_\lambda$,
  and Macdonald's hook-length formula for $K_{\lambda, (1^L)}(q)$.
- `Papers.arxiv_2412_19503.twoColPartition`, `Papers.arxiv_2412_19503.parts_twoColPartition`,
  `Papers.arxiv_2412_19503.hookPoly_ofPartition_twoColPartition`,
  `Papers.arxiv_2412_19503.hookPoly_ofPartition_twoColPartition_mul`,
  `Papers.arxiv_2412_19503.kostkaFoulkes_twoColPartition_ones`,
  `Papers.arxiv_2412_19503.eval₂_kostkaFoulkes_twoColPartition_ones_eq_bosonicZ`: two-column
  partition $\lambda = 2^s 1^{L - 2s}$, its hook polynomial, and Warnaar's specialization.

## Source correspondence

- `takagi2024_2_revised_eps.tex` (`arXiv:2412.19503v2`), Appendix A
  (`\label{secA}`, `\eqref{eq:2025jun16_3}`, lines 1646–1680) and Section 4.2 Remark (lines
  1143–1148).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_19503

open Finset MvPolynomial QAnalogue YoungDiagram
open scoped Polynomial

/-! ### 1. Conjugate Row-Weight Characterization and Hook-Length Polynomial $H_\lambda(q)$ -/

/-- Row-binomial formula $n(\mu') = \sum_{i = 0}^{\mu'_0 - 1} \binom{\mu_i}{2}$ (line 1662). -/
theorem rowWeight_transpose_eq_sum_choose_rowLen (μ : YoungDiagram) :
    μ.transpose.rowWeight = ∑ i ∈ range (μ.colLen 0), (μ.rowLen i).choose 2 := by
  rw [μ.transpose.rowWeight_eq_sum_range_rowLen_zero, μ.rowLen_transpose]
  exact sum_congr rfl fun i _ ↦ by rw [μ.colLen_transpose]

/-- Partition form of $n(\lambda') = \sum_{i = 0}^{L - 1} \binom{\lambda_i}{2}$ for `lam` of `L`. -/
theorem rowWeight_transpose_ofPartition_eq_sum_choose {L : ℕ} (lam : L.Partition) :
    (ofPartition lam).transpose.rowWeight =
      ∑ i ∈ range L, ((ofPartition lam).rowLen i).choose 2 := by
  rw [rowWeight_transpose_eq_sum_choose_rowLen]
  refine sum_subset (range_mono ((colLen_zero_ofPartition lam).trans_le lam.card_parts_le))
    fun i _ hi ↦ ?_
  rw [rowLen_eq_zero_of_colLen_le (not_lt.mp (mt mem_range.mpr hi))]; rfl

/-- The **hook-length polynomial** $H_\mu(q) = \prod_{c \in \mu} (1 - q^{h_\mu(c)}) \in
\mathbb{Z}[X]$ associated with a Young diagram `μ` (Appendix A, lines 1666–1670). -/
noncomputable def hookPoly (μ : YoungDiagram) : ℤ[X] :=
  ∏ c ∈ μ.cells, (1 - Polynomial.X ^ μ.hookLength c)
theorem hookPoly_def (μ : YoungDiagram) :
    hookPoly μ = ∏ c ∈ μ.cells, (1 - Polynomial.X ^ μ.hookLength c) := by rfl
@[simp, grind =] theorem hookPoly_bot : hookPoly ⊥ = 1 := by simp [hookPoly_def]

/-- Evaluating `hookPoly μ` at `q : R` yields $\prod_{c \in \mu} (1 - q^{h_\mu(c)})$. -/
theorem eval₂_hookPoly {R : Type*} [CommRing R] (μ : YoungDiagram) (q : R) :
    Polynomial.eval₂ (Int.castRingHom R) q (hookPoly μ) =
      ∏ c ∈ μ.cells, (1 - q ^ μ.hookLength c) := by
  change (Polynomial.eval₂RingHom (Int.castRingHom R) q) (hookPoly μ) = _
  rw [hookPoly_def, map_prod]; exact prod_congr rfl fun _ _ ↦ by simp
@[simp] theorem eval_hookPoly (μ : YoungDiagram) (q : ℤ) :
    (hookPoly μ).eval q = ∏ c ∈ μ.cells, (1 - q ^ μ.hookLength c) := by
  simpa only [Polynomial.eval, show RingHom.id ℤ = Int.castRingHom ℤ from Subsingleton.elim _ _]
    using eval₂_hookPoly μ q
@[simp] theorem aeval_hookPoly {R : Type*} [CommRing R] (μ : YoungDiagram) (q : R) :
    Polynomial.aeval q (hookPoly μ) = ∏ c ∈ μ.cells, (1 - q ^ μ.hookLength c) := by
  simpa only [Polynomial.aeval_def,
    show algebraMap ℤ R = Int.castRingHom R from Subsingleton.elim _ _] using eval₂_hookPoly μ q

/-- Transposing a Young diagram preserves its hook-length polynomial: $H_{\mu'}(q) = H_\mu(q)$. -/
@[simp, grind =] theorem hookPoly_transpose (μ : YoungDiagram) :
    hookPoly μ.transpose = hookPoly μ := by
  rw [hookPoly_def, hookPoly_def]; exact Finset.prod_equiv (Equiv.prodComm ℕ ℕ) (by simp)
    fun c _ ↦ by rw [μ.hookLength_transpose]; rfl

/-- Every hook-length polynomial $H_\mu(q)$ is nonzero in $\mathbb{Z}[X]$ ($H_\mu(0) = 1$). -/
theorem hookPoly_ne_zero (μ : YoungDiagram) : hookPoly μ ≠ 0 := fun h0 ↦ by
  have hev := congrArg (Polynomial.eval 0) h0
  rw [eval_hookPoly, Polynomial.eval_zero, prod_eq_one fun c _ ↦ by
    rw [zero_pow (μ.hookLength_pos c).ne', sub_zero]] at hev; exact one_ne_zero hev

/-- `hookPoly μ` is a regular element (non-zerodivisor) in $\mathbb{Z}[X]$. -/
theorem isRegular_hookPoly (μ : YoungDiagram) : IsRegular (hookPoly μ) :=
  ⟨fun _ _ h ↦ mul_left_cancel₀ (hookPoly_ne_zero μ) h,
    fun _ _ h ↦ mul_right_cancel₀ (hookPoly_ne_zero μ) h⟩

/-! ### 2. Word Coinversions and Single-Column Transformed Hall–Littlewood Polynomials -/

private def wordCoinv {d m : ℕ} (w : Fin d → Fin m) : ℕ :=
  ((univ : Finset (Fin d × Fin d)).filter fun p ↦ p.1 < p.2 ∧ w p.1 ≤ w p.2).card
private def wordFiber {d m : ℕ} (α : Fin m → ℕ) : Finset (Fin d → Fin m) :=
  (univ : Finset (Fin d → Fin m)).filter fun w ↦ ∀ i, (univ.filter (w · = i)).card = α i

private lemma card_lt_in_finset {d : ℕ} (S : Finset (Fin d)) :
    ((univ : Finset (Fin d × Fin d)).filter fun p ↦ p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S).card =
      S.card.choose 2 := by
  let e := S.orderIsoOfFin rfl
  have hfin : ((univ : Finset (Fin S.card × Fin S.card)).filter fun q ↦ q.1 < q.2).card =
      S.card.choose 2 := by
    rw [card_filter, Fintype.sum_prod_type, sum_comm]
    calc ∑ j : Fin S.card, ∑ i : Fin S.card, (if i < j then 1 else 0)
        = ∑ j : Fin S.card, (j : ℕ) := sum_congr rfl fun j _ ↦ by
            rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
            simpa [TauCeti.intSet_def] using TauCeti.card_intSet (Nat.zero_le j.1) j.2.le
      _ = ∑ j ∈ range S.card, j := Fin.sum_univ_eq_sum_range id S.card
      _ = S.card.choose 2 := by rw [sum_range_id, Nat.choose_two_right]
  rw [← hfin]; refine (card_bij (fun q _ ↦ ((e q.1 : Fin d), (e q.2 : Fin d)))
    (fun q hq ↦ mem_filter.mpr ⟨mem_univ _, e.strictMono (mem_filter.mp hq).2,
      (e q.1).2, (e q.2).2⟩)
    (fun _ _ _ _ h ↦ Prod.ext (e.injective (Subtype.ext (congrArg Prod.fst h)))
      (e.injective (Subtype.ext (congrArg Prod.snd h)))) fun p hp ↦ ?_).symm
  obtain ⟨hlt, hp1, hp2⟩ := (mem_filter.mp hp).2
  exact ⟨(e.symm ⟨p.1, hp1⟩, e.symm ⟨p.2, hp2⟩),
    mem_filter.mpr ⟨mem_univ _, e.symm.strictMono hlt⟩, by simp⟩

private theorem sum_pow_wordCoinv_mul_prod_qFactorial {A : Type*} [CommRing A] (q : A) :
    ∀ (m d : ℕ) (α : Fin m → ℕ), ∑ i, α i = d →
      (∑ w ∈ wordFiber (d := d) α, q ^ wordCoinv w) * ∏ i : Fin m, qFactorial q (α i) =
        qFactorial q d * ∏ i : Fin m, q ^ (α i).choose 2
  | 0, d, α, hα => by
    rw [Fin.sum_univ_zero] at hα; subst hα
    have huniq : wordFiber (d := 0) α = {Fin.elim0} := by
      ext w; simp only [wordFiber, mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun _ ↦ funext fun j ↦ j.elim0, fun _ i ↦ i.elim0⟩
    rw [huniq, sum_singleton, show wordCoinv (Fin.elim0 : Fin 0 → Fin 0) = 0 by simp [wordCoinv],
      pow_zero, Fin.prod_univ_zero, Fin.prod_univ_zero, qFactorial_zero]
  | m + 1, d, α, hα => by
    rw [Fin.sum_univ_castSucc] at hα
    set a := α (Fin.last m); set α' : Fin m → ℕ := fun i ↦ α i.castSucc
    change (∑ i : Fin m, α' i) + a = d at hα
    have had : a ≤ d := by omega
    have hα' : ∑ i : Fin m, α' i = d - a := by omega
    let lastSet (w : Fin d → Fin (m + 1)) : Finset (Fin d) := univ.filter (w · = Fin.last m)
    have hmaps : ∀ w ∈ wordFiber (d := d) α, lastSet w ∈ (univ : Finset (Fin d)).powersetCard a :=
      fun w hw ↦ mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hw).2 (Fin.last m)⟩
    have hfib (S : Finset (Fin d)) (hSm : S ∈ (univ : Finset (Fin d)).powersetCard a) :
        ∑ w ∈ (wordFiber (d := d) α).filter (fun w ↦ lastSet w = S), q ^ wordCoinv w =
          q ^ a.choose 2 * q ^ TauCeti.subsetInv S *
            ∑ w' ∈ wordFiber (d := d - a) α', q ^ wordCoinv w' := by
      have hS : S.card = a := (mem_powersetCard.mp hSm).2
      let e := Sᶜ.orderIsoOfFin (by rw [card_compl, Fintype.card_fin, hS] : Sᶜ.card = d - a)
      let mkW (w' : Fin (d - a) → Fin m) : Fin d → Fin (m + 1) := fun j ↦
        if hj : j ∈ S then Fin.last m else (w' (e.symm ⟨j, mem_compl.mpr hj⟩)).castSucc
      have hmk_last (w' : Fin (d - a) → Fin m) (j : Fin d) : mkW w' j = Fin.last m ↔ j ∈ S := by
        by_cases hj : j ∈ S <;> simp [mkW, hj, Fin.castSucc_ne_last]
      have hmk_e (w' : Fin (d - a) → Fin m) (k : Fin (d - a)) :
          mkW w' (e k).1 = (w' k).castSucc := by
        dsimp only [mkW]; rw [dite_eq_right (mem_compl.mp (e k).2)]; congr 2
        exact e.symm_apply_apply k
      have hmk_card (w' : Fin (d - a) → Fin m) (i : Fin m) :
          (univ.filter (mkW w' · = i.castSucc)).card = (univ.filter (w' · = i)).card := by
        refine (card_bij (fun k _ ↦ (e k).1)
          (fun k hk ↦ mem_filter.mpr ⟨mem_univ _, by rw [hmk_e, (mem_filter.mp hk).2]⟩)
          (fun _ _ _ _ h ↦ e.injective (Subtype.ext h)) fun j hj ↦ ?_).symm
        have heq := (mem_filter.mp hj).2
        have hjS : j ∉ S := fun h ↦ Fin.castSucc_ne_last i (heq.symm.trans ((hmk_last w' j).mpr h))
        let k := e.symm ⟨j, mem_compl.mpr hjS⟩
        have hek : (e k).1 = j := congrArg Subtype.val (e.apply_symm_apply _)
        exact ⟨k, mem_filter.mpr ⟨mem_univ _, Fin.castSucc_inj.mp (by rw [← hmk_e, hek, heq])⟩, hek⟩
      have hmk_coinv (w' : Fin (d - a) → Fin m) :
          wordCoinv (mkW w') = a.choose 2 + TauCeti.subsetInv S + wordCoinv w' := by
        let U := (univ : Finset (Fin d × Fin d)).filter fun p ↦ p.1 < p.2 ∧ mkW w' p.1 ≤ mkW w' p.2
        let U1 := (univ : Finset (Fin d × Fin d)).filter fun p ↦ p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S
        let U2 := (univ : Finset (Fin d × Fin d)).filter fun p ↦ p.1 < p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S
        let U3 := (univ : Finset (Fin d × Fin d)).filter fun p ↦
          p.1 < p.2 ∧ p.1 ∉ S ∧ p.2 ∉ S ∧ mkW w' p.1 ≤ mkW w' p.2
        have hpart : U = (U1 ∪ U2) ∪ U3 := by
          ext p; simp only [U, U1, U2, U3, mem_filter, mem_union, mem_univ, true_and]
          by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S
          · rw [(hmk_last w' p.1).mpr h1, (hmk_last w' p.2).mpr h2]; simp [h1, h2]
          · have hw1 := (hmk_last w' p.1).mpr h1
            have hw2 := Fin.lt_last_iff_ne_last.mpr ((hmk_last w' p.2).not.mpr h2)
            simp only [h1, h2, and_false, or_false, false_or, not_true_eq_false]
            exact ⟨fun ⟨_, hle⟩ ↦ absurd (hle.trans_lt (hw2.trans_eq hw1.symm)) (lt_irrefl _),
              fun h ↦ False.elim h.2.1⟩
          · rw [(hmk_last w' p.2).mpr h2]; simp [h1, h2, Fin.le_last]
          · simp [h1, h2]
        have hd12 : Disjoint U1 U2 := disjoint_left.mpr fun _ hp1 hp2 ↦
          (mem_filter.mp hp2).2.2.1 (mem_filter.mp hp1).2.2.1
        have hd123 : Disjoint (U1 ∪ U2) U3 := disjoint_left.mpr fun _ hp12 hp3 ↦
          (mem_union.mp hp12).elim (fun hp1 ↦ (mem_filter.mp hp3).2.2.1 (mem_filter.mp hp1).2.2.1)
            (fun hp2 ↦ (mem_filter.mp hp3).2.2.2.1 (mem_filter.mp hp2).2.2.2)
        have hc3 : U3.card = wordCoinv w' := by
          refine (card_bij (fun p _ ↦ ((e p.1).1, (e p.2).1))
            (fun p hp ↦ mem_filter.mpr ⟨mem_univ _, e.strictMono (mem_filter.mp hp).2.1,
              mem_compl.mp (e p.1).2, mem_compl.mp (e p.2).2, by
                rw [hmk_e, hmk_e, Fin.castSucc_le_castSucc_iff]; exact (mem_filter.mp hp).2.2⟩)
            (fun _ _ _ _ h ↦ Prod.ext (e.injective (Subtype.ext (congrArg Prod.fst h)))
              (e.injective (Subtype.ext (congrArg Prod.snd h)))) fun p hp ↦ ?_).symm
          obtain ⟨hlt, hp1, hp2, hwle⟩ := (mem_filter.mp hp).2
          have h1 := hmk_e w' (e.symm ⟨p.1, mem_compl.mpr hp1⟩)
          have h2 := hmk_e w' (e.symm ⟨p.2, mem_compl.mpr hp2⟩)
          rw [congrArg Subtype.val (e.apply_symm_apply _)] at h1
          rw [congrArg Subtype.val (e.apply_symm_apply _)] at h2
          exact ⟨(e.symm ⟨p.1, mem_compl.mpr hp1⟩, e.symm ⟨p.2, mem_compl.mpr hp2⟩),
            mem_filter.mpr ⟨mem_univ _, e.symm.strictMono hlt,
              Fin.castSucc_le_castSucc_iff.mp (h1.symm.trans_le (hwle.trans_eq h2))⟩,
            Prod.ext (congrArg Subtype.val (e.apply_symm_apply _))
              (congrArg Subtype.val (e.apply_symm_apply _))⟩
        change U.card = _; rw [hpart, card_union_of_disjoint hd123, card_union_of_disjoint hd12,
          card_lt_in_finset S, hS, hc3]; rfl
      rw [mul_sum]; symm
      refine sum_bij (fun w' _ ↦ mkW w')
        (fun w' hw' ↦ mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun i ↦ Fin.lastCases
          (by rw [show univ.filter (mkW w' · = Fin.last m) = S by ext j; simp [hmk_last], hS])
          (fun j ↦ (hmk_card w' j).trans ((mem_filter.mp hw').2 j)) i⟩,
          by ext j; simp [lastSet, hmk_last]⟩)
        (fun w₁ _ w₂ _ h ↦ funext fun k ↦ Fin.castSucc_inj.mp (by rw [← hmk_e, ← hmk_e, h]))
        (fun w hw ↦ ?_) (fun _ _ ↦ by rw [hmk_coinv, pow_add, pow_add])
      obtain ⟨hwf, hlast⟩ := mem_filter.mp hw
      have hlast_mem (j : Fin d) : w j = Fin.last m ↔ j ∈ S := by rw [← hlast]; simp [lastSet]
      have hne (k : Fin (d - a)) : w (e k).1 ≠ Fin.last m := fun heq ↦
        mem_compl.mp (e k).2 ((hlast_mem (e k).1).mp heq)
      let w' : Fin (d - a) → Fin m := fun k ↦ ⟨(w (e k).1 : ℕ),
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (w (e k).1).2) fun h ↦ hne k (Fin.ext h)⟩
      have hmk_eq : mkW w' = w := funext fun j ↦ by
        by_cases hj : j ∈ S
        · simp only [mkW, hj, ↓reduceDIte]; exact ((hlast_mem j).mpr hj).symm
        · simp only [mkW, hj, ↓reduceDIte]; apply Fin.ext; dsimp only [w', Fin.val_castSucc]
          exact congrArg (fun u : ↥(Sᶜ) ↦ (w u.1 : ℕ)) (e.apply_symm_apply ⟨j, mem_compl.mpr hj⟩)
      exact ⟨w', mem_filter.mpr ⟨mem_univ _, fun j ↦ by
        rw [← hmk_card w' j, hmk_eq]; exact (mem_filter.mp hwf).2 j.castSucc⟩, hmk_eq⟩
    rw [← sum_fiberwise_of_maps_to hmaps, sum_congr rfl hfib, ← sum_mul, ← mul_sum,
      TauCeti.sum_pow_subsetInv_eq_qBinom, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hih := sum_pow_wordCoinv_mul_prod_qFactorial q m (d - a) α' hα'
    linear_combination q ^ a.choose 2 * qBinom q d a * qFactorial q a * hih +
      (∏ i : Fin m, q ^ (α' i).choose 2) * q ^ a.choose 2 * qBinom_mul_qFactorial q had

private theorem sum_pow_wordCoinv_mul_prod_qPochhammer {A : Type*} [CommRing A] (q : A)
    {m d : ℕ} (α : Fin m → ℕ) (hα : ∑ i, α i = d) :
    (∑ w ∈ wordFiber (d := d) α, q ^ wordCoinv w) * ∏ i : Fin m, qPochhammer q q (α i) =
      qPochhammer q q d * ∏ i : Fin m, q ^ (α i).choose 2 := by
  simp_rw [qPochhammer_self_eq_one_sub_pow_mul_qFactorial]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, hα]
  linear_combination (1 - q) ^ d * sum_pow_wordCoinv_mul_prod_qFactorial q m d α hα

/-- The Young diagram of the single-column partition $(1^L)$ equals `TauCeti.singleCol L`. -/
theorem ofPartition_ones_eq_singleCol (L : ℕ) :
    ofPartition (TauCeti.Nat.Partition.ones L) = TauCeti.singleCol L := by
  have hcol : (ofPartition (TauCeti.Nat.Partition.ones L)).colLen 0 = L := by
    rw [colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate]
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_); rw [TauCeti.rowLen_singleCol]
  by_cases hi : i < L
  · have hpos := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (hcol.symm ▸ hi))
    have hle := rowLen_ofPartition_ones_le_one L i; rw [ite_eq_left hi]; omega
  · rw [ite_eq_right hi]; exact rowLen_eq_zero_of_colLen_le (hcol.trans_le (not_lt.mp hi))

private theorem transformedHL_ones_eq_sum_words (R : Type*) [CommRing R] (L m : ℕ) (q : R) :
    TauCeti.transformedHL R m (ofPartition (TauCeti.Nat.Partition.ones L)) q =
      ∑ w : Fin L → Fin m, C (q ^ wordCoinv w) * ∏ j : Fin L, X (w j) := by
  classical
  rw [ofPartition_ones_eq_singleCol, TauCeti.transformedHL_eq_sum_coinv]
  set μ := TauCeti.singleCol L
  have hcol : μ.colLen 0 = L := TauCeti.colLen_zero_singleCol L
  have hrow (j : Fin (μ.colLen 0)) : μ.rowLen j = 1 := by
    rw [TauCeti.rowLen_singleCol, ite_eq_left (j.2.trans_eq hcol)]
  let toF (w : Fin L → Fin m) : TauCeti.HLCoinvFilling m μ :=
    ⟨fun j _ ↦ w (j.cast hcol), fun _ ↦ antitone_const⟩
  refine (sum_bij (fun w _ ↦ toF w) (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ h ↦ funext fun k ↦ by
      simpa [toF] using congrFun (congrFun (congrArg Subtype.val h) (k.cast hcol.symm))
        ⟨0, by rw [hrow]; exact Nat.one_pos⟩)
    (fun σ _ ↦ ⟨fun k ↦ σ.1 (k.cast hcol.symm) ⟨0, by rw [hrow]; exact Nat.one_pos⟩, mem_univ _,
      Subtype.ext <| funext fun j ↦ funext fun r ↦ by
        obtain rfl : r = ⟨0, by rw [hrow]; exact Nat.one_pos⟩ :=
          Fin.ext (Nat.lt_one_iff.mp (r.2.trans_eq (hrow j)))
        dsimp only [toF]; congr 1⟩) fun w _ ↦ ?_).symm
  congr 1
  · congr 2; rw [TauCeti.hlCoinv_def, wordCoinv, card_filter, Fintype.sum_prod_type]
    refine (Equiv.sum_comp (finCongr hcol) _).symm.trans (sum_congr rfl fun j₁ _ ↦ ?_)
    refine (Equiv.sum_comp (finCongr hcol) _).symm.trans (sum_congr rfl fun j₂ _ ↦ ?_)
    by_cases h12 : j₁ < j₂
    · rw [dite_eq_left h12]
      have hset : ((range (μ.rowLen j₂)).filter fun r ↦ ∃ (hr2 : r < μ.rowLen j₂),
          (toF w).1 j₁ ⟨r, hr2.trans_le (μ.rowLen_anti _ _ h12.le)⟩ ≤ (toF w).1 j₂ ⟨r, hr2⟩ ∧
            ∀ hr : 0 < r, (toF w).1 j₂ ⟨r, hr2⟩ ≤ (toF w).1 j₁ ⟨r - 1,
              (Nat.sub_lt hr Nat.one_pos).trans (hr2.trans_le (μ.rowLen_anti _ _ h12.le))⟩) =
          if w (j₁.cast hcol) ≤ w (j₂.cast hcol) then {0} else ∅ := by
        ext r; simp only [mem_filter, mem_range, hrow j₂, toF]
        by_cases hw : w (j₁.cast hcol) ≤ w (j₂.cast hcol)
        · rw [ite_eq_left hw, mem_singleton]; exact ⟨fun h ↦ Nat.lt_one_iff.mp h.1, fun hr ↦ by
            subst hr; exact ⟨Nat.one_pos, Nat.one_pos, hw, fun hp ↦ absurd hp (lt_irrefl 0)⟩⟩
        · rw [ite_eq_right hw]; simp [hw]
      have hlt' : j₁.cast hcol < j₂.cast hcol := h12
      simp only [finCongr_apply, hset]
      by_cases hw : w (j₁.cast hcol) ≤ w (j₂.cast hcol) <;> simp [hlt', hw]
    · have hnot : ¬ (finCongr hcol j₁ < finCongr hcol j₂) := h12
      rw [dite_eq_right h12, ite_eq_right (fun h ↦ hnot h.1)]
  · refine (Equiv.prod_comp (finCongr hcol) _).symm.trans (prod_congr rfl fun j _ ↦ ?_)
    have hr0 : (univ : Finset (Fin (μ.rowLen j))) = {⟨0, by rw [hrow]; exact Nat.one_pos⟩} := by
      ext r; simp only [mem_univ, mem_singleton, true_iff]
      exact Fin.ext (Nat.lt_one_iff.mp (r.2.trans_eq (hrow j)))
    rw [hr0, prod_singleton]; rfl

private lemma prod_X_eq_monomial {R : Type*} [CommSemiring R] {L m : ℕ} (w : Fin L → Fin m) :
    (∏ j : Fin L, (X (w j) : MvPolynomial (Fin m) R)) =
      monomial (∑ j : Fin L, Finsupp.single (w j) 1) 1 := by
  induction L with
  | zero => simp
  | succ k ih => rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, ih (fun j ↦ w j.castSucc),
      X, MvPolynomial.monomial_mul_monomial, one_mul]
private lemma sum_single_apply_eq_card_filter {L m : ℕ} (w : Fin L → Fin m) (i : Fin m) :
    (∑ j : Fin L, Finsupp.single (w j) (1 : ℕ)) i = (univ.filter (w · = i)).card := by
  rw [← Finsupp.applyAddHom_apply i, map_sum, card_filter]
  exact sum_congr rfl fun _ _ ↦ by simp [Finsupp.single_apply, eq_comm]

private theorem coeff_transformedHL_ones (R : Type*) [CommRing R] (L : ℕ) (q : R)
    (d : Fin L →₀ ℕ) :
    (TauCeti.transformedHL R L (ofPartition (TauCeti.Nat.Partition.ones L)) q).coeff d =
      if d ∈ finsuppAntidiag (univ : Finset (Fin L)) L then
        ∑ w ∈ wordFiber (d := L) d, q ^ wordCoinv w else 0 := by
  classical
  rw [transformedHL_ones_eq_sum_words, coeff_sum]
  have hterm (w : Fin L → Fin L) :
      (C (q ^ wordCoinv w) * ∏ j : Fin L, (X (w j) : MvPolynomial (Fin L) R)).coeff d =
        if (∑ j : Fin L, Finsupp.single (w j) 1) = d then q ^ wordCoinv w else 0 := by
    rw [prod_X_eq_monomial, coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
  simp_rw [hterm]
  by_cases hd : d ∈ finsuppAntidiag (univ : Finset (Fin L)) L
  · rw [ite_eq_left hd, ← sum_filter]; refine sum_congr ?_ fun _ _ ↦ rfl
    ext w; simp [wordFiber, Finsupp.ext_iff, sum_single_apply_eq_card_filter]
  · rw [ite_eq_right hd]
    refine sum_eq_zero fun w _ ↦ ite_eq_right fun heq ↦ hd (mem_finsuppAntidiag.mpr ⟨?_,
      subset_univ _⟩)
    rw [← heq]; simp_rw [← Finsupp.applyAddHom_apply, map_sum]; rw [sum_comm]
    simp [Finsupp.single_apply]

/-! ### 3. Macdonald's Hook-Length Formula for $K_{\lambda, (1^L)}(q)$ -/

private theorem eval_pow_esymm_mul_qPochhammer {R : Type*} [CommRing R] {n k : ℕ} (hk : k ≤ n)
    (q : R) : MvPolynomial.eval (fun i : Fin n ↦ q ^ (i : ℕ)) (MvPolynomial.esymm (Fin n) R k) *
        qPochhammer q q k = q ^ k.choose 2 * ∏ m ∈ range k, (1 - q ^ (n - m)) := by
  rw [qPochhammer_self_eq_one_sub_pow_mul_qFactorial, qFactorial_def]
  have h1 : (1 - q) ^ k * ∏ m ∈ range k, qInt q (n - m) = ∏ m ∈ range k, (1 - q ^ (n - m)) := by
    rw [show (1 - q) ^ k = ∏ _ ∈ range k, (1 - q) by simp, ← prod_mul_distrib]
    exact prod_congr rfl fun m _ ↦ one_sub_mul_qInt q (n - m)
  linear_combination (1 - q) ^ k * TauCeti.eval_pow_esymm_mul_prod_qInt hk q + q ^ k.choose 2 * h1

private lemma aeval_C_pow_eq_C_eval_pow {K : Type*} [CommSemiring K] (N L : ℕ) (q : K)
    (p : MvPolynomial (Fin N) K) :
    aeval (fun k : Fin N ↦ (C (q ^ (k : ℕ)) : MvPolynomial (Fin L) K)) p =
      C (MvPolynomial.eval (fun k : Fin N ↦ q ^ (k : ℕ)) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f k hf => rw [map_mul, map_mul, map_mul, hf, aeval_X, eval_X]
private lemma poly_eval_sum {ι K : Type*} [CommSemiring K] (x : K) (s : Finset ι) (g : ι → K[X]) :
    (∑ i ∈ s, g i).eval x = ∑ i ∈ s, (g i).eval x := map_sum (Polynomial.evalRingHom x) g s

private abbrev FracZX := FractionRing ℤ[X]
private noncomputable def qFrac : FracZX := algebraMap ℤ[X] FracZX Polynomial.X
private lemma algebraMap_fracZX_eq_eval₂ (p : ℤ[X]) :
    Polynomial.eval₂ (Int.castRingHom FracZX) qFrac p = algebraMap ℤ[X] FracZX p := by
  have hcomp : (algebraMap ℤ[X] FracZX).comp Polynomial.C = Int.castRingHom FracZX :=
    Subsingleton.elim _ _
  rw [qFrac, ← hcomp, ← Polynomial.hom_eval₂, Polynomial.eval₂_C_X]
private lemma qPochhammer_qFrac_eq_algebraMap (k : ℕ) :
    qPochhammer qFrac qFrac k = algebraMap ℤ[X] FracZX (polyQPochhammer ℤ k) := by
  rw [polyQPochhammer_def, qFrac, map_qPochhammer]
private lemma qPochhammer_qFrac_ne_zero (k : ℕ) : qPochhammer qFrac qFrac k ≠ 0 := by
  rw [qPochhammer_qFrac_eq_algebraMap]; exact fun h0 ↦ (isRegular_polyQPochhammer ℤ k).ne_zero
    (IsFractionRing.injective ℤ[X] FracZX (h0.trans (map_zero _).symm))
private lemma hookPoly_fracZX_ne_zero (μ : YoungDiagram) :
    algebraMap ℤ[X] FracZX (hookPoly μ) ≠ 0 := fun h0 ↦
  hookPoly_ne_zero μ (IsFractionRing.injective ℤ[X] FracZX (h0.trans (map_zero _).symm))
private lemma injective_pow_qFrac : Function.Injective fun M : ℕ ↦ qFrac ^ M := by
  intro M₁ M₂ h; simp only [qFrac, ← map_pow] at h
  simpa [Polynomial.natDegree_X_pow] using
    congrArg Polynomial.natDegree (IsFractionRing.injective ℤ[X] FracZX h)

/-- **Macdonald's hook-length formula for $K_{\lambda, (1^L)}(q)$ (cancellation-free polynomial
form)** [Macdonald, Ch. III, §6, Ex. 2; Appendix A, lines 1660–1664]: for any $\lambda \vdash L$,
$K_{\lambda, (1^L)}(X) \cdot H_\lambda(X) = X^{n(\lambda')} (X; X)_L$ in $\mathbb{Z}[X]$. -/
theorem kostkaFoulkes_ones_mul_hookPoly {L : ℕ} (lam : L.Partition) :
    TauCeti.kostkaFoulkes lam (TauCeti.Nat.Partition.ones L) * hookPoly (ofPartition lam) =
      Polynomial.X ^ (ofPartition lam).transpose.rowWeight * polyQPochhammer ℤ L := by
  classical
  have hschur_ev (ν : L.Partition) (M : ℕ) :
      MvPolynomial.eval (fun k : Fin (L + M) ↦ qFrac ^ (k : ℕ))
          (TauCeti.schurPoly (Fin (L + M)) FracZX ν.conjugate) =
        (qFrac ^ (ofPartition ν.conjugate).rowWeight /
            algebraMap ℤ[X] FracZX (hookPoly (ofPartition ν.conjugate))) *
          ∏ c ∈ (ofPartition ν.conjugate).cells, (1 - qFrac ^ (L + c.2 - c.1) * qFrac ^ M) := by
    have hmul := TauCeti.eval_pow_schurPoly_mul_prod_one_sub_pow_hookLength ν.conjugate
      (ν.conjugate.card_parts_le.trans (Nat.le_add_right L M)) qFrac
    rw [← eval₂_hookPoly, algebraMap_fracZX_eq_eval₂] at hmul
    rw [div_mul_eq_mul_div, eq_div_iff (hookPoly_fracZX_ne_zero _), hmul]
    refine congrArg _ (prod_congr rfl fun c hc ↦ ?_)
    have hc1 : c.1 < L := (lt_colLen_zero_of_mem hc).trans_le
      ((colLen_zero_ofPartition ν.conjugate).trans_le ν.conjugate.card_parts_le)
    rw [← pow_add]; congr 2; omega
  have hesymm_ev {k : ℕ} (hk : k ≤ L) (M : ℕ) :
      MvPolynomial.eval (fun i : Fin (L + M) ↦ qFrac ^ (i : ℕ))
          (MvPolynomial.esymm (Fin (L + M)) FracZX k) =
        (qFrac ^ k.choose 2 / qPochhammer qFrac qFrac k) *
          ∏ r ∈ range k, (1 - qFrac ^ (L - r) * qFrac ^ M) := by
    rw [div_mul_eq_mul_div, eq_div_iff (qPochhammer_qFrac_ne_zero k),
      eval_pow_esymm_mul_qPochhammer (hk.trans (Nat.le_add_right L M)) qFrac]
    refine congrArg _ (prod_congr rfl fun r hr ↦ ?_)
    have := (mem_range.mp hr).trans_le hk; rw [← pow_add]; congr 2; omega
  have hmvEq : (∑ ν : L.Partition, (qFrac ^ (ofPartition ν).transpose.rowWeight /
        algebraMap ℤ[X] FracZX (hookPoly (ofPartition ν))) • TauCeti.schurPoly (Fin L) FracZX ν) =
      (qPochhammer qFrac qFrac L)⁻¹ •
        TauCeti.transformedHL FracZX L (ofPartition (TauCeti.Nat.Partition.ones L)) qFrac := by
    ext d
    let Pd : Polynomial FracZX := ∑ ν : L.Partition,
      Polynomial.C ((TauCeti.schurPoly (Fin L) FracZX ν).coeff d *
          (qFrac ^ (ofPartition ν.conjugate).rowWeight /
            algebraMap ℤ[X] FracZX (hookPoly (ofPartition ν.conjugate)))) *
        ∏ c ∈ (ofPartition ν.conjugate).cells,
          (1 - Polynomial.C (qFrac ^ (L + c.2 - c.1)) * Polynomial.X)
    let Qd : Polynomial FracZX := if d ∈ finsuppAntidiag (univ : Finset (Fin L)) L then
        ∏ i : Fin L, (Polynomial.C (qFrac ^ (d i).choose 2 / qPochhammer qFrac qFrac (d i)) *
          ∏ r ∈ range (d i), (1 - Polynomial.C (qFrac ^ (L - r)) * Polynomial.X)) else 0
    have heval_eq (M : ℕ) : Pd.eval (qFrac ^ M) = Qd.eval (qFrac ^ M) := by
      let u : Fin L → MvPolynomial (Fin L) FracZX := X
      let v : Fin (L + M) → MvPolynomial (Fin L) FracZX := fun k ↦ C (qFrac ^ (k : ℕ))
      have hdc := congrArg (fun p : MvPolynomial (Fin L) FracZX ↦ p.coeff d)
        (TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate (R := FracZX) u v L)
      have hL : (∑ ν : L.Partition, aeval u (TauCeti.schurPoly (Fin L) FracZX ν) *
            aeval v (TauCeti.schurPoly (Fin (L + M)) FracZX ν.conjugate)).coeff d =
          Pd.eval (qFrac ^ M) := by
        rw [coeff_sum, poly_eval_sum]; refine sum_congr rfl fun ν _ ↦ ?_
        rw [show aeval u (TauCeti.schurPoly (Fin L) FracZX ν) = TauCeti.schurPoly (Fin L) FracZX ν
            from aeval_X_left_apply _, aeval_C_pow_eq_C_eval_pow, mul_comm, coeff_C_mul,
          hschur_ev ν M, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
          show (∏ c ∈ (ofPartition ν.conjugate).cells,
              Polynomial.eval (qFrac ^ M) (1 - Polynomial.C (qFrac ^ (L + c.2 - c.1)) *
                Polynomial.X)) = ∏ c ∈ (ofPartition ν.conjugate).cells,
                  (1 - qFrac ^ (L + c.2 - c.1) * qFrac ^ M) from
            prod_congr rfl fun _ _ ↦ by simp]; ring
      have hR : (aeval (fun p : Fin L × Fin (L + M) ↦ u p.1 * v p.2)
            (MvPolynomial.esymm (Fin L × Fin (L + M)) FracZX L)).coeff d = Qd.eval (qFrac ^ M) := by
        rw [TauCeti.aeval_esymm_prod_eq_sum_finsuppAntidiag, coeff_sum]
        have hterm (α : Fin L →₀ ℕ) :
            (∏ i : Fin L, u i ^ α i * aeval v (MvPolynomial.esymm (Fin (L + M)) FracZX (α i))).coeff
              d = if α = d then ∏ i : Fin L, MvPolynomial.eval (fun k : Fin (L + M) ↦ qFrac ^
                (k : ℕ)) (MvPolynomial.esymm (Fin (L + M)) FracZX (α i)) else 0 := by
          have hcomm (i : Fin L) :
              u i ^ α i * aeval v (MvPolynomial.esymm (Fin (L + M)) FracZX (α i)) =
                C (MvPolynomial.eval (fun k : Fin (L + M) ↦ qFrac ^ (k : ℕ))
                  (MvPolynomial.esymm (Fin (L + M)) FracZX (α i))) * X i ^ α i := by
            rw [aeval_C_pow_eq_C_eval_pow, mul_comm]
          simp_rw [hcomm]; rw [prod_mul_distrib, ← map_prod]
          have hmon : (∏ i : Fin L, (X i : MvPolynomial (Fin L) FracZX) ^ α i) = monomial α 1 := by
            rw [monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset _ (subset_univ _)
              _ (fun _ _ ↦ pow_zero _)]
          rw [hmon, coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
        simp_rw [hterm]
        by_cases hd : d ∈ finsuppAntidiag (univ : Finset (Fin L)) L
        · rw [sum_ite_eq' _ _ _, ite_eq_left hd]; dsimp only [Qd]
          rw [ite_eq_left hd, Polynomial.eval_prod]; refine prod_congr rfl fun i _ ↦ ?_
          have hdi : d i ≤ L := (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans_eq
            (mem_finsuppAntidiag.mp hd).1
          rw [hesymm_ev hdi M, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
          exact congrArg _ (prod_congr rfl fun _ _ ↦ by simp)
        · rw [sum_ite_eq' _ _ _, ite_eq_right hd]; dsimp only [Qd]
          rw [ite_eq_right hd, Polynomial.eval_zero]
      exact hL.symm.trans (hdc.trans hR)
    have hPQ0 : Pd.eval 0 = Qd.eval 0 := congrArg (Polynomial.eval 0)
      (Polynomial.eq_of_infinite_eval_eq Pd Qd ((Set.infinite_range_of_injective
        injective_pow_qFrac).mono (by rintro _ ⟨M, rfl⟩; exact heval_eq M)))
    have hA0 : (∑ ν : L.Partition, (qFrac ^ (ofPartition ν).transpose.rowWeight /
          algebraMap ℤ[X] FracZX (hookPoly (ofPartition ν))) •
          TauCeti.schurPoly (Fin L) FracZX ν).coeff d = Pd.eval 0 := by
      dsimp only [Pd]; rw [coeff_sum, poly_eval_sum]; refine sum_congr rfl fun ν _ ↦ ?_
      rw [coeff_smul, smul_eq_mul, ofPartition_conjugate, hookPoly_transpose, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_prod, prod_eq_one (fun _ _ ↦ by simp), mul_one, mul_comm]
    have hB0 : ((qPochhammer qFrac qFrac L)⁻¹ •
          TauCeti.transformedHL FracZX L (ofPartition (TauCeti.Nat.Partition.ones L)) qFrac).coeff
          d = Qd.eval 0 := by
      rw [coeff_smul, smul_eq_mul, coeff_transformedHL_ones]; dsimp only [Qd]
      by_cases hd : d ∈ finsuppAntidiag (univ : Finset (Fin L)) L
      · rw [ite_eq_left hd, ite_eq_left hd, Polynomial.eval_prod]
        have hp0 : (∏ i : Fin L, Polynomial.eval 0
              (Polynomial.C (qFrac ^ (d i).choose 2 / qPochhammer qFrac qFrac (d i)) *
                ∏ r ∈ range (d i), (1 - Polynomial.C (qFrac ^ (L - r)) * Polynomial.X))) =
            ∏ i : Fin L, (qFrac ^ (d i).choose 2 / qPochhammer qFrac qFrac (d i)) :=
          prod_congr rfl fun i _ ↦ by
            rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
              prod_eq_one (fun _ _ ↦ by simp), mul_one]
        rw [hp0, prod_div_distrib, inv_mul_eq_div,
          div_eq_div_iff (qPochhammer_qFrac_ne_zero L)
            (prod_ne_zero_iff.mpr fun i _ ↦ qPochhammer_qFrac_ne_zero (d i)),
          sum_pow_wordCoinv_mul_prod_qPochhammer qFrac d (mem_finsuppAntidiag.mp hd).1, mul_comm]
      · rw [ite_eq_right hd, ite_eq_right hd, mul_zero, Polynomial.eval_zero]
    exact hA0.trans (hPQ0.trans hB0.symm)
  rw [TauCeti.transformedHL_ofPartition, smul_sum] at hmvEq
  have hlin : ∑ ν : L.Partition, ((qFrac ^ (ofPartition ν).transpose.rowWeight /
        algebraMap ℤ[X] FracZX (hookPoly (ofPartition ν))) - (qPochhammer qFrac qFrac L)⁻¹ *
          algebraMap ℤ[X] FracZX (TauCeti.kostkaFoulkes ν (TauCeti.Nat.Partition.ones L))) •
        TauCeti.schurPoly (Fin L) FracZX ν = 0 := by
    simp_rw [sub_smul, sum_sub_distrib, hmvEq]; refine sub_eq_zero.mpr (sum_congr rfl fun ν _ ↦ ?_)
    rw [smul_smul, algebraMap_fracZX_eq_eval₂]
  have hcoord := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp
    (TauCeti.linearIndependent_schurPoly (σ := Fin L) (R := FracZX) (n := L)
      (by rw [Fintype.card_fin])) _ hlin lam)
  rw [inv_mul_eq_div, qPochhammer_qFrac_eq_algebraMap,
    div_eq_div_iff (hookPoly_fracZX_ne_zero (ofPartition lam))
      (by simpa [qPochhammer_qFrac_eq_algebraMap] using qPochhammer_qFrac_ne_zero L)] at hcoord
  refine IsFractionRing.injective ℤ[X] FracZX ?_
  rw [map_mul, map_mul, map_pow, ← qFrac]; exact hcoord.symm

/-- Ring-evaluation form of Macdonald's hook-length formula for $K_{\lambda, (1^L)}(q)$. -/
theorem eval₂_kostkaFoulkes_ones_mul_prod_hookLength {R : Type*} [CommRing R] {L : ℕ}
    (lam : L.Partition) (q : R) :
    Polynomial.eval₂ (Int.castRingHom R) q
        (TauCeti.kostkaFoulkes lam (TauCeti.Nat.Partition.ones L)) *
      (∏ c ∈ (ofPartition lam).cells, (1 - q ^ (ofPartition lam).hookLength c)) =
      q ^ (ofPartition lam).transpose.rowWeight * qPochhammer q q L := by
  have h := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) q)
    (kostkaFoulkes_ones_mul_hookPoly lam); rw [map_mul, map_mul, map_pow] at h
  have hp : Polynomial.eval₂RingHom (Int.castRingHom R) q (polyQPochhammer ℤ L) =
      qPochhammer q q L := by
    simpa [Polynomial.aeval_def, show algebraMap ℤ R = Int.castRingHom R from
      Subsingleton.elim _ _] using aeval_polyQPochhammer (R := ℤ) q L
  simpa only [hp, Polynomial.coe_eval₂RingHom, eval₂_hookPoly, Polynomial.eval₂_X] using h
/-- Field-inverse form $K_{\lambda, (1^L)}(q) = q^{n(\lambda')} (q; q)_L H_\lambda(q)^{-1}$
whenever $H_\lambda(q) \ne 0$ (Appendix A, line 1661). -/
theorem eval₂_kostkaFoulkes_ones_eq_mul_inv {F : Type*} [Field F] {L : ℕ} (lam : L.Partition)
    {q : F} (hq : Polynomial.eval₂ (Int.castRingHom F) q (hookPoly (ofPartition lam)) ≠ 0) :
    Polynomial.eval₂ (Int.castRingHom F) q
        (TauCeti.kostkaFoulkes lam (TauCeti.Nat.Partition.ones L)) =
      q ^ (ofPartition lam).transpose.rowWeight * qPochhammer q q L *
        (Polynomial.eval₂ (Int.castRingHom F) q (hookPoly (ofPartition lam)))⁻¹ := by
  refine mul_right_cancel₀ hq ?_; rw [mul_assoc, inv_mul_cancel₀ hq, mul_one, eval₂_hookPoly]
  exact eval₂_kostkaFoulkes_ones_mul_prod_hookLength lam q
/-- Rational-function form $K_{\lambda, (1^L)}(q) = q^{n(\lambda')} (q; q)_L H_\lambda(q)^{-1}$ in
`FractionRing ℤ[X]` (Appendix A, line 1661). -/
theorem algebraMap_kostkaFoulkes_ones_eq_mul_inv {L : ℕ} (lam : L.Partition) :
    algebraMap ℤ[X] (FractionRing ℤ[X])
        (TauCeti.kostkaFoulkes lam (TauCeti.Nat.Partition.ones L)) =
      (algebraMap ℤ[X] (FractionRing ℤ[X]) Polynomial.X) ^
          (ofPartition lam).transpose.rowWeight *
        algebraMap ℤ[X] (FractionRing ℤ[X]) (polyQPochhammer ℤ L) *
        (algebraMap ℤ[X] (FractionRing ℤ[X]) (hookPoly (ofPartition lam)))⁻¹ := by
  have hne := hookPoly_fracZX_ne_zero (ofPartition lam); refine mul_right_cancel₀ hne ?_
  rw [mul_assoc, inv_mul_cancel₀ hne, mul_one, ← map_mul, kostkaFoulkes_ones_mul_hookPoly,
    map_mul, map_pow]
/-! ### 4. Two-Column Shape $\lambda = 2^s 1^{L - 2s}$ and Warnaar's Specialization -/
/-- The **two-column partition** $\lambda = 2^s 1^{L - 2s}$ of `L` for `2 * s ≤ L`, defined as the
conjugate of `Nat.Partition.twoRow L s hs` (Appendix A, lines 1652–1653 and 1671–1679). -/
def twoColPartition (L s : ℕ) (hs : 2 * s ≤ L) : L.Partition :=
  (Nat.Partition.twoRow L s hs).conjugate
theorem twoColPartition_def (L s : ℕ) (hs : 2 * s ≤ L) :
    twoColPartition L s hs = (Nat.Partition.twoRow L s hs).conjugate := by rfl
theorem ofPartition_twoColPartition (L s : ℕ) (hs : 2 * s ≤ L) :
    ofPartition (twoColPartition L s hs) = (ofPartition (Nat.Partition.twoRow L s hs)).transpose :=
  ofPartition_conjugate (Nat.Partition.twoRow L s hs)
@[grind =] theorem colLen_ofPartition_twoColPartition_zero (L s : ℕ) (hs : 2 * s ≤ L) :
    (ofPartition (twoColPartition L s hs)).colLen 0 = L - s := by
  rw [ofPartition_twoColPartition, colLen_transpose, rowLen_ofPartition_twoRow_zero]
@[grind =] theorem colLen_ofPartition_twoColPartition_one (L s : ℕ) (hs : 2 * s ≤ L) :
    (ofPartition (twoColPartition L s hs)).colLen 1 = s := by
  rw [ofPartition_twoColPartition, colLen_transpose, rowLen_ofPartition_twoRow_one]
@[grind =] theorem colLen_ofPartition_twoColPartition_add_two (L s : ℕ) (hs : 2 * s ≤ L)
    (j : ℕ) : (ofPartition (twoColPartition L s hs)).colLen (j + 2) = 0 := by
  rw [ofPartition_twoColPartition, colLen_transpose, rowLen_ofPartition_twoRow_add_two]
/-- Explicit column-length formula for `ofPartition (twoColPartition L s hs)`. -/
theorem colLen_ofPartition_twoColPartition (L s : ℕ) (hs : 2 * s ≤ L) (j : ℕ) :
    (ofPartition (twoColPartition L s hs)).colLen j =
      if j = 0 then L - s else if j = 1 then s else 0 := by
  rcases j with _ | _ | j
  · exact colLen_ofPartition_twoColPartition_zero L s hs
  · exact colLen_ofPartition_twoColPartition_one L s hs
  · exact colLen_ofPartition_twoColPartition_add_two L s hs j
/-- Explicit row-length formula for `ofPartition (twoColPartition L s hs)`. -/
theorem rowLen_ofPartition_twoColPartition (L s : ℕ) (hs : 2 * s ≤ L) (i : ℕ) :
    (ofPartition (twoColPartition L s hs)).rowLen i =
      if i < s then 2 else if i < L - s then 1 else 0 := by
  set D := ofPartition (twoColPartition L s hs)
  have hc0 : D.colLen 0 = L - s := colLen_ofPartition_twoColPartition_zero L s hs
  have hc1 : D.colLen 1 = s := colLen_ofPartition_twoColPartition_one L s hs
  have hc2 : D.colLen 2 = 0 := colLen_ofPartition_twoColPartition_add_two L s hs 0
  have hle2 : D.rowLen i ≤ 2 := by
    by_contra hgt
    have hc : i < D.colLen 2 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega)); omega
  split_ifs with his hiL
  · have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (hc1.symm ▸ his)); omega
  · have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (hc0.symm ▸ hiL))
    have hnm1 : (i, 1) ∉ D := fun h ↦ his (hc1 ▸ mem_iff_lt_colLen.mp h)
    have := not_lt.mp (mt mem_iff_lt_rowLen.mpr hnm1); omega
  · exact rowLen_eq_zero_of_colLen_le (hc0.trans_le (not_lt.mp hiL))
/-- Membership characterization for cells of `ofPartition (twoColPartition L s hs)`. -/
theorem mem_ofPartition_twoColPartition_iff {L s : ℕ} (hs : 2 * s ≤ L) {c : ℕ × ℕ} :
    c ∈ ofPartition (twoColPartition L s hs) ↔
      (c.2 = 0 ∧ c.1 < L - s) ∨ (c.2 = 1 ∧ c.1 < s) := by
  rw [mem_iff_lt_colLen, colLen_ofPartition_twoColPartition]; rcases c with ⟨i, _ | _ | j⟩ <;> simp
/-- The parts multiset of `twoColPartition L s hs` is $2^s 1^{L - 2s}$. -/
theorem parts_twoColPartition (L s : ℕ) (hs : 2 * s ≤ L) :
    (twoColPartition L s hs).parts = Multiset.replicate s 2 + Multiset.replicate (L - 2 * s) 1 := by
  refine Multiset.ext.mpr fun k ↦ ?_; rw [← rowMult_ofPartition]; rcases k with _ | m
  · simp [Multiset.count_replicate]
  · have hm := colLen_sub_colLen_add_eq_sum_rowMult (ofPartition (twoColPartition L s hs)) m 1
    rw [Icc_self, sum_singleton] at hm
    rw [← hm, colLen_ofPartition_twoColPartition, colLen_ofPartition_twoColPartition,
      Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    rcases m with _ | _ | m
    · simp only [↓reduceIte, zero_add, one_ne_zero, show ¬ (2 : ℕ) = 1 by decide]; omega
    · simp
    · simp
/-- At `s = 0`, `twoColPartition L 0 _` reduces to the single-column partition $(1^L)$. -/
@[simp, grind =] theorem twoColPartition_zero (L : ℕ) (hs : 2 * 0 ≤ L := Nat.zero_le L) :
    twoColPartition L 0 hs = TauCeti.Nat.Partition.ones L := by
  apply Nat.Partition.ext; rw [parts_twoColPartition, TauCeti.Nat.Partition.ones_parts]; simp

/-- For $\lambda = 2^s 1^{L - 2s}$, the transpose row weight satisfies $n(\lambda') = s$. -/
@[simp, grind =] theorem rowWeight_transpose_ofPartition_twoColPartition (L s : ℕ)
    (hs : 2 * s ≤ L) : (ofPartition (twoColPartition L s hs)).transpose.rowWeight = s := by
  rw [ofPartition_twoColPartition, transpose_transpose,
    rowWeight_eq_sum_mul_rowLen (colLen_zero_ofPartition_twoRow_le L s hs),
    sum_range_succ, sum_range_one, zero_mul, zero_add, one_mul, rowLen_ofPartition_twoRow_one]

/-- Three-factor $q$-Pochhammer identity for $H_{(2^s 1^{L - 2s})}(X)$ (Appendix A, line 1673):
$H_{(2^s 1^{L - 2s})}(X) = (X; X)_s \, (X; X)_{L - 2s} \, (X^{L - 2s + 2}; X)_s$. -/
theorem hookPoly_ofPartition_twoColPartition (L s : ℕ) (hs : 2 * s ≤ L) :
    hookPoly (ofPartition (twoColPartition L s hs)) =
      polyQPochhammer ℤ s * polyQPochhammer ℤ (L - 2 * s) *
        qPochhammer (Polynomial.X ^ (L - 2 * s + 2)) Polynomial.X s := by
  set D := ofPartition (twoColPartition L s hs); set X : ℤ[X] := Polynomial.X
  have hc0 : D.colLen 0 = L - s := colLen_ofPartition_twoColPartition_zero L s hs
  have hc1 : D.colLen 1 = s := colLen_ofPartition_twoColPartition_one L s hs
  rw [hookPoly_def, prod_cells_eq_prod_range D hc0.le, show L - s = s + (L - 2 * s) by omega,
    prod_range_add]
  have htop : (∏ i ∈ range s, ∏ j ∈ range (D.rowLen i), (1 - X ^ D.hookLength (i, j))) =
      qPochhammer (X ^ (L - 2 * s + 2)) X s * polyQPochhammer ℤ s := by
    have hr2 (i : ℕ) (hi : i ∈ range s) :
        (∏ j ∈ range (D.rowLen i), (1 - X ^ D.hookLength (i, j))) =
          (1 - X ^ (L - s + 1 - i)) * (1 - X ^ (s - i)) := by
      have his : i < s := mem_range.mp hi
      have hrow : D.rowLen i = 2 := by rw [rowLen_ofPartition_twoColPartition, ite_eq_left his]
      have hh0 : D.hookLength (i, 0) = L - s + 1 - i := by
        rw [hookLength_def, armLength_def, legLength_def]; dsimp only; rw [hrow, hc0]; omega
      have hh1 : D.hookLength (i, 1) = s - i := by
        rw [hookLength_def, armLength_def, legLength_def]; dsimp only; rw [hrow, hc1]; omega
      rw [hrow, prod_range_succ, prod_range_one, hh0, hh1]
    rw [prod_congr rfl hr2, prod_mul_distrib]; congr 1
    · rw [← prod_range_reflect (fun i ↦ 1 - X ^ (L - s + 1 - i)) s, qPochhammer_def]
      refine prod_congr rfl fun k hk ↦ ?_; have := mem_range.mp hk; rw [← pow_add]; congr 2; omega
    · rw [← prod_range_reflect (fun i ↦ 1 - X ^ (s - i)) s, polyQPochhammer_def,
        qPochhammer_self_eq_prod_range]
      refine prod_congr rfl fun k hk ↦ ?_; have := mem_range.mp hk; congr 2; omega
  have hbot : (∏ m ∈ range (L - 2 * s),
        ∏ j ∈ range (D.rowLen (s + m)), (1 - X ^ D.hookLength (s + m, j))) =
      polyQPochhammer ℤ (L - 2 * s) := by
    have hr1 (m : ℕ) (hm : m ∈ range (L - 2 * s)) :
        (∏ j ∈ range (D.rowLen (s + m)), (1 - X ^ D.hookLength (s + m, j))) =
          1 - X ^ (L - 2 * s - m) := by
      have := mem_range.mp hm
      have hrow : D.rowLen (s + m) = 1 := by
        rw [rowLen_ofPartition_twoColPartition, ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [hrow, prod_range_one]; congr 2
      rw [hookLength_def, armLength_def, legLength_def]; dsimp only; rw [hrow, hc0]; omega
    rw [prod_congr rfl hr1, ← prod_range_reflect (fun m ↦ 1 - X ^ (L - 2 * s - m)) (L - 2 * s),
      polyQPochhammer_def, qPochhammer_self_eq_prod_range]
    refine prod_congr rfl fun k hk ↦ ?_; have := mem_range.mp hk; congr 2; omega
  rw [htop, hbot]; ring

/-- Denominator-cleared product identity for $H_{(2^s 1^{L - 2s})}(X)$ (Appendix A, line 1673). -/
theorem hookPoly_ofPartition_twoColPartition_mul (L s : ℕ) (hs : 2 * s ≤ L) :
    hookPoly (ofPartition (twoColPartition L s hs)) * (1 - Polynomial.X ^ (L - 2 * s + 1)) =
      polyQPochhammer ℤ s * polyQPochhammer ℤ (L - s + 1) := by
  set X : ℤ[X] := Polynomial.X
  have hadd : polyQPochhammer ℤ (L - s + 1) = polyQPochhammer ℤ (L - 2 * s) *
      (1 - X ^ (L - 2 * s + 1)) * qPochhammer (X ^ (L - 2 * s + 2)) X s := by
    rw [show L - s + 1 = (L - 2 * s + 1) + s by omega, polyQPochhammer_def,
      qPochhammer_add X X (L - 2 * s + 1) s, qPochhammer_succ_right, ← polyQPochhammer_def,
      ← pow_succ', ← pow_succ']
  rw [hookPoly_ofPartition_twoColPartition L s hs, hadd]; ring

private lemma qBinom_mul_polyQPochhammer {L m : ℕ} (hm : m ≤ L) :
    qBinom (Polynomial.X : ℤ[X]) L m * (polyQPochhammer ℤ m * polyQPochhammer ℤ (L - m)) =
      polyQPochhammer ℤ L := by
  set X : ℤ[X] := Polynomial.X
  simp only [polyQPochhammer_def, qPochhammer_self_eq_one_sub_pow_mul_qFactorial]
  calc qBinom X L m * (((1 - X) ^ m * qFactorial X m) * ((1 - X) ^ (L - m) * qFactorial X (L - m)))
      = (1 - X) ^ (m + (L - m)) * (qBinom X L m * (qFactorial X m * qFactorial X (L - m))) := by
          rw [pow_add]; ring
    _ = (1 - X) ^ L * qFactorial X L := by rw [Nat.add_sub_of_le hm, qBinom_mul_qFactorial X hm]

/-- **Warnaar's bosonic difference formula for two-column Kostka–Foulkes polynomials**
(Appendix A, lines 1676–1679 and `\eqref{eq:2025jun16_3}`). -/
theorem kostkaFoulkes_twoColPartition_ones {L s : ℕ} (hs : 2 * s ≤ L) :
    TauCeti.kostkaFoulkes (twoColPartition L s hs) (TauCeti.Nat.Partition.ones L) =
      qBinom Polynomial.X L s - intQBinom Polynomial.X L ((s : ℤ) - 1) := by
  refine mul_right_cancel₀ (mul_ne_zero (isRegular_polyQPochhammer ℤ s).ne_zero
    (isRegular_polyQPochhammer ℤ (L - s + 1)).ne_zero) ?_
  have hLHS : TauCeti.kostkaFoulkes (twoColPartition L s hs) (TauCeti.Nat.Partition.ones L) *
        (polyQPochhammer ℤ s * polyQPochhammer ℤ (L - s + 1)) =
      polyQPochhammer ℤ L * (Polynomial.X ^ s - Polynomial.X ^ (L - s + 1)) := by
    rw [← hookPoly_ofPartition_twoColPartition_mul L s hs, ← mul_assoc,
      kostkaFoulkes_ones_mul_hookPoly, rowWeight_transpose_ofPartition_twoColPartition,
      show Polynomial.X ^ s * polyQPochhammer ℤ L * (1 - Polynomial.X ^ (L - 2 * s + 1)) =
        polyQPochhammer ℤ L * (Polynomial.X ^ s - Polynomial.X ^ (s + (L - 2 * s + 1))) by
          rw [pow_add]; ring, show s + (L - 2 * s + 1) = L - s + 1 by omega]
  rw [hLHS]; symm; rcases s with _ | k
  · simp only [Nat.cast_zero, zero_sub,
      intQBinom_of_neg (Polynomial.X : ℤ[X]) L (by decide : (-1 : ℤ) < 0), sub_zero,
      qBinom_zero_right, one_mul, polyQPochhammer_zero, Nat.sub_zero, pow_zero]
    rw [polyQPochhammer_def, qPochhammer_succ_right, ← polyQPochhammer_def, ← pow_succ']
  · rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, intQBinom_natCast, sub_mul]
    have ht1 : qBinom (Polynomial.X : ℤ[X]) L (k + 1) *
          (polyQPochhammer ℤ (k + 1) * polyQPochhammer ℤ (L - (k + 1) + 1)) =
        polyQPochhammer ℤ L * (1 - Polynomial.X ^ (L - (k + 1) + 1)) := by
      rw [polyQPochhammer_def ℤ (L - (k + 1) + 1), qPochhammer_succ_right, ← polyQPochhammer_def,
        ← pow_succ', ← mul_assoc (polyQPochhammer ℤ (k + 1)), ← mul_assoc,
        qBinom_mul_polyQPochhammer (by omega)]
    have ht2 : qBinom (Polynomial.X : ℤ[X]) L k *
          (polyQPochhammer ℤ (k + 1) * polyQPochhammer ℤ (L - (k + 1) + 1)) =
        polyQPochhammer ℤ L * (1 - Polynomial.X ^ (k + 1)) := by
      rw [show L - (k + 1) + 1 = L - k by omega, polyQPochhammer_def ℤ (k + 1),
        qPochhammer_succ_right, ← polyQPochhammer_def, ← pow_succ']
      linear_combination (1 - (Polynomial.X : ℤ[X]) ^ (k + 1)) *
        qBinom_mul_polyQPochhammer (L := L) (m := k) (by omega)
    rw [ht1, ht2]; ring

/-- Ring-evaluation form of `kostkaFoulkes_twoColPartition_ones` over any commutative ring `R`. -/
theorem eval₂_kostkaFoulkes_twoColPartition_ones {R : Type*} [CommRing R] {L s : ℕ}
    (hs : 2 * s ≤ L) (q : R) :
    Polynomial.eval₂ (Int.castRingHom R) q
        (TauCeti.kostkaFoulkes (twoColPartition L s hs) (TauCeti.Nat.Partition.ones L)) =
      qBinom q L s - intQBinom q L ((s : ℤ) - 1) := by
  change (Polynomial.eval₂RingHom (Int.castRingHom R) q) _ = _
  rw [kostkaFoulkes_twoColPartition_ones hs, map_sub, map_qBinom, map_intQBinom]; simp

/-- Bridge from `bosonicZ q n a r` (`r ≤ n`) to $K_{(2^{n - r} 1^{2r + a}), (1^{2n + a})}(q)$
(Section 4.2 Remark, lines 1143–1148, and Appendix A, `\eqref{eq:2025jun16_3}`). -/
theorem eval₂_kostkaFoulkes_twoColPartition_ones_eq_bosonicZ {R : Type*} [CommRing R]
    {n a r : ℕ} (hr : r ≤ n) (q : R) :
    Polynomial.eval₂ (Int.castRingHom R) q
        (TauCeti.kostkaFoulkes (twoColPartition (2 * n + a) (n - r) (by omega))
          (TauCeti.Nat.Partition.ones (2 * n + a))) = bosonicZ q n a r := by
  rw [eval₂_kostkaFoulkes_twoColPartition_ones, bosonicZ_def,
    show ((n : ℤ) - r) = ((n - r : ℕ) : ℤ) by omega, intQBinom_natCast]

/-! ### 5. Concrete Evaluations and Non-Vacuity Witnesses -/
/-- Evaluation at $L = 5, s = 2$ ($\lambda = (2, 2, 1)$), matching Example 5 (line 1161). -/
theorem kostkaFoulkes_twoColPartition_five_two :
    TauCeti.kostkaFoulkes (twoColPartition 5 2 (by decide)) (TauCeti.Nat.Partition.ones 5) =
      Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 +
        Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
  rw [kostkaFoulkes_twoColPartition_ones]
  simp only [show ((2 : ℕ) : ℤ) - 1 = ((1 : ℕ) : ℤ) by decide, intQBinom_natCast,
    qBinom_succ_succ, qBinom_zero_right, qBinom_zero_left_succ, qBinom_self]; ring
/-- Three-column evaluation of Macdonald's general formula at $L = 5$ on $\lambda = (3, 2)$. -/
theorem kostkaFoulkes_twoRow_five_two :
    TauCeti.kostkaFoulkes (Nat.Partition.twoRow 5 2 (by decide)) (TauCeti.Nat.Partition.ones 5) =
      Polynomial.X ^ 4 + Polynomial.X ^ 5 + Polynomial.X ^ 6 +
        Polynomial.X ^ 7 + Polynomial.X ^ 8 := by
  have hD : ofPartition (Nat.Partition.twoRow 5 2 (by decide)) =
      (ofPartition (twoColPartition 5 2 (by decide))).transpose := by
    rw [ofPartition_twoColPartition, transpose_transpose]
  have hwt : (ofPartition (Nat.Partition.twoRow 5 2 (by decide))).transpose.rowWeight = 4 := by
    rw [rowWeight_transpose_ofPartition_eq_sum_choose]
    simp only [sum_range_succ, sum_range_zero, zero_add, rowLen_ofPartition_twoRow_zero,
      rowLen_ofPartition_twoRow_one, rowLen_ofPartition_twoRow_add_two]; decide
  refine mul_right_cancel₀
    (hookPoly_ne_zero (ofPartition (Nat.Partition.twoRow 5 2 (by decide)))) ?_
  rw [kostkaFoulkes_ones_mul_hookPoly, hwt, hD, hookPoly_transpose,
    hookPoly_ofPartition_twoColPartition]
  simp only [polyQPochhammer_def, qPochhammer_succ_right, qPochhammer_zero]; ring
end Papers.arxiv_2412_19503
