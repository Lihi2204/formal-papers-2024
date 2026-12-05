module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Xu, Haibin Kan, Guangyue Han,
   "$r$-Minimal Codes with Respect to Rank Metric", arXiv:2408.15592 (v1),
   https://arxiv.org/abs/2408.15592, DOI:
   https://doi.org/10.1109/tit.2025.3585604. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2408_15592.QBinomialBounds
public import Papers.arxiv_2408_15592.RankMinimalChars

import Mathlib.FieldTheory.Finiteness
import Papers.arxiv_2408_15592.LatticeMinimal

/-!
# Upper Bound for the Minimal Length of $r$-Minimal Rank-Metric Codes

This module formalizes Section 5.3 of Yang Xu, Haibin Kan, and Guangyue Han,
*$r$-Minimal Codes with Respect to Rank Metric*, under standard Lean axioms:

1. **Enumeration of $[n, r + 1]$ $r$-minimal codes (Proposition 5.3)**: over a finite field
   extension $\mathbb{E}/\mathbb{F}$ of degree $m$ with $|\mathbb{F}| = q$, the number of
   $[n, r + 1]$ $r$-minimal codes equals
   $\delta_{q^m}(r + 1, r + 1)^{-1} \sum_{i = mr + 1}^{m(r + 1)} \delta_q(m(r + 1), i)
   \mathrm{bin}_q(n, i)$ (`natCard_isRankMinimalCode_succ`).
2. **Matrix rank-counting sum identity (`[18, Lemma 26]`)**: partitioning $a \times n$ matrices
   over $\mathbb{F}_q$ by rank yields
   $\sum_{i = 0}^a \delta_q(a, i) \mathrm{bin}_q(n, i) = q^{an}$
   (`sum_qDelta_mul_realQBinom_eq_pow`).
3. **General quadratic upper bound (Theorem 5.4)**: for $r + 1 \le k$,
   $\varpi_{\mathbb{E}/\mathbb{F}}(k, r) \le mr + k(r + 1) - r^2 - 2r$
   (`minCuttingBlockingDim_le_quadratic`), and an
   $[mr + k(r + 1) - r^2 - 2r, k]$ $r$-minimal rank-metric code exists
   (`exists_isRankMinimalCode_of_length_eq`).
4. **Minimal-code specialization (Corollary 5.4(1))**: for $k \ge 2$,
   $\varpi_{\mathbb{E}/\mathbb{F}}(k, 1) \le m + 2k - 3$ (`minCuttingBlockingDim_one_le`).

## Main declarations

* `natCard_isRankMinimalCode_succ`: Proposition 5.3 counting `[n, r + 1]` `r`-minimal codes.
* `sum_qDelta_mul_realQBinom_eq_pow`: matrix-rank partition identity `[18, Lemma 26]`.
* `minCuttingBlockingDim_le_quadratic`, `exists_isRankMinimalCode_of_length_eq`: Theorem 5.4.
* `minCuttingBlockingDim_one_le`: Corollary 5.4(1).

## Source correspondence

* `main.tex`:
  * Section 5.3 (lines 1159–1221): Proposition 5.3, `[18, Lemma 26]`, equations (5.11)–(5.12),
    Theorem 5.4, and Corollary 5.4(1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_15592

/-! ### Proposition 5.3: Enumeration of $[n, r + 1]$ $r$-minimal codes -/

section Proposition5_3

private lemma isRankMinimalCode_succ_iff_rankWeight_mem_Icc {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {n r : ℕ} {C : Submodule E (Fin n → E)}
    (hC : Module.finrank E C = r + 1) :
    RankMetric.IsRankMinimalCode F C r ↔
      RankMetric.rankWeight F (C : Set (Fin n → E)) ∈
        Finset.Icc (Module.finrank F E * r + 1) (Module.finrank F E * (r + 1)) := by
  rw [Finset.mem_Icc, isRankMinimalCode_iff_genRankWeight_ge hC (Nat.lt_succ_self r)]
  have hgen_wt :
      RankMetric.genRankWeight F C (r + 1) = RankMetric.rankWeight F (C : Set (Fin n → E)) := by
    rw [← hC, RankMetric.genRankWeight_finrank]
  obtain ⟨G, hG, _⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix C
  have hwt_le : RankMetric.rankWeight F (C : Set (Fin n → E)) ≤ Module.finrank F C :=
    RankMetric.rankWeight_le_finrank rfl hG
  have hfinC : Module.finrank F C = Module.finrank F E * (r + 1) := by
    rw [← Module.finrank_mul_finrank F E C, hC]
  rw [hfinC] at hwt_le
  rw [hgen_wt]
  exact ⟨fun h ↦ ⟨h, hwt_le⟩, fun h ↦ h.1⟩

private lemma card_matrix_generatedBy_eq_card_rank {E : Type*} [Field E] [Fintype E] {n k : ℕ}
    (C : Submodule E (Fin n → E)) (hC : Module.finrank E C = k) :
    Nat.card {G : Matrix (Fin k) (Fin n) E // G.generatedBy = C} =
      Fintype.card {M : Matrix (Fin k) (Fin k) E // M.rank = k} := by
  classical
  let b : Module.Basis (Fin k) E C := Module.finBasisOfFinrankEq E C hC
  let G₀ : Matrix (Fin k) (Fin n) E := Matrix.of fun i j ↦ (b i : Fin n → E) j
  have hG₀_gen : G₀.generatedBy = C :=
    (TauCeti.LinearCode.isGeneratorMatrix_def C G₀).mp
      (TauCeti.LinearCode.isGeneratorMatrix_of_basis b)
  have hG₀_row : LinearIndependent E G₀.row :=
    TauCeti.LinearCode.linearIndependent_row_of_basis b
  have hinj : Function.Injective G₀.vecMulLinear := by
    intro x y hxy
    have h0 : Matrix.vecMul (x - y) G₀ = 0 := by
      change G₀.vecMulLinear (x - y) = 0
      rw [map_sub, hxy, sub_self]
    have hlin : ∑ i : Fin k, (x - y) i • G₀.row i = 0 := by
      ext j
      simpa only [Matrix.vecMul, dotProduct, Matrix.row, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply] using congrFun h0 j
    have hcoeff := Fintype.linearIndependent_iff.mp hG₀_row (x - y) hlin
    ext i
    exact sub_eq_zero.mp (hcoeff i)
  have hrange : LinearMap.range G₀.vecMulLinear = C := by
    rw [← Matrix.generatedBy_def, hG₀_gen]
  have hmap_gen : ∀ M : Matrix (Fin k) (Fin k) E,
      (M * G₀).generatedBy = M.generatedBy.map G₀.vecMulLinear := fun M ↦ by
    rw [Matrix.generatedBy_eq_span_rows, Matrix.generatedBy_eq_span_rows, LinearMap.map_span]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    refine exists_congr fun i ↦ ?_
    have hrow : G₀.vecMulLinear (M.row i) = (M * G₀).row i := by
      ext j
      simp [Matrix.vecMul, Matrix.mul_apply, dotProduct, Matrix.row]
    rw [hrow]
  let e : {M : Matrix (Fin k) (Fin k) E // M.rank = k} ≃
      {G : Matrix (Fin k) (Fin n) E // G.generatedBy = C} :=
    { toFun := fun ⟨M, hM⟩ ↦
        have hMgen : M.generatedBy = ⊤ := Submodule.eq_top_of_finrank_eq
          (by rw [Matrix.finrank_generatedBy, hM, Module.finrank_fin_fun])
        ⟨M * G₀, by rw [hmap_gen, hMgen, Submodule.map_top, hrange]⟩
      invFun := fun ⟨G, hG⟩ ↦
        let M : Matrix (Fin k) (Fin k) E :=
          Matrix.of fun i j ↦ b.repr ⟨G.row i, hG ▸ G.row_mem_generatedBy i⟩ j
        have hMG₀ : M * G₀ = G := by
          ext i l
          have hrow : G.row i = ∑ j : Fin k, M i j • (b j : Fin n → E) := by
            ext l'
            have hsum := b.sum_repr ⟨G.row i, hG ▸ G.row_mem_generatedBy i⟩
            have hval := congrFun (congrArg Subtype.val hsum).symm l'
            simpa only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul,
              Pi.smul_apply, smul_eq_mul, M, Matrix.of_apply] using hval
          simpa [Matrix.mul_apply, G₀] using (congrFun hrow l).symm
        have hMgen : M.generatedBy = ⊤ := by
          have heq : M.generatedBy.map G₀.vecMulLinear =
              (⊤ : Submodule E (Fin k → E)).map G₀.vecMulLinear := by
            rw [← hmap_gen, hMG₀, hG, Submodule.map_top, hrange]
          exact Submodule.map_injective_of_injective hinj heq
        ⟨M, by rw [← Matrix.finrank_generatedBy, hMgen, finrank_top, Module.finrank_fin_fun]⟩
      left_inv := fun ⟨M, _⟩ ↦ Subtype.ext <| by
        ext i j
        have hrow_mem : (M * G₀).row i ∈ C := by
          rw [← hrange]
          exact ⟨M.row i, by ext l; simp [Matrix.vecMul, Matrix.mul_apply, dotProduct]⟩
        have hrow_eq : (⟨(M * G₀).row i, hrow_mem⟩ : C) = ∑ j' : Fin k, M i j' • b j' := by
          apply Subtype.ext
          ext l
          simp [Matrix.mul_apply, G₀, Finset.sum_apply, smul_eq_mul]
        simp only [Matrix.of_apply]
        rw [hrow_eq, map_sum]
        simp [b.repr_self, Finsupp.single_apply]
      right_inv := fun ⟨G, hG⟩ ↦ Subtype.ext <| by
        ext i l
        have hrow : G.row i = ∑ j : Fin k,
            b.repr ⟨G.row i, hG ▸ G.row_mem_generatedBy i⟩ j • (b j : Fin n → E) := by
          ext l'
          have hsum := b.sum_repr ⟨G.row i, hG ▸ G.row_mem_generatedBy i⟩
          have hval := congrFun (congrArg Subtype.val hsum).symm l'
          simpa only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul,
            Pi.smul_apply, smul_eq_mul] using hval
        simpa [Matrix.mul_apply, G₀] using (congrFun hrow l).symm }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card]

private lemma rank_eq_of_mul_add_one_le_finrank_span_col {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {n r : ℕ} (G : Matrix (Fin (r + 1)) (Fin n) E)
    (hle : Module.finrank F E * r + 1 ≤
      Module.finrank F (Submodule.span F (Set.range G.col))) :
    G.rank = r + 1 := by
  set U : Submodule F (Fin (r + 1) → E) := Submodule.span F (Set.range G.col)
  set W : Submodule E (Fin (r + 1) → E) := Submodule.span E (Set.range G.col)
  have hUW : U ≤ W.restrictScalars F := Submodule.span_le.mpr Submodule.subset_span
  have hfin : Module.finrank F U ≤ Module.finrank F (W.restrictScalars F) :=
    Submodule.finrank_mono hUW
  change Module.finrank F U ≤ Module.finrank F W at hfin
  rw [← Module.finrank_mul_finrank F E W, ← Matrix.rank_eq_finrank_span_cols G] at hfin
  have hm_lt : Module.finrank F E * r < Module.finrank F E * G.rank := by omega
  have hr_lt : r < G.rank := Nat.lt_of_mul_lt_mul_left hm_lt
  have hle_rank : G.rank ≤ r + 1 := (Matrix.rank_le_card_height G).trans_eq (Fintype.card_fin _)
  omega

private lemma card_matrix_finrank_span_col_eq {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [Fintype F] [Fintype E] (n r i : ℕ) :
    Fintype.card {G : Matrix (Fin (r + 1)) (Fin n) E //
      Module.finrank F (Submodule.span F (Set.range G.col)) = i} =
      Fintype.card {H : Matrix (Fin (Module.finrank F E * (r + 1))) (Fin n) F // H.rank = i} := by
  classical
  set m := Module.finrank F E
  have hdim_amb : Module.finrank F (Fin (r + 1) → E) = m * (r + 1) := by
    rw [← Module.finrank_mul_finrank F E, Module.finrank_fin_fun]
  let bE : Module.Basis (Fin (m * (r + 1))) F (Fin (r + 1) → E) :=
    Module.finBasisOfFinrankEq F (Fin (r + 1) → E) hdim_amb
  let K : Matrix (Fin (r + 1)) (Fin (m * (r + 1))) E := Matrix.of fun a t ↦ bE t a
  have hcol_mul : ∀ (H : Matrix (Fin (m * (r + 1))) (Fin n) F) (j : Fin n),
      (K * H.map (algebraMap F E)).col j = ∑ t : Fin (m * (r + 1)), H t j • bE t := by
    intro H j
    ext a
    simp only [Matrix.col_apply, Matrix.mul_apply, K, Matrix.of_apply, Matrix.map_apply,
      Finset.sum_apply, Pi.smul_apply]
    simp_rw [Algebra.smul_def, mul_comm]
  have hrank_eq : ∀ H : Matrix (Fin (m * (r + 1))) (Fin n) F,
      Module.finrank F (Submodule.span F (Set.range (K * H.map (algebraMap F E)).col)) =
        H.rank := by
    intro H
    have hmap :
        (Submodule.span F (Set.range (K * H.map (algebraMap F E)).col)).map
            bE.equivFun.toLinearMap =
          Submodule.span F (Set.range H.col) := by
      rw [LinearMap.map_span]
      congr 1
      ext v
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
      refine exists_congr fun j ↦ ?_
      have hev : bE.equivFun.toLinearMap ((K * H.map (algebraMap F E)).col j) = H.col j := by
        ext t
        rw [LinearEquiv.coe_toLinearMap, hcol_mul, map_sum]
        simp [bE.equivFun_apply, bE.repr_self, Finsupp.single_apply]
      rw [hev]
    have hdim_map :=
      (Submodule.equivMapOfInjective bE.equivFun.toLinearMap bE.equivFun.injective
        (Submodule.span F (Set.range (K * H.map (algebraMap F E)).col))).finrank_eq
    rw [hmap, ← Matrix.rank_eq_finrank_span_cols H] at hdim_map
    exact hdim_map
  let e : Matrix (Fin (m * (r + 1))) (Fin n) F ≃ Matrix (Fin (r + 1)) (Fin n) E :=
    { toFun := fun H ↦ K * H.map (algebraMap F E)
      invFun := fun G ↦ Matrix.of fun t j ↦ bE.repr (G.col j) t
      left_inv := fun H ↦ by
        ext t j
        simp only [Matrix.of_apply]
        rw [hcol_mul, map_sum]
        simp [bE.repr_self, Finsupp.single_apply]
      right_inv := fun G ↦ by
        ext a j
        have hsum : (∑ t : Fin (m * (r + 1)), bE.repr (G.col j) t • bE t) = G.col j :=
          bE.sum_repr (G.col j)
        have h1 := congrFun (hcol_mul (Matrix.of fun t j' ↦ bE.repr (G.col j') t) j) a
        rw [Matrix.col_apply] at h1
        change (K * (Matrix.of fun t j' ↦ bE.repr (G.col j') t).map (algebraMap F E)) a j = G a j
        rw [h1]
        simp only [Matrix.of_apply]
        rw [hsum]
        rfl }
  refine Fintype.card_congr
    { toFun := fun ⟨G, hG⟩ ↦ ⟨e.symm G, by
        have he : K * (e.symm G).map (algebraMap F E) = G := e.apply_symm_apply G
        rw [← hrank_eq (e.symm G), he, hG]⟩
      invFun := fun ⟨H, hH⟩ ↦ ⟨e H, by
        rw [show e H = K * H.map (algebraMap F E) from rfl, hrank_eq H, hH]⟩
      left_inv := fun ⟨G, _⟩ ↦ Subtype.ext (e.apply_symm_apply G)
      right_inv := fun ⟨H, _⟩ ↦ Subtype.ext (e.symm_apply_apply H) }

/-- **Proposition 5.3**: over a finite field extension `E / F` with `[E : F] = m` and
`|F| = q`, for any `n, r : ℕ`, the number of `[n, r + 1]` `r`-minimal codes over `E / F` equals
`(∑ i ∈ Icc (m * r + 1) (m * (r + 1)), δ_q(m * (r + 1), i) * bin_q(n, i)) /
  δ_{q^m}(r + 1, r + 1)`. -/
theorem natCard_isRankMinimalCode_succ {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [Fintype F] (n r : ℕ) :
    (Nat.card {C : Submodule E (Fin n → E) //
        Module.finrank E C = r + 1 ∧ RankMetric.IsRankMinimalCode F C r} : ℝ) =
      (∑ i ∈ Finset.Icc (Module.finrank F E * r + 1) (Module.finrank F E * (r + 1)),
          qDelta (Fintype.card F) (Module.finrank F E * (r + 1)) i *
            Real.realQBinom (Fintype.card F) n i) /
        qDelta ((Fintype.card F : ℝ) ^ Module.finrank F E) (r + 1) (r + 1) := by
  have _ : Finite E := Module.finite_of_finite F
  cases nonempty_fintype E
  classical
  set q := Fintype.card F
  set m := Module.finrank F E
  let I := Finset.Icc (m * r + 1) (m * (r + 1))
  let θ : ℕ → ℕ := fun i ↦ Fintype.card {C : Submodule E (Fin n → E) //
    Module.finrank E C = r + 1 ∧ RankMetric.rankWeight F (C : Set (Fin n → E)) = i}
  have hpart :
      Nat.card {C : Submodule E (Fin n → E) //
          Module.finrank E C = r + 1 ∧ RankMetric.IsRankMinimalCode F C r} =
        ∑ i ∈ I, θ i := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt :
        Finset.univ.filter (fun C : Submodule E (Fin n → E) ↦
            Module.finrank E C = r + 1 ∧ RankMetric.IsRankMinimalCode F C r) =
          I.biUnion (fun i ↦ Finset.univ.filter (fun C : Submodule E (Fin n → E) ↦
            Module.finrank E C = r + 1 ∧ RankMetric.rankWeight F (C : Set (Fin n → E)) = i)) := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨hC, hmin⟩
        refine ⟨RankMetric.rankWeight F (C : Set (Fin n → E)), ?_, hC, rfl⟩
        exact (isRankMinimalCode_succ_iff_rankWeight_mem_Icc hC).mp hmin
      · rintro ⟨i, hi, hC, hwt⟩
        refine ⟨hC, (isRankMinimalCode_succ_iff_rankWeight_mem_Icc hC).mpr (hwt ▸ hi)⟩
    have hdisj : (I : Set ℕ).PairwiseDisjoint (fun i ↦ Finset.univ.filter
        (fun C : Submodule E (Fin n → E) ↦
          Module.finrank E C = r + 1 ∧ RankMetric.rankWeight F (C : Set (Fin n → E)) = i)) := by
      intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun C hCi hCj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hCi hCj
      exact hij (hCi.2.symm.trans hCj.2)
    rw [hfilt, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [θ]
    rw [Fintype.card_subtype]
  have hE_card : Fintype.card E = q ^ m := Module.card_eq_pow_finrank (K := F) (V := E)
  have hE_cast : (Fintype.card E : ℝ) = (q : ℝ) ^ m := by
    rw [hE_card, Nat.cast_pow]
  have hE_gt1 : (1 : ℝ) < (Fintype.card E : ℝ) := by
    exact_mod_cast Fintype.one_lt_card (α := E)
  have hden_pos : 0 < qDelta ((q : ℝ) ^ m) (r + 1) (r + 1) :=
    qDelta_pos (by rwa [← hE_cast]) le_rfl
  have htheta : ∀ i ∈ I,
      (θ i : ℝ) * qDelta ((q : ℝ) ^ m) (r + 1) (r + 1) =
        qDelta q (m * (r + 1)) i * Real.realQBinom q n i := fun i hi ↦ by
    have hi_ge : m * r + 1 ≤ i := (Finset.mem_Icc.mp hi).1
    let N := Fintype.card {M : Matrix (Fin (r + 1)) (Fin (r + 1)) E // M.rank = r + 1}
    have hN_real : (N : ℝ) = qDelta ((q : ℝ) ^ m) (r + 1) (r + 1) := by
      rw [show (N : ℝ) = (Fintype.card {M : Matrix (Fin (r + 1)) (Fin (r + 1)) E //
          M.rank = r + 1} : ℝ) from rfl, card_matrix_rank_eq, Real.realQBinom_self hE_gt1,
        mul_one, hE_cast]
    let eFib :
        {G : Matrix (Fin (r + 1)) (Fin n) E //
            G.rank = r + 1 ∧ Module.finrank F (Submodule.span F (Set.range G.col)) = i} ≃
          Σ C : {C : Submodule E (Fin n → E) //
              Module.finrank E C = r + 1 ∧ RankMetric.rankWeight F (C : Set (Fin n → E)) = i},
            {G : Matrix (Fin (r + 1)) (Fin n) E // G.generatedBy = C.1} :=
      { toFun := fun ⟨G, hGr, hGwt⟩ ↦
          ⟨⟨G.generatedBy, by rw [Matrix.finrank_generatedBy, hGr],
            by rw [RankMetric.rankWeight_generatedBy, hGwt]⟩, ⟨G, rfl⟩⟩
        invFun := fun ⟨⟨C, hCdim, hCwt⟩, ⟨G, hG⟩⟩ ↦
          ⟨G, by rw [← Matrix.finrank_generatedBy, hG, hCdim],
            by rw [← RankMetric.rankWeight_generatedBy, hG, hCwt]⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _, _⟩, ⟨_, rfl⟩⟩ ↦ rfl }
    have hcard_sig :
        Fintype.card {G : Matrix (Fin (r + 1)) (Fin n) E //
            G.rank = r + 1 ∧ Module.finrank F (Submodule.span F (Set.range G.col)) = i} =
          θ i * N := by
      rw [Fintype.card_congr eFib, Fintype.card_sigma]
      have hfib : ∀ C : {C : Submodule E (Fin n → E) //
          Module.finrank E C = r + 1 ∧ RankMetric.rankWeight F (C : Set (Fin n → E)) = i},
          Fintype.card {G : Matrix (Fin (r + 1)) (Fin n) E // G.generatedBy = C.1} = N :=
        fun ⟨C, hCdim, _⟩ ↦ by
          rw [← Nat.card_eq_fintype_card, card_matrix_generatedBy_eq_card_rank C hCdim]
      simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rfl
    let eDrop :
        {G : Matrix (Fin (r + 1)) (Fin n) E //
            G.rank = r + 1 ∧ Module.finrank F (Submodule.span F (Set.range G.col)) = i} ≃
          {G : Matrix (Fin (r + 1)) (Fin n) E //
            Module.finrank F (Submodule.span F (Set.range G.col)) = i} :=
      { toFun := fun ⟨G, _, hG⟩ ↦ ⟨G, hG⟩
        invFun := fun ⟨G, hG⟩ ↦
          ⟨G, rank_eq_of_mul_add_one_le_finrank_span_col G (hG ▸ hi_ge), hG⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hnat : θ i * N =
        Fintype.card {H : Matrix (Fin (m * (r + 1))) (Fin n) F // H.rank = i} := by
      rw [← hcard_sig, Fintype.card_congr eDrop, card_matrix_finrank_span_col_eq]
    have hreal := congrArg (Nat.cast : ℕ → ℝ) hnat
    rw [Nat.cast_mul, hN_real, card_matrix_rank_eq] at hreal
    exact hreal
  rw [hpart, Nat.cast_sum, eq_div_iff hden_pos.ne', Finset.sum_mul]
  exact Finset.sum_congr rfl htheta

end Proposition5_3

/-! ### Matrix rank-counting sum identity (`[18, Lemma 26]`) -/

section MatrixRankSumIdentity

/-- **`[18, Lemma 26]`**: over a finite field `F` of cardinality `q = Fintype.card F`,
`∑ i ∈ Finset.Icc 0 a, qDelta q a i * Real.realQBinom q n i = q ^ (a * n)`. -/
theorem sum_qDelta_mul_realQBinom_eq_pow {F : Type*} [Field F] [Fintype F] (a n : ℕ) :
    ∑ i ∈ Finset.Icc 0 a,
        qDelta (Fintype.card F) a i * Real.realQBinom (Fintype.card F) n i =
      (Fintype.card F : ℝ) ^ (a * n) := by
  classical
  have hpart :
      (Finset.univ : Finset (Matrix (Fin a) (Fin n) F)) =
        (Finset.Icc 0 a).biUnion
          (fun i ↦ Finset.univ.filter fun M : Matrix (Fin a) (Fin n) F ↦ M.rank = i) := by
    ext M
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
      true_and, true_iff]
    exact ⟨M.rank, ⟨Nat.zero_le _, (Matrix.rank_le_card_height M).trans_eq (Fintype.card_fin a)⟩,
      rfl⟩
  have hdisj :
      ((Finset.Icc 0 a : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun i ↦ Finset.univ.filter fun M : Matrix (Fin a) (Fin n) F ↦ M.rank = i) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun M hMi hMj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hMi hMj
    exact hij (hMi.symm.trans hMj)
  have hcard_univ :
      (Finset.univ : Finset (Matrix (Fin a) (Fin n) F)).card = Fintype.card F ^ (a * n) := by
    rw [Finset.card_univ]
    change Fintype.card (Fin a → Fin n → F) = Fintype.card F ^ (a * n)
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
      mul_comm]
  have hnat :
      ∑ i ∈ Finset.Icc 0 a, Fintype.card {M : Matrix (Fin a) (Fin n) F // M.rank = i} =
        Fintype.card F ^ (a * n) := by
    rw [← hcard_univ, hpart, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.card_subtype]
  have hreal := congrArg (Nat.cast : ℕ → ℝ) hnat
  rw [Nat.cast_sum, Nat.cast_pow] at hreal
  refine Eq.trans ?_ hreal
  refine Finset.sum_congr rfl fun i _ ↦ (card_matrix_rank_eq a n i).symm

end MatrixRankSumIdentity

/-! ### Theorem 5.4 and Corollary 5.4(1): Quadratic upper bound -/

section Theorem5_4_And_Corollary5_4

private lemma natCast_quad_length (m k r : ℕ) (hrk : r + 1 ≤ k) :
    ((m * r + k * (r + 1) - r ^ 2 - 2 * r : ℕ) : ℤ) =
      (m : ℤ) * r + k * (r + 1) - r ^ 2 - 2 * r := by
  have hk2 : (r + 1) * (r + 1) ≤ k * (r + 1) := Nat.mul_le_mul_right (r + 1) hrk
  have hle : r ^ 2 + 2 * r ≤ m * r + k * (r + 1) := by nlinarith
  rw [Nat.sub_sub, Nat.cast_sub hle]
  push_cast
  ring

private lemma qDelta_lt_pow {a : ℝ} (ha : 1 < a) {n r : ℕ} (hr : 1 ≤ r) :
    qDelta a n r < a ^ (n * r) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  have ha0 : 0 < a := zero_lt_one.trans ha
  rcases lt_or_ge n (s + 1) with hlt | hle
  · rw [qDelta_eq_zero_of_lt a hlt]
    exact pow_pos ha0 _
  · rw [qDelta_succ]
    have h1 : qDelta a n s ≤ a ^ (n * s) := qDelta_le_pow ha.le n s
    have h2 : 0 < a ^ n - a ^ s := sub_pos.mpr (pow_lt_pow_right₀ ha (by omega))
    have h3 : a ^ n - a ^ s < a ^ n := sub_lt_self _ (pow_pos ha0 s)
    calc qDelta a n s * (a ^ n - a ^ s)
        ≤ a ^ (n * s) * (a ^ n - a ^ s) := mul_le_mul_of_nonneg_right h1 h2.le
      _ < a ^ (n * s) * a ^ n := mul_lt_mul_of_pos_left h3 (pow_pos ha0 _)
      _ = a ^ (n * (s + 1)) := by rw [← pow_add, Nat.mul_succ]

private lemma qDelta_div_qDelta_self_eq_realQBinom {a : ℝ} (ha : 1 < a) {n t : ℕ} (htn : t ≤ n) :
    qDelta a n t / qDelta a t t = Real.realQBinom a n t := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  rw [Real.realQBinom_def, qDelta_def, qDelta_def, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hnum : a ^ n - a ^ j = a ^ j * (a ^ (n - j) - 1) := by
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' (by omega)]
  have hden : a ^ t - a ^ j = a ^ j * (a ^ (t - j) - 1) := by
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' (by omega)]
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero j ha0.ne'),
    ← Nat.cast_sub (by omega : j ≤ n), Real.rpow_natCast]

private lemma qDelta_self_eq_pow_mul_prod {a : ℝ} (ha : 1 < a) (t : ℕ) :
    qDelta a t t = a ^ (t * t) * ∏ i ∈ Finset.Icc 1 t, (1 - a ^ (-(i : ℤ))) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hprod :
      ∏ i ∈ Finset.Icc 1 t, (1 - a ^ (-(i : ℤ))) =
        ∏ j ∈ Finset.range t, (1 - a ^ (-((t - j : ℕ) : ℤ))) := by
    refine Finset.prod_bij (fun i _ ↦ t - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_Icc] at hi₁ hi₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨t - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      rw [Finset.mem_Icc] at hi
      congr 3
      omega
  have hpow : a ^ (t * t) = ∏ _j ∈ Finset.range t, a ^ t := by
    rw [Finset.prod_const, Finset.card_range, ← pow_mul]
  rw [qDelta_def, hprod, hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hterm : a ^ t * (1 - a ^ (-((t - j : ℕ) : ℤ))) = a ^ t - a ^ j := by
    have hexp : (t : ℤ) + -((t - j : ℕ) : ℤ) = (j : ℤ) := by omega
    calc a ^ t * (1 - a ^ (-((t - j : ℕ) : ℤ)))
        = a ^ t - a ^ (t : ℤ) * a ^ (-((t - j : ℕ) : ℤ)) := by rw [mul_sub, mul_one, zpow_natCast]
      _ = a ^ t - a ^ ((t : ℤ) + -((t - j : ℕ) : ℤ)) := by rw [← zpow_add₀ ha0.ne']
      _ = a ^ t - a ^ j := by rw [hexp, zpow_natCast]
  exact hterm.symm

private lemma bound_real_511_lhs {q : ℝ} (hq : 2 ≤ q) {m k r : ℕ} (hm : 3 ≤ m)
    (hrk : r + 1 ≤ k) :
    1 / ((q - 1) * (q ^ 2 - q - 1) *
        q ^ ((m * (r + 1) : ℤ) + ((m * r + k * (r + 1) - r ^ 2 - 2 * r : ℕ) : ℤ) -
          2 * (m * r : ℤ) - 2)) +
      q ^ 2 / (q ^ 2 - q - 1) ≤ 17 / 4 := by
  have hqm1 : 1 ≤ q - 1 := by linarith
  have hquad : 1 ≤ q ^ 2 - q - 1 := by nlinarith
  have hq2 : 4 ≤ q ^ 2 := by nlinarith
  have hexp_ge : (2 : ℤ) ≤
      (m * (r + 1) : ℤ) + ((m * r + k * (r + 1) - r ^ 2 - 2 * r : ℕ) : ℤ) -
        2 * (m * r : ℤ) - 2 := by
    rw [natCast_quad_length m k r hrk]
    have hkr : (r : ℤ) + 1 ≤ k := by exact_mod_cast hrk
    have hmZ : (3 : ℤ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hpow_ge : q ^ 2 ≤
      q ^ ((m * (r + 1) : ℤ) + ((m * r + k * (r + 1) - r ^ 2 - 2 * r : ℕ) : ℤ) -
        2 * (m * r : ℤ) - 2) := by
    calc q ^ 2 = q ^ (2 : ℤ) := (zpow_natCast q 2).symm
      _ ≤ q ^ ((m * (r + 1) : ℤ) + ((m * r + k * (r + 1) - r ^ 2 - 2 * r : ℕ) : ℤ) -
          2 * (m * r : ℤ) - 2) := zpow_le_zpow_right₀ (by linarith) hexp_ge
  have hden_ge : 4 ≤ (q - 1) * (q ^ 2 - q - 1) *
      q ^ ((m * (r + 1) : ℤ) + ((m * r + k * (r + 1) - r ^ 2 - 2 * r : ℕ) : ℤ) -
        2 * (m * r : ℤ) - 2) := by
    have h12 : 1 ≤ (q - 1) * (q ^ 2 - q - 1) := by nlinarith
    have h4 : 4 ≤ (q - 1) * (q ^ 2 - q - 1) * q ^ 2 := by nlinarith
    exact h4.trans (mul_le_mul_of_nonneg_left hpow_ge (by linarith))
  have hterm1 :
      1 / ((q - 1) * (q ^ 2 - q - 1) *
        q ^ ((m * (r + 1) : ℤ) + ((m * r + k * (r + 1) - r ^ 2 - 2 * r : ℕ) : ℤ) -
          2 * (m * r : ℤ) - 2)) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) hden_ge
  have hterm2 : q ^ 2 / (q ^ 2 - q - 1) ≤ 4 :=
    (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  linarith

private lemma bound_real_511_rhs {q : ℝ} (hq : 2 ≤ q) {m k r : ℕ} (hm : r + 2 ≤ m)
    (hr : 1 ≤ r) (hrk : r + 1 ≤ k) :
    55 / 8 <
      q ^ (-((m * r : ℤ) * ((m : ℤ) + ((m * r + k * (r + 1) - r ^ 2 - 2 * r : ℕ) : ℤ)))) *
        (q ^ (m * ((m * r + k * (r + 1) - r ^ 2 - 2 * r) - k) * (r + 1)) *
          qDelta (q ^ m) (r + 1) (r + 1)) := by
  set n := m * r + k * (r + 1) - r ^ 2 - 2 * r
  have hm3 : 3 ≤ m := by omega
  have hqm8 : (8 : ℝ) ≤ q ^ m := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm3
      _ ≤ q ^ m := pow_le_pow_left₀ (by norm_num) hq m
  have ha1 : 1 < q ^ m := by linarith
  have ha0 : 0 < q ^ m := by linarith
  have hq0 : 0 < q := by linarith
  have hkn : k ≤ n := by
    zify
    rw [show (n : ℤ) = ((m * r + k * (r + 1) - r ^ 2 - 2 * r : ℕ) : ℤ) from rfl,
      natCast_quad_length m k r hrk]
    have hkr : (r : ℤ) + 1 ≤ k := by exact_mod_cast hrk
    have hmZ : (r : ℤ) + 2 ≤ m := by exact_mod_cast hm
    nlinarith
  have hexp :
      -((m * r : ℤ) * ((m : ℤ) + n)) +
          ((m * (n - k) * (r + 1) : ℕ) : ℤ) + ((m * ((r + 1) * (r + 1)) : ℕ) : ℤ) =
        (m : ℤ) := by
    have hnZ : (n : ℤ) = (m : ℤ) * r + k * (r + 1) - r ^ 2 - 2 * r :=
      natCast_quad_length m k r hrk
    have hnkZ : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := by omega
    push_cast
    rw [hnkZ, hnZ]
    ring
  have hmul_pow :
      q ^ (-((m * r : ℤ) * ((m : ℤ) + n))) *
          (q ^ (m * (n - k) * (r + 1)) * (q ^ m) ^ ((r + 1) * (r + 1))) =
        q ^ m := by
    rw [← pow_mul q m ((r + 1) * (r + 1)), ← zpow_natCast q (m * (n - k) * (r + 1)),
      ← zpow_natCast q (m * ((r + 1) * (r + 1))), ← mul_assoc,
      ← zpow_add₀ hq0.ne', ← zpow_add₀ hq0.ne', hexp, zpow_natCast]
  rw [qDelta_self_eq_pow_mul_prod ha1 (r + 1)]
  calc (55 : ℝ) / 8
      ≤ q ^ m - 1 - (q ^ m)⁻¹ := by
        have hinv_le : (q ^ m)⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hqm8
        linarith
    _ = q ^ m * (1 - (q ^ m)⁻¹ - (q ^ m) ^ (-2 : ℤ)) := by
        rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
        field_simp [ha0.ne']
    _ < q ^ m * ∏ i ∈ Finset.Icc 1 (r + 1), (1 - (q ^ m) ^ (-(i : ℤ))) := by
        refine mul_lt_mul_of_pos_left ?_ ha0
        have hweier := one_sub_inv_sub_lt_prod_one_sub_zpow ha1 (r + 1)
        exact hweier.1.trans hweier.2
    _ = q ^ (-((m * r : ℤ) * ((m : ℤ) + n))) *
          (q ^ (m * (n - k) * (r + 1)) *
            ((q ^ m) ^ ((r + 1) * (r + 1)) *
              ∏ i ∈ Finset.Icc 1 (r + 1), (1 - (q ^ m) ^ (-(i : ℤ))))) := by
        conv_rhs =>
          rw [← mul_assoc (q ^ (m * (n - k) * (r + 1))), ← mul_assoc, hmul_pow]

private lemma exists_isRankMinimalCode_of_ge_add_two {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] [Finite F] {k r : ℕ} (hr : 1 ≤ r) (hrk : r + 1 ≤ k)
    (hm : r + 2 ≤ Module.finrank F E) :
    ∃ C : Submodule E (Fin (Module.finrank F E * r + k * (r + 1) - r ^ 2 - 2 * r) → E),
      Module.finrank E C = k ∧ RankMetric.IsRankMinimalCode F C r := by
  let _ : Fintype F := Fintype.ofFinite F
  have _ : Finite E := Module.finite_of_finite F
  cases nonempty_fintype E
  classical
  set q := Fintype.card F
  set m := Module.finrank F E
  set n := m * r + k * (r + 1) - r ^ 2 - 2 * r
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hq1 : (1 : ℝ) < (q : ℝ) := by linarith
  have hm3 : 3 ≤ m := by omega
  have hkn : k ≤ n := by
    zify
    rw [show (n : ℤ) = ((m * r + k * (r + 1) - r ^ 2 - 2 * r : ℕ) : ℤ) from rfl,
      natCast_quad_length m k r hrk]
    have hkr : (r : ℤ) + 1 ≤ k := by exact_mod_cast hrk
    have hmZ : (r : ℤ) + 2 ≤ m := by exact_mod_cast hm
    nlinarith
  have hmr_le_n : m * r ≤ n := by
    zify
    rw [show (n : ℤ) = ((m * r + k * (r + 1) - r ^ 2 - 2 * r : ℕ) : ℤ) from rfl,
      natCast_quad_length m k r hrk]
    have hkr : (r : ℤ) + 1 ≤ k := by exact_mod_cast hrk
    nlinarith
  have ha_sqrt : (1 + Real.sqrt 5) / 2 < (q : ℝ) := by
    have hsqrt : Real.sqrt 5 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hprop22 := zpow_mul_sum_qDelta_mul_realQBinom_lt ha_sqrt
    (m := m * (r + 1)) (n := n) (h := m * r)
    (Nat.mul_pos (by omega) hr) (le_min (Nat.mul_le_mul_left m (Nat.le_succ r)) hmr_le_n)
  have hexp_lhs :
      -((↑(m * r) : ℤ) * (↑(m * (r + 1)) + ↑n - ↑(m * r))) =
        -((m * r : ℤ) * ((m : ℤ) + n)) := by
    push_cast
    ring
  have hexp_rhs :
      (↑(m * (r + 1)) : ℤ) + ↑n - 2 * ↑(m * r) - 2 =
        (m * (r + 1) : ℤ) + ((m * r + k * (r + 1) - r ^ 2 - 2 * r : ℕ) : ℤ) -
          2 * (m * r : ℤ) - 2 := by
    push_cast
    rfl
  rw [hexp_lhs, hexp_rhs] at hprop22
  have h511_scaled :
      (q : ℝ) ^ (-((m * r : ℤ) * ((m : ℤ) + n))) *
          (∑ i ∈ Finset.Icc 0 (m * r),
            qDelta q (m * (r + 1)) i * Real.realQBinom q n i) <
        (q : ℝ) ^ (-((m * r : ℤ) * ((m : ℤ) + n))) *
          ((q : ℝ) ^ (m * (n - k) * (r + 1)) * qDelta ((q : ℝ) ^ m) (r + 1) (r + 1)) := by
    have hIcc_eq : Finset.Icc 0 (m * r) = Finset.range (m * r + 1) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_range]
      omega
    rw [hIcc_eq]
    have hlt1 := hprop22.trans_le (bound_real_511_lhs hq2 hm3 hrk)
    have hlt2 : (17 : ℝ) / 4 < 55 / 8 := by norm_num
    exact (hlt1.trans hlt2).trans (bound_real_511_rhs hq2 hm hr hrk)
  have h511 :
      ∑ i ∈ Finset.Icc 0 (m * r), qDelta q (m * (r + 1)) i * Real.realQBinom q n i <
        (q : ℝ) ^ (m * (n - k) * (r + 1)) * qDelta ((q : ℝ) ^ m) (r + 1) (r + 1) :=
    lt_of_mul_lt_mul_left h511_scaled (zpow_pos hq0 _).le
  have hlem26 := sum_qDelta_mul_realQBinom_eq_pow (F := F) (m * (r + 1)) n
  have hsplit :
      ∑ i ∈ Finset.Icc 0 (m * (r + 1)), qDelta q (m * (r + 1)) i * Real.realQBinom q n i =
        (∑ i ∈ Finset.Icc 0 (m * r), qDelta q (m * (r + 1)) i * Real.realQBinom q n i) +
          ∑ i ∈ Finset.Icc (m * r + 1) (m * (r + 1)),
            qDelta q (m * (r + 1)) i * Real.realQBinom q n i := by
    have hdisj : Disjoint (Finset.Icc 0 (m * r)) (Finset.Icc (m * r + 1) (m * (r + 1))) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        rw [Finset.mem_Icc] at hx1 hx2
        omega
    have hm_le : m * r ≤ m * (r + 1) := Nat.mul_le_mul_left m (Nat.le_succ r)
    have hunion :
        Finset.Icc 0 (m * r) ∪ Finset.Icc (m * r + 1) (m * (r + 1)) =
          Finset.Icc 0 (m * (r + 1)) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    rw [← hunion, Finset.sum_union hdisj]
  have hqm1 : 1 < (q : ℝ) ^ m := one_lt_pow₀ hq1 (by omega)
  have hqdelta_lt :
      qDelta ((q : ℝ) ^ m) n (r + 1) < (q : ℝ) ^ (m * (r + 1) * n) := by
    have hlt := qDelta_lt_pow hqm1 (n := n) (Nat.succ_pos r)
    rwa [← pow_mul, show m * (n * r.succ) = m * (r + 1) * n by
      rw [Nat.succ_eq_add_one]; ring] at hlt
  have hlhs_512 :
      qDelta ((q : ℝ) ^ m) n (r + 1) -
          ∑ i ∈ Finset.Icc (m * r + 1) (m * (r + 1)),
            qDelta q (m * (r + 1)) i * Real.realQBinom q n i <
        ∑ i ∈ Finset.Icc 0 (m * r), qDelta q (m * (r + 1)) i * Real.realQBinom q n i := by
    linarith [hlem26, hsplit, hqdelta_lt]
  have hrhs_prod :
      (q : ℝ) ^ (m * (n - k) * (r + 1)) ≤
        ∏ i ∈ Finset.Icc (k - r) k,
          (((q : ℝ) ^ m) ^ (i + n - k) - 1) / (((q : ℝ) ^ m) ^ i - 1) := by
    have hcard : (Finset.Icc (k - r) k).card = r + 1 := by
      rw [Nat.card_Icc]
      omega
    have hpow_eq :
        (q : ℝ) ^ (m * (n - k) * (r + 1)) =
          ∏ _i ∈ Finset.Icc (k - r) k, ((q : ℝ) ^ m) ^ (n - k) := by
      rw [Finset.prod_const, hcard, ← pow_mul, ← pow_mul, mul_assoc]
    rw [hpow_eq]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (zero_lt_one.trans hqm1).le _) fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hi1 : 1 ≤ i := by omega
    have hden_pos : 0 < ((q : ℝ) ^ m) ^ i - 1 :=
      sub_pos.mpr (one_lt_pow₀ hqm1 (Nat.ne_of_gt hi1))
    rw [le_div_iff₀ hden_pos]
    have hexp_i : n - k + i = i + n - k := by omega
    have h1_le : (1 : ℝ) ≤ ((q : ℝ) ^ m) ^ (n - k) := one_le_pow₀ hqm1.le
    calc ((q : ℝ) ^ m) ^ (n - k) * (((q : ℝ) ^ m) ^ i - 1)
        = ((q : ℝ) ^ m) ^ (n - k + i) - ((q : ℝ) ^ m) ^ (n - k) := by rw [mul_sub, mul_one, pow_add]
      _ = ((q : ℝ) ^ m) ^ (i + n - k) - ((q : ℝ) ^ m) ^ (n - k) := by rw [hexp_i]
      _ ≤ ((q : ℝ) ^ m) ^ (i + n - k) - 1 := sub_le_sub_left h1_le _
  have hden_pos : 0 < qDelta ((q : ℝ) ^ m) (r + 1) (r + 1) :=
    qDelta_pos hqm1 le_rfl
  have hrhs_512 :
      (q : ℝ) ^ (m * (n - k) * (r + 1)) * qDelta ((q : ℝ) ^ m) (r + 1) (r + 1) ≤
        (∏ i ∈ Finset.Icc (k - r) k,
          (((q : ℝ) ^ m) ^ (i + n - k) - 1) / (((q : ℝ) ^ m) ^ i - 1)) *
          qDelta ((q : ℝ) ^ m) (r + 1) (r + 1) :=
    mul_le_mul_of_nonneg_right hrhs_prod hden_pos.le
  have h512 :
      qDelta ((q : ℝ) ^ m) n (r + 1) -
          ∑ i ∈ Finset.Icc (m * r + 1) (m * (r + 1)),
            qDelta q (m * (r + 1)) i * Real.realQBinom q n i <
        (∏ i ∈ Finset.Icc (k - r) k,
          (((q : ℝ) ^ m) ^ (i + n - k) - 1) / (((q : ℝ) ^ m) ^ i - 1)) *
          qDelta ((q : ℝ) ^ m) (r + 1) (r + 1) :=
    hlhs_512.trans (h511.trans_le hrhs_512)
  have hdiv := (div_lt_iff₀ hden_pos).mpr h512
  rw [sub_div, qDelta_div_qDelta_self_eq_realQBinom hqm1 (by omega)] at hdiv
  have hE_cast : (Fintype.card E : ℝ) = (q : ℝ) ^ m := by
    rw [Module.card_eq_pow_finrank (K := F) (V := E), Nat.cast_pow]
  have htot :
      (Nat.card {C : Submodule E (Fin n → E) // Module.finrank E C = r + 1} : ℝ) =
        Real.realQBinom ((q : ℝ) ^ m) n (r + 1) := by
    rw [natCard_finrank_eq_realQBinom (F := E) n (r + 1), hE_cast]
  have hmin := natCard_isRankMinimalCode_succ (F := F) (E := E) n r
  have hnonmin_eq :
      (LatticeSupport.nonMinimalCount (R := E)
          (LatticeSupport.hasLatticeLength_submodule_fin_fun F n)
          (_root_.RankMetric.rowSupport F E) (r + 1) r : ℝ) =
        (Nat.card {C : Submodule E (Fin n → E) // Module.finrank E C = r + 1} : ℝ) -
          (Nat.card {C : Submodule E (Fin n → E) //
            Module.finrank E C = r + 1 ∧ RankMetric.IsRankMinimalCode F C r} : ℝ) := by
    rw [LatticeSupport.nonMinimalCount_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype]
    have hsplit_card :
        (Finset.univ.filter (fun C : Submodule E (Fin n → E) ↦ Module.finrank E C = r + 1)).card =
          (Finset.univ.filter (fun C : Submodule E (Fin n → E) ↦
            Module.finrank E C = r + 1 ∧ RankMetric.IsRankMinimalCode F C r)).card +
          (Finset.univ.filter (fun C : Submodule E (Fin n → E) ↦
            Module.finrank E C = r + 1 ∧
              ¬ LatticeSupport.IsSigmaMinimalCode
                (LatticeSupport.hasLatticeLength_submodule_fin_fun F n)
                (_root_.RankMetric.rowSupport F E) C r)).card := by
      have hcongr :
          Finset.univ.filter (fun C : Submodule E (Fin n → E) ↦
              Module.finrank E C = r + 1 ∧
                ¬ LatticeSupport.IsSigmaMinimalCode
                  (LatticeSupport.hasLatticeLength_submodule_fin_fun F n)
                  (_root_.RankMetric.rowSupport F E) C r) =
            Finset.univ.filter (fun C : Submodule E (Fin n → E) ↦
              Module.finrank E C = r + 1 ∧ ¬ RankMetric.IsRankMinimalCode F C r) := by
        ext C
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          LatticeSupport.isSigmaMinimalCode_rowSupport_iff]
      rw [hcongr]
      have hdisj : Disjoint
          (Finset.univ.filter (fun C : Submodule E (Fin n → E) ↦
            Module.finrank E C = r + 1 ∧ RankMetric.IsRankMinimalCode F C r))
          (Finset.univ.filter (fun C : Submodule E (Fin n → E) ↦
            Module.finrank E C = r + 1 ∧ ¬ RankMetric.IsRankMinimalCode F C r)) :=
        Finset.disjoint_left.mpr fun C h1 h2 ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact h2.2 h1.2
      have hunion :
          Finset.univ.filter (fun C : Submodule E (Fin n → E) ↦
              Module.finrank E C = r + 1 ∧ RankMetric.IsRankMinimalCode F C r) ∪
            Finset.univ.filter (fun C : Submodule E (Fin n → E) ↦
              Module.finrank E C = r + 1 ∧ ¬ RankMetric.IsRankMinimalCode F C r) =
            Finset.univ.filter (fun C : Submodule E (Fin n → E) ↦ Module.finrank E C = r + 1) := by
        ext C
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hsub_nat :
        (Finset.univ.filter (fun C : Submodule E (Fin n → E) ↦
            Module.finrank E C = r + 1 ∧
              ¬ LatticeSupport.IsSigmaMinimalCode
                (LatticeSupport.hasLatticeLength_submodule_fin_fun F n)
                (_root_.RankMetric.rowSupport F E) C r)).card =
          (Finset.univ.filter (fun C : Submodule E (Fin n → E) ↦
              Module.finrank E C = r + 1)).card -
            (Finset.univ.filter (fun C : Submodule E (Fin n → E) ↦
              Module.finrank E C = r + 1 ∧ RankMetric.IsRankMinimalCode F C r)).card := by
      omega
    have hle_nat :
        (Finset.univ.filter (fun C : Submodule E (Fin n → E) ↦
            Module.finrank E C = r + 1 ∧ RankMetric.IsRankMinimalCode F C r)).card ≤
          (Finset.univ.filter (fun C : Submodule E (Fin n → E) ↦
            Module.finrank E C = r + 1)).card := by
      omega
    rw [hsub_nat, Nat.cast_sub hle_nat]
  have hlt_thm34 :
      (LatticeSupport.nonMinimalCount (R := E)
          (LatticeSupport.hasLatticeLength_submodule_fin_fun F n)
          (_root_.RankMetric.rowSupport F E) (r + 1) r : ℝ) <
        ∏ i ∈ Finset.Icc (k - (r + 1) + 1) k,
          (((Fintype.card E : ℝ) ^ (i + n - k) - 1) / ((Fintype.card E : ℝ) ^ i - 1)) := by
    rw [hnonmin_eq, htot, hmin, show k - (r + 1) + 1 = k - r by omega]
    simpa only [hE_cast] using hdiv
  obtain ⟨C, hCk, hCmin⟩ := LatticeSupport.exists_isSigmaMinimalCode_of_nonMinimalCount_lt
    (LatticeSupport.hasLatticeLength_submodule_fin_fun F n)
    (Module.finrank_fin_fun E)
    (LatticeSupport.isSublinearSupport_rowSupport F E n)
    (fun y ↦ LatticeSupport.finrank_supportSubmodule_rowSupport (F := F) (E := E) y)
    le_rfl hrk hkn hlt_thm34
  exact ⟨C, hCk, (LatticeSupport.isSigmaMinimalCode_rowSupport_iff C r).mp hCmin⟩

/-- **Theorem 5.4 (minimal-length upper bound)**: over a finite field extension `E / F` with
`[E : F] = m`, for any `r + 1 ≤ k`,
`minCuttingBlockingDim F E k r ≤ m * r + k * (r + 1) - r ^ 2 - 2 * r`. -/
theorem minCuttingBlockingDim_le_quadratic {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [Finite F] {k r : ℕ} (hrk : r + 1 ≤ k) :
    minCuttingBlockingDim F E k r ≤
      Module.finrank F E * r + k * (r + 1) - r ^ 2 - 2 * r := by
  set m := Module.finrank F E
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [minCuttingBlockingDim_zero (by omega)]
    simp
  · rcases le_or_gt m (r + 1) with hmr | hm
    · rw [minCuttingBlockingDim_eq_of_le_add_one hmr hrk]
      zify [show 1 ≤ k by omega]
      rw [show m = Module.finrank F E from rfl] at hmr ⊢
      rw [natCast_quad_length (Module.finrank F E) k r hrk]
      have hkr : (r : ℤ) + 1 ≤ k := by exact_mod_cast hrk
      have hmrZ : (Module.finrank F E : ℤ) ≤ r + 1 := by exact_mod_cast hmr
      nlinarith
    · obtain ⟨C, hCk, hCmin⟩ := exists_isRankMinimalCode_of_ge_add_two hr hrk hm
      exact (minCuttingBlockingDim_le_rankWeight_of_isRankMinimalCode hrk hCk hCmin).trans
        (RankMetric.rankWeight_le_length _)

/-- **Theorem 5.4 (existence of codes)**: over a finite field extension `E / F` with
`[E : F] = m`, for any `r + 1 ≤ k`, there exists an
`[m * r + k * (r + 1) - r ^ 2 - 2 * r, k]` `r`-minimal rank-metric code over `E / F`. -/
theorem exists_isRankMinimalCode_of_length_eq {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [Finite F] {k r : ℕ} (hrk : r + 1 ≤ k) :
    ∃ C : Submodule E (Fin (Module.finrank F E * r + k * (r + 1) - r ^ 2 - 2 * r) → E),
      Module.finrank E C = k ∧ RankMetric.IsRankMinimalCode F C r :=
  exists_isRankMinimalCode_of_minCuttingBlockingDim_le hrk
    (minCuttingBlockingDim_le_quadratic hrk)

/-- **Corollary 5.4(1)**: over a finite field extension `E / F` with `[E : F] = m`, for any
`2 ≤ k`, `minCuttingBlockingDim F E k 1 ≤ m + 2 * k - 3`. -/
theorem minCuttingBlockingDim_one_le {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [Finite F] {k : ℕ} (hk : 2 ≤ k) :
    minCuttingBlockingDim F E k 1 ≤ Module.finrank F E + 2 * k - 3 := by
  have h := minCuttingBlockingDim_le_quadratic (F := F) (E := E) (k := k) (r := 1) hk
  have heq : Module.finrank F E * 1 + k * (1 + 1) - 1 ^ 2 - 2 * 1 =
      Module.finrank F E + 2 * k - 3 := by
    omega
  exact heq ▸ h

end Theorem5_4_And_Corollary5_4

end Papers.arxiv_2408_15592
