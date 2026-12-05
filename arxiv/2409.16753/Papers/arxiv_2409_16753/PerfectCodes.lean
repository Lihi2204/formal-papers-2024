module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Usman Mushrraf, "Perfect Hermitian rank-metric codes", arXiv:2409.16753 (v1),
https://arxiv.org/abs/2409.16753v1. Original paper copyright (c) 2025 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.LinearAlgebra.SesquilinearForm.SigmaHermitian
public import Papers.arxiv_2409_16753.Defs

import Mathlib.LinearAlgebra.Matrix.Rank
import Papers.arxiv_2409_16753.SphereBounds

/-!
# Sphere-Packing Bound and Non-Existence of Non-Trivial Perfect Codes (`arXiv:2409.16753`)

This module formalizes all results of Section 3 from Usman Mushrraf,
*"Perfect Hermitian rank-metric codes"* (`arXiv:2409.16753v1`), classifying perfect Hermitian
rank-metric codes `C ⊆ H_n(q^2)`:

1. **Sphere-packing bound (Theorem 3.1)**: for every Hermitian rank-metric code `C ⊆ H_n(q^2)`
   with minimum rank distance `d` and `t = (d - 1) / 2`, `|C| * B_t ≤ q ^ (n ^ 2)`
   (`spherePacking_bound`).
2. **Perfect Hermitian rank-metric codes (Definition 3.2)**: `IsPerfectCode C`
   (`|C| * B_t = q^(n^2)`), together with triviality of `⊤` (`isPerfectCode_top`) and
   non-perfection of `⊥` for `n ≥ 1` (`not_isPerfectCode_bot`).
3. **Small-radius obstructions**: no Hermitian rank-metric
   code with `(d - 1) / 2 = 1` or `(d - 1) / 2 = 2` is perfect (`not_isPerfectCode_of_t_eq_one`,
   `not_isPerfectCode_of_t_eq_two`).
4. **Main classification theorem**: there are no non-trivial perfect
   Hermitian rank-metric codes (`not_isPerfectCode_of_ne_top`, `isPerfectCode_iff_eq_top`).

## Main declarations

* `Papers.arxiv_2409_16753.disjoint_ball_of_ne`,
  `Papers.arxiv_2409_16753.spherePacking_bound`: pairwise disjointness of radius-`t` balls around
  codewords and the sphere-packing inequality
  `Nat.card C * ballCard σ n ((minRankDist C - 1) / 2) ≤ Matrix.fixedFieldCard σ ^ (n ^ 2)`.
* `Papers.arxiv_2409_16753.IsPerfectCode`, `Papers.arxiv_2409_16753.isPerfectCode_iff`,
  `Papers.arxiv_2409_16753.isPerfectCode_iff_forall_exists_rankDist_le`,
  `Papers.arxiv_2409_16753.isPerfectCode_iff_forall_existsUnique_rankDist_le`: definition of
  perfect Hermitian rank-metric codes and equivalences with covering radius `≤ (d - 1) / 2` and
  unique ball partitioning.
* `Papers.arxiv_2409_16753.minRankDist_top_of_pos`,
  `Papers.arxiv_2409_16753.isHermitianMRD_top`,
  `Papers.arxiv_2409_16753.isPerfectCode_top`,
  `Papers.arxiv_2409_16753.not_isPerfectCode_bot`:
  trivial code behavior at `⊤` and `⊥`.
* `Papers.arxiv_2409_16753.not_isPerfectCode_of_t_eq_one`: non-existence for `(d - 1) / 2 = 1`.
* `Papers.arxiv_2409_16753.not_isPerfectCode_of_t_eq_two`: non-existence for `(d - 1) / 2 = 2`.
* `Papers.arxiv_2409_16753.isPerfectCode_iff_eq_top`,
  `Papers.arxiv_2409_16753.not_isPerfectCode_of_ne_top`: complete classification of perfect
  Hermitian rank-metric codes.

## Source correspondence

* `main.tex` (`arXiv:2409.16753v1`, Section 3 & covering remarks):
  * Covering characterization (lines 138, 320) & Definition 3.2 (lines 255–257): `IsPerfectCode`,
    `isPerfectCode_iff`, `isPerfectCode_iff_forall_exists_rankDist_le`,
    `isPerfectCode_iff_forall_existsUnique_rankDist_le`.
  * Theorem 3.1 (Sphere-packing bound, lines 243–254): `disjoint_ball_of_ne`,
    `spherePacking_bound`.
  * Lemma 3.3 (, lines 259–273): `not_isPerfectCode_of_t_eq_one`.
  * Lemma 3.4 (, lines 276–297): `not_isPerfectCode_of_t_eq_two`.
  * Theorem 3.5 (, lines 299–316): `isPerfectCode_iff_eq_top`,
    `not_isPerfectCode_of_ne_top`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16753

open scoped Matrix BigOperators

section PerfectHermitianCodes

variable {E : Type*} [Field E]

/-- Error-correcting balls of radius `(minRankDist C - 1) / 2` centered at distinct codewords
`c₁, c₂ ∈ C` are disjoint. -/
theorem disjoint_ball_of_ne [Finite E] {σ : E →+* E} {n : ℕ} {C : HermitianCode σ n}
    {c₁ c₂ : Matrix.hermitianSubmodule σ (Fin n)} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (hne : c₁ ≠ c₂) :
    Disjoint (ball σ n c₁ ((minRankDist C - 1) / 2))
      (ball σ n c₂ ((minRankDist C - 1) / 2)) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_ball_iff] at hx₁ hx₂
  have hC : C ≠ ⊥ := by
    rintro rfl
    rw [Submodule.mem_bot] at hc₁ hc₂
    exact hne (hc₁.trans hc₂.symm)
  have hd1 : 1 ≤ minRankDist C := one_le_minRankDist_of_ne_bot hC
  have hdist : minRankDist C ≤ rankDist c₁.1 c₂.1 := minRankDist_le_rankDist hc₁ hc₂ hne
  have htri : rankDist c₁.1 c₂.1 ≤ rankDist c₁.1 x.1 + rankDist x.1 c₂.1 :=
    rankDist_triangle c₁.1 x.1 c₂.1
  rw [rankDist_symm x.1 c₂.1] at htri
  omega

private lemma card_biUnion_ball_eq [Finite E] {σ : E →+* E} {n : ℕ} (C : HermitianCode σ n)
    [Fintype (Matrix.hermitianSubmodule σ (Fin n))] [DecidablePred (· ∈ C)]
    [DecidableEq (Matrix.hermitianSubmodule σ (Fin n))] :
    ((Finset.univ.filter (· ∈ C)).biUnion fun c ↦
        ball σ n c ((minRankDist C - 1) / 2)).card =
      Nat.card C * ballCard σ n ((minRankDist C - 1) / 2) := by
  set t := (minRankDist C - 1) / 2
  let s : Finset (Matrix.hermitianSubmodule σ (Fin n)) := Finset.univ.filter (· ∈ C)
  let _ : Fintype C := Fintype.ofFinite C
  have hs_card : s.card = Nat.card C := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype s (fun x ↦ Finset.mem_filter.trans
      (and_iff_right (Finset.mem_univ x)))]
  have hdisj : Set.PairwiseDisjoint (s : Set (Matrix.hermitianSubmodule σ (Fin n)))
      (fun c ↦ ball σ n c t) := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Finset.mem_coe, Finset.mem_filter] at hc₁ hc₂
    exact disjoint_ball_of_ne hc₁.2 hc₂.2 hne
  calc (s.biUnion fun c ↦ ball σ n c t).card
      = ∑ c ∈ s, (ball σ n c t).card := Finset.card_biUnion hdisj
    _ = ∑ _c ∈ s, ballCard σ n t := Finset.sum_congr rfl fun c _ ↦ card_ball_eq σ n c t
    _ = s.card * ballCard σ n t := by rw [Finset.sum_const, smul_eq_mul]
    _ = Nat.card C * ballCard σ n t := by rw [hs_card]

/-- **Sphere-packing bound**: for every Hermitian rank-metric code `C ⊆ H_n(q^2)` with minimum
distance `d` and error-correction capability `t = (d - 1) / 2`,
`Nat.card C * ballCard σ n t ≤ q ^ (n ^ 2)`. -/
theorem spherePacking_bound [Finite E] {σ : E →+* E}
    [FiniteField.IsQuadraticInvolution σ] {n : ℕ} (C : HermitianCode σ n) :
    Nat.card C * ballCard σ n ((minRankDist C - 1) / 2) ≤
      Matrix.fixedFieldCard σ ^ (n ^ 2) := by
  classical
  let _ : Fintype (Matrix.hermitianSubmodule σ (Fin n)) :=
    Fintype.ofFinite (Matrix.hermitianSubmodule σ (Fin n))
  calc Nat.card C * ballCard σ n ((minRankDist C - 1) / 2)
      = ((Finset.univ.filter (· ∈ C)).biUnion fun c ↦
          ball σ n c ((minRankDist C - 1) / 2)).card := (card_biUnion_ball_eq C).symm
    _ ≤ (Finset.univ : Finset (Matrix.hermitianSubmodule σ (Fin n))).card :=
        Finset.card_le_univ _
    _ = Nat.card (Matrix.hermitianSubmodule σ (Fin n)) :=
        Nat.card_eq_fintype_card.symm
    _ = Matrix.fixedFieldCard σ ^ (n ^ 2) := natCard_hermitianSubmodule n

/-- A Hermitian rank-metric code `C ⊆ H_n(q^2)` is **perfect** if it meets the sphere-packing
bound with equality: `Nat.card C * ballCard σ n ((minRankDist C - 1) / 2) = q ^ (n ^ 2)`. -/
def IsPerfectCode [Finite E] {σ : E →+* E} {n : ℕ} (C : HermitianCode σ n) : Prop :=
  Nat.card C * ballCard σ n ((minRankDist C - 1) / 2) = Matrix.fixedFieldCard σ ^ (n ^ 2)

/-- Definitional unfolding of `IsPerfectCode`. -/
@[simp, grind =]
theorem isPerfectCode_iff [Finite E] {σ : E →+* E} {n : ℕ} (C : HermitianCode σ n) :
    IsPerfectCode C ↔
      Nat.card C * ballCard σ n ((minRankDist C - 1) / 2) = Matrix.fixedFieldCard σ ^ (n ^ 2) :=
  Iff.rfl

/-- Covering characterization of perfect Hermitian rank-metric codes (`main.tex`, lines 138, 320):
`C` is perfect if and only if the balls of radius `(minRankDist C - 1) / 2` centered at codewords
cover `H_n(q^2)`. -/
theorem isPerfectCode_iff_forall_exists_rankDist_le [Finite E] {σ : E →+* E}
    [FiniteField.IsQuadraticInvolution σ] {n : ℕ} (C : HermitianCode σ n) :
    IsPerfectCode C ↔
      ∀ X : Matrix.hermitianSubmodule σ (Fin n),
        ∃ c ∈ C, rankDist c.1 X.1 ≤ (minRankDist C - 1) / 2 := by
  classical
  let _ : Fintype (Matrix.hermitianSubmodule σ (Fin n)) :=
    Fintype.ofFinite (Matrix.hermitianSubmodule σ (Fin n))
  set t := (minRankDist C - 1) / 2
  let U : Finset (Matrix.hermitianSubmodule σ (Fin n)) :=
    (Finset.univ.filter (· ∈ C)).biUnion fun c ↦ ball σ n c t
  have hU_card : U.card = Nat.card C * ballCard σ n t := card_biUnion_ball_eq C
  have huniv_card :
      (Finset.univ : Finset (Matrix.hermitianSubmodule σ (Fin n))).card =
        Matrix.fixedFieldCard σ ^ (n ^ 2) := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, natCard_hermitianSubmodule]
  rw [isPerfectCode_iff, ← hU_card, ← huniv_card]
  constructor
  · intro hcard X
    have hU_eq : U = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ U) (ge_of_eq hcard)
    have hmem : X ∈ U := hU_eq ▸ Finset.mem_univ X
    simpa only [U, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_ball_iff] using hmem
  · intro hcov
    have hU_eq : U = Finset.univ := by
      ext X
      simp only [U, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_ball_iff, iff_true]
      exact hcov X
    rw [hU_eq]

/-- Unique-decoding (ball-partition) characterization of perfect Hermitian rank-metric codes:
`C` is perfect if and only if every `X ∈ H_n(q^2)` lies within rank distance
`(minRankDist C - 1) / 2` of a unique codeword `c ∈ C`. -/
theorem isPerfectCode_iff_forall_existsUnique_rankDist_le [Finite E] {σ : E →+* E}
    [FiniteField.IsQuadraticInvolution σ] {n : ℕ} (C : HermitianCode σ n) :
    IsPerfectCode C ↔
      ∀ X : Matrix.hermitianSubmodule σ (Fin n),
        ∃! c : C, rankDist c.1.1 X.1 ≤ (minRankDist C - 1) / 2 := by
  rw [isPerfectCode_iff_forall_exists_rankDist_le]
  constructor
  · intro hcov X
    obtain ⟨c, hc, hdist⟩ := hcov X
    refine ⟨⟨c, hc⟩, hdist, fun ⟨c', hc'⟩ hdist' ↦ Subtype.ext ?_⟩
    by_contra hne
    have hdisj := disjoint_ball_of_ne hc' hc hne
    exact Finset.disjoint_left.mp hdisj
      ((mem_ball_iff σ n c' X _).mpr hdist')
      ((mem_ball_iff σ n c X _).mpr hdist)
  · intro huniq X
    obtain ⟨⟨c, hc⟩, hdist, _⟩ := huniq X
    exact ⟨c, hc, hdist⟩

/-- For `1 ≤ n`, the full Hermitian space `⊤ : HermitianCode σ n` has minimum rank distance `1`. -/
theorem minRankDist_top_of_pos (σ : E →+* E) {n : ℕ} (hn : 1 ≤ n) :
    minRankDist (⊤ : HermitianCode σ n) = 1 := by
  classical
  let i₀ : Fin n := ⟨0, hn⟩
  let u : Fin n → E := fun i ↦ if i = i₀ then 1 else 0
  have hu_herm : Matrix.IsSigmaHermitian σ (Matrix.vecMulVec u u) := by
    refine Matrix.IsSigmaHermitian.ext fun i j ↦ ?_
    simp only [Matrix.vecMulVec_apply, u]
    split_ifs with hi hj hj <;> simp_all
  let A₀ : Matrix.hermitianSubmodule σ (Fin n) := ⟨Matrix.vecMulVec u u, hu_herm⟩
  have hA₀_ne : A₀ ≠ 0 := by
    intro h
    have h0 := congr_fun (congr_fun (congr_arg Subtype.val h) i₀) i₀
    simp [A₀, Matrix.vecMulVec_apply, u] at h0
  have htop_ne : (⊤ : HermitianCode σ n) ≠ ⊥ := by
    intro hbot
    have hmem : A₀ ∈ (⊥ : HermitianCode σ n) := hbot ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hmem
    exact hA₀_ne hmem
  have h1 : 1 ≤ minRankDist (⊤ : HermitianCode σ n) := one_le_minRankDist_of_ne_bot htop_ne
  have h2 : minRankDist (⊤ : HermitianCode σ n) ≤ 1 := by
    exact (minRankDist_le_rank Submodule.mem_top hA₀_ne).trans
      (Matrix.rank_vecMulVec_le u u)
  omega

/-- The full Hermitian space `⊤ : HermitianCode σ n` is a Hermitian MRD code for every `n`. -/
theorem isHermitianMRD_top {σ : E →+* E} (hσ : Function.Involutive σ) (hne : σ ≠ RingHom.id E)
    (n : ℕ) :
    IsHermitianMRD (⊤ : HermitianCode σ n) := by
  rw [isHermitianMRD_iff, finrank_top, finrank_hermitianSubmodule hσ hne n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [minRankDist_top_of_pos σ hn, Nat.sub_add_cancel hn, sq]

/-- The whole space `⊤ : HermitianCode σ n` is trivially a perfect code for every `n`. -/
theorem isPerfectCode_top [Finite E] {σ : E →+* E}
    [hσ : FiniteField.IsQuadraticInvolution σ] (n : ℕ) :
    IsPerfectCode (⊤ : HermitianCode σ n) := by
  rw [isPerfectCode_iff, natCard_hermitianCode, finrank_top,
    finrank_hermitianSubmodule hσ.involutive hσ.ne_id n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ballCard_eq_of_le (Nat.zero_le _)]
    simp
  · rw [minRankDist_top_of_pos σ hn, Nat.sub_self, Nat.zero_div, ballCard_zero, mul_one]

/-- The zero code `⊥ : HermitianCode σ n` is not perfect whenever `1 ≤ n`. -/
theorem not_isPerfectCode_bot [Finite E] {σ : E →+* E}
    [hσ : FiniteField.IsQuadraticInvolution σ] {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsPerfectCode (⊥ : HermitianCode σ n) := by
  rw [isPerfectCode_iff, natCard_hermitianCode, finrank_bot, pow_zero, minRankDist_bot,
    Nat.zero_sub, Nat.zero_div, ballCard_zero, mul_one]
  have hq : 2 ≤ Matrix.fixedFieldCard σ :=
    @FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField E _ _ σ
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn
  have hpow : 2 ≤ Matrix.fixedFieldCard σ ^ (n ^ 2) :=
    le_trans (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hn2)
      (Nat.pow_le_pow_left hq (n ^ 2))
  omega

/-- No Hermitian rank-metric code with `(d - 1) / 2 = 1` is perfect. -/
theorem not_isPerfectCode_of_t_eq_one [Finite E] {σ : E →+* E}
    [hσ : FiniteField.IsQuadraticInvolution σ] {n : ℕ} {C : HermitianCode σ n}
    (ht : (minRankDist C - 1) / 2 = 1) : ¬ IsPerfectCode C := by
  intro hperf
  have hC : C ≠ ⊥ := by
    rintro rfl
    simp at ht
  have hdn : minRankDist C ≤ n := minRankDist_le_of_ne_bot hC
  have hd3 : 3 ≤ minRankDist C := by omega
  have hn3 : 3 ≤ n := hd3.trans hdn
  have hfin : Module.finrank (σ.eqLocusField (RingHom.id E)) C ≤ n * (n - 2) :=
    (finrank_le_mul_sub_add_one C).trans (Nat.mul_le_mul_left n (by omega))
  have hq_nat : 2 ≤ Matrix.fixedFieldCard σ :=
    @FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField E _ _ σ
  set q : ℚ := (Matrix.fixedFieldCard σ : ℚ)
  have hq : (2 : ℚ) ≤ q := Nat.cast_le.mpr hq_nat
  have hq_pos : 0 < q := by linarith
  have hcard_le : (Nat.card C : ℚ) ≤ q ^ (n * (n - 2)) := by
    rw [natCard_hermitianCode]
    have hpow : Matrix.fixedFieldCard σ ^ Module.finrank (σ.eqLocusField (RingHom.id E)) C ≤
        Matrix.fixedFieldCard σ ^ (n * (n - 2)) :=
      Nat.pow_le_pow_right (by omega) hfin
    simpa [q] using (Nat.cast_le (α := ℚ)).mpr hpow
  rw [isPerfectCode_iff, ht] at hperf
  have hperfQ : q ^ (n ^ 2) = (Nat.card C : ℚ) * (ballCard σ n 1 : ℚ) := by
    have h := congr_arg (Nat.cast (R := ℚ)) hperf.symm
    simpa [q] using h
  rw [ballCard_one_rat (by omega : 1 ≤ n)] at hperfQ
  have hn_split : n ^ 2 = n * (n - 2) + 2 * n := by
    zify [show 2 ≤ n by omega]
    ring
  have hq_split : q ^ (n ^ 2) = q ^ (n * (n - 2)) * q ^ (2 * n) := by
    rw [hn_split, pow_add]
  have hball_pos : 0 < 1 + (q ^ (2 * n) - 1) / (q + 1) := by
    have h1 : (1 : ℚ) ≤ q ^ (2 * n) := one_le_pow₀ (by linarith)
    have h2 : 0 ≤ (q ^ (2 * n) - 1) / (q + 1) := div_nonneg (by linarith) (by linarith)
    linarith
  have hle1 : q ^ (n * (n - 2)) * q ^ (2 * n) ≤
      q ^ (n * (n - 2)) * (1 + (q ^ (2 * n) - 1) / (q + 1)) := by
    rw [← hq_split, hperfQ]
    exact mul_le_mul_of_nonneg_right hcard_le hball_pos.le
  have hle2 : q ^ (2 * n) ≤ 1 + (q ^ (2 * n) - 1) / (q + 1) :=
    le_of_mul_le_mul_left hle1 (pow_pos hq_pos _)
  have hq2n_gt : 1 < q ^ (2 * n) :=
    one_lt_pow₀ (by linarith : 1 < q) (by omega : 2 * n ≠ 0)
  have hmul_le : (q ^ (2 * n) - 1) * (q + 1) ≤ q ^ (2 * n) - 1 :=
    (le_div_iff₀ (by linarith : 0 < q + 1)).mp (by linarith)
  nlinarith

/-- No Hermitian rank-metric code with `(d - 1) / 2 = 2` is perfect. -/
theorem not_isPerfectCode_of_t_eq_two [Finite E] {σ : E →+* E}
    [hσ : FiniteField.IsQuadraticInvolution σ] {n : ℕ} {C : HermitianCode σ n}
    (ht : (minRankDist C - 1) / 2 = 2) : ¬ IsPerfectCode C := by
  intro hperf
  have hC : C ≠ ⊥ := by
    rintro rfl
    simp at ht
  have hdn : minRankDist C ≤ n := minRankDist_le_of_ne_bot hC
  have hd5 : 5 ≤ minRankDist C := by omega
  have hn5 : 5 ≤ n := hd5.trans hdn
  have hfin : Module.finrank (σ.eqLocusField (RingHom.id E)) C ≤ n * (n - 4) :=
    (finrank_le_mul_sub_add_one C).trans (Nat.mul_le_mul_left n (by omega))
  have hq_nat : 2 ≤ Matrix.fixedFieldCard σ :=
    @FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField E _ _ σ
  set q : ℚ := (Matrix.fixedFieldCard σ : ℚ)
  have hq : (2 : ℚ) ≤ q := Nat.cast_le.mpr hq_nat
  have hq_pos : 0 < q := by linarith
  have hcard_le : (Nat.card C : ℚ) ≤ q ^ (n * (n - 4)) := by
    rw [natCard_hermitianCode]
    have hpow : Matrix.fixedFieldCard σ ^ Module.finrank (σ.eqLocusField (RingHom.id E)) C ≤
        Matrix.fixedFieldCard σ ^ (n * (n - 4)) :=
      Nat.pow_le_pow_right (by omega) hfin
    simpa [q] using (Nat.cast_le (α := ℚ)).mpr hpow
  rw [isPerfectCode_iff, ht] at hperf
  have hperfQ : q ^ (n ^ 2) = (Nat.card C : ℚ) * (ballCard σ n 2 : ℚ) := by
    have h := congr_arg (Nat.cast (R := ℚ)) hperf.symm
    simpa [q] using h
  have hn_split : n ^ 2 = n * (n - 4) + 4 * n := by
    zify [show 4 ≤ n by omega]
    ring
  have hq_split : q ^ (n ^ 2) = q ^ (n * (n - 4)) * q ^ (4 * n) := by
    rw [hn_split, pow_add]
  set X : ℚ := q ^ (2 * n - 2)
  have hX_ge : 1 ≤ X := one_le_pow₀ (by linarith)
  have hq2n : q ^ (2 * n) = q ^ 2 * X := by
    dsimp only [X]
    rw [← pow_add, (by omega : 2 + (2 * n - 2) = 2 * n)]
  have hq4n : q ^ (4 * n) = q ^ 4 * X ^ 2 := by
    dsimp only [X]
    rw [← pow_mul, ← pow_add, (by omega : 4 + (2 * n - 2) * 2 = 4 * n)]
  have hball_ge : (1 : ℚ) ≤ (ballCard σ n 2 : ℚ) := by
    have hnat : 1 ≤ ballCard σ n 2 :=
      le_trans (Nat.one_le_pow _ _ (by omega)) (pow_le_ballCard (by omega : 2 ≤ n))
    exact_mod_cast hnat
  have hle1 : q ^ (n * (n - 4)) * q ^ (4 * n) ≤
      q ^ (n * (n - 4)) * (ballCard σ n 2 : ℚ) := by
    rw [← hq_split, hperfQ]
    exact mul_le_mul_of_nonneg_right hcard_le (by linarith)
  have hle2 : q ^ (4 * n) ≤ (ballCard σ n 2 : ℚ) :=
    le_of_mul_le_mul_left hle1 (pow_pos hq_pos _)
  rw [ballCard_two_rat (by omega : 2 ≤ n)] at hle2
  change q ^ (4 * n) ≤ 1 + (q ^ (2 * n) - 1) / (q + 1) +
    q * (q ^ (2 * n) - 1) * (X - 1) / ((q + 1) * (q ^ 2 - 1)) at hle2
  rw [hq2n, hq4n] at hle2
  have hden1 : q + 1 ≠ 0 := by linarith
  have hden2 : q ^ 2 - 1 ≠ 0 := by nlinarith
  have hden_pos : 0 < (q + 1) * (q ^ 2 - 1) := by nlinarith
  have hid :
      ((q + 1) * (q ^ 2 - 1)) * (q ^ 4 * X ^ 2 -
        (1 + (q ^ 2 * X - 1) / (q + 1) +
          q * (q ^ 2 * X - 1) * (X - 1) / ((q + 1) * (q ^ 2 - 1)))) =
      (q ^ 2 * X - 1) * (q * X * (q * (q + 1) * (q ^ 2 - 1) - 1) + q ^ 3) := by
    field_simp [hden1, hden2]
    ring
  have hdiff_le : q ^ 4 * X ^ 2 -
      (1 + (q ^ 2 * X - 1) / (q + 1) +
        q * (q ^ 2 * X - 1) * (X - 1) / ((q + 1) * (q ^ 2 - 1))) ≤ 0 := by
    linarith
  have hprod_le :
      (q ^ 2 * X - 1) * (q * X * (q * (q + 1) * (q ^ 2 - 1) - 1) + q ^ 3) ≤ 0 := by
    rw [← hid]
    exact mul_nonpos_of_nonneg_of_nonpos hden_pos.le hdiff_le
  have hf1 : 0 < q ^ 2 * X - 1 := by nlinarith
  have hf2 : 0 < q * (q + 1) * (q ^ 2 - 1) - 1 := by nlinarith
  have hf3 : 0 < q * X * (q * (q + 1) * (q ^ 2 - 1) - 1) + q ^ 3 := by positivity
  nlinarith

/-- Classification of perfect Hermitian rank-metric codes: a code `C ⊆ H_n(q^2)` is perfect if
and only if `C = ⊤`. -/
theorem isPerfectCode_iff_eq_top [Finite E] {σ : E →+* E}
    [hσ : FiniteField.IsQuadraticInvolution σ] {n : ℕ} (C : HermitianCode σ n) :
    IsPerfectCode C ↔ C = ⊤ := by
  constructor
  · intro hperf
    have hamb_dim : Module.finrank (σ.eqLocusField (RingHom.id E))
        (Matrix.hermitianSubmodule σ (Fin n)) = n ^ 2 :=
      finrank_hermitianSubmodule hσ.involutive hσ.ne_id n
    have hfin_le : Module.finrank (σ.eqLocusField (RingHom.id E)) C ≤ n ^ 2 :=
      hamb_dim ▸ Submodule.finrank_le C
    rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
    · have hn_eq : n = 0 := by omega
      subst hn_eq
      exact Submodule.eq_top_of_finrank_eq (by omega)
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hfin_le) with h0 | h1
      · have hbot : C = ⊥ := Submodule.finrank_eq_zero.mp h0
        subst hbot
        exact absurd hperf (not_isPerfectCode_bot (le_refl 1))
      · exact Submodule.eq_top_of_finrank_eq (h1.trans hamb_dim.symm)
    · by_cases hC : C = ⊥
      · subst hC
        exact absurd hperf (not_isPerfectCode_bot (by omega))
      set d := minRankDist C
      set t := (d - 1) / 2
      have hd1 : 1 ≤ d := one_le_minRankDist_of_ne_bot hC
      have hdn : d ≤ n := minRankDist_le_of_ne_bot hC
      have ht_le : t ≤ n := by omega
      have hq : 2 ≤ Matrix.fixedFieldCard σ :=
        @FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField E _ _ σ
      have hcard_le : Nat.card C ≤ Matrix.fixedFieldCard σ ^ (n * (n - d + 1)) := by
        rw [natCard_hermitianCode]
        exact Nat.pow_le_pow_right (by omega) (finrank_le_mul_sub_add_one C)
      have hpow_le : Matrix.fixedFieldCard σ ^ (n ^ 2) ≤
          Matrix.fixedFieldCard σ ^ (n * (n - d + 1) + t * (2 * n - t + 1) + 3) := by
        rw [isPerfectCode_iff] at hperf
        calc Matrix.fixedFieldCard σ ^ (n ^ 2)
            = Nat.card C * ballCard σ n t := hperf.symm
          _ ≤ Matrix.fixedFieldCard σ ^ (n * (n - d + 1)) *
                Matrix.fixedFieldCard σ ^ (t * (2 * n - t + 1) + 3) :=
              Nat.mul_le_mul hcard_le (ballCard_le_pow ht_le)
          _ = Matrix.fixedFieldCard σ ^ (n * (n - d + 1) + t * (2 * n - t + 1) + 3) := by
              rw [← pow_add, add_assoc]
      have hexp_le : n ^ 2 ≤ n * (n - d + 1) + t * (2 * n - t + 1) + 3 :=
        (Nat.pow_le_pow_iff_right (by omega : 1 < Matrix.fixedFieldCard σ)).mp hpow_le
      have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 := by
        rcases Nat.even_or_odd' d with ⟨k, hk | hk⟩
        · have hk1 : 1 ≤ k := by omega
          have hdt : d = 2 * t + 2 := by omega
          have hdn' : 2 * t + 2 ≤ n := by omega
          have h2nt : t ≤ 2 * n := by omega
          have hexpZ : (n : ℤ) ^ 2 ≤ (n : ℤ) * ((n : ℤ) - (2 * (t : ℤ) + 2) + 1) +
              (t : ℤ) * (2 * (n : ℤ) - (t : ℤ) + 1) + 3 := by
            rw [hdt] at hexp_le
            zify [hdn', h2nt] at hexp_le
            exact hexp_le
          have hnt_le : (n : ℤ) + (t : ℤ) ^ 2 ≤ (t : ℤ) + 3 := by nlinarith
          have ht2_le : (t : ℤ) ^ 2 ≤ (t : ℤ) + 1 := by
            have : (2 : ℤ) ≤ n := by exact_mod_cast hn2
            linarith
          rcases (by omega : t = 0 ∨ t = 1 ∨ 2 ≤ t) with h0 | h1 | h2
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · have : (2 : ℤ) ≤ t := by exact_mod_cast h2
            nlinarith
        · have hdt : d = 2 * t + 1 := by omega
          have hdn' : 2 * t + 1 ≤ n := by omega
          have h2nt : t ≤ 2 * n := by omega
          have hexpZ : (n : ℤ) ^ 2 ≤ (n : ℤ) * ((n : ℤ) - (2 * (t : ℤ) + 1) + 1) +
              (t : ℤ) * (2 * (n : ℤ) - (t : ℤ) + 1) + 3 := by
            rw [hdt] at hexp_le
            zify [hdn', h2nt] at hexp_le
            exact hexp_le
          have ht2_le : (t : ℤ) ^ 2 ≤ (t : ℤ) + 3 := by nlinarith
          rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t) with h0 | h1 | h2 | h3
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
          · have : (3 : ℤ) ≤ t := by exact_mod_cast h3
            nlinarith
      rcases ht_cases with ht0 | ht1 | ht2
      · change Nat.card C * ballCard σ n t = Matrix.fixedFieldCard σ ^ (n ^ 2) at hperf
        rw [ht0, ballCard_zero, mul_one, natCard_hermitianCode] at hperf
        have hfin_eq : Module.finrank (σ.eqLocusField (RingHom.id E)) C = n ^ 2 :=
          (Nat.pow_right_injective (by omega : 1 < Matrix.fixedFieldCard σ)).eq_iff.mp hperf
        exact Submodule.eq_top_of_finrank_eq (hfin_eq.trans hamb_dim.symm)
      · exact absurd hperf (not_isPerfectCode_of_t_eq_one ht1)
      · exact absurd hperf (not_isPerfectCode_of_t_eq_two ht2)
  · rintro rfl
    exact isPerfectCode_top n

/-- Non-existence of non-trivial perfect Hermitian rank-metric codes
(`C ≠ ⊤ → ¬ IsPerfectCode C`). -/
theorem not_isPerfectCode_of_ne_top [Finite E] {σ : E →+* E}
    [hσ : FiniteField.IsQuadraticInvolution σ] {n : ℕ} {C : HermitianCode σ n}
    (hC : C ≠ ⊤) : ¬ IsPerfectCode C :=
  fun hperf ↦ hC ((isPerfectCode_iff_eq_top C).mp hperf)

end PerfectHermitianCodes

end Papers.arxiv_2409_16753
