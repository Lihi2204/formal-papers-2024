module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakaria Derbazi, "On a connection between
   total positivity and Bernoulli stopping problems", arXiv:2411.07103,
   https://arxiv.org/abs/2411.07103. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SignRegularity.VariationDiminishing
public import Papers.arxiv_2411_07103.EmbeddedMarkovChain
public import Mathlib.Topology.Algebra.InfiniteSum.Order

import Mathlib.Data.ENat.Lattice
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Variation-Diminishing Transformations and Quasi-Unimodal Sequences

This module formalizes Section 2 and Lemma 3.13 of Zakaria Derbazi,
*"On a connection between total positivity and Bernoulli stopping problems"*
(`arXiv:2411.07103`), establishing the sign-change characterization of unimodal and
quasi-unimodal sequences on $\mathbb{N}_{\ge 1}$, supremum attainment for bounded nonnegative
sequences vanishing at infinity, Karlin's variation-diminishing and sign-pattern preservation
theorems for infinite sign-regular kernels, preservation of quasi-unimodality under
$\mathrm{TP}_3$ stochastic kernels, the $3 \times 3$
$\mathrm{TP}_2 \setminus \mathrm{TP}_3$ counterexample, and preservation of quasi-unimodality
by the $n$-step transition kernel of the embedded Bernoulli Markov chain.

## Main declarations

- `Papers.arxiv_2411_07103.seqSignChanges`: weak sign-variation count
  $S(u) \in \mathbb{N}\cup\{\infty\}$ on indices $k \ge 1$.
- `Papers.arxiv_2411_07103.HasMinusPlusMinusSignChanges`,
  `Papers.arxiv_2411_07103.hasMinusPlusMinusSignChanges_iff_not_plusMinusPlus`: $S(u) \le 2$ with
  pattern $(-, +, -)$ at $S(u) = 2$, equivalently no $(+, -, +)$ triple $1 \le i < j < k$.
- `Papers.arxiv_2411_07103.IsUnimodalSeq`, `Papers.arxiv_2411_07103.IsUnimodalOnIcc`,
  `AttainsSupremumSeq`, `IsQuasiUnimodalSeq`: unimodal and quasi-unimodal sequences on
  $\mathbb{N}_{\ge 1}$ and
  `[a, b]`.
- `Papers.arxiv_2411_07103.lemma_sign_chg`, `Papers.arxiv_2411_07103.isUnimodalOnIcc_iff`,
  `Papers.arxiv_2411_07103.lemma_unimodal_quasiUnimodal`: sign-change
  characterizations and truncation properties of unimodality and quasi-unimodality.
- `Papers.arxiv_2411_07103.lemma_sup`: bounded nonnegative sequences
  converging to $0$ attain their supremum.
- `Papers.arxiv_2411_07103.kernelSeqApply`,
  `thm_vd`, `counterexample_thm_vd_monotone`: sequence kernel operator, Karlin's
  variation-diminishing and sign-pattern
  preservation theorem, and the rank-1 counterexample showing row-stochasticity is needed for
  monotonicity preservation in part (i).
- `Papers.arxiv_2411_07103.thm_unimodality`,
  `Papers.arxiv_2411_07103.thm_unimodality_finite`,
  `Papers.arxiv_2411_07103.exists_tpTwo_not_tpThree_not_unimodal`: preservation of
  quasi-unimodality under $\mathrm{TP}_3$ stochastic kernels, the finite-matrix unimodality
  corollary, and the $3 \times 3$ $\mathrm{TP}_2 \setminus \mathrm{TP}_3$ counterexample.
- `Papers.arxiv_2411_07103.IsQuasiUnimodalWithTop`,
  `Papers.arxiv_2411_07103.embeddedSeqApply`,
  `Papers.arxiv_2411_07103.lemma_nth_transition_quasi`,
  `embeddedSeqApply_preserves_quasiUnimodal`: quasi-unimodality on the extended state space
  $S = \{0, 1, 2, \dots, \infty\}$ and its preservation under $P^n$.

## Source correspondence

- `myopic_20251225.tex:92-98`:
  `seqSignChanges`, `HasMinusPlusMinusSignChanges`.
- `myopic_20251225.tex:100-131`: `IsUnimodalSeq`, `IsUnimodalOnIcc`, `AttainsSupremumSeq`,
  `IsQuasiUnimodalSeq`, `lemma_sign_chg`, `isUnimodalOnIcc_iff`, `lemma_unimodal_quasiUnimodal`.
- `myopic_20251225.tex:135-148`: `kernelSeqApply`, `thm_vd`,
  `thm_vd_monotone`, `thm_vd_antitone`, `counterexample_thm_vd_monotone`.
- `myopic_20251225.tex:150-166`:
  `exists_tpTwo_not_tpThree_not_unimodal`, `thm_unimodality`, `thm_unimodality_finite`.
- `myopic_20251225.tex:263-268`: `IsQuasiUnimodalWithTop`, `embeddedSeqApply`,
  `lemma_nth_transition_quasi`, `embeddedSeqApply_preserves_quasiUnimodal`.
- `myopic_20251225.tex:459-464`: `lemma_sup`.

## Formalization notes

In Theorem 2.7 (`\label{def.vd}`, part (i), `myopic_20251225.tex:142-145`), the literal statement
omits row-stochasticity for the monotonicity specialization; `counterexample_thm_vd_monotone`
exhibits an absolutely summable strictly positive $\mathrm{TP}_r$ kernel (for all $r$) mapping
$u \equiv 1$ to a non-monotone sequence, and `thm_vd_monotone`/`thm_vd_antitone` prove the sharp
row-stochastic version.
-/

namespace Papers.arxiv_2411_07103

public section

open Filter Finset Matrix Topology

/-! ### 1. Sign changes and the `- + -` pattern on sequences -/

private def prefixVec (u : ℕ → ℝ) (n : ℕ) : Fin n → ℝ := fun i ↦ u (i.1 + 1)

private lemma prefixVec_mono (u : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    Matrix.weakSignChanges (prefixVec u m) ≤ Matrix.weakSignChanges (prefixVec u n) :=
  Matrix.weakSignChanges_comp_strictMono_le (prefixVec u n) (Fin.strictMono_castLE hmn)

/-- Number of weak sign changes $S(u) \in \mathbb{N} \cup \{\infty\}$ of a real sequence
`u : ℕ → ℝ` restricted to positive indices $k \ge 1$. -/
noncomputable def seqSignChanges (u : ℕ → ℝ) : ℕ∞ :=
  ⨆ n : ℕ, (Matrix.weakSignChanges (fun i : Fin n ↦ u (i.1 + 1)) : ℕ∞)

/-- Unfolding formula for `seqSignChanges`. -/
theorem seqSignChanges_def (u : ℕ → ℝ) :
    seqSignChanges u = ⨆ n : ℕ, (Matrix.weakSignChanges (fun i : Fin n ↦ u (i.1 + 1)) : ℕ∞) := by
  unfold seqSignChanges; rfl

/-- Every finite prefix on `{1, ..., n}` has at most `seqSignChanges u` sign changes. -/
theorem weakSignChanges_prefix_le_seqSignChanges (u : ℕ → ℝ) (n : ℕ) :
    (Matrix.weakSignChanges (fun i : Fin n ↦ u (i.1 + 1)) : ℕ∞) ≤ seqSignChanges u :=
  le_iSup (fun m : ℕ ↦ (Matrix.weakSignChanges (fun i : Fin m ↦ u (i.1 + 1)) : ℕ∞)) n

/-- `seqSignChanges u ≤ m` iff every finite prefix has at most `m` weak sign changes. -/
theorem seqSignChanges_le_iff (u : ℕ → ℝ) (m : ℕ) :
    seqSignChanges u ≤ (m : ℕ∞) ↔
      ∀ n : ℕ, Matrix.weakSignChanges (fun i : Fin n ↦ u (i.1 + 1)) ≤ m := by
  rw [seqSignChanges_def, iSup_le_iff]; exact forall_congr' fun _ ↦ Nat.cast_le

/-- `(k : ℕ∞) ≤ seqSignChanges u` iff some finite prefix has at least `k` weak sign changes. -/
theorem natCast_le_seqSignChanges_iff (u : ℕ → ℝ) (k : ℕ) :
    (k : ℕ∞) ≤ seqSignChanges u ↔
      ∃ n : ℕ, k ≤ Matrix.weakSignChanges (fun i : Fin n ↦ u (i.1 + 1)) := by
  constructor
  · intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact ⟨0, Nat.zero_le _⟩
    · by_contra hno; push Not at hno
      have hle : seqSignChanges u ≤ ((k - 1 : ℕ) : ℕ∞) :=
        (seqSignChanges_le_iff u (k - 1)).mpr fun n ↦ Nat.le_pred_of_lt (hno n)
      exact not_lt_of_ge (hk.trans hle) (Nat.cast_lt.mpr (Nat.sub_lt hkpos Nat.one_pos))
  · rintro ⟨n, hn⟩
    exact (Nat.cast_le.mpr hn).trans (weakSignChanges_prefix_le_seqSignChanges u n)

/-- Congruence of `seqSignChanges` on positive indices `k ≥ 1`. -/
theorem seqSignChanges_congr {u v : ℕ → ℝ} (h : ∀ k ≥ 1, u k = v k) :
    seqSignChanges u = seqSignChanges v := by
  simp only [seqSignChanges_def]; congr 1; ext n; congr 2; ext i; exact h (i.1 + 1) (by omega)

/-- Negating a sequence preserves `seqSignChanges`. -/
@[simp]
theorem seqSignChanges_neg (u : ℕ → ℝ) : seqSignChanges (-u) = seqSignChanges u := by
  simp only [seqSignChanges_def]; congr 1; ext n
  exact congr_arg Nat.cast (Matrix.weakSignChanges_neg (fun i : Fin n ↦ u (i.1 + 1)))

/-- A sequence `u : ℕ → ℝ` has at most two sign changes on $k \ge 1$ and, whenever two sign
changes occur, exhibits the sign pattern $(-, +, -)$. -/
def HasMinusPlusMinusSignChanges (u : ℕ → ℝ) : Prop :=
  seqSignChanges u ≤ 2 ∧
    (seqSignChanges u = 2 →
      ∃ i j k : ℕ, 1 ≤ i ∧ i < j ∧ j < k ∧ u i < 0 ∧ 0 < u j ∧ u k < 0)

/-- Unfolding characterization of `HasMinusPlusMinusSignChanges`. -/
theorem hasMinusPlusMinusSignChanges_def (u : ℕ → ℝ) :
    HasMinusPlusMinusSignChanges u ↔
      seqSignChanges u ≤ 2 ∧
        (seqSignChanges u = 2 →
          ∃ i j k : ℕ, 1 ≤ i ∧ i < j ∧ j < k ∧ u i < 0 ∧ 0 < u j ∧ u k < 0) :=
  Iff.rfl

private lemma three_le_seqSignChanges_of_four_alt {u : ℕ → ℝ} {a b c d : ℕ}
    (ha1 : 1 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h1 : 0 < u a) (h2 : u b < 0) (h3 : 0 < u c) (h4 : u d < 0) :
    ((3 : ℕ) : ℕ∞) ≤ seqSignChanges u := by
  rw [natCast_le_seqSignChanges_iff]; refine ⟨d, ?_⟩
  have hne : prefixVec u d ≠ 0 := fun h0 ↦ by
    have := congr_fun h0 ⟨a - 1, by omega⟩
    simp only [prefixVec, Pi.zero_apply, Nat.sub_add_cancel ha1] at this; linarith
  change 3 ≤ Matrix.weakSignChanges (prefixVec u d)
  rw [Matrix.le_weakSignChanges_iff_exists_strictMono hne 3]
  let idx : Fin 4 → Fin d := fun m ↦ match m.1 with
    | 0 => ⟨a - 1, by omega⟩ | 1 => ⟨b - 1, by omega⟩
    | 2 => ⟨c - 1, by omega⟩ | _ => ⟨d - 1, by omega⟩
  refine ⟨idx, 1, ?_, ?_⟩
  · intro m₁ m₂ hm; fin_cases m₁ <;> fin_cases m₂ <;> simp_all [Fin.lt_def, idx] <;> omega
  · intro m; fin_cases m <;>
      simp [idx, prefixVec, Nat.sub_add_cancel ha1, Nat.sub_add_cancel (by omega : 1 ≤ b),
        Nat.sub_add_cancel (by omega : 1 ≤ c), Nat.sub_add_cancel (by omega : 1 ≤ d)] <;>
      norm_num <;> linarith

private def mkTriple {α : Type*} (x y z : α) (r : Fin 3) : α :=
  match r.1 with | 0 => x | 1 => y | _ => z

private lemma strictMono_mkTriple {α : Type*} [Preorder α] {x y z : α}
    (hxy : x < y) (hyz : y < z) :
    StrictMono (mkTriple x y z) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> dsimp [mkTriple] <;>
    first | exact absurd hab (by decide) | exact hxy | exact hyz | exact hxy.trans hyz

private lemma two_le_weakSignChanges_of_alt {n : ℕ} {v : Fin n → ℝ} {a b c : Fin n}
    (hab : a < b) (hbc : b < c) (θ : ℤˣ)
    (ha : 0 < (θ : ℝ) * v a) (hb : 0 < -(θ : ℝ) * v b) (hc : 0 < (θ : ℝ) * v c) :
    2 ≤ Matrix.weakSignChanges v := by
  have hne : v ≠ 0 := fun h0 ↦ by rw [h0] at ha; simp at ha
  refine (Matrix.le_weakSignChanges_iff_exists_strictMono hne 2).mpr
    ⟨mkTriple a b c, θ, strictMono_mkTriple hab hbc, fun r ↦ ?_⟩
  fin_cases r
  · simpa [mkTriple] using ha
  · simp only [mkTriple, pow_one]; linarith
  · simpa [mkTriple] using hc

private lemma exists_alt_of_weakSignChanges_eq_two {n : ℕ} {v : Fin n → ℝ}
    (hv : Matrix.weakSignChanges v = 2) {θ₀ : ℤˣ}
    (hfirst : Matrix.firstNonzeroSign v = SignType.sign (θ₀ : ℤ)) :
    ∃ a b c : Fin n, a < b ∧ b < c ∧
      0 < (θ₀ : ℝ) * v a ∧ 0 < -(θ₀ : ℝ) * v b ∧ 0 < (θ₀ : ℝ) * v c := by
  have hne : v ≠ 0 := fun h0 ↦ by rw [h0, Matrix.weakSignChanges_zero] at hv; omega
  obtain ⟨idx, θ, hidx, hpos⟩ := (Matrix.le_weakSignChanges_iff_exists_strictMono hne 2).mp hv.ge
  have hθ := Matrix.sign_eq_firstNonzeroSign_of_weakSignChanges_eq hv hidx hpos
  rw [hfirst] at hθ
  have hθ_eq : θ = θ₀ := by
    rcases Int.units_eq_one_or θ with rfl | rfl <;>
      rcases Int.units_eq_one_or θ₀ with rfl | rfl <;> first | rfl | (norm_num at hθ)
  subst hθ_eq
  have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, mul_neg,
    Fin.val_two, even_two, Even.neg_pow, one_pow] at h0 h1 h2
  exact ⟨idx 0, idx 1, idx 2, hidx (by decide : (0 : Fin 3) < 1),
    hidx (by decide : (1 : Fin 3) < 2), h0, by linarith, h2⟩

private lemma two_le_seqSignChanges_of_three_alt {u : ℕ → ℝ} {a b c : ℕ}
    (ha1 : 1 ≤ a) (hab : a < b) (hbc : b < c)
    (h1 : 0 < u a) (h2 : u b < 0) (h3 : 0 < u c) :
    ((2 : ℕ) : ℕ∞) ≤ seqSignChanges u := by
  rw [natCast_le_seqSignChanges_iff]
  refine ⟨c, two_le_weakSignChanges_of_alt (a := ⟨a - 1, by omega⟩) (b := ⟨b - 1, by omega⟩)
    (c := ⟨c - 1, by omega⟩)
    (by change a - 1 < b - 1; omega) (by change b - 1 < c - 1; omega) 1 ?_ ?_ ?_⟩
  · simpa [prefixVec, Nat.sub_add_cancel ha1] using h1
  · simpa [prefixVec, Nat.sub_add_cancel (by omega : 1 ≤ b)] using h2
  · simpa [prefixVec, Nat.sub_add_cancel (by omega : 1 ≤ c)] using h3

private lemma weakSignChanges_le_two_of_not_pmp {n : ℕ} {x : Fin n → ℝ}
    (hno : ¬ ∃ a b d : Fin n, a < b ∧ b < d ∧ 0 < x a ∧ x b < 0 ∧ 0 < x d) :
    Matrix.weakSignChanges x ≤ 2 := by
  by_contra hnot
  have h3 : 3 ≤ Matrix.weakSignChanges x := Nat.lt_of_not_ge hnot
  have hx : x ≠ 0 := fun h0 ↦ by rw [h0, Matrix.weakSignChanges_zero] at h3; omega
  obtain ⟨idx, θ, hidx, hpos⟩ := (Matrix.le_weakSignChanges_iff_exists_strictMono hx 3).mp h3
  rcases Int.units_eq_one_or θ with rfl | rfl
  · have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2
    simp only [Units.val_one, Int.cast_one, Fin.val_zero, pow_zero, mul_one, one_mul,
      Fin.val_one, pow_one, mul_neg, Fin.val_two, even_two, Even.neg_pow, one_pow] at h0 h1 h2
    exact hno ⟨idx 0, idx 1, idx 2, hidx (by decide : (0 : Fin 4) < 1),
      hidx (by decide : (1 : Fin 4) < 2), h0, by linarith, h2⟩
  · have h1 := hpos 1; have h2 := hpos 2; have h3' := hpos 3
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, Fin.val_one, pow_one,
      mul_neg, neg_mul, one_mul, neg_neg, Fin.val_two, even_two, Even.neg_pow, one_pow,
      Left.neg_pos_iff] at h1 h2 h3'
    have hpow3 : (-1 : ℝ) ^ (3 : Fin 4).1 = -1 := by norm_num
    rw [hpow3] at h3'
    exact hno ⟨idx 1, idx 2, idx 3, hidx (by decide : (1 : Fin 4) < 2),
      hidx (by decide : (2 : Fin 4) < 3), h1, h2, by linarith⟩

/-- `HasMinusPlusMinusSignChanges u` holds iff `u` admits no strictly increasing triple
$1 \le i < j < k$ with signs $(+, -, +)$. -/
theorem hasMinusPlusMinusSignChanges_iff_not_plusMinusPlus (u : ℕ → ℝ) :
    HasMinusPlusMinusSignChanges u ↔
      ¬ ∃ i j k : ℕ, 1 ≤ i ∧ i < j ∧ j < k ∧ 0 < u i ∧ u j < 0 ∧ 0 < u k := by
  constructor
  · rintro ⟨hle2, hmpm⟩ ⟨i, j, k, hi1, hij, hjk, hui, huj, huk⟩
    have hge2 : ((2 : ℕ) : ℕ∞) ≤ seqSignChanges u :=
      two_le_seqSignChanges_of_three_alt hi1 hij hjk hui huj huk
    obtain ⟨i₀, j₀, k₀, hi₀1, hi₀j₀, hj₀k₀, hui₀, huj₀, huk₀⟩ := hmpm (le_antisymm hle2 hge2)
    have hge3 : ((3 : ℕ) : ℕ∞) ≤ seqSignChanges u := by
      rcases le_or_gt i i₀ with hle | hgt
      · have hlt : i < i₀ := lt_of_le_of_ne hle fun heq ↦ by rw [heq] at hui; linarith
        exact three_le_seqSignChanges_of_four_alt hi1 hlt hi₀j₀ hj₀k₀ hui hui₀ huj₀ huk₀
      · have h := three_le_seqSignChanges_of_four_alt (u := -u) hi₀1 hgt hij hjk
          (by dsimp; linarith) (by dsimp; linarith) (by dsimp; linarith) (by dsimp; linarith)
        rwa [seqSignChanges_neg] at h
    exact not_lt_of_ge hle2 (lt_of_lt_of_le (by decide : ((2 : ℕ) : ℕ∞) < ((3 : ℕ) : ℕ∞)) hge3)
  · intro hno
    have hle2 : seqSignChanges u ≤ 2 :=
      (seqSignChanges_le_iff u 2).mpr fun N ↦
        weakSignChanges_le_two_of_not_pmp fun ⟨a, b, d, hab, hbd, ha, hb, hd⟩ ↦
          hno ⟨a.1 + 1, b.1 + 1, d.1 + 1, by omega,
            Nat.add_lt_add_right hab 1, Nat.add_lt_add_right hbd 1, ha, hb, hd⟩
    refine ⟨hle2, fun heq2 ↦ ?_⟩
    obtain ⟨N, hN⟩ := (natCast_le_seqSignChanges_iff u 2).mp heq2.ge
    have hN_eq : Matrix.weakSignChanges (prefixVec u N) = 2 :=
      le_antisymm (Nat.cast_le.mp (heq2 ▸ weakSignChanges_prefix_le_seqSignChanges u N)) hN
    have hne : prefixVec u N ≠ 0 := fun h0 ↦ by
      rw [h0, Matrix.weakSignChanges_zero] at hN_eq; omega
    obtain ⟨idx, θ, hidx, hpos⟩ :=
      (Matrix.le_weakSignChanges_iff_exists_strictMono hne 2).mp hN_eq.ge
    have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, mul_neg,
      Fin.val_two, even_two, Even.neg_pow, one_pow, prefixVec] at h0 h1 h2
    rcases Int.units_eq_one_or θ with rfl | rfl
    · simp only [Units.val_one, Int.cast_one, one_mul] at h0 h1 h2
      exact absurd ⟨(idx 0).1 + 1, (idx 1).1 + 1, (idx 2).1 + 1, by omega,
        Nat.add_lt_add_right (hidx (by decide : (0 : Fin 3) < 1)) 1,
        Nat.add_lt_add_right (hidx (by decide : (1 : Fin 3) < 2)) 1,
        by linarith, by linarith, by linarith⟩ hno
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h0 h1 h2
      exact ⟨(idx 0).1 + 1, (idx 1).1 + 1, (idx 2).1 + 1, by omega,
        Nat.add_lt_add_right (hidx (by decide : (0 : Fin 3) < 1)) 1,
        Nat.add_lt_add_right (hidx (by decide : (1 : Fin 3) < 2)) 1,
        by linarith, by linarith, by linarith⟩

/-! ### 2. Unimodal and quasi-unimodal sequences -/

/-- A sequence `u : ℕ → ℝ` is **unimodal** on $\mathbb{N}_{\ge 1}$ if there exists an interval
of modes $[k_1, k_2] \subset \mathbb{N}_{\ge 1}$ such that $u$ is nondecreasing on $[1, k_1]$,
constant on $[k_1, k_2]$, and nonincreasing on $[k_2, \infty)$. -/
def IsUnimodalSeq (u : ℕ → ℝ) : Prop :=
  ∃ k₁ k₂ : ℕ, 1 ≤ k₁ ∧ k₁ ≤ k₂ ∧
    (∀ i j, 1 ≤ i → i ≤ j → j ≤ k₁ → u i ≤ u j) ∧
    (∀ i j, k₁ ≤ i → i ≤ j → j ≤ k₂ → u i = u j) ∧
    (∀ i j, k₂ ≤ i → i ≤ j → u j ≤ u i)

/-- Unfolding formula for `IsUnimodalSeq`. -/
theorem isUnimodalSeq_def (u : ℕ → ℝ) :
    IsUnimodalSeq u ↔
      ∃ k₁ k₂ : ℕ, 1 ≤ k₁ ∧ k₁ ≤ k₂ ∧
        (∀ i j, 1 ≤ i → i ≤ j → j ≤ k₁ → u i ≤ u j) ∧
        (∀ i j, k₁ ≤ i → i ≤ j → j ≤ k₂ → u i = u j) ∧
        (∀ i j, k₂ ≤ i → i ≤ j → u j ≤ u i) := Iff.rfl

/-- Unimodality of `u : ℕ → ℝ` restricted to the finite interval `[a, b]`. -/
def IsUnimodalOnIcc (u : ℕ → ℝ) (a b : ℕ) : Prop :=
  ∃ k₁ k₂ : ℕ, a ≤ k₁ ∧ k₁ ≤ k₂ ∧ k₂ ≤ b ∧
    (∀ i j, a ≤ i → i ≤ j → j ≤ k₁ → u i ≤ u j) ∧
    (∀ i j, k₁ ≤ i → i ≤ j → j ≤ k₂ → u i = u j) ∧
    (∀ i j, k₂ ≤ i → i ≤ j → j ≤ b → u j ≤ u i)

/-- Unfolding formula for `IsUnimodalOnIcc`. -/
theorem isUnimodalOnIcc_def (u : ℕ → ℝ) (a b : ℕ) :
    IsUnimodalOnIcc u a b ↔
      ∃ k₁ k₂ : ℕ, a ≤ k₁ ∧ k₁ ≤ k₂ ∧ k₂ ≤ b ∧
        (∀ i j, a ≤ i → i ≤ j → j ≤ k₁ → u i ≤ u j) ∧
        (∀ i j, k₁ ≤ i → i ≤ j → j ≤ k₂ → u i = u j) ∧
        (∀ i j, k₂ ≤ i → i ≤ j → j ≤ b → u j ≤ u i) := Iff.rfl

/-- A sequence `u : ℕ → ℝ` **attains its supremum** on $\mathbb{N}_{\ge 1}$ if some $k_0 \ge 1$
satisfies $u_k \le u_{k_0}$ for all $k \ge 1$. -/
def AttainsSupremumSeq (u : ℕ → ℝ) : Prop := ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ 1, u k ≤ u k₀

/-- Unfolding formula for `AttainsSupremumSeq`. -/
theorem attainsSupremumSeq_def (u : ℕ → ℝ) :
    AttainsSupremumSeq u ↔ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ 1, u k ≤ u k₀ := Iff.rfl

/-- A sequence `u : ℕ → ℝ` is **quasi-unimodal** on $\mathbb{N}_{\ge 1}$ if for every
$c \in \mathbb{R}$, $u - c$ has at most two sign changes and pattern $(-, +, -)$ whenever two
sign changes occur (`Quasi-unimodal sequence`). -/
def IsQuasiUnimodalSeq (u : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, HasMinusPlusMinusSignChanges (fun k ↦ u k - c)

/-- Unfolding formula for `IsQuasiUnimodalSeq`. -/
theorem isQuasiUnimodalSeq_def (u : ℕ → ℝ) :
    IsQuasiUnimodalSeq u ↔ ∀ c : ℝ, HasMinusPlusMinusSignChanges (fun k ↦ u k - c) := Iff.rfl

/-- Quasi-unimodality on $\mathbb{N}_{\ge 1}$ is equivalent to quasiconcavity:
$\min(u_i, u_k) \le u_j$ for all $1 \le i < j < k$. -/
theorem isQuasiUnimodalSeq_iff_min_le (u : ℕ → ℝ) :
    IsQuasiUnimodalSeq u ↔ ∀ i j k : ℕ, 1 ≤ i → i < j → j < k → min (u i) (u k) ≤ u j := by
  simp only [isQuasiUnimodalSeq_def, hasMinusPlusMinusSignChanges_iff_not_plusMinusPlus]
  constructor
  · intro h i j k hi1 hij hjk
    by_contra hlt; push Not at hlt
    let c : ℝ := (u j + min (u i) (u k)) / 2
    have hcm : c < min (u i) (u k) := by dsimp [c]; linarith
    have hcj : u j < c := by dsimp [c]; linarith
    exact h c ⟨i, j, k, hi1, hij, hjk, sub_pos.mpr (lt_of_lt_of_le hcm (min_le_left _ _)),
      sub_neg.mpr hcj, sub_pos.mpr (lt_of_lt_of_le hcm (min_le_right _ _))⟩
  · rintro h c ⟨i, j, k, hi1, hij, hjk, hui, huj, huk⟩
    have hm := h i j k hi1 hij hjk
    have hc_lt : c < min (u i) (u k) := lt_min (sub_pos.mp hui) (sub_pos.mp huk)
    linarith [sub_neg.mp huj]

/-- Finite-interval analogue of `HasMinusPlusMinusSignChanges` on `[a, b]`. -/
def HasMinusPlusMinusSignChangesOnIcc (u : ℕ → ℝ) (a b : ℕ) : Prop :=
  let x : Fin (b - a + 1) → ℝ := fun i ↦ u (a + i.1)
  Matrix.weakSignChanges x ≤ 2 ∧
    (Matrix.weakSignChanges x = 2 →
      ∃ i j k : ℕ, a ≤ i ∧ i < j ∧ j < k ∧ k ≤ b ∧ u i < 0 ∧ 0 < u j ∧ u k < 0)

/-- **Characterization of unimodal sequences**: a sequence on
$\mathbb{N}_{\ge 1}$ is unimodal iff it is quasi-unimodal and attains its supremum. -/
theorem lemma_sign_chg (u : ℕ → ℝ) :
    IsUnimodalSeq u ↔ IsQuasiUnimodalSeq u ∧ AttainsSupremumSeq u := by
  constructor
  · rintro ⟨k₁, k₂, hk₁1, hk₁₂, hinc, hconst, hdec⟩
    refine ⟨(isQuasiUnimodalSeq_iff_min_le u).mpr fun i j k hi1 hij hjk ↦ ?_,
      k₁, hk₁1, fun k hk1 ↦ ?_⟩
    · rcases le_or_gt j k₁ with hjk₁ | hk₁j
      · exact (min_le_left _ _).trans (hinc i j hi1 hij.le hjk₁)
      · rcases le_or_gt j k₂ with hjk₂ | hk₂j
        · rw [← hconst k₁ j le_rfl hk₁j.le hjk₂]
          rcases le_or_gt i k₁ with hik₁ | hk₁i
          · exact (min_le_left _ _).trans (hinc i k₁ hi1 hik₁ le_rfl)
          · rw [hconst k₁ i le_rfl hk₁i.le (hij.le.trans hjk₂)]
            exact min_le_left _ _
        · exact (min_le_right _ _).trans (hdec j k hk₂j.le hjk.le)
    · rcases le_or_gt k k₁ with hkk₁ | hk₁k
      · exact hinc k k₁ hk1 hkk₁ le_rfl
      · rcases le_or_gt k k₂ with hkk₂ | hk₂k
        · exact (hconst k₁ k le_rfl hk₁k.le hkk₂).symm.le
        · exact (hdec k₂ k le_rfl hk₂k.le).trans (hconst k₁ k₂ le_rfl hk₁₂ le_rfl).symm.le
  · rintro ⟨hqu, k₀, hk₀1, hmax⟩
    have hmin := (isQuasiUnimodalSeq_iff_min_le u).mp hqu
    refine ⟨k₀, k₀, hk₀1, le_rfl, ?_,
      fun i j h1 hij h2 ↦ congr_arg u (le_antisymm hij (h2.trans h1)), ?_⟩
    · intro i j hi1 hij hjk₀
      rcases eq_or_lt_of_le hij with rfl | hij_lt
      · exact le_rfl
      · rcases eq_or_lt_of_le hjk₀ with rfl | hjk₀_lt
        · exact hmax i hi1
        · have hm := hmin i j k₀ hi1 hij_lt hjk₀_lt
          rwa [min_eq_left (hmax i hi1)] at hm
    · intro i j hk₀i hij
      rcases eq_or_lt_of_le hij with rfl | hij_lt
      · exact le_rfl
      · rcases eq_or_lt_of_le hk₀i with rfl | hk₀i_lt
        · exact hmax j (hk₀1.trans hij)
        · have hm := hmin k₀ i j hk₀1 hk₀i_lt hij_lt
          rwa [min_eq_right (hmax j (hk₀1.trans (hk₀i_lt.trans hij_lt).le))] at hm

private lemma seqSignChanges_eq_of_const_tail {w : ℕ → ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hconst : ∀ k ≥ M, w k = w M) :
    seqSignChanges w = (Matrix.weakSignChanges (prefixVec w M) : ℕ∞) := by
  refine le_antisymm ?_ (weakSignChanges_prefix_le_seqSignChanges w M)
  rw [seqSignChanges_le_iff]; intro n
  rcases le_or_gt n M with hn | hn
  · exact prefixVec_mono w hn
  · change Matrix.weakSignChanges (prefixVec w n) ≤ Matrix.weakSignChanges (prefixVec w M)
    by_cases hz : prefixVec w n = 0
    · rw [hz, Matrix.weakSignChanges_zero]; exact Nat.zero_le _
    · generalize hr : Matrix.weakSignChanges (prefixVec w n) = r
      obtain ⟨idx, θ, hidx, hpos⟩ :=
        (Matrix.le_weakSignChanges_iff_exists_strictMono hz r).mp hr.ge
      have hlt_tail : ∀ j : Fin (r + 1), j.1 < r → (idx j).1 + 1 < M := by
        intro j hj; by_contra hge; push Not at hge
        let j' : Fin (r + 1) := ⟨j.1 + 1, Nat.add_lt_add_right hj 1⟩
        have hjj' : idx j < idx j' := hidx (Nat.lt_succ_self j.1)
        have h1 := hpos j; have h2 := hpos j'; dsimp [prefixVec] at h1 h2
        rw [hconst ((idx j).1 + 1) hge] at h1
        rw [hconst ((idx j').1 + 1) (by omega)] at h2
        simp only [j', pow_succ, mul_neg] at h2; linarith
      let idx' : Fin (r + 1) → Fin M := fun j ↦
        if hj : j.1 < r then ⟨(idx j).1, by have := hlt_tail j hj; omega⟩
        else ⟨min (idx j).1 (M - 1), by omega⟩
      have hidx' : StrictMono idx' := fun j₁ j₂ h12 ↦ by
        have hj₁ : j₁.1 < r := Nat.lt_of_lt_of_le h12 (Nat.le_of_lt_succ j₂.2)
        dsimp [idx']; rw [dite_eq_left hj₁]
        split_ifs with hj₂
        · exact hidx h12
        · change (idx j₁).1 < min (idx j₂).1 (M - 1)
          have := hlt_tail j₁ hj₁; have : (idx j₁).1 < (idx j₂).1 := hidx h12; omega
      have hpos' : ∀ j : Fin (r + 1),
          0 < (θ : ℝ) * (-1 : ℝ) ^ j.1 * prefixVec w M (idx' j) := fun j ↦ by
        dsimp [idx', prefixVec]; split_ifs with hj
        · exact hpos j
        · have h2 := hpos j; dsimp [prefixVec] at h2
          rcases le_or_gt ((idx j).1 + 1) M with hle | hgt
          · rwa [show min (idx j).1 (M - 1) + 1 = (idx j).1 + 1 by omega]
          · rw [hconst ((idx j).1 + 1) hgt.le] at h2
            rwa [show min (idx j).1 (M - 1) + 1 = M by omega]
      have hne' : prefixVec w M ≠ 0 := fun h0 ↦ by have := hpos' 0; rw [h0] at this; simp at this
      exact (Matrix.le_weakSignChanges_iff_exists_strictMono hne' r).mpr ⟨idx', θ, hidx', hpos'⟩

/-- Finite-interval characterization of unimodality (`\label{lem.sign.chg}` for `[a, b]` with
`a < b`). -/
theorem isUnimodalOnIcc_iff {u : ℕ → ℝ} {a b : ℕ} (hab : a < b) :
    IsUnimodalOnIcc u a b ↔
      ∀ c : ℝ, HasMinusPlusMinusSignChangesOnIcc (fun k ↦ u k - c) a b := by
  let v : ℕ → ℝ := fun k ↦ if k ≤ b - a + 1 then u (a + (k - 1)) else u b
  have hv_eq : ∀ x, a ≤ x → x ≤ b → v (x - a + 1) = u x := fun x hax hxb ↦ by
    dsimp [v]; rw [ite_eq_left (by omega)]; congr 1; omega
  have hv_iff : IsUnimodalOnIcc u a b ↔ IsUnimodalSeq v := by
    constructor
    · rintro ⟨k₁, k₂, hak₁, hk₁₂, hk₂b, hinc, hconst, hdec⟩
      refine ⟨k₁ - a + 1, k₂ - a + 1, by omega, by omega, ?_, ?_, ?_⟩
      · intro i j hi1 hij hjk₁; dsimp [v]; rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        exact hinc (a + (i - 1)) (a + (j - 1)) (by omega) (by omega) (by omega)
      · intro i j hk₁i hij hjk₂; dsimp [v]; rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        exact hconst (a + (i - 1)) (a + (j - 1)) (by omega) (by omega) (by omega)
      · intro i j hk₂i hij; dsimp [v]; split_ifs with hj hi hi
        · exact hdec (a + (i - 1)) (a + (j - 1)) (by omega) (by omega) (by omega)
        · omega
        · exact hdec (a + (i - 1)) b (by omega) (by omega) le_rfl
        · exact le_rfl
    · rintro ⟨k₁, k₂, hk₁1, hk₁₂, hinc, hconst, hdec⟩
      refine ⟨a + min (k₁ - 1) (b - a), a + min (k₂ - 1) (b - a),
        by omega, by omega, by omega, ?_, ?_, ?_⟩
      · intro i j hai hij hjm₁
        rw [← hv_eq i hai (by omega), ← hv_eq j (hai.trans hij) (by omega)]
        exact hinc (i - a + 1) (j - a + 1) (by omega) (by omega) (by omega)
      · intro i j hm₁i hij hjm₂
        rcases le_or_gt k₁ (b - a + 1) with hk₁_le | hk₁_gt
        · have := Nat.min_eq_left (show k₁ - 1 ≤ b - a by omega)
          have : min (k₂ - 1) (b - a) ≤ b - a := min_le_right _ _
          rw [← hv_eq i (by omega) (by omega), ← hv_eq j (by omega) (by omega)]
          exact hconst (i - a + 1) (j - a + 1) (by omega) (by omega) (by omega)
        · have := Nat.min_eq_right (show b - a ≤ k₁ - 1 by omega)
          obtain ⟨rfl, rfl⟩ : i = b ∧ j = b := (by omega)
          rfl
      · intro i j hm₂i hij hjb
        rcases le_or_gt k₂ (b - a + 1) with hk₂_le | hk₂_gt
        · have := Nat.min_eq_left (show k₂ - 1 ≤ b - a by omega)
          rw [← hv_eq i (by omega) (hij.trans hjb), ← hv_eq j (by omega) hjb]
          exact hdec (i - a + 1) (j - a + 1) (by omega) (by omega)
        · have := Nat.min_eq_right (show b - a ≤ k₂ - 1 by omega)
          obtain ⟨rfl, rfl⟩ : i = b ∧ j = b := (by omega)
          exact le_rfl
  have hv_sup : AttainsSupremumSeq v := by
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 (b - a + 1)) v
      ⟨1, Finset.left_mem_Icc.mpr (by omega)⟩
    rw [Finset.mem_Icc] at hm
    refine ⟨m, hm.1, fun k hk1 ↦ ?_⟩
    rcases le_or_gt k (b - a + 1) with hk | hk
    · exact hmax k (Finset.mem_Icc.mpr ⟨hk1, hk⟩)
    · rw [show v k = v (b - a + 1) by
        dsimp [v]; rw [ite_eq_right (by omega), ite_eq_left le_rfl]; congr 1; omega]
      exact hmax (b - a + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hw_const : ∀ c : ℝ, ∀ k ≥ b - a + 1,
      (fun m ↦ v m - c) k = (fun m ↦ v m - c) (b - a + 1) := fun c k hk ↦ by
    dsimp [v]; rcases eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · rw [ite_eq_right (by omega), ite_eq_left le_rfl]; congr 2; omega
  have hsc_eq : ∀ c : ℝ,
      seqSignChanges (fun m ↦ v m - c) =
        (Matrix.weakSignChanges (fun m : Fin (b - a + 1) ↦ u (a + m.1) - c) : ℕ∞) := fun c ↦ by
    rw [seqSignChanges_eq_of_const_tail (by omega : 1 ≤ b - a + 1) (hw_const c)]
    congr 2; ext m; dsimp [prefixVec, v]; rw [ite_eq_left (Nat.succ_le_of_lt m.2)]
  rw [hv_iff, lemma_sign_chg]
  refine ⟨fun h c ↦ ?_, fun h ↦ ⟨fun c ↦ ?_, hv_sup⟩⟩
  · obtain ⟨hle2, hmpm⟩ := h.1 c; rw [hsc_eq c] at hle2
    refine ⟨Nat.cast_le.mp hle2, fun heq2 ↦ ?_⟩
    obtain ⟨i, j, k, hi1, hij, hjk, hui, huj, huk⟩ :=
      hmpm (by rw [hsc_eq c, heq2]; rfl)
    have hj_lt : j < b - a + 1 := by
      by_contra hge; push Not at hge
      have := hw_const c j hge; have := hw_const c k (hge.trans hjk.le); linarith
    let k' := min k (b - a + 1)
    have hvk' : v k' - c = v k - c := by
      rcases le_or_gt k (b - a + 1) with hle | hgt
      · simp [k', Nat.min_eq_left hle]
      · rw [show k' = b - a + 1 from Nat.min_eq_right hgt.le]; exact (hw_const c k hgt.le).symm
    refine ⟨a + (i - 1), a + (j - 1), a + (k' - 1), by omega, by omega, by omega,
      by dsimp [k']; omega, ?_, ?_, ?_⟩
    · have : v i = u (a + (i - 1)) := by dsimp [v]; rw [ite_eq_left (by omega)]
      linarith
    · have : v j = u (a + (j - 1)) := by dsimp [v]; rw [ite_eq_left (by omega)]
      linarith
    · have : v k' = u (a + (k' - 1)) := by dsimp [v]; rw [ite_eq_left (by dsimp [k']; omega)]
      linarith
  · obtain ⟨hle2, hmpm⟩ := h c
    refine ⟨by rw [hsc_eq c]; exact Nat.cast_le.mpr hle2, fun heq2 ↦ ?_⟩
    obtain ⟨p, q, r, hap, hpq, hqr, hrb, hup, huq, hur⟩ :=
      hmpm (Nat.cast_inj.mp (by rwa [hsc_eq c] at heq2))
    refine ⟨p - a + 1, q - a + 1, r - a + 1, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · dsimp [v]; rw [ite_eq_left (by omega), show a + (p - a) = p by omega]; exact hup
    · dsimp [v]; rw [ite_eq_left (by omega), show a + (q - a) = q by omega]; exact huq
    · dsimp [v]; rw [ite_eq_left (by omega), show a + (r - a) = r by omega]; exact hur

/-- Every unimodal sequence on $\mathbb{N}_{\ge 1}$ is quasi-unimodal. -/
theorem IsUnimodalSeq.isQuasiUnimodalSeq {u : ℕ → ℝ} (hu : IsUnimodalSeq u) :
    IsQuasiUnimodalSeq u :=
  ((lemma_sign_chg u).mp hu).1

private lemma isUnimodalOnIcc_of_min_le {u : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hmin : ∀ i j k : ℕ, a ≤ i → i < j → j < k → k ≤ b → min (u i) (u k) ≤ u j) :
    IsUnimodalOnIcc u a b := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.Icc a b) u
    ⟨a, Finset.left_mem_Icc.mpr hab⟩
  rw [Finset.mem_Icc] at hm
  refine ⟨m, m, hm.1, le_rfl, hm.2, ?_,
    fun i j h1 hij h2 ↦ congr_arg u (le_antisymm hij (h2.trans h1)), ?_⟩
  · intro i j hai hij hjm
    rcases eq_or_lt_of_le hij with rfl | hij_lt
    · exact le_rfl
    · rcases eq_or_lt_of_le hjm with rfl | hjm_lt
      · exact hmax i (Finset.mem_Icc.mpr ⟨hai, hij.trans (hjm.trans hm.2)⟩)
      · have h := hmin i j m hai hij_lt hjm_lt hm.2
        rwa [min_eq_left (hmax i (Finset.mem_Icc.mpr ⟨hai, hij.trans (hjm.trans hm.2)⟩))] at h
  · intro i j hmi hij hjb
    rcases eq_or_lt_of_le hij with rfl | hij_lt
    · exact le_rfl
    · rcases eq_or_lt_of_le hmi with rfl | hmi_lt
      · exact hmax j (Finset.mem_Icc.mpr ⟨hm.1.trans hij, hjb⟩)
      · have h := hmin m i j hm.1 hmi_lt hij_lt hjb
        rwa [min_eq_right (hmax j (Finset.mem_Icc.mpr ⟨hm.1.trans (hmi_lt.trans hij_lt).le, hjb⟩))]
          at h

/-- Every finite interval `[a, b]` (`1 ≤ a < b`) of a quasi-unimodal sequence is unimodal. -/
theorem IsQuasiUnimodalSeq.isUnimodalOnIcc {u : ℕ → ℝ} (hu : IsQuasiUnimodalSeq u)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) : IsUnimodalOnIcc u a b :=
  isUnimodalOnIcc_of_min_le hab.le fun i j k hai hij hjk _ ↦
    (isQuasiUnimodalSeq_iff_min_le u).mp hu i j k (ha.trans hai) hij hjk

/-- Every finite prefix `[1, n + 2]` of a quasi-unimodal sequence is unimodal. -/
theorem IsQuasiUnimodalSeq.isUnimodal_prefix {u : ℕ → ℝ} (hu : IsQuasiUnimodalSeq u) (n : ℕ) :
    IsUnimodalOnIcc u 1 (n + 2) :=
  hu.isUnimodalOnIcc le_rfl (by omega)

/-- Combined statement of the unlabelled lemma following Definition `Quasi-unimodal sequence`:
unimodal sequences are quasi-unimodal, and finite truncations of quasi-unimodal sequences are
unimodal. -/
theorem lemma_unimodal_quasiUnimodal (u : ℕ → ℝ) :
    (IsUnimodalSeq u → IsQuasiUnimodalSeq u) ∧
      (IsQuasiUnimodalSeq u → ∀ {a b : ℕ}, 1 ≤ a → a < b → IsUnimodalOnIcc u a b) :=
  ⟨IsUnimodalSeq.isQuasiUnimodalSeq, fun hu _ _ ha hab ↦ hu.isUnimodalOnIcc ha hab⟩

/-- **Lemma 3.13**: every bounded nonnegative sequence on $\mathbb{N}_{\ge 1}$
converging to $0$ attains its maximum. -/
theorem lemma_sup {α : ℕ → ℝ} (hnonneg : ∀ k ≥ 1, 0 ≤ α k)
    (hbdd : BddAbove (Set.range fun k ↦ α (k + 1)))
    (htend : Filter.Tendsto (fun k ↦ α (k + 1)) Filter.atTop (nhds 0)) :
    AttainsSupremumSeq α := by
  let M : ℝ := sSup (Set.range fun k ↦ α (k + 1))
  have hle_M : ∀ k ≥ 1, α k ≤ M := fun k hk ↦ by
    rw [show α k = α ((k - 1) + 1) by congr 1; omega]; exact le_csSup hbdd ⟨k - 1, rfl⟩
  have hM_nn : 0 ≤ M := (hnonneg 1 le_rfl).trans (hle_M 1 le_rfl)
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · exact ⟨1, le_rfl, fun k hk ↦ (hle_M k hk).trans (hM0 ▸ hnonneg 1 le_rfl)⟩
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (htend.eventually (gt_mem_nhds (half_pos hM_pos)))
    obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := Finset.exists_max_image (Finset.Icc 1 (N + 1)) α
      ⟨1, Finset.left_mem_Icc.mpr (by omega)⟩
    rw [Finset.mem_Icc] at hk₀_mem
    refine ⟨k₀, hk₀_mem.1, fun k hk ↦ (hle_M k hk).trans ?_⟩
    by_contra hlt; push Not at hlt
    rcases exists_lt_of_lt_csSup (⟨α 1, 0, rfl⟩ : (Set.range fun m ↦ α (m + 1)).Nonempty)
        (max_lt hlt (half_lt_self hM_pos)) with ⟨_, ⟨m, rfl⟩, hm⟩
    have hm_gt_half : M / 2 < α (m + 1) := (le_max_right _ _).trans_lt hm
    have hm_gt_k₀ : α k₀ < α (m + 1) := (le_max_left _ _).trans_lt hm
    have hm_lt_N : m < N := by by_contra hge; push Not at hge; linarith [hN m hge]
    linarith [hk₀_max (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]

/-! ### 3. Variation-diminishing sequence kernels -/

/-- Linear sequence transformation $(Ku)_n = \sum_{j=1}^\infty K(n, j)\,u_j$ for $n \ge 1$. -/
noncomputable def kernelSeqApply (K : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' j : ℕ, K n (j + 1) * u (j + 1)

/-- Unfolding formula for `kernelSeqApply`. -/
theorem kernelSeqApply_def (K : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (n : ℕ) :
    kernelSeqApply K u n = ∑' j : ℕ, K n (j + 1) * u (j + 1) := by
  unfold kernelSeqApply; rfl

private lemma summable_kernelSeqApply_term {K : ℕ → ℕ → ℝ} {u : ℕ → ℝ}
    (hK : ∀ n ≥ 1, Summable (fun j ↦ |K n (j + 1)|))
    (hu : ∃ M : ℝ, ∀ k ≥ 1, |u k| ≤ M) {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun j ↦ K n (j + 1) * u (j + 1)) := by
  obtain ⟨M, hM⟩ := hu
  refine Summable.of_norm_bounded ((hK n hn).mul_right M) fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hM (j + 1) (by omega)) (abs_nonneg _)

private lemma tendsto_trunc_mulVec {K : ℕ → ℕ → ℝ} {u : ℕ → ℝ}
    (hK : ∀ n ≥ 1, Summable (fun j ↦ |K n (j + 1)|))
    (hu : ∃ M : ℝ, ∀ k ≥ 1, |u k| ≤ M) (m : ℕ) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (Matrix.of fun a : Fin m ↦ fun b : Fin N ↦ K (a.1 + 1) (b.1 + 1)) *ᵥ
          prefixVec u N)
      Filter.atTop (nhds (prefixVec (kernelSeqApply K u) m)) := by
  rw [tendsto_pi_nhds]
  intro a
  have hsum := (summable_kernelSeqApply_term hK hu (by omega : 1 ≤ a.1 + 1)).hasSum
  have hpoint : ∀ N : ℕ,
      ((Matrix.of fun a' : Fin m ↦ fun b : Fin N ↦ K (a'.1 + 1) (b.1 + 1)) *ᵥ
        prefixVec u N) a =
        ∑ j ∈ Finset.range N, K (a.1 + 1) (j + 1) * u (j + 1) := by
    intro N
    change ∑ i : Fin N, K (a.1 + 1) (i.1 + 1) * u (i.1 + 1) =
      ∑ j ∈ Finset.range N, K (a.1 + 1) (j + 1) * u (j + 1)
    exact Fin.sum_univ_eq_sum_range (fun j ↦ K (a.1 + 1) (j + 1) * u (j + 1)) N
  simp_rw [hpoint]
  exact hsum.tendsto_sum_nat

private lemma kernelSeqApply_sub_const {K : ℕ → ℕ → ℝ} {u : ℕ → ℝ}
    (hK_summ : ∀ n ≥ 1, Summable (fun j ↦ |K n (j + 1)|))
    (hK_stoch : ∀ n ≥ 1, ∑' j : ℕ, K n (j + 1) = 1)
    (hu : ∃ M : ℝ, ∀ k ≥ 1, |u k| ≤ M) (c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    kernelSeqApply K (fun k ↦ u k - c) n = kernelSeqApply K u n - c := by
  have hs1 := summable_kernelSeqApply_term hK_summ hu hn
  have hs2 : Summable (fun j : ℕ ↦ K n (j + 1) * c) :=
    (Summable.of_abs (hK_summ n hn)).mul_right c
  have hrew : (fun j : ℕ ↦ K n (j + 1) * (u (j + 1) - c)) =
      fun j : ℕ ↦ K n (j + 1) * u (j + 1) - K n (j + 1) * c := by
    ext j; ring
  rw [kernelSeqApply_def, kernelSeqApply_def, hrew, hs1.tsum_sub hs2, tsum_mul_right,
    hK_stoch n hn, one_mul]

/-- **Karlin's variation-diminishing theorem for infinite sign-regular sequence kernels**
(`\label{def.vd}`, part (i)): if $K$ is $\mathrm{SR}_r$ ($r \ge 1$) with absolutely summable rows
and $u$ is bounded with $S(u) \le r - 1$, then $S(Ku) \le S(u)$. -/
theorem thm_vd_variation_diminishing {r : ℕ} {ε : ℕ → ℤˣ} {K : ℕ → ℕ → ℝ}
    (hr : 1 ≤ r) (hK_summ : ∀ n ≥ 1, Summable (fun j ↦ |K n (j + 1)|))
    (hK_sr : ∀ {m d : ℕ} {rows : Fin m → ℕ} {cols : Fin d → ℕ},
      StrictMono rows → StrictMono cols → (∀ a, 1 ≤ rows a) → (∀ b, 1 ≤ cols b) →
      (Matrix.of fun a b ↦ K (rows a) (cols b)).IsSignRegularOfOrderWith r ε)
    {u : ℕ → ℝ} (hu_bdd : ∃ M : ℝ, ∀ k ≥ 1, |u k| ≤ M)
    (hu_var : seqSignChanges u ≤ ((r - 1 : ℕ) : ℕ∞)) :
    seqSignChanges (kernelSeqApply K u) ≤ seqSignChanges u := by
  rw [seqSignChanges_def, iSup_le_iff]; intro m
  have hliminf := Matrix.weakSignChanges_le_liminf (tendsto_trunc_mulVec hK_summ hu_bdd m)
  have hbound : ∀ N : ℕ,
      Matrix.weakSignChanges
        ((Matrix.of fun a : Fin m ↦ fun b : Fin N ↦ K (a.1 + 1) (b.1 + 1)) *ᵥ prefixVec u N) ≤
          Matrix.weakSignChanges (prefixVec u N) := fun N ↦
    (hK_sr (fun _ _ h ↦ Nat.add_lt_add_right h 1) (fun _ _ h ↦ Nat.add_lt_add_right h 1)
      (fun a ↦ Nat.succ_le_succ (Nat.zero_le a.1))
      (fun b ↦ Nat.succ_le_succ (Nat.zero_le b.1))).weakSignChanges_mulVec_le hr
      (Nat.cast_le.mp ((weakSignChanges_prefix_le_seqSignChanges u N).trans hu_var))
  cases hsu : seqSignChanges u with
  | top => exact le_top
  | coe s =>
    rw [Nat.cast_le]
    refine hliminf.trans (Filter.liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_)
    obtain ⟨N, hN⟩ := hb.exists
    exact hN.trans ((hbound N).trans
      (Nat.cast_le.mp (hsu ▸ weakSignChanges_prefix_le_seqSignChanges u N)))

/-- Monotonicity preservation (`\label{def.vd}`, part (i) special case): a row-stochastic
$\mathrm{TP}_2$ sequence kernel maps bounded nondecreasing sequences on $\mathbb{N}_{\ge 1}$ to
nondecreasing sequences on $\mathbb{N}_{\ge 1}$. -/
theorem thm_vd_monotone {K : ℕ → ℕ → ℝ}
    (hK_summ : ∀ n ≥ 1, Summable (fun j ↦ |K n (j + 1)|))
    (hK_stoch : ∀ n ≥ 1, ∑' j : ℕ, K n (j + 1) = 1)
    (hK_tp2 : ∀ {m d : ℕ} {rows : Fin m → ℕ} {cols : Fin d → ℕ},
      StrictMono rows → StrictMono cols → (∀ a, 1 ≤ rows a) → (∀ b, 1 ≤ cols b) →
      (Matrix.of fun a b ↦ K (rows a) (cols b)).IsTotallyNonnegOfOrder 2)
    {u : ℕ → ℝ} (hu_bdd : ∃ M : ℝ, ∀ k ≥ 1, |u k| ≤ M)
    (hu_mono : MonotoneOn u (Set.Ici 1)) :
    MonotoneOn (kernelSeqApply K u) (Set.Ici 1) := by
  intro n₁ hn₁ n₂ hn₂ hle
  have hn₁' : 1 ≤ n₁ := hn₁
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · by_contra hnot
    have hgt : kernelSeqApply K u n₂ < kernelSeqApply K u n₁ := lt_of_not_ge hnot
    let α : ℝ := (kernelSeqApply K u n₁ + kernelSeqApply K u n₂) / 2
    let y : ℕ → ℝ := fun k ↦ u k - α
    obtain ⟨M, hM⟩ := hu_bdd
    have hy_bdd : ∃ M', ∀ k ≥ 1, |y k| ≤ M' := ⟨M + |α|, fun k hk ↦ by
      dsimp [y]; linarith [abs_sub (u k) α, hM k hk]⟩
    have hy_mono : MonotoneOn y (Set.Ici 1) :=
      fun a ha b hb hab ↦ sub_le_sub_right (hu_mono ha hb hab) α
    have hKy1 : 0 < kernelSeqApply K y n₁ := by
      rw [kernelSeqApply_sub_const hK_summ hK_stoch ⟨M, hM⟩ α hn₁]; dsimp [α]; linarith
    have hKy2 : kernelSeqApply K y n₂ < 0 := by
      rw [kernelSeqApply_sub_const hK_summ hK_stoch ⟨M, hM⟩ α hn₂]; dsimp [α]; linarith
    let m := n₂
    have htend := tendsto_pi_nhds.mp (tendsto_trunc_mulVec hK_summ hy_bdd m)
    let i₁ : Fin m := ⟨n₁ - 1, by dsimp [m]; omega⟩
    let i₂ : Fin m := ⟨n₂ - 1, by dsimp [m]; omega⟩
    have hi₁_eq : prefixVec (kernelSeqApply K y) m i₁ = kernelSeqApply K y n₁ :=
      congr_arg (kernelSeqApply K y) (show n₁ - 1 + 1 = n₁ by omega)
    have hi₂_eq : prefixVec (kernelSeqApply K y) m i₂ = kernelSeqApply K y n₂ :=
      congr_arg (kernelSeqApply K y) (show n₂ - 1 + 1 = n₂ by omega)
    obtain ⟨N, hN1, hN2⟩ :=
      (((htend i₁).eventually (isOpen_Ioi.mem_nhds (hi₁_eq ▸ hKy1))).and
        ((htend i₂).eventually (isOpen_Iio.mem_nhds (hi₂_eq ▸ hKy2)))).exists
    let A : Matrix (Fin m) (Fin N) ℝ :=
      Matrix.of fun a : Fin m ↦ fun b : Fin N ↦ K (a.1 + 1) (b.1 + 1)
    let z := A *ᵥ prefixVec y N
    have hz_ne : z ≠ 0 := fun h0 ↦ by have := congr_fun h0 i₁; dsimp [z, A] at this; linarith
    have hA_tp2 : A.IsTotallyNonnegOfOrder 2 :=
      hK_tp2 (fun _ _ h ↦ Nat.add_lt_add_right h 1) (fun _ _ h ↦ Nat.add_lt_add_right h 1)
        (fun a ↦ Nat.succ_le_succ (Nat.zero_le a.1))
        (fun b ↦ Nat.succ_le_succ (Nat.zero_le b.1))
    have hyN_mono : Monotone (prefixVec y N) := fun a b hab ↦
      hy_mono (by simp : 1 ≤ a.1 + 1) (by simp : 1 ≤ b.1 + 1) (Nat.add_le_add_right hab 1)
    have hyN_le1 : Matrix.weakSignChanges (prefixVec y N) ≤ 1 := by
      by_contra hgt1
      have h2 : 2 ≤ Matrix.weakSignChanges (prefixVec y N) := Nat.lt_of_not_ge hgt1
      have hyN_ne : prefixVec y N ≠ 0 := fun h0 ↦ by
        rw [h0, Matrix.weakSignChanges_zero] at h2; omega
      obtain ⟨idx, θ, hidx, hpos⟩ :=
        (Matrix.le_weakSignChanges_iff_exists_strictMono hyN_ne 2).mp h2
      have h0 := hpos 0; have h1 := hpos 1; have h2' := hpos 2
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, mul_neg, Fin.val_two,
        even_two, Even.neg_pow, one_pow] at h0 h1 h2'
      have hle01 := hyN_mono (hidx.monotone (by decide : (0 : Fin 3) ≤ 1))
      have hle12 := hyN_mono (hidx.monotone (by decide : (1 : Fin 3) ≤ 2))
      rcases Int.units_eq_one_or θ with rfl | rfl <;> norm_num at h0 h1 h2' <;> linarith
    have hz_ge1 : 1 ≤ Matrix.weakSignChanges z := by
      rw [Matrix.le_weakSignChanges_iff_exists_strictMono hz_ne 1]
      let f : Fin 2 → Fin m := fun j ↦ if j = 0 then i₁ else i₂
      have hi12 : i₁ < i₂ := Fin.mk_lt_mk.mpr (by omega)
      refine ⟨f, 1, fun a b hab ↦ ?_, fun j ↦ ?_⟩
      · fin_cases a <;> fin_cases b <;> dsimp [f] <;>
          first | exact absurd hab (by decide) | exact hi12
      · fin_cases j <;> simp [f, z, A, hN1, hN2]
    have hz_eq1 : Matrix.weakSignChanges z = 1 :=
      le_antisymm ((hA_tp2.weakSignChanges_mulVec_le (by omega) (by omega)).trans hyN_le1) hz_ge1
    have hyN_eq1 : Matrix.weakSignChanges (prefixVec y N) = 1 :=
      le_antisymm hyN_le1 (hz_ge1.trans (hA_tp2.weakSignChanges_mulVec_le (by omega) (by omega)))
    have hyN_ne : prefixVec y N ≠ 0 := fun h0 ↦ by
      rw [h0, Matrix.weakSignChanges_zero] at hyN_eq1; omega
    have hyN_first : Matrix.firstNonzeroSign (prefixVec y N) = -1 := by
      obtain ⟨idx, θ, hidx, hpos⟩ :=
        (Matrix.le_weakSignChanges_iff_exists_strictMono hyN_ne 1).mp hyN_eq1.ge
      have hθ := Matrix.sign_eq_firstNonzeroSign_of_weakSignChanges_eq hyN_eq1 hidx hpos
      have h0 := hpos 0; have h1 := hpos 1
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, mul_neg] at h0 h1
      have hle := hyN_mono (hidx.monotone (by decide : (0 : Fin 2) ≤ 1))
      rcases Int.units_eq_one_or θ with rfl | rfl
      · norm_num at h0 h1; linarith
      · rw [← hθ]; rfl
    have hz_first : Matrix.firstNonzeroSign z = -1 := by
      rw [hA_tp2.firstNonzeroSign_mulVec_eq_of_eq (by omega) hz_ne (by omega)
        (hz_eq1.trans hyN_eq1.symm), hyN_first]
    obtain ⟨idx, θ, hidx, hpos⟩ :=
      (Matrix.le_weakSignChanges_iff_exists_strictMono hz_ne 1).mp hz_eq1.ge
    have hθ := Matrix.sign_eq_firstNonzeroSign_of_weakSignChanges_eq hz_eq1 hidx hpos
    rw [hz_first] at hθ
    obtain rfl : θ = -1 := by
      rcases Int.units_eq_one_or θ with rfl | rfl <;> first | rfl | (norm_num at hθ)
    have h0 := hpos 0; have h1 := hpos 1
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, Fin.val_zero, pow_zero,
      mul_one, neg_mul, one_mul, Left.neg_pos_iff, Fin.val_one, pow_one, mul_neg, neg_neg] at h0 h1
    have h01 : idx 0 < idx 1 := hidx (by decide : (0 : Fin 2) < 1)
    have hi12 : i₁ < i₂ := by change n₁ - 1 < n₂ - 1; omega
    have hne : idx 0 ≠ i₁ := fun heq ↦ by rw [heq] at h0; linarith
    rcases lt_or_gt_of_ne hne with hlt0 | hgt0
    · have : 2 ≤ Matrix.weakSignChanges z :=
        two_le_weakSignChanges_of_alt hlt0 hi12 (-1) (by simpa [z, A] using h0)
          (by simpa [z, A] using hN1) (by simpa [z, A] using hN2)
      omega
    · have : 2 ≤ Matrix.weakSignChanges z :=
        two_le_weakSignChanges_of_alt hgt0 h01 1 (by simpa [z, A] using hN1)
          (by simpa [z, A] using h0) (by simpa [z, A] using h1)
      omega

/-- Antitonicity preservation (`\label{def.vd}`, part (i) special case): a row-stochastic
$\mathrm{TP}_2$ sequence kernel maps bounded nonincreasing sequences on $\mathbb{N}_{\ge 1}$ to
nonincreasing sequences on $\mathbb{N}_{\ge 1}$. -/
theorem thm_vd_antitone {K : ℕ → ℕ → ℝ}
    (hK_summ : ∀ n ≥ 1, Summable (fun j ↦ |K n (j + 1)|))
    (hK_stoch : ∀ n ≥ 1, ∑' j : ℕ, K n (j + 1) = 1)
    (hK_tp2 : ∀ {m d : ℕ} {rows : Fin m → ℕ} {cols : Fin d → ℕ},
      StrictMono rows → StrictMono cols → (∀ a, 1 ≤ rows a) → (∀ b, 1 ≤ cols b) →
      (Matrix.of fun a b ↦ K (rows a) (cols b)).IsTotallyNonnegOfOrder 2)
    {u : ℕ → ℝ} (hu_bdd : ∃ M : ℝ, ∀ k ≥ 1, |u k| ≤ M)
    (hu_anti : AntitoneOn u (Set.Ici 1)) :
    AntitoneOn (kernelSeqApply K u) (Set.Ici 1) := by
  obtain ⟨M, hM⟩ := hu_bdd
  have hmono := thm_vd_monotone hK_summ hK_stoch hK_tp2
    ⟨M, fun k hk ↦ by simpa using hM k hk⟩ hu_anti.neg
  have hneg_apply : ∀ n ≥ 1, kernelSeqApply K (-u) n = -kernelSeqApply K u n := fun n hn ↦ by
    simp only [kernelSeqApply_def, Pi.neg_apply, mul_neg]
    exact (summable_kernelSeqApply_term hK_summ ⟨M, hM⟩ hn).hasSum.neg.tsum_eq
  intro a ha b hb hab
  have h : kernelSeqApply K (-u) a ≤ kernelSeqApply K (-u) b := hmono ha hb hab
  rwa [hneg_apply a ha, hneg_apply b hb, neg_le_neg_iff] at h

/-- **Counterexample to the literal non-stochastic monotonicity claim in Theorem 2.7
(`\label{def.vd}`, part (i), `myopic_20251225.tex:142-145`)**: the rank-1 kernel
$K(n, j) = c_n 2^{-j}$ ($c_2 = 1$, $c_n = 2$ for $n \ne 2$) has strictly positive entries,
absolutely summable rows, and is $\mathrm{SR}_r$ (with $\varepsilon \equiv 1$, i.e.,
$\mathrm{TP}_r$) for every $r \in \mathbb{N}$, yet maps the bounded constant sequence $u \equiv 1$
to $Ku = c$, which is neither monotone nor antitone on $\mathbb{N}_{\ge 1}$. -/
theorem counterexample_thm_vd_monotone :
    let c : ℕ → ℝ := fun n ↦ if n = 2 then 1 else 2
    let K : ℕ → ℕ → ℝ := fun n j ↦ c n * (1 / 2 : ℝ) ^ j
    let u : ℕ → ℝ := fun _ ↦ 1
    (∀ n ≥ 1, ∀ j ≥ 1, 0 < K n j) ∧
      (∀ n ≥ 1, Summable (fun j : ℕ ↦ |K n (j + 1)|)) ∧
      (∀ (r : ℕ) {m d : ℕ} {rows : Fin m → ℕ} {cols : Fin d → ℕ},
        StrictMono rows → StrictMono cols → (∀ a, 1 ≤ rows a) → (∀ b, 1 ≤ cols b) →
        (Matrix.of fun a b ↦ K (rows a) (cols b)).IsSignRegularOfOrderWith r (fun _ ↦ 1) ∧
          (Matrix.of fun a b ↦ K (rows a) (cols b)).IsTotallyNonnegOfOrder r) ∧
      (MonotoneOn u (Set.Ici 1) ∧ AntitoneOn u (Set.Ici 1) ∧ (∀ k ≥ 1, |u k| ≤ 1)) ∧
      (¬ MonotoneOn (kernelSeqApply K u) (Set.Ici 1) ∧
        ¬ AntitoneOn (kernelSeqApply K u) (Set.Ici 1)) := by
  intro c K u
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by dsimp [c]; split_ifs <;> norm_num
  have hK_pos : ∀ n ≥ 1, ∀ j ≥ 1, 0 < K n j := fun n _ j _ ↦ mul_pos (hc_pos n) (by positivity)
  have hK_summ : ∀ n ≥ 1, Summable (fun j : ℕ ↦ |K n (j + 1)|) := fun n hn ↦ by
    have hgeom : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).summable
    refine (hgeom.mul_left (c n * (1 / 2))).congr fun j ↦ ?_
    rw [abs_of_pos (hK_pos n hn (j + 1) (by omega))]; dsimp [K]; rw [pow_succ']; ring
  have hK_tp : ∀ (r : ℕ) {m d : ℕ} {rows : Fin m → ℕ} {cols : Fin d → ℕ},
      StrictMono rows → StrictMono cols → (∀ a, 1 ≤ rows a) → (∀ b, 1 ≤ cols b) →
      (Matrix.of fun a b ↦ K (rows a) (cols b)).IsTotallyNonnegOfOrder r := by
    intro r m d rows cols _ _ _ _ k _ r' c' _ _
    rcases k with _ | _ | k
    · simp [Matrix.det_isEmpty]
    · rw [Matrix.det_fin_one]; exact (mul_pos (hc_pos _) (by positivity)).le
    · change 0 ≤ (Matrix.of fun a b : Fin (k + 2) ↦
        c (rows (r' a)) * (Matrix.of fun (_ : Fin (k + 2)) (q : Fin (k + 2)) ↦
          (1 / 2 : ℝ) ^ cols (c' q)) a b).det
      rw [Matrix.det_mul_column,
        Matrix.det_zero_of_row_eq (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
          (by simp) (funext fun _ ↦ rfl), mul_zero]
  have hKu : ∀ n, kernelSeqApply K u n = c n := fun n ↦ by
    rw [kernelSeqApply_def]
    have hrew : (fun j : ℕ ↦ K n (j + 1) * u (j + 1)) =
        fun j ↦ (c n * (1 / 2)) * (1 / 2 : ℝ) ^ j := by
      ext j; dsimp [K, u]; rw [pow_succ']; ring
    rw [hrew, tsum_mul_left, tsum_geometric_two]; ring
  refine ⟨hK_pos, hK_summ, fun r _ _ _ _ hr hc hr1 hc1 ↦
    ⟨(Matrix.isSignRegularOfOrderWith_one_iff_isTotallyNonnegOfOrder r _).mpr
      (hK_tp r hr hc hr1 hc1), hK_tp r hr hc hr1 hc1⟩,
    ⟨fun _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl, fun _ _ ↦ by simp [u]⟩,
    ⟨fun hm ↦ ?_, fun ha ↦ ?_⟩⟩
  · have := hm (by decide : (1 : ℕ) ∈ Set.Ici 1) (by decide : (2 : ℕ) ∈ Set.Ici 1) (by omega)
    rw [hKu 1, hKu 2] at this; norm_num [c] at this
  · have := ha (by decide : (2 : ℕ) ∈ Set.Ici 1) (by decide : (3 : ℕ) ∈ Set.Ici 1) (by omega)
    rw [hKu 2, hKu 3] at this; norm_num [c] at this

/-- **Sign-pattern preservation at equality of sign variations** (`\label{def.vd}`, part (ii)):
when $S(Ku) = S(u) = k$ with $1 \le k \le r - 1$ and $\varepsilon_k \varepsilon_{k+1} = 1$,
every sufficiently long prefix of $Ku$ has the same initial nonzero sign as every sufficiently
long prefix of $u$. -/
theorem thm_vd_firstSign_eq {r k : ℕ} {ε : ℕ → ℤˣ} {K : ℕ → ℕ → ℝ}
    (hr : 1 ≤ r) (hk1 : 1 ≤ k) (hkr : k ≤ r - 1) (hε : ε k * ε (k + 1) = 1)
    (hK_summ : ∀ n ≥ 1, Summable (fun j ↦ |K n (j + 1)|))
    (hK_sr : ∀ {m d : ℕ} {rows : Fin m → ℕ} {cols : Fin d → ℕ},
      StrictMono rows → StrictMono cols → (∀ a, 1 ≤ rows a) → (∀ b, 1 ≤ cols b) →
      (Matrix.of fun a b ↦ K (rows a) (cols b)).IsSignRegularOfOrderWith r ε)
    {u : ℕ → ℝ} (hu_bdd : ∃ M : ℝ, ∀ k ≥ 1, |u k| ≤ M)
    (hu_eq : seqSignChanges u = (k : ℕ∞))
    (hv_eq : seqSignChanges (kernelSeqApply K u) = (k : ℕ∞)) :
    ∃ M₀ N₀ : ℕ, ∀ m ≥ M₀, ∀ N ≥ N₀,
      Matrix.weakSignChanges (fun i : Fin m ↦ kernelSeqApply K u (i.1 + 1)) = k ∧
      Matrix.weakSignChanges (fun i : Fin N ↦ u (i.1 + 1)) = k ∧
      Matrix.firstNonzeroSign (fun i : Fin m ↦ kernelSeqApply K u (i.1 + 1)) =
        Matrix.firstNonzeroSign (fun i : Fin N ↦ u (i.1 + 1)) := by
  obtain ⟨M₀, hM₀⟩ := (natCast_le_seqSignChanges_iff (kernelSeqApply K u) k).mp hv_eq.ge
  obtain ⟨N₀, hN₀⟩ := (natCast_le_seqSignChanges_iff u k).mp hu_eq.ge
  refine ⟨M₀, N₀, fun m hm N hN ↦ ?_⟩
  have hvm_eq : Matrix.weakSignChanges (prefixVec (kernelSeqApply K u) m) = k :=
    le_antisymm (Nat.cast_le.mp (hv_eq ▸ weakSignChanges_prefix_le_seqSignChanges _ m))
      (hM₀.trans (prefixVec_mono (kernelSeqApply K u) hm))
  have huN_eq : Matrix.weakSignChanges (prefixVec u N) = k :=
    le_antisymm (Nat.cast_le.mp (hu_eq ▸ weakSignChanges_prefix_le_seqSignChanges u N))
      (hN₀.trans (prefixVec_mono u hN))
  have hvm_ne : prefixVec (kernelSeqApply K u) m ≠ 0 := fun h0 ↦ by
    rw [h0, Matrix.weakSignChanges_zero] at hvm_eq; omega
  obtain ⟨idx, θ, hidx, hpos⟩ :=
    (Matrix.le_weakSignChanges_iff_exists_strictMono hvm_ne k).mp hvm_eq.ge
  have hθ := Matrix.sign_eq_firstNonzeroSign_of_weakSignChanges_eq hvm_eq hidx hpos
  have htend := tendsto_pi_nhds.mp (tendsto_trunc_mulVec hK_summ hu_bdd m)
  have hev_idx : ∀ᶠ L in Filter.atTop,
      ∀ j : Fin (k + 1),
        0 < (θ : ℝ) * (-1 : ℝ) ^ j.1 *
          ((Matrix.of fun a : Fin m ↦ fun b : Fin L ↦ K (a.1 + 1) (b.1 + 1)) *ᵥ
            prefixVec u L) (idx j) := by
    rw [Filter.eventually_all]; intro j
    exact (tendsto_const_nhds.mul (htend (idx j))).eventually (isOpen_Ioi.mem_nhds (hpos j))
  obtain ⟨L, hLN, hL_alt⟩ := ((Filter.eventually_ge_atTop N).and hev_idx).exists
  let A : Matrix (Fin m) (Fin L) ℝ :=
    Matrix.of fun a : Fin m ↦ fun b : Fin L ↦ K (a.1 + 1) (b.1 + 1)
  let z := A *ᵥ prefixVec u L
  have hA : A.IsSignRegularOfOrderWith r ε :=
    hK_sr (fun _ _ h ↦ Nat.add_lt_add_right h 1) (fun _ _ h ↦ Nat.add_lt_add_right h 1)
      (fun _ ↦ by omega) (fun _ ↦ by omega)
  have huL_eq : Matrix.weakSignChanges (prefixVec u L) = k :=
    le_antisymm (Nat.cast_le.mp (hu_eq ▸ weakSignChanges_prefix_le_seqSignChanges u L))
      (huN_eq ▸ prefixVec_mono u hLN)
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    have h0' : 0 < (θ : ℝ) * (-1 : ℝ) ^ (0 : Fin (k + 1)).1 * z (idx 0) := hL_alt 0
    rw [h0] at h0'; simp at h0'
  have hz_eq : Matrix.weakSignChanges z = k := le_antisymm
    ((hA.weakSignChanges_mulVec_le hr (huL_eq.le.trans hkr)).trans huL_eq.le)
    ((Matrix.le_weakSignChanges_iff_exists_strictMono hz_ne k).mpr ⟨idx, θ, hidx, hL_alt⟩)
  have hz_first_vm : Matrix.firstNonzeroSign z =
      Matrix.firstNonzeroSign (prefixVec (kernelSeqApply K u) m) := by
    rw [← Matrix.sign_eq_firstNonzeroSign_of_weakSignChanges_eq hz_eq hidx hL_alt, hθ]
  have hz_first_uL : Matrix.firstNonzeroSign z = Matrix.firstNonzeroSign (prefixVec u L) := by
    have h := hA.firstNonzeroSign_mulVec_eq_of_eq hr hz_ne (huL_eq.le.trans hkr)
      (hz_eq.trans huL_eq.symm)
    rwa [huL_eq, ite_eq_right (Nat.ne_of_gt hk1), hε, Units.val_one, sign_pos zero_lt_one,
      one_mul] at h
  have huN_ne : prefixVec u L ∘ Fin.castLE hLN ≠ 0 := fun h0 ↦ by
    change prefixVec u N = 0 at h0; rw [h0, Matrix.weakSignChanges_zero] at huN_eq; omega
  have huN_first : Matrix.firstNonzeroSign (prefixVec u N) =
      Matrix.firstNonzeroSign (prefixVec u L) :=
    Matrix.firstNonzeroSign_comp_strictMono_eq_of_eq (Fin.strictMono_castLE hLN) huN_ne
      (huN_eq.trans huL_eq.symm)
  exact ⟨hvm_eq, huN_eq, hz_first_vm.symm.trans (hz_first_uL.trans huN_first.symm)⟩

/-- Preservation of the $(-, +, -)$ sign pattern when $S(Ku) = S(u) = 2$, $r \ge 3$, and
$\varepsilon_2 \varepsilon_3 = 1$ (`\label{def.vd}`, part (ii) for $k = 2$). -/
theorem thm_vd_minusPlusMinus {r : ℕ} {ε : ℕ → ℤˣ} {K : ℕ → ℕ → ℝ}
    (hr : 3 ≤ r) (hε : ε 2 * ε 3 = 1)
    (hK_summ : ∀ n ≥ 1, Summable (fun j ↦ |K n (j + 1)|))
    (hK_sr : ∀ {m d : ℕ} {rows : Fin m → ℕ} {cols : Fin d → ℕ},
      StrictMono rows → StrictMono cols → (∀ a, 1 ≤ rows a) → (∀ b, 1 ≤ cols b) →
      (Matrix.of fun a b ↦ K (rows a) (cols b)).IsSignRegularOfOrderWith r ε)
    {u : ℕ → ℝ} (hu_bdd : ∃ M : ℝ, ∀ k ≥ 1, |u k| ≤ M)
    (hu_eq : seqSignChanges u = 2)
    (hv_eq : seqSignChanges (kernelSeqApply K u) = 2)
    (hu_mpm : HasMinusPlusMinusSignChanges u) :
    HasMinusPlusMinusSignChanges (kernelSeqApply K u) := by
  refine ⟨hv_eq.le, fun _ ↦ ?_⟩
  obtain ⟨i₀, j₀, k₀, hi₀1, hi₀j₀, hj₀k₀, hui₀, huj₀, huk₀⟩ := hu_mpm.2 hu_eq
  obtain ⟨M₀, N₀, hmain⟩ :=
    thm_vd_firstSign_eq (by omega : 1 ≤ r) (by omega : 1 ≤ 2) (by omega : 2 ≤ r - 1) hε
      hK_summ hK_sr hu_bdd hu_eq hv_eq
  let m := max M₀ 1
  let N := max N₀ k₀
  obtain ⟨hvm_eq, huN_eq, hfirst_eq⟩ := hmain m (le_max_left _ _) N (le_max_left _ _)
  change Matrix.weakSignChanges (prefixVec (kernelSeqApply K u) m) = 2 at hvm_eq
  change Matrix.weakSignChanges (prefixVec u N) = 2 at huN_eq
  change Matrix.firstNonzeroSign (prefixVec (kernelSeqApply K u) m) =
    Matrix.firstNonzeroSign (prefixVec u N) at hfirst_eq
  let idx₀ : Fin 3 → Fin N := mkTriple ⟨i₀ - 1, by dsimp [N]; omega⟩
    ⟨j₀ - 1, by dsimp [N]; omega⟩ ⟨k₀ - 1, by dsimp [N]; omega⟩
  have hidx₀ : StrictMono idx₀ :=
    strictMono_mkTriple (by change i₀ - 1 < j₀ - 1; omega) (by change j₀ - 1 < k₀ - 1; omega)
  have hpos₀ : ∀ a : Fin 3, 0 < ((-1 : ℤˣ) : ℝ) * (-1 : ℝ) ^ a.1 * prefixVec u N (idx₀ a) := by
    intro a; fin_cases a <;> simp [idx₀, mkTriple, prefixVec, Nat.sub_add_cancel hi₀1,
      Nat.sub_add_cancel (by omega : 1 ≤ j₀), Nat.sub_add_cancel (by omega : 1 ≤ k₀),
      hui₀, huj₀, huk₀]
  have huN_first : Matrix.firstNonzeroSign (prefixVec u N) = SignType.sign ((-1 : ℤˣ) : ℤ) :=
    (Matrix.sign_eq_firstNonzeroSign_of_weakSignChanges_eq huN_eq (θ := -1) hidx₀ hpos₀).symm
  obtain ⟨a, b, d, hab, hbd, ha, hb, hd⟩ :=
    exists_alt_of_weakSignChanges_eq_two hvm_eq (hfirst_eq.trans huN_first)
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
    neg_neg, Left.neg_pos_iff, prefixVec] at ha hb hd
  exact ⟨a.1 + 1, b.1 + 1, d.1 + 1, by omega, Nat.add_lt_add_right hab 1,
    Nat.add_lt_add_right hbd 1, ha, hb, hd⟩

/-- **Karlin's variation-diminishing theorem**: combined variation-diminishing
bound and sign-pattern preservation at equality of sign changes. -/
theorem thm_vd {r : ℕ} {ε : ℕ → ℤˣ} {K : ℕ → ℕ → ℝ}
    (hr : 1 ≤ r) (hK_summ : ∀ n ≥ 1, Summable (fun j ↦ |K n (j + 1)|))
    (hK_sr : ∀ {m d : ℕ} {rows : Fin m → ℕ} {cols : Fin d → ℕ},
      StrictMono rows → StrictMono cols → (∀ a, 1 ≤ rows a) → (∀ b, 1 ≤ cols b) →
      (Matrix.of fun a b ↦ K (rows a) (cols b)).IsSignRegularOfOrderWith r ε)
    {u : ℕ → ℝ} (hu_bdd : ∃ M : ℝ, ∀ k ≥ 1, |u k| ≤ M)
    (hu_var : seqSignChanges u ≤ ((r - 1 : ℕ) : ℕ∞)) :
    seqSignChanges (kernelSeqApply K u) ≤ seqSignChanges u ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ r - 1 → ε k * ε (k + 1) = 1 →
        seqSignChanges u = (k : ℕ∞) → seqSignChanges (kernelSeqApply K u) = (k : ℕ∞) →
        ∃ M₀ N₀ : ℕ, ∀ m ≥ M₀, ∀ N ≥ N₀,
          Matrix.firstNonzeroSign (fun i : Fin m ↦ kernelSeqApply K u (i.1 + 1)) =
            Matrix.firstNonzeroSign (fun i : Fin N ↦ u (i.1 + 1))) :=
  ⟨thm_vd_variation_diminishing hr hK_summ hK_sr hu_bdd hu_var,
    fun _ hk1 hkr hε hu_eq hv_eq ↦
      let ⟨M₀, N₀, h⟩ := thm_vd_firstSign_eq hr hk1 hkr hε hK_summ hK_sr hu_bdd hu_eq hv_eq
      ⟨M₀, N₀, fun m hm N hN ↦ (h m hm N hN).2.2⟩⟩

/-! ### 4. Preservation of quasi-unimodality by $\mathrm{TP}_3$ stochastic kernels -/

/-- **Theorem**: if $K$ is a row-stochastic $\mathrm{TP}_3$ kernel on
$\mathbb{N}_{\ge 1}$ and $u : \mathbb{N} \to \mathbb{R}$ is bounded and quasi-unimodal, then
$v = Ku$ is quasi-unimodal. If in addition $v$ attains its supremum, then $v$ is unimodal. -/
theorem thm_unimodality {K : ℕ → ℕ → ℝ}
    (hK_stoch : ∀ n ≥ 1, ∑' j : ℕ, K n (j + 1) = 1)
    (hK_tp3 : ∀ {m d : ℕ} {rows : Fin m → ℕ} {cols : Fin d → ℕ},
      StrictMono rows → StrictMono cols → (∀ a, 1 ≤ rows a) → (∀ b, 1 ≤ cols b) →
      (Matrix.of fun a b ↦ K (rows a) (cols b)).IsTotallyNonnegOfOrder 3)
    {u : ℕ → ℝ} (hu_bdd : ∃ M : ℝ, ∀ k ≥ 1, |u k| ≤ M)
    (hu_quasi : IsQuasiUnimodalSeq u) :
    IsQuasiUnimodalSeq (kernelSeqApply K u) ∧
      (AttainsSupremumSeq (kernelSeqApply K u) → IsUnimodalSeq (kernelSeqApply K u)) := by
  have hK_nonneg : ∀ n ≥ 1, ∀ j ≥ 1, 0 ≤ K n j := fun n hn j hj ↦ by
    have h1 := hK_tp3 (rows := fun _ : Fin 1 ↦ n) (cols := fun _ : Fin 1 ↦ j)
      (fun a b hab ↦ absurd hab (by omega)) (fun a b hab ↦ absurd hab (by omega))
      (fun _ ↦ hn) (fun _ ↦ hj)
    simpa [Matrix.det_fin_one] using h1 (k := 1) (by omega) (rows := fun _ : Fin 1 ↦ 0)
      (cols := fun _ : Fin 1 ↦ 0) (fun a b hab ↦ absurd hab (by omega))
      (fun a b hab ↦ absurd hab (by omega))
  have hK_summ : ∀ n ≥ 1, Summable (fun j ↦ |K n (j + 1)|) := fun n hn ↦ by
    have hs : Summable (fun j : ℕ ↦ K n (j + 1)) := by
      by_contra hnot; have hsum1 := hK_stoch n hn
      rw [tsum_eq_zero_of_not_summable hnot] at hsum1; norm_num at hsum1
    exact hs.congr fun j ↦ (abs_of_nonneg (hK_nonneg n hn (j + 1) (by omega))).symm
  have hK_sr3 : ∀ {m d : ℕ} {rows : Fin m → ℕ} {cols : Fin d → ℕ},
      StrictMono rows → StrictMono cols → (∀ a, 1 ≤ rows a) → (∀ b, 1 ≤ cols b) →
      (Matrix.of fun a b ↦ K (rows a) (cols b)).IsSignRegularOfOrderWith 3 (fun _ ↦ 1) :=
    fun hrows hcols hr hc ↦
      (Matrix.isSignRegularOfOrderWith_one_iff_isTotallyNonnegOfOrder 3 _).mpr
        (hK_tp3 hrows hcols hr hc)
  have hv_quasi : IsQuasiUnimodalSeq (kernelSeqApply K u) := by
    intro c; obtain ⟨M, hM⟩ := hu_bdd
    let u_c : ℕ → ℝ := fun k ↦ u k - c
    have huc_bdd : ∃ M', ∀ k ≥ 1, |u_c k| ≤ M' := ⟨M + |c|, fun k hk ↦ by
      dsimp [u_c]; linarith [abs_sub (u k) c, hM k hk]⟩
    have huc_mpm : HasMinusPlusMinusSignChanges u_c := hu_quasi c
    have hshift_eq : ∀ n ≥ 1, kernelSeqApply K u n - c = kernelSeqApply K u_c n :=
      fun n hn ↦ (kernelSeqApply_sub_const hK_summ hK_stoch ⟨M, hM⟩ c hn).symm
    have hcongr : HasMinusPlusMinusSignChanges (fun n ↦ kernelSeqApply K u n - c) ↔
        HasMinusPlusMinusSignChanges (kernelSeqApply K u_c) := by
      simp only [hasMinusPlusMinusSignChanges_def, seqSignChanges_congr hshift_eq]
      refine and_congr_right fun _ ↦ imp_congr_right fun _ ↦
        exists_congr fun i ↦ exists_congr fun j ↦ exists_congr fun k ↦
          ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, hshift_eq i h1 ▸ h4,
            hshift_eq j (h1.trans h2.le) ▸ h5, hshift_eq k (h1.trans (h2.trans h3).le) ▸ h6⟩,
           fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, (hshift_eq i h1).symm ▸ h4,
            (hshift_eq j (h1.trans h2.le)).symm ▸ h5,
            (hshift_eq k (h1.trans (h2.trans h3).le)).symm ▸ h6⟩⟩
    rw [hcongr]
    have hle : seqSignChanges (kernelSeqApply K u_c) ≤ seqSignChanges u_c :=
      thm_vd_variation_diminishing (by omega : 1 ≤ 3) hK_summ hK_sr3 huc_bdd huc_mpm.1
    refine ⟨hle.trans huc_mpm.1, fun heq2 ↦ ?_⟩
    have huc_eq2 : seqSignChanges u_c = 2 := le_antisymm huc_mpm.1 (heq2 ▸ hle)
    exact (thm_vd_minusPlusMinus (by omega : 3 ≤ 3) (by decide) hK_summ hK_sr3 huc_bdd
      huc_eq2 heq2 huc_mpm).2 heq2
  exact ⟨hv_quasi, fun hv_sup ↦ (lemma_sign_chg (kernelSeqApply K u)).mpr ⟨hv_quasi, hv_sup⟩⟩

private lemma not_pmp_mulVec_of_isTotallyNonnegOfOrder_three {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsTotallyNonnegOfOrder 3) {x : Fin n → ℝ}
    (hx_not_pmp : ¬ ∃ a b d : Fin n, a < b ∧ b < d ∧ 0 < x a ∧ x b < 0 ∧ 0 < x d) :
    ¬ ∃ i j k : Fin m, i < j ∧ j < k ∧
      0 < (A *ᵥ x) i ∧ (A *ᵥ x) j < 0 ∧ 0 < (A *ᵥ x) k := by
  rintro ⟨i, j, k, hij, hjk, hi, hj, hk⟩
  let z := A *ᵥ x
  have hx_le2 : Matrix.weakSignChanges x ≤ 2 := weakSignChanges_le_two_of_not_pmp hx_not_pmp
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    have := congr_fun h0 i; change (A *ᵥ x) i = 0 at this; linarith
  have hz_ge2 : 2 ≤ Matrix.weakSignChanges z :=
    two_le_weakSignChanges_of_alt hij hjk 1 (by simpa [z] using hi)
      (by simpa [z] using hj) (by simpa [z] using hk)
  have hz_eq2 : Matrix.weakSignChanges z = 2 :=
    le_antisymm ((hA.weakSignChanges_mulVec_le (by omega) (by omega)).trans hx_le2) hz_ge2
  have hx_eq2 : Matrix.weakSignChanges x = 2 :=
    le_antisymm hx_le2 (hz_ge2.trans (hA.weakSignChanges_mulVec_le (by omega) (by omega)))
  have hz_first : Matrix.firstNonzeroSign z = SignType.sign ((1 : ℤˣ) : ℤ) :=
    (Matrix.sign_eq_firstNonzeroSign_of_weakSignChanges_eq hz_eq2 (θ := 1)
      (strictMono_mkTriple hij hjk)
      (fun r ↦ by fin_cases r <;> simp [mkTriple, z, hi, hj, hk])).symm
  have hx_first : Matrix.firstNonzeroSign x = SignType.sign ((1 : ℤˣ) : ℤ) := by
    have h := hA.firstNonzeroSign_mulVec_eq_of_eq (by omega) hz_ne (by omega)
      (hz_eq2.trans hx_eq2.symm)
    rw [hz_first] at h; exact h.symm
  obtain ⟨a, b, d, hab, hbd, ha, hb, hd⟩ := exists_alt_of_weakSignChanges_eq_two hx_eq2 hx_first
  simp only [Units.val_one, Int.cast_one, one_mul, neg_mul, Left.neg_pos_iff] at ha hb hd
  exact hx_not_pmp ⟨a, b, d, hab, hbd, ha, hb, hd⟩

/-- **Finite-matrix corollary**: if $K \in \mathbb{R}^{m \times n}$
($m \ge 2$) is row-stochastic and $\mathrm{TP}_3$, and $u \in \mathbb{R}^n$ is quasiconcave
($\min(u_a, u_c) \le u_b$ for all $a < b < c$), then the finite sequence $v = Ku$ is unimodal
on $[1, m]$. -/
theorem thm_unimodality_finite {m n : ℕ} (hm : 2 ≤ m) {K : Matrix (Fin m) (Fin n) ℝ}
    (hK_stoch : ∀ i : Fin m, ∑ j : Fin n, K i j = 1)
    (hK_tp3 : K.IsTotallyNonnegOfOrder 3)
    {u : Fin n → ℝ}
    (hu : ∀ a b c : Fin n, a < b → b < c → min (u a) (u c) ≤ u b) :
    IsUnimodalOnIcc (fun k ↦ if h : 1 ≤ k ∧ k ≤ m then (K *ᵥ u) ⟨k - 1, by omega⟩ else 0) 1 m := by
  have hmin : ∀ i j k : Fin m, i < j → j < k →
      min ((K *ᵥ u) i) ((K *ᵥ u) k) ≤ (K *ᵥ u) j := fun i j k hij hjk ↦ by
    by_contra hlt; push Not at hlt
    let c : ℝ := ((K *ᵥ u) j + min ((K *ᵥ u) i) ((K *ᵥ u) k)) / 2
    have hcm : c < min ((K *ᵥ u) i) ((K *ᵥ u) k) := by dsimp [c]; linarith
    have hci : c < (K *ᵥ u) i := lt_of_lt_of_le hcm (min_le_left _ _)
    have hck : c < (K *ᵥ u) k := lt_of_lt_of_le hcm (min_le_right _ _)
    have hcj : (K *ᵥ u) j < c := by dsimp [c]; linarith
    let uc : Fin n → ℝ := fun q ↦ u q - c
    have hshift : ∀ r : Fin m, (K *ᵥ uc) r = (K *ᵥ u) r - c := fun r ↦ by
      simp only [Matrix.mulVec, dotProduct, uc, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hK_stoch r, one_mul]
    have huc_not_pmp : ¬ ∃ a b d : Fin n, a < b ∧ b < d ∧ 0 < uc a ∧ uc b < 0 ∧ 0 < uc d := by
      rintro ⟨a, b, d, hab, hbd, ha, hb, hd⟩
      have := hu a b d hab hbd
      have : c < min (u a) (u d) := lt_min (sub_pos.mp ha) (sub_pos.mp hd)
      linarith [sub_neg.mp hb]
    exact not_pmp_mulVec_of_isTotallyNonnegOfOrder_three hK_tp3 huc_not_pmp
      ⟨i, j, k, hij, hjk, by rw [hshift]; linarith, by rw [hshift]; linarith,
        by rw [hshift]; linarith⟩
  refine isUnimodalOnIcc_of_min_le (by omega) fun i j k hi hij hjk hkm ↦ ?_
  rw [dite_eq_left ⟨hi, by omega⟩, dite_eq_left ⟨by omega, hkm⟩, dite_eq_left ⟨by omega, by omega⟩]
  exact hmin ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩ ⟨k - 1, by omega⟩
    (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))

private lemma strictMono_finThree_pair (f : Fin 2 → Fin 3) (hf : StrictMono f) :
    (f 0 = 0 ∧ f 1 = 1) ∨ (f 0 = 0 ∧ f 1 = 2) ∨ (f 0 = 1 ∧ f 1 = 2) := by
  have : (f 0).1 < (f 1).1 := hf (by decide); omega

/-- **Concrete counterexample (`myopic_20251225.tex:150-157`)**: the $3 \times 3$ matrix
`K` with rows `(10, 5, 0)`, `(8, 4, 3)`, `(4, 3, 8)` is $\mathrm{TP}_2$
(`IsTotallyNonnegOfOrder 2`), not $\mathrm{TP}_3$ (`det K = -30 < 0`), and maps the unimodal
vector `u = ![3, 3.5, 3.15]` to `K *ᵥ u = ![47.5, 47.45, 47.7]`, which fails unimodality. -/
theorem exists_tpTwo_not_tpThree_not_unimodal :
    let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => 10 | 0, 1 => 5 | 0, 2 => 0
      | 1, 0 => 8  | 1, 1 => 4 | 1, 2 => 3
      | 2, 0 => 4  | 2, 1 => 3 | _, _ => 8
    let u : Fin 3 → ℝ := ![3, 3.5, 3.15]
    K.IsTotallyNonnegOfOrder 2 ∧
      ¬ K.IsTotallyNonnegOfOrder 3 ∧
      K *ᵥ u = ![47.5, 47.45, 47.7] ∧
      IsUnimodalOnIcc (fun k ↦ if h : 1 ≤ k ∧ k ≤ 3 then u ⟨k - 1, by omega⟩ else 0) 1 3 ∧
      ¬ IsUnimodalOnIcc
        (fun k ↦ if h : 1 ≤ k ∧ k ≤ 3 then (K *ᵥ u) ⟨k - 1, by omega⟩ else 0) 1 3 := by
  intro K u
  have hTP2 : K.IsTotallyNonnegOfOrder 2 := fun k hk2 rows cols hrows hcols ↦ by
    interval_cases k
    · simp [Matrix.det_isEmpty]
    · rw [Matrix.det_fin_one]
      have := (rows 0).2; have := (cols 0).2
      interval_cases hri : (rows 0).1 <;> interval_cases hcj : (cols 0).1 <;>
        norm_num [K, hri, hcj]
    · rw [Matrix.det_fin_two]
      rcases strictMono_finThree_pair rows hrows with ⟨r0, r1⟩ | ⟨r0, r1⟩ | ⟨r0, r1⟩ <;>
        rcases strictMono_finThree_pair cols hcols with ⟨c0, c1⟩ | ⟨c0, c1⟩ | ⟨c0, c1⟩ <;>
        norm_num [K, r0, r1, c0, c1]
  have hnotTP3 : ¬ K.IsTotallyNonnegOfOrder 3 := fun hTP3 ↦ by
    have hdet := hTP3 (k := 3) le_rfl (rows := id) (cols := id) strictMono_id strictMono_id
    rw [Matrix.submatrix_id_id, Matrix.det_fin_three] at hdet; norm_num [K] at hdet
  have hKu : K *ᵥ u = ![47.5, 47.45, 47.7] := by
    ext i; fin_cases i <;> simp [K, u, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hu_uni :
      IsUnimodalOnIcc (fun k ↦ if h : 1 ≤ k ∧ k ≤ 3 then u ⟨k - 1, by omega⟩ else 0) 1 3 := by
    refine ⟨2, 2, by omega, le_rfl, by omega, ?_,
      fun i j h1 hij h2 ↦ by obtain rfl := le_antisymm hij (h2.trans h1); rfl, ?_⟩
    · intro i j hi1 hij hj2; have : i ≤ 3 := (by omega); have : j ≤ 3 := (by omega)
      interval_cases i <;> interval_cases j <;> norm_num [u]
    · intro i j hi2 hij hj3; have : i ≤ 3 := (by omega); have : j ≤ 3 := (by omega)
      interval_cases i <;> interval_cases j <;> norm_num [u]
  have hKu_not_uni :
      ¬ IsUnimodalOnIcc
        (fun k ↦ if h : 1 ≤ k ∧ k ≤ 3 then (K *ᵥ u) ⟨k - 1, by omega⟩ else 0) 1 3 := by
    rw [hKu]; rintro ⟨k₁, k₂, hk1, hk12, hk23, hinc, hconst, hdec⟩
    have : k₁ ≤ 3 := (by omega); have : k₂ ≤ 3 := (by omega)
    interval_cases k₁ <;> interval_cases k₂
    · have := hdec 1 3 (by omega) (by omega) le_rfl; norm_num at this
    · have := hdec 2 3 (by omega) (by omega) le_rfl; norm_num at this
    · have := hconst 1 2 (by omega) (by omega) (by omega); norm_num at this
    · have := hinc 1 2 (by omega) (by omega) (by omega); norm_num at this
    · have := hinc 1 2 (by omega) (by omega) (by omega); norm_num at this
    · have := hinc 1 2 (by omega) (by omega) (by omega); norm_num at this
  exact ⟨hTP2, hnotTP3, hKu, hu_uni, hKu_not_uni⟩

/-! ### 5. Bridge to the embedded Bernoulli Markov chain -/

/-- Action of the $n$-step embedded transition kernel $P^n$ on a function
$f : \mathrm{WithTop}\ \mathbb{N} \to \mathbb{R}$:
$(P^n f)(i) = \sum_{j \in S} P^n(i, j)\,f(j)$. -/
noncomputable def embeddedSeqApply (p : ℕ → ℝ) (n : ℕ) (f : WithTop ℕ → ℝ)
    (i : WithTop ℕ) : ℝ :=
  ∑' j : WithTop ℕ, embeddedTransitionPow p n i j * f j

/-- Unfolding formula for `embeddedSeqApply`. -/
theorem embeddedSeqApply_def (p : ℕ → ℝ) (n : ℕ) (f : WithTop ℕ → ℝ) (i : WithTop ℕ) :
    embeddedSeqApply p n f i = ∑' j : WithTop ℕ, embeddedTransitionPow p n i j * f j := by
  unfold embeddedSeqApply; rfl

private lemma embeddedTransitionPow_top_coe (p : ℕ → ℝ) (n b : ℕ) :
    embeddedTransitionPow p n ⊤ (b : WithTop ℕ) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [embeddedTransitionPow_succ]
    have hzero : (fun k : WithTop ℕ ↦
        embeddedTransition p ⊤ k * embeddedTransitionPow p n k (b : WithTop ℕ)) = 0 := by
      ext k; cases k with
      | top => simp [ih]
      | coe c => simp [embeddedTransition_top_coe]
    rw [hzero]; exact tsum_zero

private lemma embeddedTransitionPow_coe_zero_of_pos (p : ℕ → ℝ) (n : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    embeddedTransitionPow p n (a : WithTop ℕ) ((0 : ℕ) : WithTop ℕ) = 0 := by
  induction n generalizing a with
  | zero =>
    rw [embeddedTransitionPow_zero, ite_eq_right_iff]
    intro h; have : a = 0 := WithTop.coe_inj.mp h; omega
  | succ n ih =>
    rw [embeddedTransitionPow_succ]
    have hzero : (fun k : WithTop ℕ ↦
        embeddedTransition p (a : WithTop ℕ) k *
          embeddedTransitionPow p n k ((0 : ℕ) : WithTop ℕ)) = 0 := by
      ext k; cases k with
      | top => exact mul_eq_zero_of_right _ (embeddedTransitionPow_top_coe p n 0)
      | coe c =>
        rcases Nat.eq_zero_or_pos c with rfl | hc
        · have h0 : embeddedTransition p (a : WithTop ℕ) ((0 : ℕ) : WithTop ℕ) = 0 := by
            rw [embeddedTransition_coe_coe, ite_eq_right (by omega)]
          exact mul_eq_zero_of_left h0 _
        · exact mul_eq_zero_of_right _ (ih hc)
    rw [hzero]; exact tsum_zero

/-- A function `f : WithTop ℕ → ℝ` is quasi-unimodal on the extended state space
$S = \{0, 1, 2, \dots, \infty\}$ if for every $i < j < k$ in `WithTop ℕ`,
$\min(f(i), f(k)) \le f(j)$ (equivalently, $f - c$ has no $(+, -, +)$ sign pattern for any
$c \in \mathbb{R}$). -/
def IsQuasiUnimodalWithTop (f : WithTop ℕ → ℝ) : Prop :=
  ∀ i j k : WithTop ℕ, i < j → j < k → min (f i) (f k) ≤ f j

/-- Unfolding formula for `IsQuasiUnimodalWithTop`. -/
theorem isQuasiUnimodalWithTop_def (f : WithTop ℕ → ℝ) :
    IsQuasiUnimodalWithTop f ↔
      ∀ i j k : WithTop ℕ, i < j → j < k → min (f i) (f k) ≤ f j := Iff.rfl

/-- `IsQuasiUnimodalWithTop f` holds iff for every `c : ℝ`, `f - c` has no strictly increasing
triple `i < j < k` in `WithTop ℕ` with sign pattern `(+, -, +)`. -/
theorem isQuasiUnimodalWithTop_iff_not_plusMinusPlus (f : WithTop ℕ → ℝ) :
    IsQuasiUnimodalWithTop f ↔
      ∀ c : ℝ, ¬ ∃ i j k : WithTop ℕ, i < j ∧ j < k ∧
        0 < f i - c ∧ f j - c < 0 ∧ 0 < f k - c := by
  constructor
  · rintro h c ⟨i, j, k, hij, hjk, hi, hj, hk⟩
    have hm := h i j k hij hjk
    have hc_lt : c < min (f i) (f k) := lt_min (sub_pos.mp hi) (sub_pos.mp hk)
    linarith [sub_neg.mp hj]
  · intro h i j k hij hjk
    by_contra hlt; push Not at hlt
    let c : ℝ := (f j + min (f i) (f k)) / 2
    have hcm : c < min (f i) (f k) := by dsimp [c]; linarith
    have hcj : f j < c := by dsimp [c]; linarith
    exact h c ⟨i, j, k, hij, hjk, sub_pos.mpr (lt_of_lt_of_le hcm (min_le_left _ _)),
      sub_neg.mpr hcj, sub_pos.mpr (lt_of_lt_of_le hcm (min_le_right _ _))⟩

private def liftStateAll (M : ℕ) (m : Fin (M + 2)) : WithTop ℕ :=
  if m.1 ≤ M then (m.1 : WithTop ℕ) else ⊤

private lemma strictMono_liftStateAll (M : ℕ) : StrictMono (liftStateAll M) := by
  intro a b hab
  have ha : a.1 < M + 2 := a.2; have hb : b.1 < M + 2 := b.2
  dsimp [liftStateAll]; split_ifs with haM hbM hbM
  · exact WithTop.coe_lt_coe.mpr hab
  · exact WithTop.coe_lt_top a.1
  all_goals omega

private lemma sum_liftStateAll_eq (M : ℕ) (g : WithTop ℕ → ℝ) :
    ∑ m : Fin (M + 2), g (liftStateAll M m) =
      g ⊤ + ∑ k ∈ Finset.range (M + 1), g (k : WithTop ℕ) := by
  rw [Fin.sum_univ_castSucc,
    show g (liftStateAll M (Fin.last (M + 1))) = g ⊤ by
      dsimp [liftStateAll]; rw [ite_eq_right_iff.mpr (by simp)],
    show ∑ i : Fin (M + 1), g (liftStateAll M i.castSucc) =
        ∑ k ∈ Finset.range (M + 1), g (k : WithTop ℕ) by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp [liftStateAll]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_iff.mp i.2) h],
    add_comm]

private lemma tendsto_sum_liftStateAll {g : WithTop ℕ → ℝ} (hg : Summable g) :
    Tendsto (fun M : ℕ ↦ ∑ m : Fin (M + 2), g (liftStateAll M m))
      atTop (𝓝 (∑' k : WithTop ℕ, g k)) := by
  have hnat : Summable (fun k : ℕ ↦ g (k : WithTop ℕ)) := hg.comp_injective WithTop.coe_injective
  have hsplit : HasSum g (g ⊤ + ∑' n : ℕ, g (n : WithTop ℕ)) := by
    let h : WithTop ℕ → ℝ := fun x ↦ if x = ⊤ then 0 else g x
    have hsupp : ∀ x : WithTop ℕ, x ∉ Set.range ((↑) : ℕ → WithTop ℕ) → h x = 0 := fun x hx ↦ by
      cases x with | top => simp [h] | coe n => exact absurd ⟨n, rfl⟩ hx
    have hh : HasSum h (∑' n : ℕ, g (n : WithTop ℕ)) :=
      (WithTop.coe_injective.hasSum_iff hsupp).mp
        ((by ext n; simp [h] : h ∘ ((↑) : ℕ → WithTop ℕ) = fun n : ℕ ↦ g (n : WithTop ℕ)) ▸
          hnat.hasSum)
    exact ((hasSum_ite_eq (⊤ : WithTop ℕ) (g ⊤)).add hh).congr_fun fun x ↦ by cases x <;> simp [h]
  simp_rw [sum_liftStateAll_eq]; rw [hsplit.tsum_eq]
  exact tendsto_const_nhds.add (hnat.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))

private lemma summable_embeddedSeqApply_term {p : ℕ → ℝ}
    (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1) (n : ℕ) {f : WithTop ℕ → ℝ}
    (hbdd : ∃ M : ℝ, ∀ x : WithTop ℕ, |f x| ≤ M) (i : WithTop ℕ) :
    Summable (fun j : WithTop ℕ ↦ embeddedTransitionPow p n i j * f j) := by
  obtain ⟨M, hM⟩ := hbdd
  refine Summable.of_norm_bounded ((hasSum_embeddedTransitionPow hp n i).summable.mul_right M)
    fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (embeddedTransitionPow_nonneg hp n i j)]
  exact mul_le_mul_of_nonneg_left (hM j) (embeddedTransitionPow_nonneg hp n i j)

/-- **Preservation of quasi-unimodality under $P^n$**:
for every $n \in \mathbb{N}$ and bounded quasi-unimodal function
$f : \mathrm{WithTop}\ \mathbb{N} \to \mathbb{R}$ on the extended state space
$S = \{0, 1, 2, \dots, \infty\}$, the $n$-step expected payoff $P^n f$ is quasi-unimodal on $S$. -/
theorem lemma_nth_transition_quasi {p : ℕ → ℝ}
    (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1) (n : ℕ) {f : WithTop ℕ → ℝ}
    (hbdd : ∃ M : ℝ, ∀ x : WithTop ℕ, |f x| ≤ M)
    (hf_quasi : IsQuasiUnimodalWithTop f) :
    IsQuasiUnimodalWithTop (embeddedSeqApply p n f) := by
  intro i j k hij hjk
  by_contra hlt; push Not at hlt
  let v : WithTop ℕ → ℝ := embeddedSeqApply p n f
  let c : ℝ := (v j + min (v i) (v k)) / 2
  have hc_lt_min : c < min (v i) (v k) := by dsimp [c, v]; linarith
  have hci : c < v i := lt_of_lt_of_le hc_lt_min (min_le_left _ _)
  have hck : c < v k := lt_of_lt_of_le hc_lt_min (min_le_right _ _)
  have hcj : v j < c := by dsimp [c, v]; linarith
  let fc : WithTop ℕ → ℝ := fun x ↦ f x - c
  have hfc_summ : ∀ x : WithTop ℕ,
      Summable (fun r : WithTop ℕ ↦ embeddedTransitionPow p n x r * fc r) := fun x ↦
    ((summable_embeddedSeqApply_term hp n hbdd x).sub
      ((hasSum_embeddedTransitionPow hp n x).summable.mul_right c)).congr fun r ↦ by
        dsimp [fc]; ring
  have hfc_eq : ∀ x : WithTop ℕ,
      ∑' r : WithTop ℕ, embeddedTransitionPow p n x r * fc r = v x - c := fun x ↦ by
    have hrew : (fun r : WithTop ℕ ↦ embeddedTransitionPow p n x r * fc r) =
        fun r ↦ embeddedTransitionPow p n x r * f r -
          embeddedTransitionPow p n x r * c := by ext r; dsimp [fc]; ring
    rw [hrew, (summable_embeddedSeqApply_term hp n hbdd x).tsum_sub
      ((hasSum_embeddedTransitionPow hp n x).summable.mul_right c),
      tsum_mul_right, embeddedTransitionPow_stochastic hp n x, one_mul]; rfl
  let rows : Fin 3 → WithTop ℕ := mkTriple i j k
  let A (M : ℕ) : Matrix (Fin 3) (Fin (M + 2)) ℝ :=
    Matrix.of fun a' q ↦ embeddedTransitionPow p n (rows a') (liftStateAll M q)
  let x (M : ℕ) : Fin (M + 2) → ℝ := fun q ↦ fc (liftStateAll M q)
  have htend : ∀ a : Fin 3,
      Tendsto (fun M : ℕ ↦ (A M *ᵥ x M) a) atTop (𝓝 (v (rows a) - c)) := fun a ↦ by
    have hpoint : ∀ M : ℕ, (A M *ᵥ x M) a =
        ∑ q : Fin (M + 2), embeddedTransitionPow p n (rows a) (liftStateAll M q) *
          fc (liftStateAll M q) := fun M ↦ by simp [A, x, Matrix.mulVec, dotProduct]
    simp_rw [hpoint]; rw [← hfc_eq (rows a)]; exact tendsto_sum_liftStateAll (hfc_summ (rows a))
  obtain ⟨M, hM0, hM1, hM2⟩ :=
    (((htend 0).eventually (isOpen_Ioi.mem_nhds (sub_pos.mpr hci))).and
      (((htend 1).eventually (isOpen_Iio.mem_nhds (sub_neg.mpr hcj))).and
        ((htend 2).eventually (isOpen_Ioi.mem_nhds (sub_pos.mpr hck))))).exists
  have hA_tp3 : (A M).IsTotallyNonnegOfOrder 3 :=
    ((embeddedTransitionPow_isTotallyNonneg hp n).submatrix
      (strictMono_mkTriple hij hjk) (strictMono_liftStateAll M)).ofOrder 3
  have hx_not_pmp : ¬ ∃ a b d : Fin (M + 2), a < b ∧ b < d ∧
      0 < x M a ∧ x M b < 0 ∧ 0 < x M d := by
    rintro ⟨a, b, d, hab, hbd, ha, hb, hd⟩
    exact (isQuasiUnimodalWithTop_iff_not_plusMinusPlus f).mp hf_quasi c
      ⟨liftStateAll M a, liftStateAll M b, liftStateAll M d,
        strictMono_liftStateAll M hab, strictMono_liftStateAll M hbd, ha, hb, hd⟩
  exact not_pmp_mulVec_of_isTotallyNonnegOfOrder_three hA_tp3 hx_not_pmp
    ⟨0, 1, 2, by decide, by decide, hM0, hM1, hM2⟩

/-- Restriction of `lemma_nth_transition_quasi` to $\mathbb{N}_{\ge 1}$ when $f$ is nonnegative
on $\mathbb{N}_{\ge 1}$ and vanishes at $\infty$: the $n$-step expected payoff sequence
$k \mapsto (P^n f)(k)$ is quasi-unimodal on $\mathbb{N}_{\ge 1}$. -/
theorem embeddedSeqApply_preserves_quasiUnimodal {p : ℕ → ℝ}
    (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1) (n : ℕ) {f : WithTop ℕ → ℝ}
    (hbdd : ∃ M : ℝ, ∀ k : ℕ, 1 ≤ k → |f (k : WithTop ℕ)| ≤ M)
    (hf_nonneg : ∀ k : ℕ, 0 ≤ f ((k + 1 : ℕ) : WithTop ℕ))
    (hf_top : f ⊤ = 0)
    (hf_quasi : IsQuasiUnimodalSeq (fun k ↦ f (k : WithTop ℕ))) :
    IsQuasiUnimodalSeq (fun k ↦ embeddedSeqApply p n f (k : WithTop ℕ)) := by
  let f' : WithTop ℕ → ℝ := fun x ↦ if x = WithTop.some 0 then 0 else f x
  have hf'_pos : ∀ k : ℕ, 1 ≤ k → f' (WithTop.some k) = f (k : WithTop ℕ) := fun k hk ↦ by
    dsimp [f']; exact ite_eq_right_iff.mpr fun h ↦ by have : k = 0 := WithTop.coe_inj.mp h; omega
  have hbdd' : ∃ M' : ℝ, ∀ x : WithTop ℕ, |f' x| ≤ M' := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨max M 0, fun x ↦ ?_⟩
    cases x with
    | top => simp [f', hf_top]
    | coe k =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [f']
      · rw [hf'_pos k hk]; exact (hM k hk).trans (le_max_left M 0)
  have hf'_quasi : IsQuasiUnimodalWithTop f' := by
    intro i j k hij hjk
    cases j with
    | top => exact absurd hjk not_top_lt
    | coe b =>
      cases i with
      | top => exact absurd hij not_top_lt
      | coe a =>
        have hab : a < b := WithTop.coe_lt_coe.mp hij
        have hfb_nn : 0 ≤ f' (WithTop.some b) := by
          rw [hf'_pos b (by omega), show b = (b - 1) + 1 by omega]; exact hf_nonneg (b - 1)
        rcases Nat.eq_zero_or_pos a with rfl | ha1
        · rw [show f' (WithTop.some 0) = 0 by simp [f']]; exact (min_le_left _ _).trans hfb_nn
        · cases k with
          | top => rw [show f' ⊤ = 0 by simp [f', hf_top]]; exact (min_le_right _ _).trans hfb_nn
          | coe c =>
            have hbc : b < c := WithTop.coe_lt_coe.mp hjk
            rw [hf'_pos a ha1, hf'_pos b (by omega), hf'_pos c (by omega)]
            exact (isQuasiUnimodalSeq_iff_min_le _).mp hf_quasi a b c ha1 hab hbc
  have hres := lemma_nth_transition_quasi hp n hbdd' hf'_quasi
  have heq : ∀ k : ℕ, 1 ≤ k →
      embeddedSeqApply p n f' (k : WithTop ℕ) = embeddedSeqApply p n f (k : WithTop ℕ) := by
    intro k hk; simp only [embeddedSeqApply_def]; congr 1; ext r
    by_cases hr : r = WithTop.some 0
    · subst hr
      rw [show (WithTop.some 0 : WithTop ℕ) = ((0 : ℕ) : WithTop ℕ) from rfl,
        embeddedTransitionPow_coe_zero_of_pos p n hk, zero_mul, zero_mul]
    · congr 1; dsimp [f']; exact ite_eq_right_iff.mpr fun h ↦ absurd h hr
  rw [isQuasiUnimodalSeq_iff_min_le]; intro i j k hi1 hij hjk
  rw [← heq i hi1, ← heq j (hi1.trans hij.le), ← heq k (hi1.trans (hij.trans hjk).le)]
  exact hres i j k (WithTop.coe_lt_coe.mpr hij) (WithTop.coe_lt_coe.mpr hjk)

end

end Papers.arxiv_2411_07103
