module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Cera Da Conceição, "Multinomial
   Catalan Numbers and Lucas Analogues", arXiv:2410.04857 (v1), https://arxiv.org/abs/2410.04857
   (J. Integer Sequences 26 (2023) Article 23.9.7). Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2410_04857.Consequences

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Multi-Catalan Parameter Table, Fast Lucas Evaluator, and Shared Valuation Helpers

This module defines the Appendix Table C (`\label{TableC}`, `main.tex` lines 1138–1163)
multi-Catalan parameter predicates and Lemma 25 (`\label{exceptions}`, `main.tex` lines 848–863)
exception predicate of Joaquim Cera Da Conceição, *"Multinomial Catalan Numbers and Lucas
Analogues"* (`arXiv:2410.04857v1`), together with the fast Lucas evaluator and shared rank/valuation
lemmas used across the Section 6 integrality and classification proofs.

## Main declarations

- `Papers.arxiv_2410_04857.IsTableCMultiCatalanPos`,
  `Papers.arxiv_2410_04857.IsTableCMultiCatalan`,
  `Papers.arxiv_2410_04857.IsTableCException`: parameter predicates for Table C pairs and their
  non-integrality indices.
- `Papers.arxiv_2410_04857.lucasPairFast`,
  `Papers.arxiv_2410_04857.lucasRank_eq_of_first_dvd`,
  `Papers.arxiv_2410_04857.not_isMultiCatalan_by_witness`: linear-time Lucas evaluator, exact
  rank certification from initial divisibility checks, and Lemma 23 non-multi-Catalan witness check.
- `Papers.arxiv_2410_04857.exists_param_of_dvd_lucasSeqInt`,
  `Papers.arxiv_2410_04857.padicValInt_lucasSeqInt_param`,
  `Papers.arxiv_2410_04857.pv_binom_lam1_pos`,
  `Papers.arxiv_2410_04857.pv_binom_lam1_two_rank`,
  `Papers.arxiv_2410_04857.exists_ge_two_val_le_of_rank_eq`: $\lambda \rho p^j - 1$ valuation
  formulas and lower bounds extracted from multi-Catalan hypotheses.
-/

public section

namespace Papers.arxiv_2410_04857

/-! ### 1. Multi-Catalan Parameter Table and Exception Predicates -/

/-- Positive-$P$ multi-Catalan parameter table predicate for $l \ge 2$ and $P > 0$. -/
def IsTableCMultiCatalanPos (l : ℕ) (P Q : ℤ) : Prop :=
  (l = 2 ∧ ((P = 1 ∧ Q ≠ 1) ∨ (P = 2 ∧ ¬ (2 : ℤ) ∣ Q ∧ Q ≠ 1))) ∨
  (l = 3 ∧ ((P = 1 ∧ Q = -5) ∨ (P = 1 ∧ Q = -2) ∨ (P = 1 ∧ Q = -1) ∨ (P = 1 ∧ Q = 2) ∨
    (P = 1 ∧ Q = 3) ∨ (P = 1 ∧ Q = 4) ∨ (P = 1 ∧ Q = 7) ∨ (P = 2 ∧ Q = 3) ∨ (P = 2 ∧ Q = 5) ∨
    (P = 2 ∧ Q = 7) ∨ (P = 3 ∧ Q = 7) ∨ (P = 3 ∧ Q = 8) ∨ (P = 3 ∧ Q = 10) ∨ (P = 3 ∧ Q = 11) ∨
    (P = 6 ∧ Q = 35) ∨ (P = 6 ∧ Q = 37))) ∨
  (l = 4 ∧ ((P = 1 ∧ Q = -1) ∨ (P = 1 ∧ Q = 2))) ∨
  (l = 5 ∧ ((P = 1 ∧ Q = -1) ∨ (P = 1 ∧ Q = 2) ∨ (P = 1 ∧ Q = 3))) ∨
  (l = 6 ∧ ((P = 1 ∧ Q = -1) ∨ (P = 1 ∧ Q = 2))) ∨ (l = 7 ∧ P = 1 ∧ Q = 2) ∨
  (l = 8 ∧ P = 1 ∧ Q = 2)

theorem isTableCMultiCatalanPos_def (l : ℕ) (P Q : ℤ) :
    IsTableCMultiCatalanPos l P Q =
      ((l = 2 ∧ ((P = 1 ∧ Q ≠ 1) ∨ (P = 2 ∧ ¬ (2 : ℤ) ∣ Q ∧ Q ≠ 1))) ∨
      (l = 3 ∧ ((P = 1 ∧ Q = -5) ∨ (P = 1 ∧ Q = -2) ∨ (P = 1 ∧ Q = -1) ∨ (P = 1 ∧ Q = 2) ∨
        (P = 1 ∧ Q = 3) ∨ (P = 1 ∧ Q = 4) ∨ (P = 1 ∧ Q = 7) ∨ (P = 2 ∧ Q = 3) ∨ (P = 2 ∧ Q = 5) ∨
        (P = 2 ∧ Q = 7) ∨ (P = 3 ∧ Q = 7) ∨ (P = 3 ∧ Q = 8) ∨ (P = 3 ∧ Q = 10) ∨
        (P = 3 ∧ Q = 11) ∨ (P = 6 ∧ Q = 35) ∨ (P = 6 ∧ Q = 37))) ∨
      (l = 4 ∧ ((P = 1 ∧ Q = -1) ∨ (P = 1 ∧ Q = 2))) ∨
      (l = 5 ∧ ((P = 1 ∧ Q = -1) ∨ (P = 1 ∧ Q = 2) ∨ (P = 1 ∧ Q = 3))) ∨
      (l = 6 ∧ ((P = 1 ∧ Q = -1) ∨ (P = 1 ∧ Q = 2))) ∨ (l = 7 ∧ P = 1 ∧ Q = 2) ∨
      (l = 8 ∧ P = 1 ∧ Q = 2)) := by
  unfold IsTableCMultiCatalanPos; rfl

theorem isTableCMultiCatalanPos_iff {l : ℕ} {P Q : ℤ} :
    IsTableCMultiCatalanPos l P Q ↔
      (l = 2 ∧ ((P = 1 ∧ Q ≠ 1) ∨ (P = 2 ∧ ¬ (2 : ℤ) ∣ Q ∧ Q ≠ 1))) ∨
      (l = 3 ∧ ((P = 1 ∧ Q = -5) ∨ (P = 1 ∧ Q = -2) ∨ (P = 1 ∧ Q = -1) ∨ (P = 1 ∧ Q = 2) ∨
        (P = 1 ∧ Q = 3) ∨ (P = 1 ∧ Q = 4) ∨ (P = 1 ∧ Q = 7) ∨ (P = 2 ∧ Q = 3) ∨ (P = 2 ∧ Q = 5) ∨
        (P = 2 ∧ Q = 7) ∨ (P = 3 ∧ Q = 7) ∨ (P = 3 ∧ Q = 8) ∨ (P = 3 ∧ Q = 10) ∨
        (P = 3 ∧ Q = 11) ∨ (P = 6 ∧ Q = 35) ∨ (P = 6 ∧ Q = 37))) ∨
      (l = 4 ∧ ((P = 1 ∧ Q = -1) ∨ (P = 1 ∧ Q = 2))) ∨
      (l = 5 ∧ ((P = 1 ∧ Q = -1) ∨ (P = 1 ∧ Q = 2) ∨ (P = 1 ∧ Q = 3))) ∨
      (l = 6 ∧ ((P = 1 ∧ Q = -1) ∨ (P = 1 ∧ Q = 2))) ∨ (l = 7 ∧ P = 1 ∧ Q = 2) ∨
      (l = 8 ∧ P = 1 ∧ Q = 2) := by
  rw [isTableCMultiCatalanPos_def]

@[simp] theorem isTableCMultiCatalanPos_two {P Q : ℤ} :
    IsTableCMultiCatalanPos 2 P Q ↔ (P = 1 ∧ Q ≠ 1) ∨ (P = 2 ∧ ¬ (2 : ℤ) ∣ Q ∧ Q ≠ 1) := by
  simp [isTableCMultiCatalanPos_iff]

@[simp] theorem isTableCMultiCatalanPos_three {P Q : ℤ} :
    IsTableCMultiCatalanPos 3 P Q ↔
      (P = 1 ∧ Q = -5) ∨ (P = 1 ∧ Q = -2) ∨ (P = 1 ∧ Q = -1) ∨ (P = 1 ∧ Q = 2) ∨
      (P = 1 ∧ Q = 3) ∨ (P = 1 ∧ Q = 4) ∨ (P = 1 ∧ Q = 7) ∨ (P = 2 ∧ Q = 3) ∨ (P = 2 ∧ Q = 5) ∨
      (P = 2 ∧ Q = 7) ∨ (P = 3 ∧ Q = 7) ∨ (P = 3 ∧ Q = 8) ∨ (P = 3 ∧ Q = 10) ∨ (P = 3 ∧ Q = 11) ∨
      (P = 6 ∧ Q = 35) ∨ (P = 6 ∧ Q = 37) := by
  simp [isTableCMultiCatalanPos_iff]

@[simp] theorem isTableCMultiCatalanPos_four {P Q : ℤ} :
    IsTableCMultiCatalanPos 4 P Q ↔ (P = 1 ∧ Q = -1) ∨ (P = 1 ∧ Q = 2) := by
  simp [isTableCMultiCatalanPos_iff]

@[simp] theorem isTableCMultiCatalanPos_five {P Q : ℤ} :
    IsTableCMultiCatalanPos 5 P Q ↔ (P = 1 ∧ Q = -1) ∨ (P = 1 ∧ Q = 2) ∨ (P = 1 ∧ Q = 3) := by
  simp [isTableCMultiCatalanPos_iff]

@[simp] theorem isTableCMultiCatalanPos_six {P Q : ℤ} :
    IsTableCMultiCatalanPos 6 P Q ↔ (P = 1 ∧ Q = -1) ∨ (P = 1 ∧ Q = 2) := by
  simp [isTableCMultiCatalanPos_iff]

@[simp] theorem isTableCMultiCatalanPos_seven {P Q : ℤ} :
    IsTableCMultiCatalanPos 7 P Q ↔ P = 1 ∧ Q = 2 := by
  simp [isTableCMultiCatalanPos_iff]

@[simp] theorem isTableCMultiCatalanPos_eight {P Q : ℤ} :
    IsTableCMultiCatalanPos 8 P Q ↔ P = 1 ∧ Q = 2 := by
  simp [isTableCMultiCatalanPos_iff]

/-- Sign-invariant multi-Catalan parameter table predicate (`IsTableCMultiCatalanPos` evaluated at
$|P|$). -/
def IsTableCMultiCatalan (l : ℕ) (P Q : ℤ) : Prop :=
  IsTableCMultiCatalanPos l (P.natAbs : ℤ) Q

theorem isTableCMultiCatalan_def (l : ℕ) (P Q : ℤ) :
    IsTableCMultiCatalan l P Q = IsTableCMultiCatalanPos l (P.natAbs : ℤ) Q := by
  unfold IsTableCMultiCatalan; rfl

@[simp]
theorem isTableCMultiCatalan_iff {l : ℕ} {P Q : ℤ} :
    IsTableCMultiCatalan l P Q ↔ IsTableCMultiCatalanPos l (P.natAbs : ℤ) Q := by
  rw [isTableCMultiCatalan_def]

/-- Sign invariance of `IsTableCMultiCatalan` under $P \mapsto -P$. -/
theorem isTableCMultiCatalan_neg_left (l : ℕ) (P Q : ℤ) :
    IsTableCMultiCatalan l (-P) Q ↔ IsTableCMultiCatalan l P Q := by
  simp

/-- For $P > 0$, `IsTableCMultiCatalan l P Q` coincides with `IsTableCMultiCatalanPos l P Q`. -/
theorem isTableCMultiCatalan_of_pos {l : ℕ} {P Q : ℤ} (hP : 0 < P) :
    IsTableCMultiCatalan l P Q ↔ IsTableCMultiCatalanPos l P Q := by
  rw [isTableCMultiCatalan_iff, Int.natAbs_of_nonneg hP.le]

/-- Non-integrality exception predicate for `lucasnomialCatalan P Q l n` on `IsTableCMultiCatalan`
pairs: $n = l - 1$ when $l$ is prime and $l \mid \Delta$, $n = l - 2$ when $l$ is prime and
$\rho_U(l) = l - 1$, or $(|P|, Q, l, n) = (1, -1, 6, 5)$. -/
def IsTableCException (l : ℕ) (P Q : ℤ) (n : ℕ) : Prop :=
  (l.Prime ∧ (l : ℤ) ∣ (P ^ 2 - 4 * Q) ∧ n = l - 1) ∨
    (l.Prime ∧ lucasRank P Q l = l - 1 ∧ n = l - 2) ∨
    (P.natAbs = 1 ∧ Q = -1 ∧ l = 6 ∧ n = 5)

theorem isTableCException_def (l : ℕ) (P Q : ℤ) (n : ℕ) :
    IsTableCException l P Q n =
      ((l.Prime ∧ (l : ℤ) ∣ (P ^ 2 - 4 * Q) ∧ n = l - 1) ∨
        (l.Prime ∧ lucasRank P Q l = l - 1 ∧ n = l - 2) ∨
        (P.natAbs = 1 ∧ Q = -1 ∧ l = 6 ∧ n = 5)) := by
  unfold IsTableCException; rfl

@[simp]
theorem isTableCException_iff {l : ℕ} {P Q : ℤ} {n : ℕ} :
    IsTableCException l P Q n ↔
      (l.Prime ∧ (l : ℤ) ∣ (P ^ 2 - 4 * Q) ∧ n = l - 1) ∨
        (l.Prime ∧ lucasRank P Q l = l - 1 ∧ n = l - 2) ∨
        (P.natAbs = 1 ∧ Q = -1 ∧ l = 6 ∧ n = 5) := by
  rw [isTableCException_def]

/-- Sign invariance of `IsTableCException` under $P \mapsto -P$. -/
theorem isTableCException_neg_left (l : ℕ) (P Q : ℤ) (n : ℕ) :
    IsTableCException l (-P) Q n ↔ IsTableCException l P Q n := by
  simp [IsTableCException, LucasSequence.lucasRank_neg_left]

/-- Positive-$P$ characterization of `IsTableCException`. -/
theorem isTableCException_of_pos {l : ℕ} {P Q : ℤ} (hP : 0 < P) (n : ℕ) :
    IsTableCException l P Q n ↔
      (l.Prime ∧ (l : ℤ) ∣ (P ^ 2 - 4 * Q) ∧ n = l - 1) ∨
        (l.Prime ∧ lucasRank P Q l = l - 1 ∧ n = l - 2) ∨
        (P = 1 ∧ Q = -1 ∧ l = 6 ∧ n = 5) := by
  rw [isTableCException_iff]
  have h1 : P.natAbs = 1 ↔ P = 1 := by omega
  rw [h1]

/-! ### 2. Fast Lucas Evaluator and Shared Rank/Valuation Lemmas -/

/-- Linear-time pair evaluator computing `(lucasSeqInt P Q k, lucasSeqInt P Q (k + 1))`. -/
@[expose]
def lucasPairFast (P Q : ℤ) : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | k + 1 =>
    let p := lucasPairFast P Q k
    (p.2, P * p.2 - Q * p.1)

/-- Closed-form identification of `lucasPairFast P Q k` with consecutive terms of `lucasSeqInt`. -/
theorem lucasPairFast_eq (P Q : ℤ) (k : ℕ) :
    lucasPairFast P Q k = (lucasSeqInt P Q k, lucasSeqInt P Q (k + 1)) := by
  induction k with
  | zero => simp [lucasPairFast]
  | succ k ih => simp [lucasPairFast, ih, lucasSeqInt_add_two]

/-- First coordinate of `lucasPairFast P Q k` equals `lucasSeqInt P Q k`. -/
theorem lucasSeqInt_eq_lucasPairFast_fst (P Q : ℤ) (k : ℕ) :
    lucasSeqInt P Q k = (lucasPairFast P Q k).1 :=
  (congrArg Prod.fst (lucasPairFast_eq P Q k)).symm

private lemma coprime_natAbs_of_not_dvd {p : ℕ} {Q : ℤ} (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q) :
    Nat.Coprime p Q.natAbs :=
  hp.coprime_iff_not_dvd.mpr fun h ↦ hpQ (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))

private lemma two_le_lucasRank_of_not_dvd {P Q : ℤ} {p : ℕ} (hp : p.Prime)
    (hpQ : ¬ (p : ℤ) ∣ Q) : 2 ≤ lucasRank P Q p := by
  have hcop := coprime_natAbs_of_not_dvd hp hpQ
  have hpos := lucasRank_pos P hp.one_lt.le hcop
  by_contra! hlt
  have hd := dvd_lucasSeqInt_lucasRank P hp.one_lt.le hcop
  rw [show lucasRank P Q p = 1 by omega, lucasSeqInt_one] at hd
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hd)

/-- Certifies `lucasRank P Q p = ρ` from divisibility of `U_ρ` and non-divisibility on
`[1, ρ)`. -/
theorem lucasRank_eq_of_first_dvd {P Q : ℤ} {p ρ : ℕ} (hp : p.Prime)
    (hpQ : ¬ (p : ℤ) ∣ Q) (hρ : 1 ≤ ρ) (hdvd : (p : ℤ) ∣ (lucasPairFast P Q ρ).1)
    (hmin : ∀ k ∈ Finset.Ico 1 ρ, ¬ (p : ℤ) ∣ (lucasPairFast P Q k).1) :
    lucasRank P Q p = ρ := by
  rw [← lucasSeqInt_eq_lucasPairFast_fst] at hdvd
  have hcop := coprime_natAbs_of_not_dvd hp hpQ
  have hle : lucasRank P Q p ≤ ρ := lucasRank_le_of_dvd hp.one_lt.le hcop hρ hdvd
  have hpos : 1 ≤ lucasRank P Q p := lucasRank_pos P hp.one_lt.le hcop
  have hdvd_rank : (p : ℤ) ∣ (lucasPairFast P Q (lucasRank P Q p)).1 := by
    rw [← lucasSeqInt_eq_lucasPairFast_fst]
    exact dvd_lucasSeqInt_lucasRank P hp.one_lt.le hcop
  by_contra hne
  exact hmin (lucasRank P Q p) (Finset.mem_Ico.mpr ⟨hpos, lt_of_le_of_ne hle hne⟩) hdvd_rank

/-- Parametric decomposition `n = λ ρ p^j - 1` (`p ∤ λ`) whenever `p ∣ U_{n+1}` and `p ∤ Q`. -/
theorem exists_param_of_dvd_lucasSeqInt {P Q : ℤ} {p n : ℕ} (hp : p.Prime)
    (hpQ : ¬ (p : ℤ) ∣ Q) (hdvd : (p : ℤ) ∣ lucasSeqInt P Q (n + 1)) :
    ∃ lam j : ℕ, 1 ≤ lam ∧ ¬ p ∣ lam ∧ n = lam * lucasRank P Q p * p ^ j - 1 := by
  set ρ := lucasRank P Q p
  obtain ⟨m, hm⟩ := (dvd_lucasSeqInt_iff_lucasRank_dvd hp hpQ (n + 1)).mp hdvd
  have hm_ne : m ≠ 0 := fun h0 ↦ by simp [h0] at hm
  set j := multiplicity p m
  set lam := m.divMaxPow p
  have hm_eq : p ^ j * lam = m := Nat.pow_multiplicity_mul_divMaxPow p m
  have hlam_pos : 1 ≤ lam := Nat.pos_of_ne_zero fun h0 ↦ hm_ne (by rw [← hm_eq, h0, mul_zero])
  have hlam_ndvd : ¬ p ∣ lam := Nat.not_dvd_divMaxPow hp.one_lt hm_ne
  refine ⟨lam, j, hlam_pos, hlam_ndvd, ?_⟩
  have h1 : n + 1 = lam * ρ * p ^ j := by rw [hm, ← hm_eq]; ring
  omega

private lemma padicValNat_mul_eq {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [Nat.padicValNat_def]
  exact Nat.multiplicity_mul ha hb

private lemma padicValNat_eq_zero_of_ndvd {p a : ℕ} (hp : p.Prime) (h : ¬ p ∣ a) :
    padicValNat p a = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd h

private lemma padicValNat_pow_self {p k : ℕ} (hp : p.Prime) : padicValNat p (p ^ k) = k := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def]
  exact multiplicity_pow_self_of_prime hp.prime k

/-- Exact valuation $v_p(U_{\lambda \rho p^j}) = v_p(U_\rho) + j + \delta_j$ for `p ∤ λ`. -/
theorem padicValInt_lucasSeqInt_param {P Q : ℤ} (hU : LucasSequence.IsNonDegenerate P Q)
    {p : ℕ} (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q) {lam : ℕ} (hlam : 1 ≤ lam)
    (hp_lam : ¬ p ∣ lam) (j : ℕ) :
    let ρ := lucasRank P Q p
    padicValInt p (lucasSeqInt P Q (lam * ρ * p ^ j - 1 + 1)) =
      padicValInt p (lucasSeqInt P Q ρ) + j + lucasDyadicDeltaAt P Q p j := by
  intro ρ
  have hρ_pos : 1 ≤ ρ := lucasRank_pos_of_not_dvd_Q P hp hpQ
  have hpj_pos : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
  have hm_pos : 1 ≤ lam * p ^ j := Nat.mul_pos hlam hpj_pos
  have hprod_pos : 1 ≤ lam * ρ * p ^ j := Nat.mul_pos (Nat.mul_pos hlam hρ_pos) hpj_pos
  have hpv : padicValNat p (lam * p ^ j) = j := by
    rw [padicValNat_mul_eq hp (by omega) (by omega), padicValNat_eq_zero_of_ndvd hp hp_lam,
      zero_add, padicValNat_pow_self hp]
  rw [Nat.sub_add_cancel hprod_pos, show lam * ρ * p ^ j = ρ * (lam * p ^ j) by ring,
    padicValInt_lucasSeqInt_lucasRank_mul hU hp hpQ hm_pos, hpv]

/-- Exact Lemma 23 witness rule: excludes `IsMultiCatalan P Q l` from an odd prime `p ∤ Q`
whose certified rank `ρ` satisfies `ρ ≤ l ≤ min (2 * ρ) (p - 1)`. -/
theorem not_isMultiCatalan_by_witness {P Q : ℤ} (hU : LucasSequence.IsNonDegenerate P Q)
    (p ρ l : ℕ) (hp : p.Prime)
    (hcert : p ≠ 2 ∧ ¬ (p : ℤ) ∣ Q ∧ 1 ≤ ρ ∧ (p : ℤ) ∣ (lucasPairFast P Q ρ).1 ∧
      (∀ k ∈ Finset.Ico 1 ρ, ¬ (p : ℤ) ∣ (lucasPairFast P Q k).1) ∧
      ρ ≤ l ∧ l ≤ min (2 * ρ) (p - 1)) :
    ¬ IsMultiCatalan P Q l := by
  obtain ⟨hp2, hpQ, hρ1, hdvd, hmin, hlo, hhi⟩ := hcert
  have hrank : lucasRank P Q p = ρ := lucasRank_eq_of_first_dvd hp hpQ hρ1 hdvd hmin
  exact not_isMultiCatalan_of_rank_le_min hU hp hp2 hpQ (hrank ▸ hlo) (hrank ▸ hhi)

/-- Characterization of `lucasRank P Q p = 3` from `p ∤ Q`, `p ∤ P`, and `p ∣ P^2 - Q`. -/
theorem lucasRank_eq_three_of_dvd_U3 {P Q : ℤ} {p : ℕ} (hp : p.Prime)
    (hpQ : ¬ (p : ℤ) ∣ Q) (hpP : ¬ (p : ℤ) ∣ P) (hU3 : (p : ℤ) ∣ P ^ 2 - Q) :
    lucasRank P Q p = 3 := by
  refine lucasRank_eq_of_first_dvd hp hpQ (by decide) ?_ fun k hk ↦ ?_
  · rwa [← lucasSeqInt_eq_lucasPairFast_fst, lucasSeqInt_three]
  · rw [← lucasSeqInt_eq_lucasPairFast_fst]
    obtain ⟨hk1, hk3⟩ := Finset.mem_Ico.mp hk
    interval_cases k
    · rw [lucasSeqInt_one]; exact fun h ↦ hp.not_dvd_one (Int.natCast_dvd_natCast.mp h)
    · rwa [lucasSeqInt_two]

/-- Valuation of `lucasBinomInt P Q ((i + 1) * (ρ * p^j - 1)) (ρ * p^j - 1)` for `j > 0` and
`1 ≤ i < 2 * ρ`. -/
theorem pv_binom_lam1_pos {P Q : ℤ} (hU : LucasSequence.IsNonDegenerate P Q)
    {p j i : ℕ} (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q) (hj : 0 < j) (hi1 : 1 ≤ i)
    (hi_lt : i < 2 * lucasRank P Q p) :
    let ρ := lucasRank P Q p; let n := ρ * p ^ j - 1
    padicValInt p (lucasBinomInt P Q ((i + 1) * n) n) =
      j + lucasDyadicDelta P Q p +
        (if i = ρ then 0 else padicValInt p (lucasSeqInt P Q ρ)) + padicValNat p i := by
  dsimp only
  rcases le_or_gt i (lucasRank P Q p) with hle | hgt
  · have h := padicValInt_lucasBinomInt_le_rank_deltaAt hU hp hpQ (lam := 1) (j := j)
      (i := i) le_rfl hp.not_dvd_one hi1 hle (Or.inl hj)
    dsimp only at h; rw [one_mul] at h
    rw [h, lucasDyadicDeltaAt_of_pos P Q p hj, baseCarries_zero_left]
    simp only [hj, true_or, ↓reduceIte, one_mul, Nat.add_sub_cancel, add_zero]
    split_ifs <;> omega
  · have h := padicValInt_lucasBinomInt_gt_rank_lt_two_rank_deltaAt hU hp hpQ (lam := 1)
      (j := j) (i := i) le_rfl hp.not_dvd_one hgt hi_lt (Or.inl hj)
    dsimp only at h; rw [one_mul] at h
    rw [h, lucasDyadicDeltaAt_of_pos P Q p hj, baseCarries_zero_left]
    simp only [hj.ne', ↓reduceIte, one_mul, Nat.sub_zero, Nat.add_sub_cancel, add_zero]
    split_ifs <;> omega

/-- Valuation of `lucasBinomInt P Q ((2 * ρ + 1) * (ρ * p^j - 1)) (ρ * p^j - 1)` for `j > 0`. -/
theorem pv_binom_lam1_two_rank {P Q : ℤ} (hU : LucasSequence.IsNonDegenerate P Q)
    {p j : ℕ} (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q) (hj : 0 < j) :
    let ρ := lucasRank P Q p; let n := ρ * p ^ j - 1
    padicValInt p (lucasBinomInt P Q ((2 * ρ + 1) * n) n) =
      if 2 < p then j + padicValNat p (2 * ρ)
      else if 1 < j then j + padicValNat 2 (2 * ρ) - 1 else 0 := by
  dsimp only
  have h := padicValInt_lucasBinomInt_eq_two_rank hU hp hpQ (lam := 1) (j := j) le_rfl
    hp.not_dvd_one
  dsimp only at h; rw [one_mul] at h; rw [h, baseCarries_zero_left, zero_add]
  simp only [hj, ↓reduceIte, one_mul, Nat.add_sub_cancel]

private theorem exists_ge_two_val_le_of_isMultiCatalan {P Q : ℤ}
    (hU : LucasSequence.IsNonDegenerate P Q) {p l : ℕ} (hmc : IsMultiCatalan P Q l)
    (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q) :
    let ρ := lucasRank P Q p
    ∃ j : ℕ, 2 ≤ j ∧
      l * (padicValInt p (lucasSeqInt P Q ρ) + j + lucasDyadicDelta P Q p) ≤
        ∑ i ∈ Finset.Icc 1 l,
          padicValInt p (lucasBinomInt P Q ((i + 1) * (ρ * p ^ j - 1)) (ρ * p ^ j - 1)) := by
  intro ρ
  have h2ρ : 2 ≤ ρ := two_le_lucasRank_of_not_dvd hp hpQ
  let f : ℕ → ℕ := fun j ↦ ρ * p ^ j - 1
  have hf_mono : StrictMono f := fun a b hab ↦ by
    dsimp only [f]
    have hp_lt : p ^ a < p ^ b := Nat.pow_lt_pow_right hp.one_lt hab
    have hpa_pos : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
    have h2 : 2 ≤ ρ * p ^ a := by nlinarith
    have hlt : ρ * p ^ a < ρ * p ^ b := by nlinarith
    omega
  have hex_int : ∃ j : ℕ, 2 ≤ j ∧ ∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q l (f j) := by
    by_contra hno
    refine ((Set.Ici_infinite 2).image hf_mono.injective.injOn)
      ((isMultiCatalan_iff.mp hmc).subset ?_)
    rintro _ ⟨j, hj, rfl⟩
    have hpj_pos : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
    have h2 : 2 ≤ ρ * p ^ j := by nlinarith
    exact ⟨by dsimp [f]; omega, fun hex ↦ hno ⟨j, hj, hex⟩⟩
  obtain ⟨j, hj2, hint⟩ := hex_int
  refine ⟨j, hj2, ?_⟩
  have hndvd := (exists_int_cast_eq_lucasnomialCatalan_iff_not_dvd_den P Q l (f j)).mp hint p hp
  rw [not_dvd_den_lucasnomialCatalan_iff hU hp, padicValInt_centralLucasMultinomInt hU hp] at hndvd
  have hv := padicValInt_lucasSeqInt_param hU hp hpQ (lam := 1) le_rfl hp.not_dvd_one j
  dsimp only at hv; rw [one_mul, lucasDyadicDeltaAt_of_pos P Q p (by omega)] at hv
  dsimp only [f] at hndvd; rwa [hv] at hndvd

/-- Extracts an exponent `j ≥ 2` at which `lucasnomialCatalan P Q l (ρ * p^j - 1)` is integral at
prime `p` (of rank `ρ`), yielding the valuation inequality for `IsMultiCatalan P Q l`. -/
theorem exists_ge_two_val_le_of_rank_eq {P Q : ℤ} (hU : LucasSequence.IsNonDegenerate P Q)
    {p l ρ : ℕ} (hmc : IsMultiCatalan P Q l) (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q)
    (hrank : lucasRank P Q p = ρ) :
    ∃ j : ℕ, 2 ≤ j ∧
      l * (padicValInt p (lucasSeqInt P Q ρ) + j + lucasDyadicDelta P Q p) ≤
        ∑ i ∈ Finset.Icc 1 l,
          padicValInt p (lucasBinomInt P Q ((i + 1) * (ρ * p ^ j - 1)) (ρ * p ^ j - 1)) := by
  subst hrank; exact exists_ge_two_val_le_of_isMultiCatalan hU hmc hp hpQ

end Papers.arxiv_2410_04857
