module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seamus Albion, Theresia Eisenkölbl, Ilse
   Fischer, Moritz Gangl, Hans Höngesberg, Christian Krattenthaler, Martin Rubey, "A
   Generalization of Conjugation of Integer Partitions", arXiv:2407.16043,
   https://arxiv.org/abs/2407.16043, DOI: https://doi.org/10.37236/13489. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16043.GeneratingFunctions

/-!
# Computational Proof of the Fixed-Statistics Generating Function (`arXiv:2407.16043`)

Algebraic (first) proof of the fixed-statistics generating function for integer partitions
$\lambda$ with remainder sequence $\boldsymbol{\rho}_s(\lambda) = \boldsymbol{\rho}$ and statistics
$(r_s(\lambda), c_s(\lambda)) = (r, c)$ (`rc.tex`).

Starting from the simplified multivariate generating series, the inner sum over $k \ge 1$ is split
across $i > k$ and $i \le k$ to eliminate $\max(i - m, k - m)$, the $Q$-binomial series for
$1 / (R Q; Q)_m$ is evaluated, the $[R^r C^c]$-coefficient is extracted for both $c = 0$ and
$c \ge 1$, and the resulting finite $Q$-binomial sums are closed via $q$-hockey-stick identities.

## Main declarations

- **Formal inverse of $(R Q; Q)_k$**: `qPochhammer_mul_invQPochhammerRQ`,
  `invQPochhammerRQ_mul_qPochhammer`, `formalSum_pow_mul_qBinom_eq_invQPochhammerRQ`,
  `qPochhammer_mul_formalSum_pow_mul_qBinom`.
- **Core series and $\max$-free decomposition**: `theogenCoreSeries`,
  `partSeries_eq_mul_theogenCoreSeries`, `pow_wmaj_mul_partSeries_eq_mul_theogenCoreSeries`,
  `theogenCoreSeries_eq_formalSum_pos`, `theogenCoreSeries_eq_formalSum_nat`,
  `theogenCoreSeries_eq_splitBeforeInv`, `theogenCoreSeries_eq_splitWithoutMax`.
- **Coefficient extraction and algebraic proof**: `coeffRC_theogenCoreSeries_zero`,
  `coeffRC_theogenCoreSeries_pos`, `coeffRC_theogenCoreSeries_pos_eval`,
  `coeffRC_theogenCoreSeries`, `pow_wmaj_mul_coeffRC_partSeries_algebraic`,
  `coeffRC_partSeries_algebraic`.

## Source correspondence

- `rc.tex:1397-1416`, `\eqref{EquationMultipleLines}`: `theogenCoreSeries`,
  `theogenCoreSeries_eq_formalSum_pos`, `theogenCoreSeries_eq_formalSum_nat`,
  `theogenCoreSeries_eq_splitBeforeInv`.
- `rc.tex:1417-1438`, `\eqref{GFSplitIntoPartsWithoutMax}`:
  `qPochhammer_mul_invQPochhammerRQ`, `formalSum_pow_mul_qBinom_eq_invQPochhammerRQ`,
  `theogenCoreSeries_eq_splitWithoutMax`.
- `rc.tex:1439-1449`, `\eqref{CoefficientR}`, `\eqref{CoefficientofRC}`:
  `coeffRC_theogenCoreSeries_zero`, `coeffRC_theogenCoreSeries_pos`.
- `rc.tex:1450-1472`, `\eqref{eq:simplesum}`, First Proof of `Theorem \ref{coefficient}`:
  `coeffRC_theogenCoreSeries_pos_eval`, `coeffRC_theogenCoreSeries`,
  `pow_wmaj_mul_coeffRC_partSeries_algebraic`, `coeffRC_partSeries_algebraic`.
-/

public section

namespace Papers.arxiv_2407_16043

open QAnalogue

/-! ### Formal Inverse of $(R Q; Q)_k$ and $Q$-Binomial Evaluation -/

/-- Formal inverse identity $(R Q; Q)_k \cdot \mathrm{invQPochhammerRQ}(s, k, A) = 1$ in
`MvPowerSeries (Fin 3) A`. -/
theorem qPochhammer_mul_invQPochhammerRQ (s k : ℕ) (A : Type*) [CommRing A] :
    let Q : MvPowerSeries (Fin 3) A := MvPowerSeries.X 0 ^ s
    qPochhammer (MvPowerSeries.X 1 * Q) Q k * invQPochhammerRQ s k A = 1 := by
  intro Q; induction k with
  | zero =>
    rw [qPochhammer_zero, one_mul]; refine ext_coeffRC fun r c ↦ ?_
    rw [coeffRC_invQPochhammerRQ, coeffRC_one]; rcases r with _ | r <;> simp
  | succ k ih =>
    have hstep : (1 - MvPowerSeries.X 1 * Q * Q ^ k) * invQPochhammerRQ s (k + 1) A =
        invQPochhammerRQ s k A := by
      refine ext_coeffRC fun r c ↦ ?_
      have hrew : MvPowerSeries.X 1 * Q * Q ^ k * invQPochhammerRQ s (k + 1) A =
          MvPowerSeries.X 1 ^ 1 *
            (liftQ (((PowerSeries.X : PowerSeries A) ^ s) ^ (k + 1)) *
              invQPochhammerRQ s (k + 1) A) := by
        rw [map_pow, map_pow, liftQ_X]; dsimp only [Q]; ring
      rw [sub_mul, one_mul, coeffRC_sub, hrew, coeffRC_X_one_pow_mul,
        coeffRC_invQPochhammerRQ, coeffRC_invQPochhammerRQ]
      by_cases hc : c = 0
      · subst hc; simp only [↓reduceIte, coeffRC_liftQ_mul, coeffRC_invQPochhammerRQ]
        cases r with
        | zero => simp
        | succ n =>
          simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
          cases k with
          | zero => simp; ring
          | succ k' =>
            rw [show n + 1 + (k' + 1 + 1) - 1 = (n + (k' + 1)) + 1 by omega,
              show n + (k' + 1 + 1) - 1 = n + (k' + 1) by omega,
              show n + 1 + (k' + 1) - 1 = n + (k' + 1) by omega,
              qBinom_succ_succ' _ (n + (k' + 1)) n, Nat.add_sub_cancel_left]; ring
      · rw [ite_eq_right hc, ite_eq_right hc]
        split_ifs
        · rw [coeffRC_liftQ_mul, coeffRC_invQPochhammerRQ, ite_eq_right hc, mul_zero, sub_zero]
        · exact sub_zero _
    rw [qPochhammer_succ_right, mul_assoc, hstep, ih]

/-- Commuted formal inverse identity $\mathrm{invQPochhammerRQ}(s, k, A) \cdot (R Q; Q)_k = 1$. -/
theorem invQPochhammerRQ_mul_qPochhammer (s k : ℕ) (A : Type*) [CommRing A] :
    let Q : MvPowerSeries (Fin 3) A := MvPowerSeries.X 0 ^ s
    invQPochhammerRQ s k A * qPochhammer (MvPowerSeries.X 1 * Q) Q k = 1 := by
  intro Q; rw [mul_comm, qPochhammer_mul_invQPochhammerRQ]

private lemma coeffRC_rqTerm (s m r c i : ℕ) (A : Type*) [CommSemiring A] :
    let Q : MvPowerSeries (Fin 3) A := MvPowerSeries.X 0 ^ s
    let Q' : PowerSeries A := (PowerSeries.X : PowerSeries A) ^ s
    coeffRC r c ((MvPowerSeries.X 1 * Q) ^ (i - m) * qBinom Q (i - 1) (m - 1)) =
      if r = i - m ∧ c = 0 then Q' ^ (i - m) * qBinom Q' (i - 1) (m - 1) else 0 := by
  intro Q Q'
  have hrew : (MvPowerSeries.X 1 * Q) ^ (i - m) * qBinom Q (i - 1) (m - 1) =
      liftQ (Q' ^ (i - m) * qBinom Q' (i - 1) (m - 1)) * MvPowerSeries.X 1 ^ (i - m) := by
    dsimp only [Q, Q']; rw [map_mul, liftQ_qBinom_pow, map_pow, map_pow, liftQ_X]; ring
  rw [hrew, coeffRC_liftQ_mul, coeffRC_X_one_pow, mul_ite, mul_one, mul_zero]

/-- $Q$-binomial series evaluation $\sum_{i \ge m} (R Q)^{i - m} \binom{i - 1}{m - 1}_Q =
\mathrm{invQPochhammerRQ}(s, m, A)$ for $1 \le m$. -/
theorem formalSum_pow_mul_qBinom_eq_invQPochhammerRQ (s : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (A : Type*) [CommSemiring A] :
    let Q : MvPowerSeries (Fin 3) A := MvPowerSeries.X 0 ^ s
    (formalSum fun i : {i : ℕ // m ≤ i} ↦
      (MvPowerSeries.X 1 * Q) ^ (i.1 - m) * qBinom Q (i.1 - 1) (m - 1)) =
      invQPochhammerRQ s m A := by
  intro Q; refine ext_coeffRC fun r c ↦ ?_
  rw [coeffRC_invQPochhammerRQ,
    coeffRC_formalSum_eq_sum r c _ {⟨r + m, Nat.le_add_left m r⟩}, Finset.sum_singleton]
  · dsimp only [Q]; rw [coeffRC_rqTerm, Nat.add_sub_cancel]
    by_cases hc : c = 0
    · subst hc; simp only [and_self, ↓reduceIte]
      rw [← qBinom_sub_self _ (by omega : r ≤ r + m - 1),
        show r + m - 1 - r = m - 1 by omega, mul_comm]
    · simp [hc]
  · intro i hi; rw [Finset.mem_singleton] at hi
    dsimp only [Q]; rw [coeffRC_rqTerm]
    exact ite_eq_right fun h ↦ hi (Subtype.ext (by dsimp only; have := h.1; have := i.2; omega))

/-- Denominator-cleared $Q$-binomial identity $(R Q; Q)_m \sum_{i \ge m} (R Q)^{i - m}
\binom{i - 1}{m - 1}_Q = 1$ for $1 \le m$. -/
theorem qPochhammer_mul_formalSum_pow_mul_qBinom (s : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (A : Type*) [CommRing A] :
    let Q : MvPowerSeries (Fin 3) A := MvPowerSeries.X 0 ^ s
    qPochhammer (MvPowerSeries.X 1 * Q) Q m *
      (formalSum fun i : {i : ℕ // m ≤ i} ↦
        (MvPowerSeries.X 1 * Q) ^ (i.1 - m) * qBinom Q (i.1 - 1) (m - 1)) = 1 := by
  intro Q
  rw [formalSum_pow_mul_qBinom_eq_invQPochhammerRQ s hm A, qPochhammer_mul_invQPochhammerRQ]

/-! ### Core Reduced Series and $\max$-Free Decomposition -/

/-- Core reduced multivariate series $\sum_{i \ge m} Q^{i - m} \binom{i - 1}{m - 1}_Q
\mathrm{bracketSeries}(s, m, i, A)$ obtained by factoring out the prefactor
$q^{|\boldsymbol{\rho}|} Q^{\binom{m}{2} - \mathrm{wmaj}(\boldsymbol{\rho})}$. -/
noncomputable def theogenCoreSeries (s m : ℕ) (A : Type*) [Semiring A] :
    MvPowerSeries (Fin 3) A :=
  let Q : MvPowerSeries (Fin 3) A := MvPowerSeries.X 0 ^ s
  formalSum fun i : {i : ℕ // m ≤ i} ↦
    Q ^ (i.1 - m) * qBinom Q (i.1 - 1) (m - 1) * bracketSeries s m i.1 A

/-- Explicit unfolding of `theogenCoreSeries`. -/
lemma theogenCoreSeries_def (s m : ℕ) (A : Type*) [Semiring A] :
    theogenCoreSeries s m A =
      formalSum fun i : {i : ℕ // m ≤ i} ↦
        (MvPowerSeries.X 0 ^ s) ^ (i.1 - m) *
          qBinom (MvPowerSeries.X 0 ^ s) (i.1 - 1) (m - 1) * bracketSeries s m i.1 A := by rfl

/-- Rewrite of `partSeries` as the prefactor $q^{|\boldsymbol{\rho}|}
Q^{\binom{m}{2} - \mathrm{wmaj}(\boldsymbol{\rho})}$ times `theogenCoreSeries`. -/
theorem partSeries_eq_mul_theogenCoreSeries {s m : ℕ} (hs : 0 < s) (hm : 1 ≤ m) {rem : List ℕ}
    (hlen : rem.length = m) (hrem : ∀ x ∈ rem, 0 < x ∧ x < s) (A : Type*) [CommSemiring A] :
    let q : MvPowerSeries (Fin 3) A := MvPowerSeries.X 0
    let Q : MvPowerSeries (Fin 3) A := q ^ s
    partSeries s rem A =
      q ^ rem.sum * Q ^ (m.choose 2 - wmaj rem) * theogenCoreSeries s m A := by
  intro q Q; rw [partSeries_eq_theogen hs hm hlen hrem A, theogenCoreSeries_def]

/-- Denominator-cleared rewrite of `Q ^ wmaj rem * partSeries s rem A` in terms of
`theogenCoreSeries`. -/
theorem pow_wmaj_mul_partSeries_eq_mul_theogenCoreSeries {s m : ℕ} (hs : 0 < s) (hm : 1 ≤ m)
    {rem : List ℕ} (hlen : rem.length = m) (hrem : ∀ x ∈ rem, 0 < x ∧ x < s)
    (A : Type*) [CommSemiring A] :
    let q : MvPowerSeries (Fin 3) A := MvPowerSeries.X 0
    let Q : MvPowerSeries (Fin 3) A := q ^ s
    Q ^ wmaj rem * partSeries s rem A =
      q ^ rem.sum * Q ^ m.choose 2 * theogenCoreSeries s m A := by
  intro q Q; dsimp only [q, Q]
  rw [partSeries_eq_mul_theogenCoreSeries hs hm hlen hrem A]
  have hwmaj : wmaj rem ≤ m.choose 2 := hlen ▸ wmaj_le_choose_two rem
  calc ((MvPowerSeries.X 0 : MvPowerSeries (Fin 3) A) ^ s) ^ wmaj rem *
        (MvPowerSeries.X 0 ^ rem.sum * (MvPowerSeries.X 0 ^ s) ^ (m.choose 2 - wmaj rem) *
          theogenCoreSeries s m A)
      = MvPowerSeries.X 0 ^ rem.sum *
          (((MvPowerSeries.X 0 ^ s) ^ wmaj rem *
            (MvPowerSeries.X 0 ^ s) ^ (m.choose 2 - wmaj rem)) *
            theogenCoreSeries s m A) := by ring
    _ = MvPowerSeries.X 0 ^ rem.sum * (MvPowerSeries.X 0 ^ s) ^ m.choose 2 *
          theogenCoreSeries s m A := by rw [← pow_add, Nat.add_sub_of_le hwmaj, mul_assoc]

private lemma coeffRC_coreSummand (s m i r c : ℕ) (A : Type*) [CommSemiring A] :
    let Q : MvPowerSeries (Fin 3) A := MvPowerSeries.X 0 ^ s
    let Q' : PowerSeries A := (PowerSeries.X : PowerSeries A) ^ s
    coeffRC r c (Q ^ (i - m) * qBinom Q (i - 1) (m - 1) * bracketSeries s m i A) =
      Q' ^ (i - m) * qBinom Q' (i - 1) (m - 1) * coeffRC r c (bracketSeries s m i A) := by
  intro Q Q'
  have hrew : Q ^ (i - m) * qBinom Q (i - 1) (m - 1) * bracketSeries s m i A =
      liftQ (Q' ^ (i - m) * qBinom Q' (i - 1) (m - 1)) * bracketSeries s m i A := by
    dsimp only [Q, Q']; rw [map_mul, liftQ_qBinom_pow, map_pow, map_pow, liftQ_X]
  rw [hrew, coeffRC_liftQ_mul]

/-- Extension of the index sum in `theogenCoreSeries` from $i \ge m$ to all $i \ge 1$ when
$1 \le m$, since $\binom{i - 1}{m - 1}_Q = 0$ for $1 \le i < m$. -/
theorem theogenCoreSeries_eq_formalSum_pos (s : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (A : Type*) [CommSemiring A] :
    let Q : MvPowerSeries (Fin 3) A := MvPowerSeries.X 0 ^ s
    theogenCoreSeries s m A =
      formalSum fun i : {i : ℕ // 1 ≤ i} ↦
        Q ^ (i.1 - m) * qBinom Q (i.1 - 1) (m - 1) * bracketSeries s m i.1 A := by
  intro Q; refine ext_coeffRC fun r c ↦ ?_; dsimp only [Q]
  rw [theogenCoreSeries_def,
    coeffRC_formalSum_eq_sum r c _ (subIccFinset m (r + m)),
    coeffRC_formalSum_eq_sum r c _ (subIccFinset 1 (r + m)),
    sum_subIccFinset, sum_subIccFinset]
  · symm
    refine (Finset.sum_subset
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨hm.trans (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2⟩)
      fun i hi hni ↦ ?_).symm.trans (Finset.sum_congr rfl fun i hi ↦ ?_)
    · have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hlt : i < m := by
        by_contra! hge; exact hni (Finset.mem_Icc.mpr ⟨hge, (Finset.mem_Icc.mp hi).2⟩)
      rw [dite_eq_left hi1, coeffRC_coreSummand,
        qBinom_eq_zero_of_lt _ (by omega : i - 1 < m - 1), mul_zero, zero_mul]
    · rw [dite_eq_left (Finset.mem_Icc.mp hi).1,
        dite_eq_left (hm.trans (Finset.mem_Icc.mp hi).1)]
  · intro i hi; rw [mem_subIccFinset_iff] at hi
    rw [coeffRC_coreSummand, coeffRC_bracketSeries_eq_zero_of_lt (by omega), mul_zero]
  · intro i hi; rw [mem_subIccFinset_iff] at hi
    rw [coeffRC_coreSummand, coeffRC_bracketSeries_eq_zero_of_lt (by omega), mul_zero]

/-- Extension of the index sum in `theogenCoreSeries` to all $i \in \mathbb{N}$ when $2 \le m$,
since $\binom{i - 1}{m - 1}_Q = 0$ for $0 \le i < m$. -/
theorem theogenCoreSeries_eq_formalSum_nat (s : ℕ) {m : ℕ} (hm : 2 ≤ m)
    (A : Type*) [CommSemiring A] :
    let Q : MvPowerSeries (Fin 3) A := MvPowerSeries.X 0 ^ s
    theogenCoreSeries s m A =
      formalSum fun i : ℕ ↦
        Q ^ (i - m) * qBinom Q (i - 1) (m - 1) * bracketSeries s m i A := by
  intro Q; refine ext_coeffRC fun r c ↦ ?_; dsimp only [Q]
  rw [theogenCoreSeries_def,
    coeffRC_formalSum_eq_sum r c _ (subIccFinset m (r + m)),
    coeffRC_formalSum_eq_sum r c _ (Finset.Iic (r + m)), sum_subIccFinset]
  · symm
    refine (Finset.sum_subset (fun i hi ↦ Finset.mem_Iic.mpr (Finset.mem_Icc.mp hi).2)
      fun i hi hni ↦ ?_).symm.trans (Finset.sum_congr rfl fun i hi ↦ ?_)
    · have hlt : i < m := by
        by_contra! hge; exact hni (Finset.mem_Icc.mpr ⟨hge, Finset.mem_Iic.mp hi⟩)
      rw [coeffRC_coreSummand, qBinom_eq_zero_of_lt _ (by omega : i - 1 < m - 1),
        mul_zero, zero_mul]
    · rw [dite_eq_left (Finset.mem_Icc.mp hi).1]
  · intro i hi; rw [Finset.mem_Iic] at hi
    rw [coeffRC_coreSummand, coeffRC_bracketSeries_eq_zero_of_lt (by omega), mul_zero]
  · intro i hi; rw [mem_subIccFinset_iff] at hi
    rw [coeffRC_coreSummand, coeffRC_bracketSeries_eq_zero_of_lt (by omega), mul_zero]

private lemma coeffRC_mul_of_pureCQ_of_pureRQ {A : Type*} [Semiring A]
    {F G : MvPowerSeries (Fin 3) A}
    (hF : ∀ r' c', r' ≠ 0 → coeffRC r' c' F = 0)
    (hG : ∀ r' c', c' ≠ 0 → coeffRC r' c' G = 0) (r c : ℕ) :
    coeffRC r c (F * G) = coeffRC 0 c F * coeffRC r 0 G := by
  ext n; rw [coeff_coeffRC, MvPowerSeries.coeff_mul, PowerSeries.coeff_mul]
  have hF0 : ∀ e : Fin 3 →₀ ℕ, e 1 ≠ 0 → MvPowerSeries.coeff e F = 0 := fun e he ↦ by
    simpa [coeff_coeffRC, ← eq_fin3Exp e] using
      congrArg (PowerSeries.coeff (e 0)) (hF (e 1) (e 2) he)
  have hG0 : ∀ e : Fin 3 →₀ ℕ, e 2 ≠ 0 → MvPowerSeries.coeff e G = 0 := fun e he ↦ by
    simpa [coeff_coeffRC, ← eq_fin3Exp e] using
      congrArg (PowerSeries.coeff (e 0)) (hG (e 1) (e 2) he)
  have hfilt : ∑ q ∈ Finset.antidiagonal (fin3Exp n r c),
      MvPowerSeries.coeff q.1 F * MvPowerSeries.coeff q.2 G =
      ∑ q ∈ (Finset.antidiagonal (fin3Exp n r c)).filter (fun q ↦ q.1 1 = 0 ∧ q.2 2 = 0),
        MvPowerSeries.coeff q.1 F * MvPowerSeries.coeff q.2 G := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hcond : q.1 1 = 0 ∧ q.2 2 = 0
    · rw [ite_eq_left hcond]
    · rw [ite_eq_right hcond]
      by_cases h1 : q.1 1 = 0
      · have h2 : q.2 2 ≠ 0 := fun h ↦ hcond ⟨h1, h⟩
        rw [hG0 q.2 h2, mul_zero]
      · rw [hF0 q.1 h1, zero_mul]
  rw [hfilt]; symm
  refine Finset.sum_bij (fun p _ ↦ (fin3Exp p.1 0 c, fin3Exp p.2 r 0))
    (fun p hp ↦ Finset.mem_filter.mpr ⟨by
      rw [Finset.mem_antidiagonal, fin3Exp_add, Finset.mem_antidiagonal.mp hp, zero_add,
        add_zero], by simp⟩)
    (fun p₁ _ p₂ _ hp ↦ Prod.ext (fin3Exp_inj.mp (congrArg Prod.fst hp)).1
      (fin3Exp_inj.mp (congrArg Prod.snd hp)).1)
    (fun q hq ↦ ?_) (fun p _ ↦ by simp)
  rcases Finset.mem_filter.mp hq with ⟨hanti, hq1, hq2⟩
  have hsum := Finset.mem_antidiagonal.mp hanti
  have hr : q.2 1 = r := by simpa [hq1] using congrArg (· 1) hsum
  have hc : q.1 2 = c := by simpa [hq2] using congrArg (· 2) hsum
  exact ⟨(q.1 0, q.2 0), Finset.mem_antidiagonal.mpr (by simpa using congrArg (· 0) hsum),
    Prod.ext (by conv_rhs => rw [eq_fin3Exp q.1, hq1, hc])
      (by conv_rhs => rw [eq_fin3Exp q.2, hr, hq2])⟩

private lemma coeffRC_upperTail (s m k r c : ℕ) (A : Type*) [CommSemiring A] :
    let Q : MvPowerSeries (Fin 3) A := MvPowerSeries.X 0 ^ s
    let Q' : PowerSeries A := (PowerSeries.X : PowerSeries A) ^ s
    coeffRC r c (formalSum fun i : {i : ℕ // max m (k + 1) ≤ i} ↦
      (MvPowerSeries.X 1 * Q) ^ (i.1 - m) * qBinom Q (i.1 - 1) (m - 1)) =
      if k < r + m ∧ c = 0 then Q' ^ r * qBinom Q' (r + m - 1) (m - 1) else 0 := by
  intro Q Q'; dsimp only [Q, Q']
  by_cases hk : k < r + m
  · have hge : max m (k + 1) ≤ r + m := max_le (Nat.le_add_left m r) (by omega)
    rw [coeffRC_formalSum_eq_sum r c _ {⟨r + m, hge⟩}, Finset.sum_singleton, coeffRC_rqTerm]
    · simp only [Nat.add_sub_cancel, hk, true_and]
    · intro i hi; rw [Finset.mem_singleton] at hi; rw [coeffRC_rqTerm]
      exact ite_eq_right fun h ↦
        hi (Subtype.ext (by dsimp only; have := h.1; have := max_le_iff.mp i.2; omega))
  · rw [ite_eq_right (by simp [hk]), coeffRC_formalSum_eq_sum r c _ ∅, Finset.sum_empty]
    intro i _; rw [coeffRC_rqTerm]
    exact ite_eq_right fun h ↦ hk (by have := h.1; have := max_le_iff.mp i.2; omega)

private lemma coeffRC_secondPart (s m r c : ℕ) (A : Type*) [CommSemiring A] :
    let Q : MvPowerSeries (Fin 3) A := MvPowerSeries.X 0 ^ s
    let Q' : PowerSeries A := (PowerSeries.X : PowerSeries A) ^ s
    coeffRC r c (formalSum fun k : {k : ℕ // 1 ≤ k} ↦
      cqSeries s k.1 A *
        formalSum (fun i : {i : ℕ // max m (k.1 + 1) ≤ i} ↦
          (MvPowerSeries.X 1 * Q) ^ (i.1 - m) * qBinom Q (i.1 - 1) (m - 1))) =
      ∑ k ∈ Finset.Icc 1 (r + m - 1),
        coeffRC 0 c (cqSeries s k A) * (Q' ^ r * qBinom Q' (r + m - 1) (m - 1)) := by
  intro Q Q'; dsimp only [Q, Q']
  have hterm (k : ℕ) :
      coeffRC r c (cqSeries s k A *
        formalSum (fun i : {i : ℕ // max m (k + 1) ≤ i} ↦
          (MvPowerSeries.X 1 * (MvPowerSeries.X 0 ^ s)) ^ (i.1 - m) *
            qBinom (MvPowerSeries.X 0 ^ s) (i.1 - 1) (m - 1))) =
      if k < r + m then
        coeffRC 0 c (cqSeries s k A) *
          (((PowerSeries.X : PowerSeries A) ^ s) ^ r *
            qBinom ((PowerSeries.X : PowerSeries A) ^ s) (r + m - 1) (m - 1))
      else 0 := by
    rw [coeffRC_mul_of_pureCQ_of_pureRQ
      (fun r' c' hr' ↦ by rw [coeffRC_cqSeries]; exact ite_eq_right fun h ↦ hr' h.1)
      (fun r' c' hc' ↦ by rw [coeffRC_upperTail]; exact ite_eq_right fun h ↦ hc' h.2),
      coeffRC_upperTail]
    by_cases hk : k < r + m <;> simp [hk]
  rw [coeffRC_formalSum_eq_sum r c _ (subIccFinset 1 (r + m - 1)), sum_subIccFinset]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
    rw [dite_eq_left hk1, hterm k, ite_eq_left (by omega)]
  · intro k hk; rw [mem_subIccFinset_iff] at hk
    rw [hterm k.1]; exact ite_eq_right (by have := k.2; omega)

private lemma coeffRC_lowerSum (s m k r c : ℕ) (A : Type*) [CommSemiring A] :
    let Q : MvPowerSeries (Fin 3) A := MvPowerSeries.X 0 ^ s
    let Q' : PowerSeries A := (PowerSeries.X : PowerSeries A) ^ s
    coeffRC r c (MvPowerSeries.X 1 ^ (k - m) *
      ∑ i ∈ Finset.Icc m k, Q ^ (i - m) * qBinom Q (i - 1) (m - 1)) =
      if k = r + m ∧ c = 0 then
        ∑ i ∈ Finset.Icc m k, Q' ^ (i - m) * qBinom Q' (i - 1) (m - 1)
      else 0 := by
  intro Q Q'
  have hlift : (∑ i ∈ Finset.Icc m k, Q ^ (i - m) * qBinom Q (i - 1) (m - 1)) =
      liftQ (∑ i ∈ Finset.Icc m k, Q' ^ (i - m) * qBinom Q' (i - 1) (m - 1)) := by
    dsimp only [Q, Q']; rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, liftQ_qBinom_pow, map_pow, map_pow, liftQ_X]
  rw [hlift, mul_comm, coeffRC_liftQ_mul, coeffRC_X_one_pow, mul_ite, mul_one, mul_zero]
  by_cases hkm : m ≤ k
  · by_cases hc : c = 0
    · subst hc; simp only [and_true]
      by_cases heq : k = r + m
      · subst heq; simp
      · have hne : r ≠ k - m := by omega
        simp [heq, hne]
    · simp [hc]
  · have hemp : Finset.Icc m k = ∅ := Finset.Icc_eq_empty hkm
    have hne : k ≠ r + m := by omega
    simp [hemp, hne]

private lemma coeffRC_thirdPart (s : ℕ) {m : ℕ} (hm : 1 ≤ m) (r c : ℕ)
    (A : Type*) [CommSemiring A] :
    let Q : MvPowerSeries (Fin 3) A := MvPowerSeries.X 0 ^ s
    let Q' : PowerSeries A := (PowerSeries.X : PowerSeries A) ^ s
    coeffRC r c (formalSum fun k : {k : ℕ // 1 ≤ k} ↦
      cqSeries s k.1 A * MvPowerSeries.X 1 ^ (k.1 - m) *
        ∑ i ∈ Finset.Icc m k.1, Q ^ (i - m) * qBinom Q (i - 1) (m - 1)) =
      coeffRC 0 c (cqSeries s (r + m) A) *
        ∑ i ∈ Finset.Icc m (r + m), Q' ^ (i - m) * qBinom Q' (i - 1) (m - 1) := by
  intro Q Q'; dsimp only [Q, Q']
  have hterm (k : ℕ) :
      coeffRC r c (cqSeries s k A * MvPowerSeries.X 1 ^ (k - m) *
        ∑ i ∈ Finset.Icc m k,
          (MvPowerSeries.X 0 ^ s) ^ (i - m) * qBinom (MvPowerSeries.X 0 ^ s) (i - 1) (m - 1)) =
      if k = r + m then
        coeffRC 0 c (cqSeries s k A) *
          ∑ i ∈ Finset.Icc m k,
            ((PowerSeries.X : PowerSeries A) ^ s) ^ (i - m) *
              qBinom ((PowerSeries.X : PowerSeries A) ^ s) (i - 1) (m - 1)
      else 0 := by
    rw [mul_assoc, coeffRC_mul_of_pureCQ_of_pureRQ
      (fun r' c' hr' ↦ by rw [coeffRC_cqSeries]; exact ite_eq_right fun h ↦ hr' h.1)
      (fun r' c' hc' ↦ by rw [coeffRC_lowerSum]; exact ite_eq_right fun h ↦ hc' h.2),
      coeffRC_lowerSum]
    by_cases hk : k = r + m <;> simp [hk]
  rw [coeffRC_formalSum_eq_sum r c _ {⟨r + m, by omega⟩}, Finset.sum_singleton, hterm (r + m),
    ite_eq_left rfl]
  intro k hk; rw [Finset.mem_singleton] at hk
  rw [hterm k.1]; exact ite_eq_right fun h ↦ hk (Subtype.ext h)

/-- Decomposition of `theogenCoreSeries` into three $\max$-free parts before evaluating the first
$Q$-binomial series ($1 \le m$). -/
theorem theogenCoreSeries_eq_splitBeforeInv (s : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (A : Type*) [CommSemiring A] :
    let Q : MvPowerSeries (Fin 3) A := MvPowerSeries.X 0 ^ s
    theogenCoreSeries s m A =
      formalSum (fun i : {i : ℕ // m ≤ i} ↦
        (MvPowerSeries.X 1 * Q) ^ (i.1 - m) * qBinom Q (i.1 - 1) (m - 1)) +
      formalSum (fun k : {k : ℕ // 1 ≤ k} ↦
        cqSeries s k.1 A *
          formalSum (fun i : {i : ℕ // max m (k.1 + 1) ≤ i} ↦
            (MvPowerSeries.X 1 * Q) ^ (i.1 - m) * qBinom Q (i.1 - 1) (m - 1))) +
      formalSum (fun k : {k : ℕ // 1 ≤ k} ↦
        cqSeries s k.1 A * MvPowerSeries.X 1 ^ (k.1 - m) *
          ∑ i ∈ Finset.Icc m k.1, Q ^ (i - m) * qBinom Q (i - 1) (m - 1)) := by
  intro Q; refine ext_coeffRC fun r c ↦ ?_; dsimp only [Q]
  set Q' : PowerSeries A := (PowerSeries.X : PowerSeries A) ^ s
  rw [coeffRC_add, coeffRC_add, coeffRC_secondPart, coeffRC_thirdPart s hm,
    formalSum_pow_mul_qBinom_eq_invQPochhammerRQ s hm A, coeffRC_invQPochhammerRQ,
    theogenCoreSeries_def, coeffRC_formalSum_eq_sum r c _ (subIccFinset m (r + m)),
    sum_subIccFinset]
  · have hlhs : ∑ i ∈ Finset.Icc m (r + m),
        (if h : m ≤ i then
          coeffRC r c (((MvPowerSeries.X 0 : MvPowerSeries (Fin 3) A) ^ s) ^ (i - m) *
            qBinom (MvPowerSeries.X 0 ^ s) (i - 1) (m - 1) * bracketSeries s m i A)
        else 0) =
        (∑ i ∈ Finset.Icc m (r + m),
          Q' ^ (i - m) * qBinom Q' (i - 1) (m - 1) * (if r = i - m ∧ c = 0 then 1 else 0)) +
        ∑ i ∈ Finset.Icc m (r + m), ∑ k ∈ Finset.Icc 1 (r + m),
          Q' ^ (i - m) * qBinom Q' (i - 1) (m - 1) *
            (if max (i - m) (k - m) = r then coeffRC 0 c (cqSeries s k A) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [dite_eq_left (Finset.mem_Icc.mp hi).1, coeffRC_coreSummand, coeffRC_bracketSeries,
        mul_add, Finset.mul_sum]
    rw [hlhs, add_assoc]; congr 1
    · rw [Finset.sum_eq_single (r + m)]
      · rw [Nat.add_sub_cancel]
        by_cases hc : c = 0
        · subst hc; simp only [and_self, ↓reduceIte, mul_one]
          rw [← qBinom_sub_self _ (by omega : r ≤ r + m - 1),
            show r + m - 1 - r = m - 1 by omega, mul_comm]
        · simp [hc]
      · intro i hi hne
        have him := (Finset.mem_Icc.mp hi).1
        rw [ite_eq_right (by omega), mul_zero]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨Nat.le_add_left m r, le_rfl⟩) hnot
    · rw [Finset.sum_comm]
      have hsplit : Finset.Icc 1 (r + m) =
          Finset.Icc 1 (r + m - 1) ∪ {r + m} := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
      have hdisj : Disjoint (Finset.Icc 1 (r + m - 1)) ({r + m} : Finset ℕ) := by
        rw [Finset.disjoint_singleton_right, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
        rw [Finset.sum_eq_single (r + m)]
        · rw [Nat.add_sub_cancel, ite_eq_left (by omega)]; ring
        · intro i hi hne
          rcases Finset.mem_Icc.mp hi with ⟨him, hirm⟩
          rw [ite_eq_right (by omega), mul_zero]
        · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨Nat.le_add_left m r, le_rfl⟩) hnot
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rcases Finset.mem_Icc.mp hi with ⟨him, hirm⟩
        rw [ite_eq_left (by omega), mul_comm]
  · intro i hi; rw [mem_subIccFinset_iff] at hi
    rw [coeffRC_coreSummand, coeffRC_bracketSeries_eq_zero_of_lt (by omega), mul_zero]

/-- $\max$-free decomposition of `theogenCoreSeries` after evaluating the first sum to
$\mathrm{invQPochhammerRQ}(s, m, A)$ ($1 \le m$). -/
theorem theogenCoreSeries_eq_splitWithoutMax (s : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (A : Type*) [CommSemiring A] :
    let Q : MvPowerSeries (Fin 3) A := MvPowerSeries.X 0 ^ s
    theogenCoreSeries s m A =
      invQPochhammerRQ s m A +
      formalSum (fun k : {k : ℕ // 1 ≤ k} ↦
        cqSeries s k.1 A *
          formalSum (fun i : {i : ℕ // max m (k.1 + 1) ≤ i} ↦
            (MvPowerSeries.X 1 * Q) ^ (i.1 - m) * qBinom Q (i.1 - 1) (m - 1))) +
      formalSum (fun k : {k : ℕ // 1 ≤ k} ↦
        cqSeries s k.1 A * MvPowerSeries.X 1 ^ (k.1 - m) *
          ∑ i ∈ Finset.Icc m k.1, Q ^ (i - m) * qBinom Q (i - 1) (m - 1)) := by
  intro Q
  rw [theogenCoreSeries_eq_splitBeforeInv s hm A,
    formalSum_pow_mul_qBinom_eq_invQPochhammerRQ s hm A]

/-! ### Extracting $[R^r C^c]$ and $q$-Hockey-Stick Evaluation -/

/-- Extraction of the $[R^r C^0]$-coefficient of `theogenCoreSeries` ($1 \le m$):
$\mathrm{coeffRC}(r, 0, \mathrm{theogenCoreSeries}(s, m, A)) = Q^r \binom{r + m - 1}{r}_Q$. -/
theorem coeffRC_theogenCoreSeries_zero (s : ℕ) {m : ℕ} (hm : 1 ≤ m) (r : ℕ)
    (A : Type*) [CommSemiring A] :
    coeffRC r 0 (theogenCoreSeries s m A) =
      ((PowerSeries.X : PowerSeries A) ^ s) ^ r *
        qBinom ((PowerSeries.X : PowerSeries A) ^ s) (r + m - 1) r := by
  rw [theogenCoreSeries_eq_splitWithoutMax s hm A, coeffRC_add, coeffRC_add,
    coeffRC_invQPochhammerRQ, ite_eq_left rfl, coeffRC_secondPart, coeffRC_thirdPart s hm]
  have h2 : ∑ k ∈ Finset.Icc 1 (r + m - 1),
      coeffRC 0 0 (cqSeries s k A) *
        (((PowerSeries.X : PowerSeries A) ^ s) ^ r *
          qBinom ((PowerSeries.X : PowerSeries A) ^ s) (r + m - 1) (m - 1)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [coeffRC_cqSeries]; simp
  have h3 : coeffRC 0 0 (cqSeries s (r + m) A) = 0 := by rw [coeffRC_cqSeries]; simp
  rw [h2, h3, zero_mul, add_zero, add_zero, mul_comm]

/-- Extraction of the $[R^r C^c]$-coefficient of `theogenCoreSeries` for $1 \le m$ and $1 \le c$
as the sum of two finite $Q$-binomial sums. -/
theorem coeffRC_theogenCoreSeries_pos (s : ℕ) {m : ℕ} (hm : 1 ≤ m) (r : ℕ) {c : ℕ} (hc : 1 ≤ c)
    (A : Type*) [CommSemiring A] :
    let Q : PowerSeries A := (PowerSeries.X : PowerSeries A) ^ s
    coeffRC r c (theogenCoreSeries s m A) =
      Q ^ r * qBinom Q (r + m - 1) (m - 1) *
          (∑ k ∈ Finset.Icc 1 (r + m - 1), Q ^ (k + c - 1) * qBinom Q (c + k - 2) (c - 1)) +
        Q ^ (r + m + c - 1) * qBinom Q (r + c + m - 2) (c - 1) *
          (∑ i ∈ Finset.Icc m (r + m), Q ^ (i - m) * qBinom Q (i - 1) (m - 1)) := by
  intro Q
  rw [theogenCoreSeries_eq_splitWithoutMax s hm A, coeffRC_add, coeffRC_add,
    coeffRC_invQPochhammerRQ, ite_eq_right (Nat.ne_of_gt hc), zero_add,
    coeffRC_secondPart, coeffRC_thirdPart s hm]
  congr 1
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeffRC_cqSeries, ite_eq_left ⟨rfl, hc⟩]; dsimp only [Q]; ring
  · rw [coeffRC_cqSeries, ite_eq_left ⟨rfl, hc⟩,
      show c + (r + m) - 2 = r + c + m - 2 by omega,
      show r + m + c - 1 = r + m + c - 1 from rfl]

/-- Closed-form evaluation of `coeffRC r c (theogenCoreSeries s m A)` for $1 \le m$ and $1 \le c$
via the shifted $q$-hockey-stick summations. -/
theorem coeffRC_theogenCoreSeries_pos_eval (s : ℕ) {m : ℕ} (hm : 1 ≤ m) (r : ℕ) {c : ℕ}
    (hc : 1 ≤ c) (A : Type*) [CommSemiring A] :
    let Q : PowerSeries A := (PowerSeries.X : PowerSeries A) ^ s
    coeffRC r c (theogenCoreSeries s m A) =
      Q ^ (r + c) *
        (qBinom Q (r + m - 1) (m - 1) * qBinom Q (r + c + m - 2) c +
          Q ^ (m - 1) * (qBinom Q (r + m) m * qBinom Q (r + c + m - 2) (c - 1))) := by
  intro Q
  rw [coeffRC_theogenCoreSeries_pos s hm r hc A]
  dsimp only [Q]
  rw [sum_Icc_pow_add_mul_qBinom _ hc (r + m - 1), sum_Icc_pow_sub_mul_qBinom _ hm r,
    show c + (r + m - 1) - 1 = r + c + m - 2 by omega,
    show r + m + c - 1 = (r + c) + (m - 1) by omega, pow_add, pow_add]; ring

/-- Unified closed-form evaluation of `coeffRC r c (theogenCoreSeries s m A)` for all $r, c \ge 0$
and $1 \le m$. -/
theorem coeffRC_theogenCoreSeries (s : ℕ) {m : ℕ} (hm : 1 ≤ m) (r c : ℕ)
    (A : Type*) [CommSemiring A] :
    let Q : PowerSeries A := (PowerSeries.X : PowerSeries A) ^ s
    coeffRC r c (theogenCoreSeries s m A) =
      Q ^ (r + c) *
        (qBinom Q (r + m - 1) (m - 1) * qBinom Q (r + c + m - 2) c +
          Q ^ (m - 1) * (qBinom Q (r + m) m *
            if c = 0 then 0 else qBinom Q (r + c + m - 2) (c - 1))) := by
  intro Q
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [coeffRC_theogenCoreSeries_zero s hm r A, ite_eq_left rfl, mul_zero, mul_zero, add_zero,
      add_zero, qBinom_zero_right, mul_one, ← qBinom_sub_self _ (by omega : r ≤ r + m - 1),
      show r + m - 1 - r = m - 1 by omega]
  · rw [coeffRC_theogenCoreSeries_pos_eval s hm r hc A, ite_eq_right hc.ne']

/-- Denominator-cleared algebraic proof of the fixed-statistics generating function ($0 < s$,
$1 \le m$). -/
theorem pow_wmaj_mul_coeffRC_partSeries_algebraic {s m : ℕ} (hs : 0 < s) (hm : 1 ≤ m)
    {rem : List ℕ} (hlen : rem.length = m) (hrem : ∀ x ∈ rem, 0 < x ∧ x < s) (r c : ℕ)
    (A : Type*) [CommSemiring A] :
    let q : PowerSeries A := PowerSeries.X
    let Q : PowerSeries A := q ^ s
    Q ^ wmaj rem * coeffRC r c (partSeries s rem A) =
      q ^ rem.sum * Q ^ (m.choose 2 + r + c) *
        (qBinom Q (r + m - 1) (m - 1) * qBinom Q (r + c + m - 2) c +
          Q ^ (m - 1) * (qBinom Q (r + m) m *
            if c = 0 then 0 else qBinom Q (r + c + m - 2) (c - 1))) := by
  intro q Q
  have hmv := congrArg (coeffRC r c)
    (pow_wmaj_mul_partSeries_eq_mul_theogenCoreSeries hs hm hlen hrem A)
  rw [← pow_mul (MvPowerSeries.X 0) s (wmaj rem), coeffRC_X_zero_pow_mul,
    ← pow_mul (MvPowerSeries.X 0) s (m.choose 2), ← pow_add (MvPowerSeries.X 0),
    coeffRC_X_zero_pow_mul, coeffRC_theogenCoreSeries s hm r c A] at hmv
  dsimp only [q, Q]
  rw [← pow_mul (PowerSeries.X : PowerSeries A) s (wmaj rem), hmv,
    pow_add (PowerSeries.X : PowerSeries A),
    pow_mul (PowerSeries.X : PowerSeries A) s (m.choose 2),
    show m.choose 2 + r + c = m.choose 2 + (r + c) by omega,
    pow_add ((PowerSeries.X : PowerSeries A) ^ s) (m.choose 2) (r + c)]; ring

/-- First (computational) proof of the fixed-statistics generating function for partitions $\lambda$
with $\boldsymbol{\rho}_s(\lambda) = \boldsymbol{\rho}$ and $(r_s(\lambda), c_s(\lambda)) = (r, c)$
($0 < s$, $1 \le m$). -/
theorem coeffRC_partSeries_algebraic {s m : ℕ} (hs : 0 < s) (hm : 1 ≤ m) {rem : List ℕ}
    (hlen : rem.length = m) (hrem : ∀ x ∈ rem, 0 < x ∧ x < s) (r c : ℕ)
    (A : Type*) [CommSemiring A] :
    let q : PowerSeries A := PowerSeries.X
    let Q : PowerSeries A := q ^ s
    coeffRC r c (partSeries s rem A) =
      q ^ rem.sum * Q ^ (m.choose 2 + r + c - wmaj rem) *
        (qBinom Q (r + m - 1) (m - 1) * qBinom Q (r + c + m - 2) c +
          Q ^ (m - 1) * (qBinom Q (r + m) m *
            if c = 0 then 0 else qBinom Q (r + c + m - 2) (c - 1))) := by
  intro q Q
  have hmv := congrArg (coeffRC r c) (partSeries_eq_mul_theogenCoreSeries hs hm hlen hrem A)
  have hwmaj : wmaj rem ≤ m.choose 2 := hlen ▸ wmaj_le_choose_two rem
  rw [← pow_mul (MvPowerSeries.X 0) s (m.choose 2 - wmaj rem), ← pow_add (MvPowerSeries.X 0),
    coeffRC_X_zero_pow_mul, coeffRC_theogenCoreSeries s hm r c A] at hmv
  dsimp only [q, Q]
  rw [hmv, pow_add (PowerSeries.X : PowerSeries A),
    pow_mul (PowerSeries.X : PowerSeries A) s (m.choose 2 - wmaj rem),
    show m.choose 2 + r + c - wmaj rem = (m.choose 2 - wmaj rem) + (r + c) by omega,
    pow_add ((PowerSeries.X : PowerSeries A) ^ s) (m.choose 2 - wmaj rem) (r + c)]; ring

end Papers.arxiv_2407_16043
