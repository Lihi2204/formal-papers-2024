module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Leo Kaminski, Ian A. B.
   Strachan, "Legendre transforms for type $A_{n}$ and $B_{n}$ $\vee$-systems",
   arXiv:2407.20349v1, https://arxiv.org/abs/2407.20349, DOI:
   https://doi.org/10.1088/1751-8121/ad8cb3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20349.TypeATrigonometricVV

/-!
# Type $A_n$ Trigonometric WDVV Theorems and Special Cases (Theorems 4.1, 4.7, 4.8)

Formalization of the main WDVV theorems and degenerate-parameter special cases in Section 4 of
Feigin--Kaminski--Strachan (`arXiv:2407.20349v1`):
* the WDVV compatibility polynomial `anTrigWdvvPoly` (`\eqref{eqn: An trig condWDVV}`) and the
  combined antisymmetrized matrix entry identity `anTrig_FBF_antisymm_eq`
  (`\eqref{eqn.Antrig.FBF0}`);
* **Theorem 4.1**: sufficiency (`anTrig_satisfiesWDVVOn`) and converse
  for $n \ge 3$ (`anTrig_wdvv_converse`), plus the diagonal metric remark
  (`anTrigEta_diagonal_of_b_eq`, `anTrigWdvvPoly_iff_of_b_eq`);
* **Theorem 4.7**: the $b M + c = 0$ special case with diagonal metric
  `anTrigQ m` (`anTrig_sc1_satisfiesWDVVOn`, `anTrig_sc1_converse`);
* **Repaired Theorem 4.8**: the metric reconstruction
  `sum_anTrigScH_smul_thirdDerivMatrix_eq` and `anTrig_sc2_metric_eq`, together with a concrete
  counterexample `anTrig_sc2_kappa_zero_counterexample` showing the necessity of
  $\sum_{q=1}^n m_q e^{2 b y_q} \neq 0$.

## Main declarations

* `Papers.arxiv_2407_20349.anTrigWdvvPoly`, `Papers.arxiv_2407_20349.anTrigWdvvPoly_def`
* `Papers.arxiv_2407_20349.anTrig_FBF_antisymm_eq`
* `Papers.arxiv_2407_20349.anTrig_satisfiesWDVVOn` (Theorem 4.1 forward)
* `Papers.arxiv_2407_20349.anTrig_wdvv_converse` (Theorem 4.1 converse, $n \ge 3$)
* `Papers.arxiv_2407_20349.anTrigEta_diagonal_of_b_eq`,
  `Papers.arxiv_2407_20349.anTrigWdvvPoly_iff_of_b_eq`
* `Papers.arxiv_2407_20349.anTrigQ`, `Papers.arxiv_2407_20349.anTrigQ_def`,
  `Papers.arxiv_2407_20349.anTrigQ_apply`, `Papers.arxiv_2407_20349.isUnit_anTrigQ_det`,
  `Papers.arxiv_2407_20349.anTrigQ_inv_apply`
* `Papers.arxiv_2407_20349.anTrig_sc1_satisfiesWDVVOn` (Theorem 4.7 forward)
* `Papers.arxiv_2407_20349.anTrig_sc1_converse` (Theorem 4.7 converse, $n \ge 3$)
* `Papers.arxiv_2407_20349.anTrigScH`, `Papers.arxiv_2407_20349.anTrigScH_def`,
  `Papers.arxiv_2407_20349.anTrigScKappa`, `Papers.arxiv_2407_20349.anTrigScKappa_def`,
  `Papers.arxiv_2407_20349.sum_anTrigScH_smul_thirdDerivMatrix_eq`,
  `Papers.arxiv_2407_20349.anTrig_sc2_metric_eq` (Repaired Theorem 4.8),
  `Papers.arxiv_2407_20349.anTrig_sc2_kappa_zero_counterexample`

## Source correspondence

Corresponds to `main.tex` Section 4:
Theorem 4.1 (`\label{thm: An trig}`, lines 511--529 and 891--905), the diagonal metric remark
(lines 907--912), Theorem 4.7 (`\label{thm.Antrig.sc1}`, lines 917--939), and Theorem 4.8
(`\label{thm.Antrig.sc2}`, lines 942--979).

## Formalization notes

In `main.tex` (`\label{thm.Antrig.sc2}`, Theorem 4.8,
lines 942--955), the statement $Q = \kappa^{-1} \sum_{k=1}^n h_k F_k$ with
$\kappa = -2 b (a M + 2 b) \sum_{q=1}^n m_q e^{2 b y_q}$ omits the hypothesis
$\sum_{q=1}^n m_q e^{2 b y_q} \neq 0$. Under the paper's standing assumptions ($m_i \neq 0$,
$b M + c = 0$, $b = \pm 1$, $a M + 2 b \neq 0$) on `anTrigDomain n`, one can have
$\sum_{q=1}^n m_q e^{2 b y_q} = 0$ (e.g. $n = 2$, $a = b = 1$, $m = (1, -e^2)$,
$y = (2, 1) \in \mathrm{anTrigDomain}(2)$, formalized in
`anTrig_sc2_kappa_zero_counterexample`), in which case $\kappa = 0$ and $\kappa^{-1}$ is
undefined. Here `sum_anTrigScH_smul_thirdDerivMatrix_eq` proves the unscaled identity
$\sum_k h_k F_k = \kappa Q$ unconditionally, and `anTrig_sc2_metric_eq` establishes
$Q = \kappa^{-1} \sum_k h_k F_k$ under the explicit hypothesis
$\sum_{q=1}^n m_q e^{2 b y_q} \neq 0$.
-/

public section

namespace Papers.arxiv_2407_20349

open Matrix Set

/-! ### WDVV Compatibility Polynomial and Theorem 4.1 -/

section AnTrigWDVV

variable {n : ℕ}

/-- The WDVV compatibility polynomial
`b ^ 3 * M + 3 * b ^ 2 * c - a * c ^ 2 + a * M ^ 2 + 3 * b * M + c`
(`\eqref{eqn: An trig condWDVV}`). -/
def anTrigWdvvPoly (a b c M : ℂ) : ℂ :=
  b ^ 3 * M + 3 * b ^ 2 * c - a * c ^ 2 + a * M ^ 2 + 3 * b * M + c

/-- Definitional unfolding of `anTrigWdvvPoly`. -/
theorem anTrigWdvvPoly_def (a b c M : ℂ) :
    anTrigWdvvPoly a b c M =
      b ^ 3 * M + 3 * b ^ 2 * c - a * c ^ 2 + a * M ^ 2 + 3 * b * M + c := by
  rfl

/-- Combined antisymmetrized WDVV product formula (`\eqref{eqn.Antrig.FBF0}`). -/
theorem anTrig_FBF_antisymm_eq {a b c : ℂ} {m y : Fin n → ℂ} (hm : ∀ k, m k ≠ 0)
    (hy : y ∈ anTrigDomain n) (h1 : b * anTrigParamSum m + c ≠ 0)
    (h2 : a * anTrigParamSum m ^ 2 + 3 * b * anTrigParamSum m + c ≠ 0) (i j r s : Fin n) :
    (thirdDerivMatrix (anTrigPotential a b c m) i y * (anTrigEta a b c m)⁻¹ *
        thirdDerivMatrix (anTrigPotential a b c m) j y) r s -
      (thirdDerivMatrix (anTrigPotential a b c m) j y * (anTrigEta a b c m)⁻¹ *
        thirdDerivMatrix (anTrigPotential a b c m) i y) r s =
      (m r * m s * anTrigWdvvPoly a b c (anTrigParamSum m) *
          (anTrigParamSum m *
              ((if i = r ∧ j = s then 1 else 0) - (if j = r ∧ i = s then 1 else 0)) +
            m j * ((if i = s then 1 else 0) - (if i = r then 1 else 0)) +
            m i * ((if j = r then 1 else 0) - (if j = s then 1 else 0)))) /
        ((a * anTrigParamSum m ^ 2 + 3 * b * anTrigParamSum m + c) *
          (b * anTrigParamSum m + c)) := by
  rw [anTrig_FBF_antisymm hm hy h1 h2 i j r s, anTrigLambda_antisymm b c hm hy h1 i j r s,
    anTrigKappa_def, anTrigWdvvPoly_def]
  set M : ℂ := anTrigParamSum m
  set d : ℂ := b * M + c
  set D : ℂ := a * M ^ 2 + 3 * b * M + c
  have hd : d ≠ 0 := h1
  have hD : D ≠ 0 := h2
  field_simp [hd, hD]
  dsimp only [d, D]
  ring

/-- **Theorem 4.1 (Forward)**: when $b M + c \neq 0$,
$a M^2 + 3 b M + c \neq 0$, and `anTrigWdvvPoly a b c M = 0`, the metric $\eta$ is nonsingular,
$\sum_k F_k(y) = \eta$, and `anTrigPotential a b c m` satisfies the WDVV equations on
`anTrigDomain n`. -/
theorem anTrig_satisfiesWDVVOn {a b c : ℂ} {n : ℕ} (hn : 0 < n) {m : Fin n → ℂ}
    (hm : ∀ i, m i ≠ 0) (h1 : b * anTrigParamSum m + c ≠ 0)
    (h2 : a * anTrigParamSum m ^ 2 + 3 * b * anTrigParamSum m + c ≠ 0)
    (hpoly : anTrigWdvvPoly a b c (anTrigParamSum m) = 0) :
    IsUnit (anTrigEta a b c m).det ∧
      (∀ y ∈ anTrigDomain n,
        ∑ k : Fin n, thirdDerivMatrix (anTrigPotential a b c m) k y = anTrigEta a b c m) ∧
      SatisfiesWDVVOn (anTrigPotential a b c m) (anTrigEta a b c m) (anTrigDomain n) := by
  have hdet : IsUnit (anTrigEta a b c m).det :=
    (isUnit_anTrigEta_det_iff hn hm).mpr ⟨h2, Or.inr h1⟩
  refine ⟨hdet, fun y hy ↦ sum_thirdDerivMatrix_anTrigPotential_eq hy, ?_⟩
  rw [satisfiesWDVVOn_def]
  intro y hy
  rw [satisfiesWDVVAt_def]
  refine ⟨hdet, fun i j ↦ ?_⟩
  rw [← sub_eq_zero]
  ext r s
  rw [Matrix.sub_apply, Matrix.zero_apply, anTrig_FBF_antisymm_eq hm hy h1 h2 i j r s, hpoly]
  simp

/-- **Theorem 4.1 (Converse)**: for $n \ge 3$, if
`anTrigPotential a b c m` satisfies the WDVV equations with respect to $\eta$ at some point
`y ∈ anTrigDomain n`, then `anTrigWdvvPoly a b c (anTrigParamSum m) = 0`. -/
theorem anTrig_wdvv_converse {a b c : ℂ} {n : ℕ} (hn : 3 ≤ n) {m y : Fin n → ℂ}
    (hm : ∀ i, m i ≠ 0) (h1 : b * anTrigParamSum m + c ≠ 0)
    (h2 : a * anTrigParamSum m ^ 2 + 3 * b * anTrigParamSum m + c ≠ 0)
    (hy : y ∈ anTrigDomain n)
    (hwdvv : SatisfiesWDVVAt (anTrigPotential a b c m) (anTrigEta a b c m) y) :
    anTrigWdvvPoly a b c (anTrigParamSum m) = 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have hwdvv' := (satisfiesWDVVAt_def _ _ _).mp hwdvv
  have hdiff :
      (thirdDerivMatrix (anTrigPotential a b c m) i0 y * (anTrigEta a b c m)⁻¹ *
          thirdDerivMatrix (anTrigPotential a b c m) i1 y) i0 i2 -
        (thirdDerivMatrix (anTrigPotential a b c m) i1 y * (anTrigEta a b c m)⁻¹ *
          thirdDerivMatrix (anTrigPotential a b c m) i0 y) i0 i2 = 0 := by
    rw [hwdvv'.2 i0 i1, sub_self]
  rw [anTrig_FBF_antisymm_eq hm hy h1 h2 i0 i1 i0 i2] at hdiff
  simp only [h02, h01.symm, h12, ↓reduceIte, and_false, sub_zero, zero_sub,
    mul_zero, zero_add, add_zero, mul_neg] at hdiff
  have hdiv := div_eq_zero_iff.mp hdiff
  rcases hdiv with hnum | hden
  · have hprod : -(m i0 * m i2 * anTrigWdvvPoly a b c (anTrigParamSum m) * m i1) = 0 := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hnum
    rw [neg_eq_zero] at hprod
    rcases mul_eq_zero.mp hprod with h02p | hm1
    · rcases mul_eq_zero.mp h02p with h0p | hpoly
      · rcases mul_eq_zero.mp h0p with hm0 | hm2
        · exact absurd hm0 (hm i0)
        · exact absurd hm2 (hm i2)
      · exact hpoly
    · exact absurd hm1 (hm i1)
  · exact absurd hden (mul_ne_zero h2 h1)

/-- **Diagonal metric remark** (lines 907--912): when $b = -\frac{1}{2} a M$, the metric
$\eta$ is diagonal and $a M^2 + 3 b M + c = b M + c$. -/
theorem anTrigEta_diagonal_of_b_eq {a b c : ℂ} (m : Fin n → ℂ)
    (hb : b = -(1 / 2 : ℂ) * a * anTrigParamSum m) :
    anTrigEta a b c m = Matrix.diagonal (fun r ↦ (b * anTrigParamSum m + c) * m r) ∧
      a * anTrigParamSum m ^ 2 + 3 * b * anTrigParamSum m + c = b * anTrigParamSum m + c := by
  constructor
  · ext r s
    simp only [anTrigEta_apply, Matrix.diagonal_apply]
    have ha : a * anTrigParamSum m + 2 * b = 0 := by rw [hb]; ring
    rw [ha, zero_mul, zero_mul, zero_add]
  · rw [hb]; ring

/-- **Diagonal compatibility equivalence** (lines 907--912): when $b = -\frac{1}{2} a M$ and
$b M + c \neq 0$, `anTrigWdvvPoly a b c M = 0 ↔ a ^ 2 * M ^ 2 - 4 * a * c + 4 = 0`. -/
theorem anTrigWdvvPoly_iff_of_b_eq {a b c M : ℂ} (hb : b = -(1 / 2 : ℂ) * a * M)
    (h1 : b * M + c ≠ 0) :
    anTrigWdvvPoly a b c M = 0 ↔ a ^ 2 * M ^ 2 - 4 * a * c + 4 = 0 := by
  have hfac : 4 * anTrigWdvvPoly a b c M = (b * M + c) * (a ^ 2 * M ^ 2 - 4 * a * c + 4) := by
    rw [anTrigWdvvPoly_def, hb]; ring
  constructor
  · intro h
    have hmul : (b * M + c) * (a ^ 2 * M ^ 2 - 4 * a * c + 4) = 0 := by
      rw [← hfac, h, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left h1
  · intro h
    have h4 : (4 : ℂ) * anTrigWdvvPoly a b c M = 0 := by
      rw [hfac, h, mul_zero]
    exact (mul_eq_zero.mp h4).resolve_left (by norm_num)

end AnTrigWDVV

/-! ### Degenerate Special Case $b M + c = 0$ (Theorems 4.7--4.8) -/

section AnTrigSpecialCase

variable {n : ℕ}

/-- The diagonal metric $Q = \mathrm{diag}(m_1, \dots, m_n)$ used in the degenerate
case $b M + c = 0$ (Theorem 4.7). -/
def anTrigQ (m : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal m

/-- Definitional unfolding of `anTrigQ`. -/
theorem anTrigQ_def (m : Fin n → ℂ) : anTrigQ m = Matrix.diagonal m := by
  rfl

/-- Entry evaluation of `anTrigQ`. -/
@[simp, grind =]
theorem anTrigQ_apply (m : Fin n → ℂ) (r s : Fin n) :
    anTrigQ m r s = if r = s then m r else 0 := by
  simp [anTrigQ, Matrix.diagonal_apply]

/-- Invertibility of `anTrigQ m` whenever `∀ i, m i ≠ 0`. -/
theorem isUnit_anTrigQ_det {m : Fin n → ℂ} (hm : ∀ i, m i ≠ 0) :
    IsUnit (anTrigQ m).det := by
  rw [anTrigQ_def, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hm i

/-- Entry evaluation of `(anTrigQ m)⁻¹` whenever `∀ i, m i ≠ 0`. -/
theorem anTrigQ_inv_apply {m : Fin n → ℂ} (hm : ∀ i, m i ≠ 0) (r s : Fin n) :
    (anTrigQ m)⁻¹ r s = if r = s then 1 / m r else 0 := by
  have hmul : anTrigQ m * Matrix.diagonal (fun k ↦ 1 / m k) = 1 := by
    ext p q
    rw [Matrix.mul_apply, Matrix.one_apply, anTrigQ_def]
    by_cases hpq : p = q
    · subst hpq
      simp only [Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact mul_one_div_cancel (hm p)
    · simp only [Matrix.diagonal_apply, hpq, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hpk : p = k
      · subst hpk; simp [hpq]
      · simp [hpk]
  rw [Matrix.inv_eq_right_inv hmul, Matrix.diagonal_apply]

private lemma anTrig_F_invQ_F_sub_entry {a b c : ℂ} {m y : Fin n → ℂ} (hm : ∀ k, m k ≠ 0)
    (hbc : b * anTrigParamSum m + c = 0) (hy : y ∈ anTrigDomain n) (i j r s : Fin n) :
    (thirdDerivMatrix (anTrigPotential a b c m) i y * (anTrigQ m)⁻¹ *
        thirdDerivMatrix (anTrigPotential a b c m) j y) r s -
      (thirdDerivMatrix (anTrigPotential a b c m) j y * (anTrigQ m)⁻¹ *
        thirdDerivMatrix (anTrigPotential a b c m) i y) r s =
      (1 - b ^ 2) * m r * m s *
        (anTrigParamSum m *
            ((if i = r ∧ j = s then 1 else 0) - (if j = r ∧ i = s then 1 else 0)) +
          m i * ((if j = r then 1 else 0) - (if j = s then 1 else 0)) +
          m j * ((if i = s then 1 else 0) - (if i = r then 1 else 0))) := by
  have hprod : ∀ u v : Fin n,
      (thirdDerivMatrix (anTrigPotential a b c m) u y * (anTrigQ m)⁻¹ *
          thirdDerivMatrix (anTrigPotential a b c m) v y) r s =
        ∑ k : Fin n, (1 / m k) * thirdDerivMatrix (anTrigPotential a b c m) u y r k *
          thirdDerivMatrix (anTrigPotential a b c m) v y k s := fun u v ↦ by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_apply]
    have hrow : (∑ l : Fin n,
        thirdDerivMatrix (anTrigPotential a b c m) u y r l * (anTrigQ m)⁻¹ l k) =
        (1 / m k) * thirdDerivMatrix (anTrigPotential a b c m) u y r k := by
      have hterm : ∀ l : Fin n,
          thirdDerivMatrix (anTrigPotential a b c m) u y r l * (anTrigQ m)⁻¹ l k =
            if l = k then (1 / m k) * thirdDerivMatrix (anTrigPotential a b c m) u y r k
            else 0 := fun l ↦ by
        rw [anTrigQ_inv_apply hm l k]
        by_cases hlk : l = k
        · subst hlk; simp only [↓reduceIte]; ring
        · simp [hlk]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hrow]
  rw [hprod i j, hprod j i, ← Finset.sum_sub_distrib]
  have hsub :
      (∑ k : Fin n,
        ((1 / m k) * thirdDerivMatrix (anTrigPotential a b c m) i y r k *
            thirdDerivMatrix (anTrigPotential a b c m) j y k s -
          (1 / m k) * thirdDerivMatrix (anTrigPotential a b c m) j y r k *
            thirdDerivMatrix (anTrigPotential a b c m) i y k s)) =
      ∑ k : Fin n, (1 / m k) *
        (thirdDerivMatrix (anTrigPotential a b c m) i y r k *
            thirdDerivMatrix (anTrigPotential a b c m) j y k s -
          thirdDerivMatrix (anTrigPotential a b c m) j y r k *
            thirdDerivMatrix (anTrigPotential a b c m) i y k s) := by
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsub, anTrig_F_invQ_F_antisymm a b c hm hy i j r s, hbc, mul_zero, zero_mul, zero_mul,
    zero_mul, add_zero, anTrig_V_invQ_V_antisymm b c hm hy i j r s]
  have hc : c = -b * anTrigParamSum m := by linear_combination hbc
  rw [hc]
  ring

/-- **Theorem 4.7 (Forward)**: when $b M + c = 0$ and $b = \pm 1$,
`anTrigPotential a b c m` satisfies the WDVV equations on `anTrigDomain n` with respect to the
diagonal metric `anTrigQ m`. -/
theorem anTrig_sc1_satisfiesWDVVOn {a b c : ℂ} {m : Fin n → ℂ}
    (hm : ∀ i, m i ≠ 0) (hbc : b * anTrigParamSum m + c = 0) (hb : b = 1 ∨ b = -1) :
    SatisfiesWDVVOn (anTrigPotential a b c m) (anTrigQ m) (anTrigDomain n) := by
  rw [satisfiesWDVVOn_def]
  intro y hy
  rw [satisfiesWDVVAt_def]
  refine ⟨isUnit_anTrigQ_det hm, fun i j ↦ ?_⟩
  rw [← sub_eq_zero]
  ext r s
  rw [Matrix.sub_apply, Matrix.zero_apply, anTrig_F_invQ_F_sub_entry hm hbc hy i j r s]
  rcases hb with rfl | rfl <;> norm_num

/-- **Theorem 4.7 (Converse)**: for $n \ge 3$ and $b M + c = 0$, if
`anTrigPotential a b c m` satisfies the WDVV equations with respect to `anTrigQ m` at some
`y ∈ anTrigDomain n`, then $b = 1$ or $b = -1$. -/
theorem anTrig_sc1_converse {a b c : ℂ} {n : ℕ} (hn : 3 ≤ n) {m y : Fin n → ℂ}
    (hm : ∀ i, m i ≠ 0) (hbc : b * anTrigParamSum m + c = 0) (hy : y ∈ anTrigDomain n)
    (hwdvv : SatisfiesWDVVAt (anTrigPotential a b c m) (anTrigQ m) y) :
    b = 1 ∨ b = -1 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have hwdvv' := (satisfiesWDVVAt_def _ _ _).mp hwdvv
  have hdiff :
      (thirdDerivMatrix (anTrigPotential a b c m) i0 y * (anTrigQ m)⁻¹ *
          thirdDerivMatrix (anTrigPotential a b c m) i1 y) i0 i2 -
        (thirdDerivMatrix (anTrigPotential a b c m) i1 y * (anTrigQ m)⁻¹ *
          thirdDerivMatrix (anTrigPotential a b c m) i0 y) i0 i2 = 0 := by
    rw [hwdvv'.2 i0 i1, sub_self]
  rw [anTrig_F_invQ_F_sub_entry hm hbc hy i0 i1 i0 i2] at hdiff
  simp only [h02, h01.symm, h12, ↓reduceIte, and_false, sub_zero, zero_sub,
    mul_zero, zero_add, add_zero, mul_neg] at hdiff
  have h1b : (1 - b ^ 2) * (m i0 * m i2 * m i1) = 0 := by
    linear_combination -hdiff
  have hm012 : m i0 * m i2 * m i1 ≠ 0 := mul_ne_zero (mul_ne_zero (hm i0) (hm i2)) (hm i1)
  have hb2 : b ^ 2 = 1 := by linear_combination -(mul_eq_zero.mp h1b).resolve_right hm012
  have hfac : (b - 1) * (b + 1) = 0 := by linear_combination hb2
  rcases mul_eq_zero.mp hfac with hbm1 | hbp1
  · exact Or.inl (sub_eq_zero.mp hbm1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left hbp1)

/-- Weight coefficients `h_k = -(a M + 2 b) e^{2 b y_k} + a \sum_q m_q e^{2 b y_q}` in
Theorem 4.8 (`\eqref{eqn: An trig h}`). -/
noncomputable def anTrigScH (a b : ℂ) (m y : Fin n → ℂ) (k : Fin n) : ℂ :=
  -(a * anTrigParamSum m + 2 * b) * Complex.exp (2 * b * y k) +
    a * ∑ q : Fin n, m q * Complex.exp (2 * b * y q)

/-- Definitional unfolding of `anTrigScH`. -/
theorem anTrigScH_def (a b : ℂ) (m y : Fin n → ℂ) (k : Fin n) :
    anTrigScH a b m y k =
      -(a * anTrigParamSum m + 2 * b) * Complex.exp (2 * b * y k) +
        a * ∑ q : Fin n, m q * Complex.exp (2 * b * y q) := by
  rfl

/-- Scalar factor `\kappa = -2 b (a M + 2 b) \sum_q m_q e^{2 b y_q}` in Theorem 4.8. -/
noncomputable def anTrigScKappa (a b : ℂ) (m y : Fin n → ℂ) : ℂ :=
  -2 * b * (a * anTrigParamSum m + 2 * b) * ∑ q : Fin n, m q * Complex.exp (2 * b * y q)

/-- Definitional unfolding of `anTrigScKappa`. -/
theorem anTrigScKappa_def (a b : ℂ) (m y : Fin n → ℂ) :
    anTrigScKappa a b m y =
      -2 * b * (a * anTrigParamSum m + 2 * b) * ∑ q : Fin n, m q * Complex.exp (2 * b * y q) := by
  rfl

/-- **Unscaled Theorem 4.8**: $\sum_{k=1}^n h_k F_k(y) = \kappa Q$ whenever $b M + c = 0$,
$b = \pm 1$, and `y ∈ anTrigDomain n`, valid unconditionally without dividing by $\kappa$. -/
theorem sum_anTrigScH_smul_thirdDerivMatrix_eq {a b c : ℂ} {m y : Fin n → ℂ}
    (hbc : b * anTrigParamSum m + c = 0) (hb : b = 1 ∨ b = -1) (hy : y ∈ anTrigDomain n) :
    ∑ k : Fin n, anTrigScH a b m y k • thirdDerivMatrix (anTrigPotential a b c m) k y =
      anTrigScKappa a b m y • anTrigQ m := by
  set M : ℂ := anTrigParamSum m
  set α : ℂ := a * M + 2 * b
  let E : Fin n → ℂ := fun k ↦ Complex.exp (2 * b * y k)
  set S : ℂ := ∑ q : Fin n, m q * E q
  have hc : c = -b * M := by linear_combination hbc
  have hβE : ∀ u v : Fin n,
      anTrigBeta y u v * (E u - E v) =
        b * (E u + E v) - if u = v then 2 * b * E u else 0 := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; simp [anTrigBeta_self]; ring
    · simp only [huv, ↓reduceIte, sub_zero, anTrigBeta_of_ne y huv, E]
      exact coth_mul_exp_sub_exp hb (sinh_sub_ne_zero_of_mem_anTrigDomain hy huv)
  ext r s
  rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, anTrigQ_apply, anTrigScKappa_def]
  have hsplit : (∑ k : Fin n,
      (anTrigScH a b m y k • thirdDerivMatrix (anTrigPotential a b c m) k y) r s) =
      (a * S) * (∑ k : Fin n, thirdDerivMatrix (anTrigPotential a b c m) k y r s) -
        α * ∑ k : Fin n, E k * (anTrigW a m k r s + anTrigV b c m y k r s) := by
    have hpt : ∀ k : Fin n,
        (anTrigScH a b m y k • thirdDerivMatrix (anTrigPotential a b c m) k y) r s =
          (a * S) * thirdDerivMatrix (anTrigPotential a b c m) k y r s -
            α * (E k * (anTrigW a m k r s + anTrigV b c m y k r s)) := fun k ↦ by
      rw [Matrix.smul_apply, smul_eq_mul, thirdDerivMatrix_apply,
        thirdPartial_anTrigPotential hy, anTrigScH_def]
      change (-α * E k + a * S) * _ = _
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have heta : (∑ k : Fin n, thirdDerivMatrix (anTrigPotential a b c m) k y r s) =
      α * m r * m s := by
    rw [← Matrix.sum_apply, sum_thirdDerivMatrix_anTrigPotential_eq hy, anTrigEta_apply, hbc,
      zero_mul]
    simp only [ite_self, add_zero, α, M]
  have hW : (∑ k : Fin n, E k * anTrigW a m k r s) = a * S * m r * m s := by
    have hpt : ∀ k : Fin n, E k * anTrigW a m k r s = (m k * E k) * (a * m r * m s) :=
      fun k ↦ by simp only [anTrigW_def]; ring
    simp_rw [hpt, ← Finset.sum_mul]
    dsimp only [S]
    ring
  have hV : (∑ k : Fin n, E k * anTrigV b c m y k r s) =
      if r = s then 2 * b * m r * S else 0 := by
    have ht1 : (∑ k : Fin n,
        E k * (if k = r ∧ r = s then m k * (∑ q : Fin n, m q * anTrigBeta y k q + c) else 0)) =
        if r = s then E r * m r * (∑ q : Fin n, m q * anTrigBeta y r q - b * M) else 0 := by
      by_cases hrs : r = s
      · subst hrs
        simp only [and_true, ↓reduceIte]
        have hpt : ∀ k : Fin n,
            E k * (if k = r then m k * (∑ q : Fin n, m q * anTrigBeta y k q + c) else 0) =
              if k = r then E r * m r * (∑ q : Fin n, m q * anTrigBeta y r q - b * M) else 0 :=
          fun k ↦ by
            by_cases hkr : k = r
            · rw [hkr]; simp [hc]; ring
            · simp [hkr]
        simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · simp [hrs]
    have ht2 : (∑ k : Fin n, E k * (if k = r then m k * m s * anTrigBeta y s k else 0)) =
        -(E r * m r * m s * anTrigBeta y r s) := by
      have hpt : ∀ k : Fin n, E k * (if k = r then m k * m s * anTrigBeta y s k else 0) =
          if k = r then -(E r * m r * m s * anTrigBeta y r s) else 0 := fun k ↦ by
        by_cases hkr : k = r
        · rw [hkr, anTrigBeta_swap y s r]; simp; ring
        · simp [hkr]
      simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have ht3 : (∑ k : Fin n, E k * (if k = s then m k * m r * anTrigBeta y r k else 0)) =
        E s * m r * m s * anTrigBeta y r s := by
      have hpt : ∀ k : Fin n, E k * (if k = s then m k * m r * anTrigBeta y r k else 0) =
          if k = s then E s * m r * m s * anTrigBeta y r s else 0 := fun k ↦ by
        by_cases hks : k = s
        · rw [hks]; simp; ring
        · simp [hks]
      simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have ht4 : (∑ k : Fin n, E k * (if r = s then m k * m r * anTrigBeta y k r else 0)) =
        if r = s then -(m r * ∑ k : Fin n, m k * E k * anTrigBeta y r k) else 0 := by
      by_cases hrs : r = s
      · subst hrs
        simp only [↓reduceIte]
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [anTrigBeta_swap y k r]; ring
      · simp [hrs]
    have ht5 : (∑ k : Fin n, E k * (if k = r then b * m k * m s else 0)) =
        b * E r * m r * m s := by
      have hpt : ∀ k : Fin n, E k * (if k = r then b * m k * m s else 0) =
          if k = r then b * E r * m r * m s else 0 := fun k ↦ by
        by_cases hkr : k = r
        · rw [hkr]; simp; ring
        · simp [hkr]
      simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have ht6 : (∑ k : Fin n, E k * (if k = s then b * m k * m r else 0)) =
        b * E s * m r * m s := by
      have hpt : ∀ k : Fin n, E k * (if k = s then b * m k * m r else 0) =
          if k = s then b * E s * m r * m s else 0 := fun k ↦ by
        by_cases hks : k = s
        · rw [hks]; simp; ring
        · simp [hks]
      simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have ht7 : (∑ k : Fin n, E k * (if r = s then b * m k * m r else 0)) =
        if r = s then b * m r * S else 0 := by
      by_cases hrs : r = s
      · subst hrs
        simp only [↓reduceIte, S, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      · simp [hrs]
    have hVsum : (∑ k : Fin n, E k * anTrigV b c m y k r s) =
        (if r = s then E r * m r * (∑ q : Fin n, m q * anTrigBeta y r q - b * M) else 0) +
          (-(E r * m r * m s * anTrigBeta y r s)) +
          E s * m r * m s * anTrigBeta y r s +
          (if r = s then -(m r * ∑ k : Fin n, m k * E k * anTrigBeta y r k) else 0) +
          b * E r * m r * m s + b * E s * m r * m s +
          (if r = s then b * m r * S else 0) := by
      have hVpt : ∀ k : Fin n, E k * anTrigV b c m y k r s =
          E k *
              (if k = r ∧ r = s then m k * (∑ q : Fin n, m q * anTrigBeta y k q + c) else 0) +
            E k * (if k = r then m k * m s * anTrigBeta y s k else 0) +
            E k * (if k = s then m k * m r * anTrigBeta y r k else 0) +
            E k * (if r = s then m k * m r * anTrigBeta y k r else 0) +
            E k * (if k = r then b * m k * m s else 0) +
            E k * (if k = s then b * m k * m r else 0) +
            E k * (if r = s then b * m k * m r else 0) := fun k ↦ by
        rw [anTrigV_def]; ring
      simp only [hVpt, Finset.sum_add_distrib, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
    have hsym : -(E r * m r * m s * anTrigBeta y r s) + E s * m r * m s * anTrigBeta y r s +
        b * E r * m r * m s + b * E s * m r * m s =
        if r = s then 2 * b * m r ^ 2 * E r else 0 := by
      have hcomb : -(E r * m r * m s * anTrigBeta y r s) + E s * m r * m s * anTrigBeta y r s +
          b * E r * m r * m s + b * E s * m r * m s =
          m r * m s * (b * (E r + E s) - anTrigBeta y r s * (E r - E s)) := by ring
      rw [hcomb, hβE r s]
      by_cases hrs : r = s
      · subst hrs; simp only [↓reduceIte]; ring
      · simp [hrs]
    rw [hVsum]
    by_cases hrs : r = s
    · subst hrs
      have hdiag : E r * m r * (∑ q : Fin n, m q * anTrigBeta y r q - b * M) +
          (-(m r * ∑ k : Fin n, m k * E k * anTrigBeta y r k)) =
          b * m r * S - 2 * b * m r ^ 2 * E r := by
        have hsum_eq : (∑ k : Fin n, m k * (anTrigBeta y r k * (E r - E k))) =
            b * M * E r + b * S - 2 * b * m r * E r := by
          have hpt : ∀ k : Fin n, m k * (anTrigBeta y r k * (E r - E k)) =
              b * E r * m k + b * (m k * E k) - if k = r then 2 * b * m r * E r else 0 :=
            fun k ↦ by
              rw [hβE r k]
              by_cases hkr : k = r
              · rw [hkr]; simp; ring
              · simp [hkr, Ne.symm hkr]; ring
          simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [← anTrigParamSum_def]
          change b * E r * M + b * S - 2 * b * m r * E r = _
          ring
        have hdiff_eq : E r * m r * (∑ q : Fin n, m q * anTrigBeta y r q - b * M) +
            (-(m r * ∑ k : Fin n, m k * E k * anTrigBeta y r k)) =
            m r * (∑ k : Fin n, m k * (anTrigBeta y r k * (E r - E k))) -
              b * M * m r * E r := by
          have h1 : E r * m r * (∑ q : Fin n, m q * anTrigBeta y r q) +
              -(m r * ∑ k : Fin n, m k * E k * anTrigBeta y r k) =
              m r * ∑ k : Fin n, m k * (anTrigBeta y r k * (E r - E k)) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
          linear_combination h1
        rw [hdiff_eq, hsum_eq]
        ring
      have hsym_diag : -(E r * m r * m r * anTrigBeta y r r) +
          E r * m r * m r * anTrigBeta y r r + b * E r * m r * m r + b * E r * m r * m r =
          2 * b * m r ^ 2 * E r := by
        ring
      simp only [↓reduceIte]
      linear_combination hdiag + hsym_diag
    · have hsym_off : -(E r * m r * m s * anTrigBeta y r s) +
          E s * m r * m s * anTrigBeta y r s + b * E r * m r * m s + b * E s * m r * m s = 0 := by
        rw [hsym]; simp only [hrs, ↓reduceIte]
      simp only [hrs, ↓reduceIte, zero_add, add_zero]
      exact hsym_off
  have hWV : (∑ k : Fin n, E k * (anTrigW a m k r s + anTrigV b c m y k r s)) =
      (∑ k : Fin n, E k * anTrigW a m k r s) + ∑ k : Fin n, E k * anTrigV b c m y k r s := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hsplit, heta, hWV, hW, hV]
  by_cases hrs : r = s
  · subst hrs
    simp only [↓reduceIte]
    change (a * S) * (α * m r * m r) - α * (a * S * m r * m r + 2 * b * m r * S) =
      (-2 * b * α * S) * m r
    ring
  · simp only [hrs, ↓reduceIte, add_zero, mul_zero]
    ring

/-- **Repaired Theorem 4.8**: assuming $b M + c = 0$, $b = \pm 1$,
$a M + 2 b \neq 0$, and the repaired nonvanishing hypothesis $\sum_q m_q e^{2 b y_q} \neq 0$ at
`y ∈ anTrigDomain n`, we have $\kappa \neq 0$ and $Q = \kappa^{-1} \sum_{k=1}^n h_k F_k(y)$. -/
theorem anTrig_sc2_metric_eq {a b c : ℂ} {m y : Fin n → ℂ}
    (hbc : b * anTrigParamSum m + c = 0) (hb : b = 1 ∨ b = -1)
    (hab : a * anTrigParamSum m + 2 * b ≠ 0)
    (hexp : ∑ q : Fin n, m q * Complex.exp (2 * b * y q) ≠ 0)
    (hy : y ∈ anTrigDomain n) :
    anTrigScKappa a b m y ≠ 0 ∧
      anTrigQ m = (anTrigScKappa a b m y)⁻¹ •
        ∑ k : Fin n, anTrigScH a b m y k • thirdDerivMatrix (anTrigPotential a b c m) k y := by
  have hb0 : b ≠ 0 := by rcases hb with rfl | rfl <;> norm_num
  have hkap : anTrigScKappa a b m y ≠ 0 := by
    rw [anTrigScKappa_def]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hb0) hab) hexp
  refine ⟨hkap, ?_⟩
  rw [sum_anTrigScH_smul_thirdDerivMatrix_eq hbc hb hy, smul_smul, inv_mul_cancel₀ hkap, one_smul]

/-- Concrete counterexample showing why the omitted hypothesis
$\sum_{q=1}^n m_q e^{2 b y_q} \neq 0$ is necessary in Theorem 4.8:
with $n = 2$, $a = b = 1$, $m = (1, -e^2)$, $c = -(1 - e^2)$, and
$y = (2, 1) \in \mathrm{anTrigDomain}(2)$, all stated hypotheses hold while
`anTrigScKappa a b m y = 0`. -/
theorem anTrig_sc2_kappa_zero_counterexample :
    let m : Fin 2 → ℂ := ![1, -Complex.exp 2]
    let a : ℂ := 1
    let b : ℂ := 1
    let c : ℂ := -(b * anTrigParamSum m)
    let y : Fin 2 → ℂ := anTrigWitness 2
    (∀ i, m i ≠ 0) ∧
      b * anTrigParamSum m + c = 0 ∧
      (b = 1 ∨ b = -1) ∧
      a * anTrigParamSum m + 2 * b ≠ 0 ∧
      y ∈ anTrigDomain 2 ∧
      anTrigScKappa a b m y = 0 := by
  intro m a b c y
  have hm : ∀ i : Fin 2, m i ≠ 0 := by
    intro i
    fin_cases i
    · simp [m]
    · simp [m, Complex.exp_ne_zero]
  have hab : a * anTrigParamSum m + 2 * b ≠ 0 := by
    have hexp_gt : (3 : ℝ) < Real.exp 2 := by
      linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    have hM : anTrigParamSum m = 1 - Complex.exp 2 := by
      simp [anTrigParamSum_def, Fin.sum_univ_two, m, sub_eq_add_neg]
    have hval : a * anTrigParamSum m + 2 * b = ((3 - Real.exp 2 : ℝ) : ℂ) := by
      rw [hM]
      dsimp only [a, b]
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp]
      push_cast
      ring
    rw [hval]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hexp0 : ∑ q : Fin 2, m q * Complex.exp (2 * b * y q) = 0 := by
    simp only [Fin.sum_univ_two, m, y, anTrigWitness_apply, b]
    norm_num
    rw [← Complex.exp_add]
    ring_nf
  refine ⟨hm, by simp [c], Or.inl rfl, hab, anTrigWitness_mem_anTrigDomain 2, ?_⟩
  rw [anTrigScKappa_def, hexp0, mul_zero]

end AnTrigSpecialCase

end Papers.arxiv_2407_20349
