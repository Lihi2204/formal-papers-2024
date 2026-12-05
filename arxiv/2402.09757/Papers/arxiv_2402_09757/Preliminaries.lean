module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Ghosh, Sachin Pathak, "Construction
   of CCC and ZCCS Through Additive Characters Over Galois Field", arXiv:2402.09757 (v1),
   https://arxiv.org/abs/2402.09757. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.InformationTheory.Coding.ComplementaryCode.AperiodicCorrelation
public import PaperLib.InformationTheory.Coding.ComplementaryCode.Basic
public import PaperLib.InformationTheory.Coding.ComplementaryCode.CodeSets
public import PaperLib.InformationTheory.Coding.ComplementaryCode.MultivariablePhase
public import PaperLib.InformationTheory.Coding.ComplementaryCode.PathConstruction
public import PaperLib.InformationTheory.Coding.ComplementaryCode.PathZCCS
public import PaperLib.InformationTheory.Coding.ComplementaryCode.SubfamilyCorrelation
public import PaperLib.InformationTheory.Coding.ComplementaryCode.CorrelationBound

import Mathlib.FieldTheory.Finite.Trace

/-!
# Preliminaries: Aperiodic Correlation, ZCCS Set-Size Bounds, and Finite-Field Additive Characters

This module formalizes Section 2 (*Preliminary*) of Gobinda Ghosh and Sachin Pathak,
*Construction of CCC and ZCCS Through Additive Characters Over Galois Field* (`arXiv:2402.09757v1`),
covering:

1. **Aperiodic correlation and code-set definitions (Definitions 1–3)**:
   - Aperiodic cross-correlation function (`accf`, $\Phi(\mathbf{a}, \mathbf{b})(\tau)$) and
     aperiodic auto-correlation function (`aacf`, $\Phi(\mathbf{a})(\tau)$) of complex sequences of
     length $l$, proven equal to `InformationTheory.aperiodicCrossCorr a b (-τ)`
     (`accf_eq_aperiodicCrossCorr_neg`).
   - Aperiodic cross-correlation sum (`codeSetACCS`, $\Phi(\mathbf{D}_i, \mathbf{D}_j)(\tau)$) of
     sequence sets $\mathbf{D}_i, \mathbf{D}_j \in \mathbb{C}^{m \times l}$.
   - Aperiodic $(s, m, l, z)$-ZCCS (`IsZCCS`) and $(n, n, l)$-CCC (`IsCCC`) predicates, together
     with their equivalences `isZCCS_iff_isTypeIZCCS` and
     `isCCC_iff_isCompleteComplementaryCode`.
2. **Aperiodic ZCCS set-size bound and optimality (Lemma 1, repaired with counterexample)**:
   - Tight aperiodic bound $s \le m \lfloor (l + z - 1) / z \rfloor$ (`lemma1_repaired`) and
     divisibility specialization $s \le m (l / z)$ when $z \mid l$ (`lemma1_repaired_of_dvd`),
     along with optimality (`IsOptimalZCCS`).
   - Compiling counterexample (`erratum_lemma1_counterexample`) exhibiting an explicit unimodular
     aperiodic $(3, 2, 3, 2)$-ZCCS violating the periodic-form bound $s \le m \lfloor l / z \rfloor$
     printed in Lemma 1 (`main.tex:160-166`).
3. **Additive characters over Galois fields (Subsection 2.1)**:
   - Trace additive characters `gfAddChar` ($\chi_b(c) = \omega_p^{\mathrm{Tr}(b c)}$) over finite
     fields of prime characteristic $p$, exponential and canonical forms (`gfAddChar_eq_exp`,
     `gfAddChar_eq_canonical`), character orthogonality (`gfAddChar_sum_mul_star_eq_ite`), and the
     Frobenius polynomial trace expansion (`algebraMap_trace_eq_sum_pow_of_finrank`).

## References

* G. Ghosh and S. Pathak, *Construction of CCC and ZCCS Through Additive Characters Over Galois
  Field*, `arXiv:2402.09757v1` (2024), Section 2.
-/

@[expose] public section

open scoped BigOperators
open PaperLib

namespace Papers.arxiv_2402_09757

/-! ### 1. Aperiodic Correlation Functions and Code-Set Predicates (Definitions 1–3) -/

section CorrelationDefinitions

/-- **Definition 1 (ACCF)**: for complex-valued sequences $\mathbf{a} = (a_0, \dots, a_{l-1})$ and
$\mathbf{b} = (b_0, \dots, b_{l-1})$ of length $l$, the aperiodic cross-correlation function at
shift $\tau \in \mathbb{Z}$ is
$$\Phi(\mathbf{a}, \mathbf{b})(\tau) = \begin{cases}
\sum_{k = 0}^{l - 1 - \tau} a_k \overline{b_{k + \tau}}, & 0 \le \tau < l, \\
\sum_{k = 0}^{l + \tau - 1} a_{k - \tau} \overline{b_k}, & -l < \tau < 0, \\
0, & \text{otherwise.}
\end{cases}$$ -/
def accf {l : ℕ} (a b : Fin l → ℂ) (τ : ℤ) : ℂ :=
  if 0 ≤ τ ∧ τ < (l : ℤ) then
    ∑ k : Fin l, if h : k.val + τ.natAbs < l then a k * star (b ⟨k.val + τ.natAbs, h⟩) else 0
  else if -(l : ℤ) < τ ∧ τ < 0 then
    ∑ k : Fin l, if h : k.val + τ.natAbs < l then a ⟨k.val + τ.natAbs, h⟩ * star (b k) else 0
  else 0

/-- Definitional formula for `accf`. -/
theorem accf_def {l : ℕ} (a b : Fin l → ℂ) (τ : ℤ) :
    accf a b τ =
      if 0 ≤ τ ∧ τ < (l : ℤ) then
        ∑ k : Fin l,
          if h : k.val + τ.natAbs < l then a k * star (b ⟨k.val + τ.natAbs, h⟩) else 0
      else if -(l : ℤ) < τ ∧ τ < 0 then
        ∑ k : Fin l,
          if h : k.val + τ.natAbs < l then a ⟨k.val + τ.natAbs, h⟩ * star (b k) else 0
      else 0 := rfl

/-- Bridge identity `accf a b τ = InformationTheory.aperiodicCrossCorr a b (-τ)` linking the paper's
ACCF sign convention (`arXiv:2402.09757v1`, eq. (1)) with `InformationTheory.aperiodicCrossCorr`. -/
@[simp, grind =]
theorem accf_eq_aperiodicCrossCorr_neg {l : ℕ} (a b : Fin l → ℂ) (τ : ℤ) :
    accf a b τ = InformationTheory.aperiodicCrossCorr a b (-τ) := by
  by_cases h0 : τ = 0
  · subst h0
    by_cases hl : 0 < (l : ℤ)
    · have hcond : (0 : ℤ) ≤ 0 ∧ (0 : ℤ) < (l : ℤ) := ⟨le_refl 0, hl⟩
      rw [accf_def, ite_eq_left hcond, neg_zero, InformationTheory.aperiodicCrossCorr_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Int.natAbs_zero, add_zero, k.isLt, ↓reduceDIte, Fin.eta]
    · have hl0 : l = 0 := by omega
      subst hl0
      simp [accf_def]
  · by_cases hpos : 0 < τ ∧ τ < (l : ℤ)
    · have hcond : 0 ≤ τ ∧ τ < (l : ℤ) := ⟨le_of_lt hpos.1, hpos.2⟩
      have hneg : -τ < 0 := by omega
      rw [accf_def, ite_eq_left hcond, InformationTheory.aperiodicCrossCorr_of_neg _ _ hneg,
        Int.natAbs_neg]
    · by_cases hneg : -(l : ℤ) < τ ∧ τ < 0
      · have hnot : ¬ (0 ≤ τ ∧ τ < (l : ℤ)) := by omega
        have hnonneg : 0 ≤ -τ := by omega
        rw [accf_def, ite_eq_right hnot, ite_eq_left hneg,
          InformationTheory.aperiodicCrossCorr_of_nonneg _ _ hnonneg, Int.natAbs_neg]
      · have hnot1 : ¬ (0 ≤ τ ∧ τ < (l : ℤ)) := by omega
        have hge : (l : ℤ) ≤ |-τ| := by
          by_cases hlt : 0 ≤ τ
          · have h1 : (l : ℤ) ≤ τ := by omega
            have h2 : |-τ| = τ := by rw [abs_neg, abs_of_nonneg hlt]
            omega
          · have h1 : τ ≤ -(l : ℤ) := by omega
            have h2 : |-τ| = -τ := abs_of_pos (by omega)
            omega
        rw [accf_def, ite_eq_right hnot1, ite_eq_right hneg,
          InformationTheory.aperiodicCrossCorr_eq_zero_of_le a b hge]

/-- Conjugate symmetry $\Phi(\mathbf{a}, \mathbf{b})(-\tau) =
\overline{\Phi(\mathbf{b}, \mathbf{a})(\tau)}$. -/
theorem accf_neg {l : ℕ} (a b : Fin l → ℂ) (τ : ℤ) :
    accf a b (-τ) = star (accf b a τ) := by
  rw [accf_eq_aperiodicCrossCorr_neg, neg_neg, accf_eq_aperiodicCrossCorr_neg,
    ← InformationTheory.aperiodicCrossCorr_neg, neg_neg]

/-- Vanishing of `accf` outside $\lvert \tau \rvert < l$. -/
theorem accf_eq_zero_of_le {l : ℕ} (a b : Fin l → ℂ) {τ : ℤ} (hτ : (l : ℤ) ≤ |τ|) :
    accf a b τ = 0 := by
  rw [accf_eq_aperiodicCrossCorr_neg]
  exact InformationTheory.aperiodicCrossCorr_eq_zero_of_le a b (by simpa [abs_neg] using hτ)

/-- **Definition 1 (AACF)**: aperiodic auto-correlation function $\Phi(\mathbf{a})(\tau) :=
\Phi(\mathbf{a}, \mathbf{a})(\tau)$. -/
def aacf {l : ℕ} (a : Fin l → ℂ) (τ : ℤ) : ℂ :=
  accf a a τ

/-- Definitional formula for `aacf`. -/
theorem aacf_def {l : ℕ} (a : Fin l → ℂ) (τ : ℤ) :
    aacf a τ = accf a a τ := rfl

/-- Reduction of `aacf` to `accf`. -/
@[simp, grind =]
theorem aacf_apply {l : ℕ} (a : Fin l → ℂ) (τ : ℤ) :
    aacf a τ = accf a a τ := rfl

/-- **Definition 2 (ACCS)**: for two sequence sets
$\mathbf{D}_i, \mathbf{D}_j \in \mathbb{C}^{m \times l}$,
$$\Phi(\mathbf{D}_i, \mathbf{D}_j)(\tau) =
\sum_{k = 0}^{m - 1} \Phi(\mathbf{a}_k^i, \mathbf{a}_k^j)(\tau).$$ -/
def codeSetACCS {m l : ℕ} (D₁ D₂ : Matrix (Fin m) (Fin l) ℂ) (τ : ℤ) : ℂ :=
  ∑ k : Fin m, accf (D₁ k) (D₂ k) τ

/-- Definitional formula for `codeSetACCS`. -/
theorem codeSetACCS_def {m l : ℕ} (D₁ D₂ : Matrix (Fin m) (Fin l) ℂ) (τ : ℤ) :
    codeSetACCS D₁ D₂ τ = ∑ k : Fin m, accf (D₁ k) (D₂ k) τ := rfl

/-- Bridge identity `codeSetACCS D₁ D₂ τ = InformationTheory.codeCrossCorr D₁ D₂ (-τ)`. -/
@[simp, grind =]
theorem codeSetACCS_eq_codeCrossCorr_neg {m l : ℕ}
    (D₁ D₂ : Matrix (Fin m) (Fin l) ℂ) (τ : ℤ) :
    codeSetACCS D₁ D₂ τ = InformationTheory.codeCrossCorr D₁ D₂ (-τ) := by
  rw [codeSetACCS_def, InformationTheory.codeCrossCorr_def]
  simp_rw [accf_eq_aperiodicCrossCorr_neg]

/-- Conjugate symmetry $\Phi(\mathbf{D}_i, \mathbf{D}_j)(-\tau) =
\overline{\Phi(\mathbf{D}_j, \mathbf{D}_i)(\tau)}$. -/
theorem codeSetACCS_neg {m l : ℕ} (D₁ D₂ : Matrix (Fin m) (Fin l) ℂ) (τ : ℤ) :
    codeSetACCS D₁ D₂ (-τ) = star (codeSetACCS D₂ D₁ τ) := by
  rw [codeSetACCS_eq_codeCrossCorr_neg, neg_neg, codeSetACCS_eq_codeCrossCorr_neg,
    ← InformationTheory.codeCrossCorr_neg, neg_neg]

/-- **Definition 3 (Aperiodic $(s, m, l, z)$-ZCCS)**: a collection
$\mathbf{D} = \{\mathbf{D}_0, \dots, \mathbf{D}_{s-1}\}$ of $s$ sequence sets in
$\mathbb{C}^{m \times l}$ is an $(s, m, l, z)$-ZCCS if for all $\nu_1, \nu_2 \in \{0, \dots, s-1\}$,
$$\Phi(\mathbf{D}_{\nu_1}, \mathbf{D}_{\nu_2})(\tau) = \begin{cases}
m l, & \tau = 0,\; \nu_1 = \nu_2, \\
0, & 0 < \lvert \tau \rvert < z,\; \nu_1 = \nu_2, \\
0, & \lvert \tau \rvert < z,\; \nu_1 \neq \nu_2.
\end{cases}$$ -/
def IsZCCS (s m l z : ℕ) (D : Fin s → Matrix (Fin m) (Fin l) ℂ) : Prop :=
  (∀ ν₁ ν₂ : Fin s,
    codeSetACCS (D ν₁) (D ν₂) 0 = if ν₁ = ν₂ then ((m * l : ℕ) : ℂ) else 0) ∧
  (∀ (ν₁ ν₂ : Fin s) (τ : ℤ), 1 ≤ |τ| → |τ| < (z : ℤ) → codeSetACCS (D ν₁) (D ν₂) τ = 0)

/-- Definitional characterization of `IsZCCS`. -/
theorem isZCCS_def (s m l z : ℕ) (D : Fin s → Matrix (Fin m) (Fin l) ℂ) :
    IsZCCS s m l z D ↔
      (∀ ν₁ ν₂ : Fin s,
        codeSetACCS (D ν₁) (D ν₂) 0 = if ν₁ = ν₂ then ((m * l : ℕ) : ℂ) else 0) ∧
      (∀ (ν₁ ν₂ : Fin s) (τ : ℤ),
        1 ≤ |τ| → |τ| < (z : ℤ) → codeSetACCS (D ν₁) (D ν₂) τ = 0) :=
  Iff.rfl

/-- Equivalence between `IsZCCS s m l z D` and `InformationTheory.IsTypeIZCCS s m z l D`. -/
theorem isZCCS_iff_isTypeIZCCS (s m l z : ℕ) (D : Fin s → Matrix (Fin m) (Fin l) ℂ) :
    IsZCCS s m l z D ↔ InformationTheory.IsTypeIZCCS s m z l D := by
  rw [isZCCS_def, InformationTheory.isTypeIZCCS_def]
  simp_rw [codeSetACCS_eq_codeCrossCorr_neg, neg_zero, Nat.cast_mul, mul_comm (m : ℂ) (l : ℂ)]
  constructor
  · rintro ⟨h0, htau⟩
    refine ⟨h0, fun ν₁ ν₂ τ h1 h2 ↦ ?_⟩
    simpa [neg_neg] using
      htau ν₁ ν₂ (-τ) (by simpa [abs_neg] using h1) (by simpa [abs_neg] using h2)
  · rintro ⟨h0, htau⟩
    refine ⟨h0, fun ν₁ ν₂ τ h1 h2 ↦ ?_⟩
    exact htau ν₁ ν₂ (-τ) (by simpa [abs_neg] using h1) (by simpa [abs_neg] using h2)

/-- **Definition 3 (Complete Complementary Code, $(n, n, l)$-CCC)**: when $z = l$ and $s = n$
(with $m = n$), a collection $\mathbf{D} = \{\mathbf{D}_0, \dots, \mathbf{D}_{n-1}\}$ of $n$
sequence sets in $\mathbb{C}^{n \times l}$ is an $(n, n, l)$-CCC if
$\Phi(\mathbf{D}_{\nu_1}, \mathbf{D}_{\nu_2})(\tau) = n l$ when $\nu_1 = \nu_2$ and $\tau = 0$,
and $0$ for all other $(\nu_1, \nu_2, \tau)$. -/
def IsCCC (n l : ℕ) (D : Fin n → Matrix (Fin n) (Fin l) ℂ) : Prop :=
  (∀ ν₁ ν₂ : Fin n,
    codeSetACCS (D ν₁) (D ν₂) 0 = if ν₁ = ν₂ then ((n * l : ℕ) : ℂ) else 0) ∧
  (∀ (ν₁ ν₂ : Fin n) (τ : ℤ), τ ≠ 0 → codeSetACCS (D ν₁) (D ν₂) τ = 0)

/-- Definitional characterization of `IsCCC`. -/
theorem isCCC_def (n l : ℕ) (D : Fin n → Matrix (Fin n) (Fin l) ℂ) :
    IsCCC n l D ↔
      (∀ ν₁ ν₂ : Fin n,
        codeSetACCS (D ν₁) (D ν₂) 0 = if ν₁ = ν₂ then ((n * l : ℕ) : ℂ) else 0) ∧
      (∀ (ν₁ ν₂ : Fin n) (τ : ℤ), τ ≠ 0 → codeSetACCS (D ν₁) (D ν₂) τ = 0) :=
  Iff.rfl

/-- Equivalence between `IsCCC n l D` and
`InformationTheory.IsCompleteComplementaryCode n n l D`. -/
theorem isCCC_iff_isCompleteComplementaryCode (n l : ℕ) (D : Fin n → Matrix (Fin n) (Fin l) ℂ) :
    IsCCC n l D ↔ InformationTheory.IsCompleteComplementaryCode n n l D := by
  rw [isCCC_def, InformationTheory.isCompleteComplementaryCode_def]
  simp_rw [codeSetACCS_eq_codeCrossCorr_neg, Nat.cast_mul, mul_comm (n : ℂ) (l : ℂ), true_and]
  constructor
  · rintro ⟨h0, htau⟩ ν₁ ν₂ τ
    by_cases hτ : τ = 0
    · subst hτ
      simpa using h0 ν₁ ν₂
    · have hne : -τ ≠ 0 := neg_ne_zero.mpr hτ
      have h1 : ¬ (ν₁ = ν₂ ∧ τ = 0) := fun h ↦ hτ h.2
      rw [ite_eq_right h1]
      simpa [neg_neg] using htau ν₁ ν₂ (-τ) hne
  · intro h
    refine ⟨fun ν₁ ν₂ ↦ ?_, fun ν₁ ν₂ τ hτ ↦ ?_⟩
    · simpa using h ν₁ ν₂ 0
    · simpa [hτ] using h ν₁ ν₂ (-τ)

end CorrelationDefinitions

/-! ### 2. Lemma 1 (Repaired Aperiodic Bound and Counterexample) -/

section Lemma1AndErratum

/-- Optimality of an aperiodic $(s, m, l, z)$-ZCCS with respect to the tight Liu–Guan–Ng–Chen
aperiodic set-size bound $s = m \lfloor (l + z - 1) / z \rfloor$. -/
def IsOptimalZCCS (s m l z : ℕ) (D : Fin s → Matrix (Fin m) (Fin l) ℂ) : Prop :=
  IsZCCS s m l z D ∧ s = m * ((l + z - 1) / z)

/-- Definitional characterization of `IsOptimalZCCS`. -/
theorem isOptimalZCCS_def (s m l z : ℕ) (D : Fin s → Matrix (Fin m) (Fin l) ℂ) :
    IsOptimalZCCS s m l z D ↔ IsZCCS s m l z D ∧ s = m * ((l + z - 1) / z) :=
  Iff.rfl

/-- Equivalence between `IsOptimalZCCS s m l z D` and
`InformationTheory.IsOptimalTypeIZCCS s m z l D`. -/
theorem isOptimalZCCS_iff_isOptimalTypeIZCCS (s m l z : ℕ)
    (D : Fin s → Matrix (Fin m) (Fin l) ℂ) :
    IsOptimalZCCS s m l z D ↔ InformationTheory.IsOptimalTypeIZCCS s m z l D := by
  rw [isOptimalZCCS_def, InformationTheory.isOptimalTypeIZCCS_def, isZCCS_iff_isTypeIZCCS,
    add_comm l z]

/-- **Lemma 1 (Repaired)**: for any aperiodic $(s, m, l, z)$-ZCCS with $m, l, z \ge 1$, the set
size satisfies the tight Liu–Guan–Ng–Chen aperiodic bound
$$s \le m \left\lfloor \frac{l + z - 1}{z} \right\rfloor.$$ -/
theorem lemma1_repaired {s m l z : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l) (hz : 1 ≤ z)
    {D : Fin s → Matrix (Fin m) (Fin l) ℂ} (hD : IsZCCS s m l z D) :
    s ≤ m * ((l + z - 1) / z) := by
  simpa only [Nat.add_comm] using
    InformationTheory.card_le_of_isTypeIZCCS hm hz hl ((isZCCS_iff_isTypeIZCCS s m l z D).mp hD)

/-- **Lemma 1 (Divisibility specialization)**: when $z \mid l$ with $m, l, z \ge 1$, every
aperiodic $(s, m, l, z)$-ZCCS satisfies $s \le m (l / z)$. -/
theorem lemma1_repaired_of_dvd {s m l z : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l) (hz : 1 ≤ z)
    (hzl : z ∣ l) {D : Fin s → Matrix (Fin m) (Fin l) ℂ} (hD : IsZCCS s m l z D) :
    s ≤ m * (l / z) :=
  InformationTheory.card_le_of_isTypeIZCCS_of_dvd hm hz hl hzl
    ((isZCCS_iff_isTypeIZCCS s m l z D).mp hD)

/-- When $z \mid l$ with $l, z \ge 1$, achieving $s = m (l / z)$ establishes `IsOptimalZCCS`. -/
theorem isOptimalZCCS_of_dvd {s m l z : ℕ} (hl : 1 ≤ l) (hz : 1 ≤ z) (hzl : z ∣ l)
    {D : Fin s → Matrix (Fin m) (Fin l) ℂ} (hD : IsZCCS s m l z D)
    (hcard : s = m * (l / z)) : IsOptimalZCCS s m l z D :=
  (isOptimalZCCS_iff_isOptimalTypeIZCCS s m l z D).mpr
    (InformationTheory.isOptimalTypeIZCCS_of_dvd hz hl hzl
      ((isZCCS_iff_isTypeIZCCS s m l z D).mp hD) hcard)

private noncomputable def erratum1CounterexampleZCCS : Fin 3 → Matrix (Fin 2) (Fin 3) ℂ :=
  fun u ↦ Matrix.of fun ν i ↦
    let ω : ℂ := InformationTheory.rootOfUnity 3 (by omega) ((u.val : ZMod 3) * (i.val : ZMod 3))
    if ν.val = 1 ∧ i.val = 1 then -ω else ω

private lemma erratum1_row_zero_inner (u v : Fin 3) :
    (∑ i : Fin 3, erratum1CounterexampleZCCS u 0 i * star (erratum1CounterexampleZCCS v 0 i)) =
      if u = v then 3 else 0 := by
  have hterm : ∀ i : Fin 3,
      erratum1CounterexampleZCCS u 0 i * star (erratum1CounterexampleZCCS v 0 i) =
        InformationTheory.rootOfUnity 3 (by omega)
          ((((u.val : ZMod 3) - (v.val : ZMod 3))) * (i.val : ZMod 3)) := by
    intro i
    simp only [erratum1CounterexampleZCCS, Matrix.of_apply, Fin.val_zero, zero_ne_one, false_and,
      ↓reduceIte, InformationTheory.rootOfUnity_mul_star]
    congr 1
    ring
  simp_rw [hterm]
  by_cases huv : u = v
  · subst huv
    simp
  · rw [ite_eq_right huv]
    let diffZ : ℤ := (u.val : ℤ) - (v.val : ℤ)
    have hdvd : ¬ ((3 : ℤ) ∣ diffZ) := by
      intro hd
      have hu := u.isLt
      have hv := v.isLt
      have hne : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
      rcases hd with ⟨q, hq⟩
      have hq0 : q = 0 := by nlinarith
      subst hq0
      simp only [diffZ] at hq
      omega
    have hcast :
        (∑ i : Fin 3,
          InformationTheory.rootOfUnity 3 (by omega)
            ((((u.val : ZMod 3) - (v.val : ZMod 3))) * (i.val : ZMod 3))) =
        ∑ i : Fin 3,
          InformationTheory.rootOfUnity 3 (by omega) ((diffZ : ZMod 3) * (i.val : ZMod 3)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      simp only [diffZ]
      push_cast
      rfl
    rw [hcast]
    exact InformationTheory.sum_rootOfUnity_eq_zero (by omega) hdvd

private lemma erratum1_row_one_inner (u v : Fin 3) :
    (∑ i : Fin 3, erratum1CounterexampleZCCS u 1 i * star (erratum1CounterexampleZCCS v 1 i)) =
      if u = v then 3 else 0 := by
  rw [← erratum1_row_zero_inner u v]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  fin_cases i <;>
    simp [erratum1CounterexampleZCCS, Matrix.of_apply]

private lemma erratum1_lag_one (u v : Fin 3) :
    codeSetACCS (erratum1CounterexampleZCCS u) (erratum1CounterexampleZCCS v) 1 = 0 := by
  rw [codeSetACCS_def, Fin.sum_univ_two]
  have h01 : (0 : ℤ) ≤ 1 ∧ (1 : ℤ) < (3 : ℤ) := by omega
  have hnat : (1 : ℤ).natAbs = 1 := rfl
  simp only [accf_def, h01, hnat, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  simp only [erratum1CounterexampleZCCS, Matrix.of_apply]
  norm_num
  ring

private lemma erratum1CounterexampleZCCS_isZCCS :
    IsZCCS 3 2 3 2 erratum1CounterexampleZCCS := by
  refine ⟨?_, ?_⟩
  · intro ν₁ ν₂
    rw [codeSetACCS_def, Fin.sum_univ_two]
    have haccf : ∀ ν : Fin 2,
        accf (erratum1CounterexampleZCCS ν₁ ν) (erratum1CounterexampleZCCS ν₂ ν) 0 =
          ∑ i : Fin 3,
            erratum1CounterexampleZCCS ν₁ ν i * star (erratum1CounterexampleZCCS ν₂ ν i) := by
      intro ν
      rw [accf_eq_aperiodicCrossCorr_neg, neg_zero, InformationTheory.aperiodicCrossCorr_zero]
    rw [haccf 0, haccf 1, erratum1_row_zero_inner ν₁ ν₂, erratum1_row_one_inner ν₁ ν₂]
    by_cases h : ν₁ = ν₂ <;> simp [h]
    norm_num
  · intro ν₁ ν₂ τ h1 h2
    have htau : τ = 1 ∨ τ = -1 := by
      rcases abs_choice τ with h | h <;> omega
    rcases htau with rfl | rfl
    · exact erratum1_lag_one ν₁ ν₂
    · rw [codeSetACCS_neg, erratum1_lag_one ν₂ ν₁, star_zero]

/-- **Erratum 1 Counterexample (`arXiv:2402.09757v1`, Lemma 1, `main.tex:160-166`)**:
Lemma 1 of `arXiv:2402.09757v1` states that every aperiodic $(s, m, l, z)$-ZCCS satisfies
$s \le m \lfloor l / z \rfloor$ (which holds for periodic ZCCS, whereas for aperiodic ZCCS the
tight bound of Liu–Guan–Ng–Chen is $s \le m \lfloor (l + z - 1) / z \rfloor$).
Here `erratum1CounterexampleZCCS` is an explicit unimodular aperiodic $(3, 2, 3, 2)$-ZCCS with
$s = 3 > 2 = 2 \lfloor 3 / 2 \rfloor = m \lfloor l / z \rfloor$, while satisfying
$s = 3 \le 4 = 2 \lfloor (3 + 2 - 1) / 2 \rfloor$ in the repaired bound (`lemma1_repaired`). -/
theorem erratum_lemma1_counterexample :
    ∃ D : Fin 3 → Matrix (Fin 2) (Fin 3) ℂ,
      (∀ (u : Fin 3) (ν : Fin 2) (i : Fin 3), ‖D u ν i‖ = 1) ∧
      IsZCCS 3 2 3 2 D ∧
      ¬ (3 ≤ 2 * (3 / 2)) := by
  refine ⟨erratum1CounterexampleZCCS, ?_, erratum1CounterexampleZCCS_isZCCS, by omega⟩
  intro u ν i
  fin_cases ν <;> fin_cases i <;>
    simp [erratum1CounterexampleZCCS, Matrix.of_apply]

end Lemma1AndErratum

/-! ### 3. Additive Characters Over Galois Fields (Subsection 2.1) -/

section GaloisFieldCharacters

/-- **Subsection 2.1 (Additive character over $GF(q)$)**: for a prime $p$, a finite field $F$
over $\mathbb{Z}/p\mathbb{Z}$, and $b \in F$, the additive character $\chi_b : F \to \mathbb{C}$ is
$$\chi_b(c) = e^{\frac{2 \pi i}{p} \mathrm{Tr}(b c)},$$
where $\mathrm{Tr} = \mathrm{Algebra.trace}\,(\mathbb{Z}/p\mathbb{Z})\,F$. -/
noncomputable def gfAddChar (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    (b : F) : AddChar F ℂ where
  toFun c := InformationTheory.rootOfUnity p (Fact.out : p.Prime).pos
    (Algebra.trace (ZMod p) F (b * c))
  map_zero_eq_one' := by
    simp [mul_zero, map_zero, InformationTheory.rootOfUnity_zero]
  map_add_eq_mul' x y := by
    simp [mul_add, map_add, InformationTheory.rootOfUnity_add]

/-- Definitional evaluation formula for `gfAddChar`. -/
theorem gfAddChar_def (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    (b c : F) :
    gfAddChar p b c =
      InformationTheory.rootOfUnity p (Fact.out : p.Prime).pos
        (Algebra.trace (ZMod p) F (b * c)) := rfl

/-- Evaluation of `gfAddChar` in exponential form
$\chi_b(c) = \exp(2 \pi i \, \mathrm{Tr}(b c) / p)$. -/
theorem gfAddChar_eq_exp (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    (b c : F) :
    gfAddChar p b c =
      Complex.exp (2 * Real.pi * Complex.I *
        ((ZMod.val (Algebra.trace (ZMod p) F (b * c)) : ℕ) : ℂ) / (p : ℂ)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [gfAddChar_def, ← ZMod.natCast_zmod_val (Algebra.trace (ZMod p) F (b * c)),
    ← Int.cast_natCast, InformationTheory.rootOfUnity_intCast hp]
  simp

/-- Canonical additive character relation $\chi_b(c) = \chi_1(b c)$. -/
theorem gfAddChar_eq_canonical (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    (b c : F) :
    gfAddChar p b c = gfAddChar p 1 (b * c) := by
  simp [gfAddChar_def]

/-- Unit modulus $\lvert \chi_b(c) \rvert = 1$. -/
@[simp]
theorem norm_gfAddChar (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    (b c : F) :
    ‖gfAddChar p b c‖ = 1 :=
  InformationTheory.norm_rootOfUnity (Fact.out : p.Prime).pos _

/-- Conjugate-product simplification
$\chi_a(c) \overline{\chi_b(c)} = \chi_{a - b}(c)$. -/
theorem gfAddChar_mul_star (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    (a b c : F) :
    gfAddChar p a c * star (gfAddChar p b c) = gfAddChar p (a - b) c := by
  rw [gfAddChar_def, gfAddChar_def, gfAddChar_def, InformationTheory.rootOfUnity_mul_star]
  congr 1
  rw [sub_mul, map_sub]

/-- **Subsection 2.1 (Additive character orthogonality)**: for any $a, b \in F$,
$$\sum_{c \in F} \chi_a(c) \overline{\chi_b(c)} = \begin{cases}
\lvert F \rvert, & a = b, \\
0, & a \neq b.
\end{cases}$$ -/
theorem gfAddChar_sum_mul_star_eq_ite (p : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod p) F] (a b : F) [Decidable (a = b)] :
    (∑ c : F, gfAddChar p a c * star (gfAddChar p b c)) =
      if a = b then (Fintype.card F : ℂ) else 0 := by
  classical
  simp_rw [gfAddChar_mul_star]
  by_cases hab : a = b
  · subst hab
    simp only [sub_self, zero_mul, map_zero, gfAddChar_def, InformationTheory.rootOfUnity_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ↓reduceIte]
  · rw [ite_eq_right hab]
    refine AddChar.sum_eq_zero_of_ne_one ?_
    intro htriv
    have hsurj : Function.Surjective (Algebra.trace (ZMod p) F) :=
      FiniteField.trace_surjective
    obtain ⟨x, hx⟩ := hsurj (1 : ZMod p)
    have heq1 := DFunLike.congr_fun htriv ((a - b)⁻¹ * x)
    have hmul : (a - b) * ((a - b)⁻¹ * x) = x := by
      rw [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hab), one_mul]
    rw [gfAddChar_def, hmul, hx, one_apply] at heq1
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have h1z : ((1 : ℤ) : ZMod p) = 1 := Int.cast_one
    rw [← h1z, InformationTheory.rootOfUnity_intCast (Fact.out : p.Prime).pos] at heq1
    have h2pi : (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / (p : ℂ)) =
        (((2 * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [h2pi, Complex.exp_eq_one_iff] at heq1
    rcases heq1 with ⟨k, hk⟩
    have hkI := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, mul_one,
      Complex.I_re, mul_zero, add_zero, Complex.intCast_im, Complex.intCast_re] at hkI
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hk_eq : (k : ℝ) * (p : ℝ) = 1 := by
      have h1 : (2 * Real.pi / (p : ℝ)) = (k : ℝ) * (2 * Real.pi) := by simpa using hkI
      field_simp at h1
      linarith
    have hkZ : k * (p : ℤ) = 1 := by exact_mod_cast hk_eq
    have hp_dvd : (p : ℤ) ∣ 1 := ⟨k, by linarith⟩
    have hp_le1 : p ≤ 1 := Int.ofNat_le.mp (Int.le_of_dvd zero_lt_one hp_dvd)
    omega

/-- Orthogonality of `gfAddChar` over a field $F$ of cardinality $q = p^r$. -/
theorem gfAddChar_sum_mul_star_eq_ite_of_card (p r : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod p) F]
    (hcard : Fintype.card F = p ^ r) (a b : F) [Decidable (a = b)] :
    (∑ c : F, gfAddChar p a c * star (gfAddChar p b c)) =
      if a = b then ((p ^ r : ℕ) : ℂ) else 0 := by
  rw [gfAddChar_sum_mul_star_eq_ite p a b, hcard]

/-- Self-orthogonality $\sum_{c \in F} \chi_a(c) \overline{\chi_a(c)} = \lvert F \rvert$. -/
theorem gfAddChar_sum_mul_star_self (p : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod p) F] (a : F) :
    (∑ c : F, gfAddChar p a c * star (gfAddChar p a c)) = (Fintype.card F : ℂ) := by
  classical
  rw [gfAddChar_sum_mul_star_eq_ite p a a, ite_eq_left rfl]

/-- Distinct-character orthogonality $\sum_{c \in F} \chi_a(c) \overline{\chi_b(c)} = 0$ for
$a \neq b$. -/
theorem gfAddChar_sum_mul_star_of_ne (p : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod p) F] {a b : F} (hab : a ≠ b) :
    (∑ c : F, gfAddChar p a c * star (gfAddChar p b c)) = 0 := by
  classical
  rw [gfAddChar_sum_mul_star_eq_ite p a b, ite_eq_right hab]

/-- Frobenius polynomial trace expansion $\mathrm{Tr}_{F / GF(p)}(c) =
\sum_{i = 0}^{r - 1} c^{p^i}$ inside $F$ when $[F : GF(p)] = r$. -/
theorem algebraMap_trace_eq_sum_pow_of_finrank (p r : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Finite F] [Algebra (ZMod p) F] (hdim : Module.finrank (ZMod p) F = r) (c : F) :
    algebraMap (ZMod p) F (Algebra.trace (ZMod p) F c) =
      ∑ i ∈ Finset.range r, c ^ p ^ i := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, hdim, Nat.card_zmod]

end GaloisFieldCharacters

end Papers.arxiv_2402_09757
