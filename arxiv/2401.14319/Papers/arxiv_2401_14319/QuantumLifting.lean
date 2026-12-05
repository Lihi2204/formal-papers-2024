module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Katz, Ben Sela, "A Quantum
   "Lifting Theorem" for Constructions of Pseudorandom Generators from Random Oracles",
   arXiv:2401.14319, https://arxiv.org/abs/2401.14319. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_14319.ClassicalLifting
public import Papers.arxiv_2401_14319.PseudoDeterministic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Lifting Theorem for Quantum-Query PRGs (`arXiv:2401.14319`, Section 4.3)

This module formalizes Section 4.3 of Jonathan Katz and Ben Sela,
*"A Quantum 'Lifting Theorem' for Constructions of Pseudorandom Generators from Random Oracles"*
(`arXiv:2401.14319`, `main.tex:879–922`), together with unconditional non-degenerate intended-domain
witnesses for both main lifting theorems:

## Main results

* `Papers.arxiv_2401_14319.classical_quantum_prg_advantage`
  (`lemma:classical_quantum_prg_advantage`, `main.tex:881–902`): any distinguisher `A₁` against a
  `δ`-deterministic quantum PRG `G₁` retains advantage at least `Adv_{A₁,G₁}^{PRG} - δ` against
  any `δ`-equivalent classical PRG `G₂`.
* `Papers.arxiv_2401_14319.lifting_theorem_quantum_prg` (unlabeled Section 4.3 lifting lemma,
  `main.tex:905–921`): for any `δ`-deterministic `Q_G`-query quantum PRG `G : {0,1}^k → {0,1}^l`
  (`0 ≤ δ < 1/2`) and `Q_A`-query quantum distinguisher `A` with advantage `ε`, there exists a
  randomized classical distinguisher `B` with query complexity polynomial in
  `(Q_G, Q_A, ε⁻¹, (1 - 2δ)⁻¹)` achieving `Adv_{B,G}^{PRG} ≥ ε / 2 - δ`.
* `Papers.arxiv_2401_14319.classical_lifting_nondegenerate_witness`,
  `Papers.arxiv_2401_14319.quantum_lifting_nondegenerate_witness`: unconditional non-degenerate
  intended-domain joint-hypothesis witnesses (`k = 1 < l = 2`, `Q_G = Q_A = 1`, `ε = 3/4`).
-/

public section

namespace Papers.arxiv_2401_14319

open Cslib Cslib.Quantum Cslib.Probability Finset
open scoped BigOperators ENNReal

section QuantumPRGLifting

variable {n m k l : ℕ}

private theorem pmf_apply_toReal_le_one {α : Type*} (p : PMF α) (a : α) :
    (p a).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one a)

/-- Pointwise bound on `|E_{g ← p}[a g] - a g₀|` when `1 - δ ≤ p(g₀)` and `a : Out → [0, 1]`. -/
private theorem abs_expectation_sub_point_le {Out : Type*} [Fintype Out]
    (p : PMF Out) (g₀ : Out) (a : Out → ℝ) (ha0 : ∀ g, 0 ≤ a g) (ha1 : ∀ g, a g ≤ 1)
    {δ : ℝ} (hp : 1 - δ ≤ (p g₀).toReal) :
    |(∑ g : Out, (p g).toReal * a g) - a g₀| ≤ δ := by
  classical
  have hsum_p : ∑ g : Out, (p g).toReal = 1 := Cslib.Probability.PMF.sum_toReal p
  have hdiff :
      (∑ g : Out, (p g).toReal * a g) - a g₀ =
        ∑ g ∈ Finset.univ.erase g₀, (p g).toReal * (a g - a g₀) := by
    have h1 : (∑ g : Out, (p g).toReal * a g) - a g₀ =
        ∑ g : Out, (p g).toReal * (a g - a g₀) := by
      have hconst : a g₀ = ∑ g : Out, (p g).toReal * a g₀ := by
        rw [← Finset.sum_mul, hsum_p, one_mul]
      conv_lhs => rw [hconst]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun g _ ↦ by ring
    rw [h1, ← Finset.add_sum_erase Finset.univ (fun g ↦ (p g).toReal * (a g - a g₀))
      (Finset.mem_univ g₀)]
    ring
  have hsum_erase : ∑ g ∈ Finset.univ.erase g₀, (p g).toReal = 1 - (p g₀).toReal := by
    have h := Finset.add_sum_erase Finset.univ (fun g ↦ (p g).toReal) (Finset.mem_univ g₀)
    linarith
  rw [hdiff]
  calc
    |∑ g ∈ Finset.univ.erase g₀, (p g).toReal * (a g - a g₀)|
        ≤ ∑ g ∈ Finset.univ.erase g₀, |(p g).toReal * (a g - a g₀)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g ∈ Finset.univ.erase g₀, (p g).toReal := by
          refine Finset.sum_le_sum fun g _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          have habs : |a g - a g₀| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith [ha0 g, ha1 g, ha0 g₀, ha1 g₀]
          calc
            (p g).toReal * |a g - a g₀| ≤ (p g).toReal * 1 :=
              mul_le_mul_of_nonneg_left habs ENNReal.toReal_nonneg
            _ = (p g).toReal := mul_one _
    _ = 1 - (p g₀).toReal := hsum_erase
    _ ≤ δ := by linarith

/-- Replacing a PRG `G₁` by a `δ`-equivalent deterministic classical PRG `G₂` shifts the real
PRG game acceptance probability of any distinguisher `D` by at most `δ` (`main.tex:897–900`). -/
theorem abs_prgExp_sub_le_of_deltaEquiv
    (G₁ : Oracle n m → BitString k → PMF (BitString l))
    (G₂ : ClassicalDetAlg n m (BitString k) (BitString l))
    (D : Oracle n m → BitString l → PMF Bool)
    {δ : ℝ} (hδ : 0 ≤ δ) (heq : ∀ H s, DeltaEquiv (G₁ H s) (G₂.run H s) δ) :
    |(prgExp G₁ D true).toReal - (prgExp G₂.run D true).toReal| ≤ δ := by
  rw [prgExp_true_toReal, prgExp_true_toReal]
  have hinner (H : Oracle n m) (s : BitString k) :
      |(∑ g : BitString l, (G₁ H s g).toReal * (D H g true).toReal) -
          (∑ g : BitString l, (G₂.run H s g).toReal * (D H g true).toReal)| ≤ δ := by
    have hG₂_sum :
        (∑ g : BitString l, (G₂.run H s g).toReal * (D H g true).toReal) =
          (D H (G₂.eval H s) true).toReal := by
      have hterm (g : BitString l) :
          (G₂.run H s g).toReal * (D H g true).toReal =
            if g = G₂.eval H s then (D H g true).toReal else 0 := by
        rw [G₂.run_eq, PMF.pure_apply]
        by_cases hg : g = G₂.eval H s <;> simp [hg]
      simp_rw [hterm]
      simp
    rw [hG₂_sum]
    have hp : 1 - δ ≤ (G₁ H s (G₂.eval H s)).toReal := by
      have h := heq H s
      rw [G₂.run_eq, deltaEquiv_pure_iff hδ] at h
      exact h
    exact abs_expectation_sub_point_le (G₁ H s) (G₂.eval H s)
      (fun g ↦ (D H g true).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      (fun g ↦ pmf_apply_toReal_le_one (D H g) true) hp
  calc
    |(∑ H : Oracle n m, (uniformOracle n m H).toReal *
          ∑ s : BitString k, (PMF.uniformOfFintype (BitString k) s).toReal *
            ∑ g : BitString l, (G₁ H s g).toReal * (D H g true).toReal) -
        (∑ H : Oracle n m, (uniformOracle n m H).toReal *
          ∑ s : BitString k, (PMF.uniformOfFintype (BitString k) s).toReal *
            ∑ g : BitString l, (G₂.run H s g).toReal * (D H g true).toReal)|
        = |∑ H : Oracle n m, (uniformOracle n m H).toReal *
            ∑ s : BitString k, (PMF.uniformOfFintype (BitString k) s).toReal *
              ((∑ g : BitString l, (G₁ H s g).toReal * (D H g true).toReal) -
                (∑ g : BitString l, (G₂.run H s g).toReal * (D H g true).toReal))| := by
          rw [← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun H _ ↦ ?_
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun s _ ↦ by ring
    _ ≤ ∑ H : Oracle n m, (uniformOracle n m H).toReal *
          ∑ s : BitString k, (PMF.uniformOfFintype (BitString k) s).toReal *
            |(∑ g : BitString l, (G₁ H s g).toReal * (D H g true).toReal) -
              (∑ g : BitString l, (G₂.run H s g).toReal * (D H g true).toReal)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun H _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ H : Oracle n m, (uniformOracle n m H).toReal *
          ∑ s : BitString k, (PMF.uniformOfFintype (BitString k) s).toReal * δ := by
          refine Finset.sum_le_sum fun H _ ↦
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦
              mul_le_mul_of_nonneg_left (hinner H s) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    _ = δ := by
          simp_rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

/-- Direct advantage preservation under `δ`-equivalent PRGs (`main.tex:889`). -/
theorem prgAdvantage_sub_le_of_deltaEquiv
    (G₁ : Oracle n m → BitString k → PMF (BitString l))
    (G₂ : ClassicalDetAlg n m (BitString k) (BitString l))
    (D : Oracle n m → BitString l → PMF Bool)
    {δ : ℝ} (hδ : 0 ≤ δ) (heq : ∀ H s, DeltaEquiv (G₁ H s) (G₂.run H s) δ) :
    prgAdvantage G₁ D - δ ≤ prgAdvantage G₂.run D := by
  have hdiff := abs_prgExp_sub_le_of_deltaEquiv G₁ G₂ D hδ heq
  rw [prgAdvantage_eq, prgAdvantage_eq]
  have hsplit :
      (prgExp G₁ D true).toReal - (randExp D true).toReal =
        ((prgExp G₁ D true).toReal - (prgExp G₂.run D true).toReal) +
          ((prgExp G₂.run D true).toReal - (randExp D true).toReal) := by ring
  have htri := abs_add_le
    ((prgExp G₁ D true).toReal - (prgExp G₂.run D true).toReal)
    ((prgExp G₂.run D true).toReal - (randExp D true).toReal)
  rw [← hsplit] at htri
  linarith

/-- **Lemma 11** (`lemma:classical_quantum_prg_advantage`, `main.tex:881–902`):
If `G₁` is a quantum-query PRG and `G₂` is a deterministic classical-query PRG satisfying
`G₁^{|H⟩}(s) ≃_δ G₂^H(s)` for all oracles `H` and seeds `s`, then for every quantum distinguisher
`A₁` against `G₁` there exists a quantum distinguisher `A₂` (in fact `A₂ = A₁`) with the same
query count satisfying `Adv_{A₂,G₂}^{PRG} ≥ Adv_{A₁,G₁}^{PRG} - δ`. -/
theorem classical_quantum_prg_advantage {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (G₁ : QuantumOracleAlg n m (BitString k) (BitString l) W₁)
    (G₂ : ClassicalDetAlg n m (BitString k) (BitString l))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (heq : ∀ H s, DeltaEquiv (G₁.run H s) (G₂.run H s) δ)
    (A₁ : QuantumOracleAlg n m (BitString l) Bool W₂) :
    ∃ A₂ : QuantumOracleAlg n m (BitString l) Bool W₂,
      A₂.queries = A₁.queries ∧
      prgAdvantage G₁.run A₁.run - δ ≤ prgAdvantage G₂.run A₂.run :=
  ⟨A₁, rfl, prgAdvantage_sub_le_of_deltaEquiv G₁.run G₂ A₁.run hδ heq⟩

/-- Sharp pointwise coupling inequality for two observables `a ≤ 1`, `0 ≤ b` under a
distribution `p` with mass `≥ 1 - δ` on `g₀`:
`E_p[a] - E_p[b] ≤ (1 - δ) * (a g₀ - b g₀) + δ`. -/
private theorem expectation_sub_le_of_point_mass {Out : Type*} [Fintype Out]
    (p : PMF Out) (g₀ : Out) (a b : Out → ℝ)
    (ha1 : ∀ g, a g ≤ 1) (hb0 : ∀ g, 0 ≤ b g)
    {δ : ℝ} (hp : 1 - δ ≤ (p g₀).toReal) :
    (∑ g : Out, (p g).toReal * a g) - (∑ g : Out, (p g).toReal * b g) ≤
      (1 - δ) * (a g₀ - b g₀) + δ := by
  classical
  let d : ℝ := 1 - (p g₀).toReal
  have hd_le : d ≤ δ := by dsimp only [d]; linarith
  have hsum_erase : ∑ g ∈ Finset.univ.erase g₀, (p g).toReal = d := by
    have h := Finset.add_sum_erase Finset.univ (fun g ↦ (p g).toReal) (Finset.mem_univ g₀)
    have htot := Cslib.Probability.PMF.sum_toReal p
    dsimp only [d]
    linarith
  have hS1_le : ∑ g ∈ Finset.univ.erase g₀, (p g).toReal * a g ≤ d := by
    calc
      ∑ g ∈ Finset.univ.erase g₀, (p g).toReal * a g
          ≤ ∑ g ∈ Finset.univ.erase g₀, (p g).toReal * 1 :=
        Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left (ha1 g) ENNReal.toReal_nonneg
      _ = d := by simp [hsum_erase]
  have hS2_nonneg : 0 ≤ ∑ g ∈ Finset.univ.erase g₀, (p g).toReal * b g :=
    Finset.sum_nonneg fun g _ ↦ mul_nonneg ENNReal.toReal_nonneg (hb0 g)
  have hsplit_a :
      ∑ g : Out, (p g).toReal * a g =
        (1 - d) * a g₀ + ∑ g ∈ Finset.univ.erase g₀, (p g).toReal * a g := by
    rw [← Finset.add_sum_erase Finset.univ (fun g ↦ (p g).toReal * a g) (Finset.mem_univ g₀)]
    dsimp only [d]
    ring
  have hsplit_b :
      ∑ g : Out, (p g).toReal * b g =
        (1 - d) * b g₀ + ∑ g ∈ Finset.univ.erase g₀, (p g).toReal * b g := by
    rw [← Finset.add_sum_erase Finset.univ (fun g ↦ (p g).toReal * b g) (Finset.mem_univ g₀)]
    dsimp only [d]
    ring
  rw [hsplit_a, hsplit_b]
  have h1m : 0 ≤ 1 - (a g₀ - b g₀) := by linarith [ha1 g₀, hb0 g₀]
  have hprod : 0 ≤ (δ - d) * (1 - (a g₀ - b g₀)) := mul_nonneg (by linarith) h1m
  nlinarith

/-- Sharp simultaneous coupling bound comparing two distinguishers `D₁, D₂` on `δ`-equivalent PRGs
`G₁` and `G₂`:
`|Pr[PRG_{D₁,G₁} = 1] - Pr[PRG_{D₂,G₁} = 1]| ≤
  (1 - δ) * |Pr[PRG_{D₁,G₂} = 1] - Pr[PRG_{D₂,G₂} = 1]| + δ`. -/
theorem abs_prgExp_sub_of_deltaEquiv_le
    (G₁ : Oracle n m → BitString k → PMF (BitString l))
    (G₂ : ClassicalDetAlg n m (BitString k) (BitString l))
    (D₁ D₂ : Oracle n m → BitString l → PMF Bool)
    {δ : ℝ} (hδ_nonneg : 0 ≤ δ) (hδ_le : δ ≤ 1)
    (heq : ∀ H s, DeltaEquiv (G₁ H s) (G₂.run H s) δ) :
    |(prgExp G₁ D₁ true).toReal - (prgExp G₁ D₂ true).toReal| ≤
      (1 - δ) * |(prgExp G₂.run D₁ true).toReal - (prgExp G₂.run D₂ true).toReal| + δ := by
  have hone_dir (E₁ E₂ : Oracle n m → BitString l → PMF Bool) :
      (prgExp G₁ E₁ true).toReal - (prgExp G₁ E₂ true).toReal ≤
        (1 - δ) * ((prgExp G₂.run E₁ true).toReal - (prgExp G₂.run E₂ true).toReal) + δ := by
    rw [prgExp_true_toReal, prgExp_true_toReal, prgExp_true_toReal, prgExp_true_toReal]
    have hpt (H : Oracle n m) (s : BitString k) :
        (∑ g : BitString l, (G₁ H s g).toReal * (E₁ H g true).toReal) -
          (∑ g : BitString l, (G₁ H s g).toReal * (E₂ H g true).toReal) ≤
        (1 - δ) *
          ((∑ g : BitString l, (G₂.run H s g).toReal * (E₁ H g true).toReal) -
            (∑ g : BitString l, (G₂.run H s g).toReal * (E₂ H g true).toReal)) + δ := by
      have hG₂_eval (E : Oracle n m → BitString l → PMF Bool) :
          (∑ g : BitString l, (G₂.run H s g).toReal * (E H g true).toReal) =
            (E H (G₂.eval H s) true).toReal := by
        have hterm (g : BitString l) :
            (G₂.run H s g).toReal * (E H g true).toReal =
              if g = G₂.eval H s then (E H g true).toReal else 0 := by
          rw [G₂.run_eq, PMF.pure_apply]
          by_cases hg : g = G₂.eval H s <;> simp [hg]
        simp_rw [hterm]
        simp
      rw [hG₂_eval E₁, hG₂_eval E₂]
      have hp : 1 - δ ≤ (G₁ H s (G₂.eval H s)).toReal := by
        have h := heq H s
        rw [G₂.run_eq, deltaEquiv_pure_iff hδ_nonneg] at h
        exact h
      exact expectation_sub_le_of_point_mass (G₁ H s) (G₂.eval H s)
        (fun g ↦ (E₁ H g true).toReal) (fun g ↦ (E₂ H g true).toReal)
        (fun g ↦ pmf_apply_toReal_le_one (E₁ H g) true)
        (fun _ ↦ ENNReal.toReal_nonneg) hp
    have havg :
        (∑ H : Oracle n m, (uniformOracle n m H).toReal *
          ∑ s : BitString k, (PMF.uniformOfFintype (BitString k) s).toReal *
            ((∑ g : BitString l, (G₁ H s g).toReal * (E₁ H g true).toReal) -
              (∑ g : BitString l, (G₁ H s g).toReal * (E₂ H g true).toReal))) ≤
        (∑ H : Oracle n m, (uniformOracle n m H).toReal *
          ∑ s : BitString k, (PMF.uniformOfFintype (BitString k) s).toReal *
            ((1 - δ) *
              ((∑ g : BitString l, (G₂.run H s g).toReal * (E₁ H g true).toReal) -
                (∑ g : BitString l, (G₂.run H s g).toReal * (E₂ H g true).toReal)) + δ)) := by
      refine Finset.sum_le_sum fun H _ ↦
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (hpt H s) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    have hL :
        (∑ H : Oracle n m, (uniformOracle n m H).toReal *
          ∑ s : BitString k, (PMF.uniformOfFintype (BitString k) s).toReal *
            ((∑ g : BitString l, (G₁ H s g).toReal * (E₁ H g true).toReal) -
              (∑ g : BitString l, (G₁ H s g).toReal * (E₂ H g true).toReal))) =
        (∑ H : Oracle n m, (uniformOracle n m H).toReal *
          ∑ s : BitString k, (PMF.uniformOfFintype (BitString k) s).toReal *
            ∑ g : BitString l, (G₁ H s g).toReal * (E₁ H g true).toReal) -
        (∑ H : Oracle n m, (uniformOracle n m H).toReal *
          ∑ s : BitString k, (PMF.uniformOfFintype (BitString k) s).toReal *
            ∑ g : BitString l, (G₁ H s g).toReal * (E₂ H g true).toReal) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    have hR :
        (∑ H : Oracle n m, (uniformOracle n m H).toReal *
          ∑ s : BitString k, (PMF.uniformOfFintype (BitString k) s).toReal *
            ((1 - δ) *
              ((∑ g : BitString l, (G₂.run H s g).toReal * (E₁ H g true).toReal) -
                (∑ g : BitString l, (G₂.run H s g).toReal * (E₂ H g true).toReal)) + δ)) =
        (1 - δ) *
          ((∑ H : Oracle n m, (uniformOracle n m H).toReal *
            ∑ s : BitString k, (PMF.uniformOfFintype (BitString k) s).toReal *
              ∑ g : BitString l, (G₂.run H s g).toReal * (E₁ H g true).toReal) -
          (∑ H : Oracle n m, (uniformOracle n m H).toReal *
            ∑ s : BitString k, (PMF.uniformOfFintype (BitString k) s).toReal *
              ∑ g : BitString l, (G₂.run H s g).toReal * (E₂ H g true).toReal)) + δ := by
      have hterm (H : Oracle n m) (s : BitString k) :
          (PMF.uniformOfFintype (BitString k) s).toReal *
              ((1 - δ) *
                ((∑ g : BitString l, (G₂.run H s g).toReal * (E₁ H g true).toReal) -
                  (∑ g : BitString l, (G₂.run H s g).toReal * (E₂ H g true).toReal)) + δ) =
            (1 - δ) * ((PMF.uniformOfFintype (BitString k) s).toReal *
                ∑ g : BitString l, (G₂.run H s g).toReal * (E₁ H g true).toReal) -
            (1 - δ) * ((PMF.uniformOfFintype (BitString k) s).toReal *
                ∑ g : BitString l, (G₂.run H s g).toReal * (E₂ H g true).toReal) +
            (PMF.uniformOfFintype (BitString k) s).toReal * δ := by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul, mul_add, mul_sub]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        Cslib.Probability.PMF.sum_toReal, one_mul]
      have hpull (f : Oracle n m → ℝ) :
          ∑ H : Oracle n m, (uniformOracle n m H).toReal * ((1 - δ) * f H) =
            (1 - δ) * ∑ H : Oracle n m, (uniformOracle n m H).toReal * f H := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun H _ ↦ by ring
      rw [hpull, hpull]
    rw [hL, hR] at havg
    exact havg
  rw [abs_le]
  have h1m_nn : 0 ≤ 1 - δ := by linarith
  constructor
  · have h2 := hone_dir D₂ D₁
    have hle : (prgExp G₂.run D₂ true).toReal - (prgExp G₂.run D₁ true).toReal ≤
        |(prgExp G₂.run D₁ true).toReal - (prgExp G₂.run D₂ true).toReal| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    nlinarith
  · have h1 := hone_dir D₁ D₂
    have hle : (prgExp G₂.run D₁ true).toReal - (prgExp G₂.run D₂ true).toReal ≤
        |(prgExp G₂.run D₁ true).toReal - (prgExp G₂.run D₂ true).toReal| :=
      le_abs_self _
    nlinarith

/-- Explicit query complexity bound for the classical distinguisher `B` in the quantum-PRG
lifting theorem (`main.tex:906–909`). -/
noncomputable def quantumLiftingQueryBound (Q_G Q_A : ℕ) (δ ε : ℝ) : ℕ :=
  if Q_A = 0 ∨ ε = 0 then 0
  else
    let Q_sim : ℕ := if Q_G = 0 then 0 else 2 * (simIterBound Q_G δ) ^ 3
    Nat.floor (1296 * (Q_sim : ℝ) * (Q_A : ℝ) ^ 4 / ε ^ 4) + 1

/-- **Lifting Theorem for Quantum-Query PRGs** (Section 4.3 unlabeled Lemma, `main.tex:905–921`):
Let `G : {0,1}^k → {0,1}^l` be a `δ`-deterministic PRG (`0 ≤ δ < 1/2`) making `Q_G` quantum
queries to a random oracle `H : {0,1}^n → {0,1}^m`, and let `A` be a `Q_A`-query quantum
distinguisher with distinguishing advantage `ε = Adv_{A,G}^{PRG}`. Then there exists a randomized
classical distinguisher `B` making at most `quantumLiftingQueryBound Q_G Q_A δ ε` (polynomial in
`Q_G, Q_A, ε⁻¹, (1 - 2δ)⁻¹`) classical queries to `H` such that `Adv_{B,G}^{PRG} ≥ ε / 2 - δ`. -/
theorem lifting_theorem_quantum_prg {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (G : QuantumOracleAlg n m (BitString k) (BitString l) W₁)
    (A : QuantumOracleAlg n m (BitString l) Bool W₂)
    {δ : ℝ} (hδ_nonneg : 0 ≤ δ) (hδ_lt : δ < 1 / 2)
    (hdet : IsDeltaDeterministic G δ) :
    let ε := prgAdvantage G.run A.run
    ∃ B : ClassicalRandAlg n m (BitString l) Bool,
      B.queries ≤ quantumLiftingQueryBound G.queries A.queries δ ε ∧
      ε / 2 - δ ≤ prgAdvantage G.run B.run := by
  intro ε
  by_cases hε0 : ε = 0
  · refine ⟨⟨0, fun _ ↦ .leaf (PMF.pure false), fun _ ↦ by simp⟩, ?_, ?_⟩
    · simp [quantumLiftingQueryBound, hε0]
    · rw [hε0, zero_div]
      linarith [prgAdvantage_nonneg G.run
        (ClassicalRandAlg.mk (n := n) (m := m) 0 (fun _ ↦ .leaf (PMF.pure false))
          (fun _ ↦ by simp)).run]
  · by_cases hQ0 : A.queries = 0
    · let B₀ : ClassicalRandAlg n m (BitString l) Bool :=
        ⟨0, fun g ↦ .leaf (A.run (fun _ ↦ 0) g), fun _ ↦ by simp⟩
      refine ⟨B₀, ?_, ?_⟩
      · simp [quantumLiftingQueryBound, hQ0, B₀]
      · have hrun_eq : ∀ H g, A.run (fun _ ↦ 0) g = A.run H g := by
          intro H g
          rw [A.run_eq, A.run_eq]
          have hst := A.finalState_eq_of_queries_zero hQ0 (fun _ ↦ 0) H g
          congr 1
        have hprg_eq : prgExp G.run (fun H g ↦ A.run (fun _ ↦ 0) g) = prgExp G.run A.run := by
          rw [prgExp_eq, prgExp_eq]
          congr 1; funext H; congr 1; funext s; congr 1; funext g
          exact hrun_eq H g
        have hrand_eq : randExp (fun (_ : Oracle n m) g ↦ A.run (fun _ ↦ 0) g) = randExp A.run := by
          rw [randExp_eq, randExp_eq]
          congr 1; funext H; congr 1; funext g
          exact hrun_eq H g
        have hrun_B : B₀.run = fun _ g ↦ A.run (fun _ ↦ 0) g := by
          funext H g
          rw [ClassicalRandAlg.run_eq]
          simp [B₀]
        have hadv_eq : prgAdvantage G.run B₀.run = ε := by
          rw [hrun_B, prgAdvantage_eq, hprg_eq, hrand_eq, ← prgAdvantage_eq]
        rw [hadv_eq]
        linarith [prgAdvantage_nonneg G.run A.run]
    · have hε_pos : 0 < ε := lt_of_le_of_ne (prgAdvantage_nonneg G.run A.run) (Ne.symm hε0)
      have hε_le1 : ε ≤ 1 := prgAdvantage_le_one G.run A.run
      have hQ_ge1 : 1 ≤ A.queries := Nat.one_le_iff_ne_zero.mpr hQ0
      have hQ_pos : (0 : ℝ) < (A.queries : ℝ) := by exact_mod_cast hQ_ge1
      have hQ_ge1_r : (1 : ℝ) ≤ (A.queries : ℝ) := by exact_mod_cast hQ_ge1
      obtain ⟨G₂, hG₂q, hG₂_corr⟩ := simulate_pseudo_deterministic G hδ_nonneg hδ_lt hdet
      let δ' : ℝ := (ε / (6 * (A.queries : ℝ))) ^ 2
      have hδ'_pos : 0 < δ' := sq_pos_of_pos (div_pos hε_pos (by positivity))
      let B : ClassicalRandAlg n m (BitString l) Bool := classicalDistinguisherOfDelta G₂ A δ'
      refine ⟨B, ?_, ?_⟩
      · simp only [quantumLiftingQueryBound, hQ0, hε0, or_self, ↓reduceIte, B,
          classicalDistinguisherOfDelta_queries, findTranscriptLimit_eq]
        have hval : (G₂.queries : ℝ) / δ' ^ 2 =
            1296 * (G₂.queries : ℝ) * (A.queries : ℝ) ^ 4 / ε ^ 4 := by
          dsimp only [δ']
          have hQ_ne : (A.queries : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ0
          field_simp
          ring
        rw [hval]
        refine Nat.add_le_add_right (Nat.floor_mono ?_) 1
        have hG₂q_r :
            (G₂.queries : ℝ) ≤
              ((if G.queries = 0 then 0 else 2 * (simIterBound G.queries δ) ^ 3 : ℕ) : ℝ) := by
          exact_mod_cast hG₂q
        have hfac_nn : 0 ≤ 1296 * (A.queries : ℝ) ^ 4 / ε ^ 4 := by positivity
        have hmul :
            1296 * (G₂.queries : ℝ) * (A.queries : ℝ) ^ 4 / ε ^ 4 =
              (G₂.queries : ℝ) * (1296 * (A.queries : ℝ) ^ 4 / ε ^ 4) := by ring
        have hmul2 :
            1296 * ((if G.queries = 0 then 0 else 2 * (simIterBound G.queries δ) ^ 3 : ℕ) : ℝ) *
                (A.queries : ℝ) ^ 4 / ε ^ 4 =
              ((if G.queries = 0 then 0 else 2 * (simIterBound G.queries δ) ^ 3 : ℕ) : ℝ) *
                (1296 * (A.queries : ℝ) ^ 4 / ε ^ 4) := by ring
        rw [hmul, hmul2]
        exact mul_le_mul_of_nonneg_right hG₂q_r hfac_nn
      · have hmain_G₂ :
            |(prgExp G₂.run A.run true).toReal - (prgExp G₂.run B.run true).toReal| ≤ ε / 2 := by
          have hbound := main_lemma_of_delta G₂ A hδ'_pos
          have hsqrt : Real.sqrt δ' = ε / (6 * (A.queries : ℝ)) :=
            Real.sqrt_sq (le_of_lt (div_pos hε_pos (by positivity)))
          rw [hsqrt] at hbound
          have h1 : 2 * (A.queries : ℝ) * (ε / (6 * (A.queries : ℝ))) = ε / 3 := by
            field_simp
            ring
          have h2 : δ' ≤ ε / 36 := by
            have hdenom : (36 : ℝ) ≤ (6 * (A.queries : ℝ)) ^ 2 := by nlinarith
            have hsq : ε ^ 2 ≤ ε := by nlinarith
            calc
              δ' = ε ^ 2 / (6 * (A.queries : ℝ)) ^ 2 := by dsimp only [δ']; rw [div_pow]
              _ ≤ ε / (6 * (A.queries : ℝ)) ^ 2 :=
                div_le_div_of_nonneg_right hsq (by positivity)
              _ ≤ ε / 36 := div_le_div_of_nonneg_left (le_of_lt hε_pos) (by norm_num) hdenom
          linarith
        have hcouple := abs_prgExp_sub_of_deltaEquiv_le G.run G₂ A.run B.run
          hδ_nonneg (by linarith) (fun H s ↦ (hG₂_corr H s).1)
        have hdiff_G :
            |(prgExp G.run A.run true).toReal - (prgExp G.run B.run true).toReal| ≤ ε / 2 + δ := by
          have h1m_le : (1 - δ) *
              |(prgExp G₂.run A.run true).toReal - (prgExp G₂.run B.run true).toReal| ≤
              1 * (ε / 2) :=
            mul_le_mul (by linarith) hmain_G₂ (abs_nonneg _) (by norm_num)
          linarith
        have hrand : (randExp B.run true).toReal = (randExp A.run true).toReal := by
          rw [randExp_classicalDistinguisher_eq G₂ A δ']
        have htri :
            ε - |(prgExp G.run A.run true).toReal - (prgExp G.run B.run true).toReal| ≤
              prgAdvantage G.run B.run := by
          dsimp only [ε]
          rw [prgAdvantage_eq, prgAdvantage_eq, hrand]
          have hsub :
              (prgExp G.run A.run true).toReal - (randExp A.run true).toReal =
                ((prgExp G.run A.run true).toReal - (prgExp G.run B.run true).toReal) +
                  ((prgExp G.run B.run true).toReal - (randExp A.run true).toReal) := by ring
          have habs := abs_add_le
            ((prgExp G.run A.run true).toReal - (prgExp G.run B.run true).toReal)
            ((prgExp G.run B.run true).toReal - (randExp A.run true).toReal)
          rw [← hsub] at habs
          linarith
        linarith

end QuantumPRGLifting

/-! ### Unconditional non-degenerate intended-domain witnesses -/

section NonDegenerateWitnesses

/-- A 1-query quantum distinguisher against expanding PRGs `{0,1}^1 → {0,1}^2` using oracle
`H : {0,1}^1 → {0,1}^2`: it queries `H(0)` and tests whether `g = H(0)`. -/
private noncomputable def witnessDistinguisher :
    QuantumOracleAlg 1 2 (BitString 2) Bool (BitString 2) :=
  { queries := 1
    initState := fun g ↦ ket ((0 : BitString 1), (0 : BitString 2), g)
    norm_initState := fun _ ↦ norm_ket _
    unitary := fun _ _ ↦ LinearIsometry.id
    readout := fun p ↦ decide (p.2.1 = p.2.2) }

private theorem witnessDistinguisher_run (H : Oracle 1 2) (g : BitString 2) :
    witnessDistinguisher.run H g = PMF.pure (decide (H 0 = g)) := by
  rw [witnessDistinguisher.run_eq]
  have hfinal : witnessDistinguisher.finalState H g = ket ((0 : BitString 1), H 0, g) := by
    ext ⟨a, b, w⟩
    rw [witnessDistinguisher.finalState_eq_runValue]
    simp only [witnessDistinguisher, runValue, LinearIsometry.id_apply, valueOracle_apply,
      addStep_apply, ket_apply]
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = H 0
      · subst hb; simp
      · have hsub : b - H 0 ≠ 0 := sub_ne_zero.mpr hb
        simp [hb, hsub]
    · simp [ha]
  have hro : witnessDistinguisher.readout = fun p ↦ decide (p.2.1 = p.2.2) := rfl
  simpa only [hfinal, hro] using
    measureOut_ket ((0 : BitString 1), H 0, g) (fun p ↦ decide (p.2.1 = p.2.2))

private theorem randExp_witnessDistinguisher :
    (randExp witnessDistinguisher.run true).toReal = 1 / 4 := by
  rw [randExp_true_toReal]
  have hinner (H : Oracle 1 2) :
      ∑ g : BitString 2, (PMF.uniformOfFintype (BitString 2) g).toReal *
          (witnessDistinguisher.run H g true).toReal = 1 / 4 := by
    have hterm (g : BitString 2) :
        (PMF.uniformOfFintype (BitString 2) g).toReal *
            (witnessDistinguisher.run H g true).toReal =
          if g = H 0 then (1 / 4 : ℝ) else 0 := by
      rw [witnessDistinguisher_run, PMF.uniformOfFintype_apply]
      by_cases hg : g = H 0
      · subst hg; simp
      · simp [hg, Ne.symm hg]
    simp_rw [hterm]
    simp
  simp_rw [hinner, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

/-- **Unconditional non-degenerate witness for Theorem 1 (`lifting_theorem_classical_prg`)**:
For expanding parameters `k = 1 < l = 2` and oracle `H : {0,1}^1 → {0,1}^2`, there exist a
1-query deterministic classical PRG `G` (`G^H(s) = H(0)`) and a 1-query quantum distinguisher `A`
with `Adv_{A,G}^{PRG} = 3/4 > 0`, yielding a randomized classical distinguisher `B` with
`Adv_{B,G}^{PRG} ≥ 3/8 > 0`. -/
theorem classical_lifting_nondegenerate_witness :
    ∃ (G : ClassicalDetAlg 1 2 (BitString 1) (BitString 2))
      (A : QuantumOracleAlg 1 2 (BitString 2) Bool (BitString 2))
      (B : ClassicalRandAlg 1 2 (BitString 2) Bool),
      G.queries = 1 ∧ A.queries = 1 ∧
      prgAdvantage G.run A.run = 3 / 4 ∧
      3 / 8 ≤ prgAdvantage G.run B.run := by
  let G : ClassicalDetAlg 1 2 (BitString 1) (BitString 2) :=
    { queries := 1
      tree := fun _ ↦ .query (0 : BitString 1) fun y ↦ .leaf y
      depth_le := fun _ ↦ by simp }
  have hGeval (H : Oracle 1 2) (s : BitString 1) : G.eval H s = H 0 := by
    rw [G.eval_eq]
    simp [G]
  have hprg : (prgExp G.run witnessDistinguisher.run true).toReal = 1 := by
    rw [prgExp_true_toReal]
    have hinner (H : Oracle 1 2) (s : BitString 1) :
        ∑ g : BitString 2, (G.run H s g).toReal *
            (witnessDistinguisher.run H g true).toReal = 1 := by
      have hterm (g : BitString 2) :
          (G.run H s g).toReal * (witnessDistinguisher.run H g true).toReal =
            if g = H 0 then (1 : ℝ) else 0 := by
        rw [G.run_eq, hGeval, witnessDistinguisher_run, PMF.pure_apply]
        by_cases hg : g = H 0
        · subst hg; simp
        · simp [hg]
      simp_rw [hterm]
      simp
    simp only [hinner, mul_one, Cslib.Probability.PMF.sum_toReal]
  have hadv : prgAdvantage G.run witnessDistinguisher.run = 3 / 4 := by
    rw [prgAdvantage_eq, hprg, randExp_witnessDistinguisher]
    norm_num
  obtain ⟨B, _, hB_adv⟩ := lifting_theorem_classical_prg G witnessDistinguisher
  refine ⟨G, witnessDistinguisher, B, rfl, rfl, hadv, ?_⟩
  rw [hadv] at hB_adv
  linarith

/-- **Unconditional non-degenerate witness for Lemma 12 (`lifting_theorem_quantum_prg`)**:
For expanding parameters `k = 1 < l = 2` and oracle `H : {0,1}^1 → {0,1}^2`, there exist a
1-query `0`-deterministic quantum PRG `G` (`G^{|H⟩}(s) = H(0)`) and a 1-query quantum
distinguisher `A` with `Adv_{A,G}^{PRG} = 3/4 > 0`, yielding a randomized classical distinguisher
`B` with `Adv_{B,G}^{PRG} ≥ 3/8 > 0`. -/
theorem quantum_lifting_nondegenerate_witness :
    ∃ (G : QuantumOracleAlg 1 2 (BitString 1) (BitString 2) Unit)
      (A : QuantumOracleAlg 1 2 (BitString 2) Bool (BitString 2))
      (B : ClassicalRandAlg 1 2 (BitString 2) Bool),
      G.queries = 1 ∧ A.queries = 1 ∧
      IsDeltaDeterministic G 0 ∧
      prgAdvantage G.run A.run = 3 / 4 ∧
      3 / 8 ≤ prgAdvantage G.run B.run := by
  let G : QuantumOracleAlg 1 2 (BitString 1) (BitString 2) Unit :=
    { queries := 1
      initState := fun _ ↦ ket ((0 : BitString 1), (0 : BitString 2), ())
      norm_initState := fun _ ↦ norm_ket _
      unitary := fun _ _ ↦ LinearIsometry.id
      readout := fun p ↦ p.2.1 }
  have hGrun (H : Oracle 1 2) (s : BitString 1) : G.run H s = PMF.pure (H 0) := by
    rw [G.run_eq]
    have hfinal : G.finalState H s = ket ((0 : BitString 1), H 0, ()) := by
      ext ⟨a, b, w⟩
      rw [G.finalState_eq_runValue]
      simp only [G, runValue, LinearIsometry.id_apply, valueOracle_apply, addStep_apply, ket_apply]
      by_cases ha : a = 0
      · subst ha
        by_cases hb : b = H 0
        · subst hb; simp
        · have hsub : b - H 0 ≠ 0 := sub_ne_zero.mpr hb
          simp [hb, hsub]
      · simp [ha]
    simpa only [hfinal] using measureOut_ket ((0 : BitString 1), H 0, ()) (fun p ↦ p.2.1)
  have hdet : IsDeltaDeterministic G 0 := by
    rw [isDeltaDeterministic_iff]
    intro H s
    rw [isDeltaDetDist_iff]
    refine ⟨H 0, ?_⟩
    rw [hGrun H s]
    simp
  have hprg : (prgExp G.run witnessDistinguisher.run true).toReal = 1 := by
    rw [prgExp_true_toReal]
    have hinner (H : Oracle 1 2) (s : BitString 1) :
        ∑ g : BitString 2, (G.run H s g).toReal *
            (witnessDistinguisher.run H g true).toReal = 1 := by
      have hterm (g : BitString 2) :
          (G.run H s g).toReal * (witnessDistinguisher.run H g true).toReal =
            if g = H 0 then (1 : ℝ) else 0 := by
        rw [hGrun, witnessDistinguisher_run, PMF.pure_apply]
        by_cases hg : g = H 0
        · subst hg; simp
        · simp [hg]
      simp_rw [hterm]
      simp
    simp only [hinner, mul_one, Cslib.Probability.PMF.sum_toReal]
  have hadv : prgAdvantage G.run witnessDistinguisher.run = 3 / 4 := by
    rw [prgAdvantage_eq, hprg, randExp_witnessDistinguisher]
    norm_num
  obtain ⟨B, _, hB_adv⟩ :=
    lifting_theorem_quantum_prg G witnessDistinguisher (by norm_num) (by norm_num) hdet
  refine ⟨G, witnessDistinguisher, B, rfl, rfl, hdet, hadv, ?_⟩
  rw [hadv] at hB_adv
  linarith

end NonDegenerateWitnesses

end Papers.arxiv_2401_14319
