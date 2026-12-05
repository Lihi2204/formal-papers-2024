module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akinori Nishino, Naomichi Hatano, "Exact
   time-evolving scattering states in open quantum-dot systems with an interaction: Discovery of
   time-evolving resonant states", arXiv:2403.10251 (v1), https://arxiv.org/abs/2403.10251, DOI:
   https://doi.org/10.1088/1751-8121/ad4d31. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10251.DoubleQuantumDot
public import Papers.arxiv_2403_10251.Wavefunctions
public import Papers.arxiv_2403_10251.SchrodingerEq
public import Papers.arxiv_2403_10251.StationaryResonantStates
public import Papers.arxiv_2403_10251.TwoBodyResonantStates
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Normalizability and Probability Conservation of Two-Body Resonant States

This module proves $L^2$-normalizability at all times $t \in \mathbb{R}$ and exact two-electron
probability conservation for the time-evolving two-body resonant state constructed in
`Papers.arxiv_2403_10251.TwoBodyResonantStates` (Section 4.2 of `arXiv:2403.10251v1`), along
with an explicit intended-domain non-vacuity benchmark on an interacting parallel double
quantum-dot system.

## Main declarations

- `DoubleQuantumDot.twoBodyResonantWavefunction_isNormalizableAt`: $L^2$-normalizability of
  `dqd.twoBodyResonantWavefunction` at every time $t \in \mathbb{R}$.
- `DoubleQuantumDot.twoBodyResonantWavefunction_norm_conservation`: exact conservation of total
  two-electron probability
  $\sum_{m_1, m_2} \int_0^t dx_1 \int_{x_1}^t dx_2\, |g_{m_1 m_2}(x_1, x_2, t)|^2 +
   \sum_{m, \alpha} \int_0^t dx\, |e_{m,\alpha}(x, t)|^2 + |f_{01}(t)|^2 = 1$
  for $\eta \neq 0$ and all $t \ge 0$.
- `exists_nondegenerate_twoBodyResonantSol`: concrete intended-domain witness with $\eta \neq 0$,
  $U' \neq 0$, and $\overline{\Gamma} > 0$.

## Source correspondence

- `t-dep-DQD_20240223_arXiv.tex` (`arXiv:2403.10251v1`):
  - $L^2$-normalizability and two-electron probability conservation: Section 4.2, lines 2319–2327.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_10251

private lemma gamma_eq (dqd : DoubleQuantumDot) (α β : Fin 2) :
    dqd.gamma α β = (1 / 2 : ℂ) * ∑ m : Fin 2, star (dqd.v m α) * dqd.v m β := rfl

private lemma twoBodyResEnergy_eq (dqd : DoubleQuantumDot) :
    dqd.twoBodyResEnergy = 2 * dqd.epsBar + dqd.uPrime - 2 * Complex.I * dqd.gammaBar := rfl

private lemma couplingY_eq (dqd : DoubleQuantumDot) (m α : Fin 2) (s : BranchSign) :
    dqd.couplingY m α s =
      (1 / dqd.etaSigned s) *
        (Complex.I * dqd.lambda α s.flip * dqd.v m (otherDot α) +
          (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) * dqd.v m α) := rfl

private lemma measurable_heavisideZero : Measurable heavisideZero :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

private lemma measurable_heavisideHalf : Measurable heavisideHalf :=
  Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const)

private lemma epsBar_eq (dqd : DoubleQuantumDot) :
    dqd.epsBar = (dqd.epsD 0 + dqd.epsD 1) / 2 := rfl

private lemma norm_heavisideZero_le_one (x : ℝ) : ‖heavisideZero x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (heavisideZero_nonneg x)]
  exact heavisideZero_le_one x

private lemma norm_heavisideHalf_le_one (x : ℝ) : ‖heavisideHalf x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (heavisideHalf_nonneg x)]
  exact heavisideHalf_le_one x

private lemma measurable_normSq_comp {α : Type*} [MeasurableSpace α]
    {f : α → ℂ} (hf : Measurable f) :
    Measurable (fun x ↦ Complex.normSq (f x)) := by
  simp_rw [Complex.normSq_apply]
  exact (Complex.continuous_re.measurable.comp hf).mul
      (Complex.continuous_re.measurable.comp hf) |>.add
    ((Complex.continuous_im.measurable.comp hf).mul
      (Complex.continuous_im.measurable.comp hf))

private lemma integrable_normSq_of_bound
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (S : Set α) (hS_meas : MeasurableSet S) (hS_lt : μ S < ⊤)
    (f : α → ℂ) (hf : Measurable f) (C : ℝ)
    (hbound : ∀ x ∈ S, ‖f x‖ ≤ C) (hsupp : ∀ x ∉ S, f x = 0) :
    MeasureTheory.Integrable (fun x ↦ Complex.normSq (f x)) μ := by
  have hfn : Measurable (fun x ↦ Complex.normSq (f x)) := measurable_normSq_comp hf
  have hIntOn : MeasureTheory.IntegrableOn (fun x ↦ Complex.normSq (f x)) S μ := by
    refine MeasureTheory.IntegrableOn.of_bound hS_lt hfn.aestronglyMeasurable (C ^ 2) ?_
    refine (MeasureTheory.ae_restrict_iff' hS_meas).mpr (Filter.Eventually.of_forall fun x hx ↦ ?_)
    have hC0 : 0 ≤ C := (norm_nonneg (f x)).trans (hbound x hx)
    rw [Real.norm_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
    exact sq_le_sq.mpr
      (by rw [abs_of_nonneg (norm_nonneg (f x)), abs_of_nonneg hC0]; exact hbound x hx)
  have hind : S.indicator (fun x ↦ Complex.normSq (f x)) = fun x ↦ Complex.normSq (f x) := by
    ext x
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [hx, hsupp x hx]
  rw [← hind]
  exact (MeasureTheory.integrable_indicator_iff hS_meas).mpr hIntOn

namespace DoubleQuantumDot

/-- $L^2$-normalizability of `dqd.twoBodyResonantWavefunction` at every time $t \in \mathbb{R}$. -/
theorem twoBodyResonantWavefunction_isNormalizableAt
    (dqd : DoubleQuantumDot) (t : ℝ) :
    dqd.twoBodyResonantWavefunction.IsNormalizableAt t := by
  refine ⟨fun m₁ m₂ ↦ ?_, fun m α ↦ ?_⟩
  · rcases le_or_gt t 0 with ht | ht
    · have hzero :
          (fun p : ℝ × ℝ ↦
            Complex.normSq (dqd.twoBodyResonantWavefunction.lead m₁ m₂ p.1 p.2 t)) = 0 := by
        ext p
        have hp1 : p.1 ∉ Set.Ico 0 t := fun h ↦ absurd (h.1.trans_lt h.2) (not_lt.mpr ht)
        simp [dqd.twoBodyResonantLead_eq_zero_of_notMem_Ico m₁ m₂ (Or.inl hp1)]
      rw [hzero]
      exact MeasureTheory.integrable_zero _ _ _
    · set S : Set (ℝ × ℝ) := Set.Icc 0 t ×ˢ Set.Icc 0 t
      have hS_compact : IsCompact S := isCompact_Icc.prod isCompact_Icc
      have hcoord : ∀ i : Fin 2, Continuous (fun p : ℝ × ℝ ↦ (![p.1, p.2] i : ℝ)) := by
        intro i; fin_cases i <;> [exact continuous_fst; exact continuous_snd]
      have hf_meas : Measurable (fun p : ℝ × ℝ ↦ dqd.twoBodyResonantLead m₁ m₂ p.1 p.2 t) := by
        simp_rw [dqd.twoBodyResonantLead_eq]
        refine Measurable.mul measurable_const (Finset.measurable_sum _ fun Q _ ↦
          Finset.measurable_sum _ fun α _ ↦ Finset.measurable_sum _ fun s _ ↦ ?_)
        have hexp : Continuous (fun p : ℝ × ℝ ↦
            dotSign α * (Equiv.Perm.sign Q : ℂ) * dqd.v (![m₁, m₂] (Q 0)) α *
              dqd.couplingY (![m₁, m₂] (Q 1)) α s *
              Complex.exp (Complex.I * dqd.twoBodyResEnergy *
                  ((![p.1, p.2] (Q 1) : ℂ) - t) -
                Complex.I * dqd.oneBodyResEnergy s *
                  ((![p.1, p.2] (Q 1) : ℂ) - ![p.1, p.2] (Q 0)))) := by
          have h1 := Complex.continuous_ofReal.comp (hcoord (Q 1))
          have h0 := Complex.continuous_ofReal.comp (hcoord (Q 0))
          fun_prop
        have hs1 : Measurable (fun p : ℝ × ℝ ↦
            (heavisideZero (t - ![p.1, p.2] (Q 1)) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp
            (measurable_heavisideZero.comp (continuous_const.sub (hcoord (Q 1))).measurable)
        have hs2 : Measurable (fun p : ℝ × ℝ ↦
            (heavisideHalf (![p.1, p.2] (Q 1) - ![p.1, p.2] (Q 0)) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp (measurable_heavisideHalf.comp
            ((hcoord (Q 1)).sub (hcoord (Q 0))).measurable)
        have hs3 : Measurable (fun p : ℝ × ℝ ↦ (heavisideHalf (![p.1, p.2] (Q 0)) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp
            (measurable_heavisideHalf.comp (hcoord (Q 0)).measurable)
        exact ((hexp.measurable.mul hs1).mul hs2).mul hs3
      set boundFn : ℝ × ℝ → ℝ := fun p ↦
        ∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign,
          ‖dotSign α * (Equiv.Perm.sign Q : ℂ) * dqd.v (![m₁, m₂] (Q 0)) α *
            dqd.couplingY (![m₁, m₂] (Q 1)) α s *
            Complex.exp (Complex.I * dqd.twoBodyResEnergy *
                ((![p.1, p.2] (Q 1) : ℂ) - t) -
              Complex.I * dqd.oneBodyResEnergy s *
                ((![p.1, p.2] (Q 1) : ℂ) - ![p.1, p.2] (Q 0)))‖
      have hbound_cont : Continuous boundFn := by
        have hterm : ∀ Q : Equiv.Perm (Fin 2), ∀ α : Fin 2, ∀ s : BranchSign,
            Continuous (fun p : ℝ × ℝ ↦
              ‖dotSign α * (Equiv.Perm.sign Q : ℂ) * dqd.v (![m₁, m₂] (Q 0)) α *
                dqd.couplingY (![m₁, m₂] (Q 1)) α s *
                Complex.exp (Complex.I * dqd.twoBodyResEnergy *
                    ((![p.1, p.2] (Q 1) : ℂ) - t) -
                  Complex.I * dqd.oneBodyResEnergy s *
                    ((![p.1, p.2] (Q 1) : ℂ) - ![p.1, p.2] (Q 0)))‖) := by
          intro Q α s
          have h1 := Complex.continuous_ofReal.comp (hcoord (Q 1))
          have h0 := Complex.continuous_ofReal.comp (hcoord (Q 0))
          exact Continuous.norm (by fun_prop)
        have sum_branchSign_real : ∀ f : BranchSign → ℝ,
            (∑ s : BranchSign, f s) = f .pos + f .neg := by
          intro f
          rw [show (Finset.univ : Finset BranchSign) = {.pos, .neg} from rfl]
          exact Finset.sum_pair (by decide)
        have hb : ∀ Q : Equiv.Perm (Fin 2), Continuous (fun p : ℝ × ℝ ↦
            ∑ α : Fin 2, ∑ s : BranchSign,
              ‖dotSign α * (Equiv.Perm.sign Q : ℂ) * dqd.v (![m₁, m₂] (Q 0)) α *
                dqd.couplingY (![m₁, m₂] (Q 1)) α s *
                Complex.exp (Complex.I * dqd.twoBodyResEnergy *
                    ((![p.1, p.2] (Q 1) : ℂ) - t) -
                  Complex.I * dqd.oneBodyResEnergy s *
                    ((![p.1, p.2] (Q 1) : ℂ) - ![p.1, p.2] (Q 0)))‖) := by
          intro Q
          simp only [sum_fin2, sum_branchSign_real]
          exact ((hterm Q 0 .pos).add (hterm Q 0 .neg)).add
            ((hterm Q 1 .pos).add (hterm Q 1 .neg))
        have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
          ext Q
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          have hne01 : Q 1 ≠ Q 0 := Q.injective.ne (by decide)
          rcases Fin.exists_fin_two.mp ⟨Q 0, rfl⟩ with h0 | h0 <;>
            rcases Fin.exists_fin_two.mp ⟨Q 1, rfl⟩ with h1 | h1
          · exact absurd (h1.trans h0.symm) hne01
          · left; exact Equiv.ext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)
          · right; exact Equiv.ext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)
          · exact absurd (h1.trans h0.symm) hne01
        have hpair :
            boundFn = fun p : ℝ × ℝ ↦
              (∑ α : Fin 2, ∑ s : BranchSign,
                ‖dotSign α * (Equiv.Perm.sign (1 : Equiv.Perm (Fin 2)) : ℂ) *
                  dqd.v (![m₁, m₂] ((1 : Equiv.Perm (Fin 2)) 0)) α *
                  dqd.couplingY (![m₁, m₂] ((1 : Equiv.Perm (Fin 2)) 1)) α s *
                  Complex.exp (Complex.I * dqd.twoBodyResEnergy *
                      ((![p.1, p.2] ((1 : Equiv.Perm (Fin 2)) 1) : ℂ) - t) -
                    Complex.I * dqd.oneBodyResEnergy s *
                      ((![p.1, p.2] ((1 : Equiv.Perm (Fin 2)) 1) : ℂ) -
                        ![p.1, p.2] ((1 : Equiv.Perm (Fin 2)) 0)))‖) +
              (∑ α : Fin 2, ∑ s : BranchSign,
                ‖dotSign α * (Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℂ) *
                  dqd.v (![m₁, m₂] (Equiv.swap (0 : Fin 2) 1 0)) α *
                  dqd.couplingY (![m₁, m₂] (Equiv.swap (0 : Fin 2) 1 1)) α s *
                  Complex.exp (Complex.I * dqd.twoBodyResEnergy *
                      ((![p.1, p.2] (Equiv.swap (0 : Fin 2) 1 1) : ℂ) - t) -
                    Complex.I * dqd.oneBodyResEnergy s *
                      ((![p.1, p.2] (Equiv.swap (0 : Fin 2) 1 1) : ℂ) -
                        ![p.1, p.2] (Equiv.swap (0 : Fin 2) 1 0)))‖) := by
          ext p
          dsimp only [boundFn]
          rw [huniv, Finset.sum_pair (by intro h; have := DFunLike.congr_fun h 0; simp at this)]
        rw [hpair]
        exact (hb 1).add (hb (Equiv.swap 0 1))
      obtain ⟨C, hC⟩ := hS_compact.exists_bound_of_continuousOn hbound_cont.continuousOn
      refine integrable_normSq_of_bound MeasureTheory.volume S hS_compact.measurableSet
        hS_compact.measure_lt_top (fun p : ℝ × ℝ ↦ dqd.twoBodyResonantLead m₁ m₂ p.1 p.2 t)
        hf_meas C (fun p hp ↦ ?_) (fun p hp ↦ ?_)
      · rw [dqd.twoBodyResonantLead_eq, norm_mul, Complex.norm_I, one_mul]
        refine (norm_sum_le _ _).trans ?_
        have hsum_le :
            (∑ Q : Equiv.Perm (Fin 2), ‖∑ α : Fin 2, ∑ s : BranchSign,
              dotSign α * (Equiv.Perm.sign Q : ℂ) * dqd.v (![m₁, m₂] (Q 0)) α *
                dqd.couplingY (![m₁, m₂] (Q 1)) α s *
                Complex.exp (Complex.I * dqd.twoBodyResEnergy *
                    ((![p.1, p.2] (Q 1) : ℂ) - t) -
                  Complex.I * dqd.oneBodyResEnergy s *
                    ((![p.1, p.2] (Q 1) : ℂ) - ![p.1, p.2] (Q 0))) *
                heavisideZero (t - ![p.1, p.2] (Q 1)) *
                heavisideHalf (![p.1, p.2] (Q 1) - ![p.1, p.2] (Q 0)) *
                heavisideHalf (![p.1, p.2] (Q 0))‖) ≤ boundFn p := by
          refine Finset.sum_le_sum fun Q _ ↦ (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun α _ ↦ (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun s _ ↦ ?_))
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Complex.norm_real]
          have h1 : ‖heavisideZero (t - ![p.1, p.2] (Q 1))‖ ≤ 1 := norm_heavisideZero_le_one _
          have h2 : ‖heavisideHalf (![p.1, p.2] (Q 1) - ![p.1, p.2] (Q 0))‖ ≤ 1 :=
            norm_heavisideHalf_le_one _
          have h3 : ‖heavisideHalf (![p.1, p.2] (Q 0))‖ ≤ 1 := norm_heavisideHalf_le_one _
          calc
            ‖dotSign α * (Equiv.Perm.sign Q : ℂ) * dqd.v (![m₁, m₂] (Q 0)) α *
                dqd.couplingY (![m₁, m₂] (Q 1)) α s *
                Complex.exp (Complex.I * dqd.twoBodyResEnergy *
                    ((![p.1, p.2] (Q 1) : ℂ) - t) -
                  Complex.I * dqd.oneBodyResEnergy s *
                    ((![p.1, p.2] (Q 1) : ℂ) - ![p.1, p.2] (Q 0)))‖ *
                ‖heavisideZero (t - ![p.1, p.2] (Q 1))‖ *
                ‖heavisideHalf (![p.1, p.2] (Q 1) - ![p.1, p.2] (Q 0))‖ *
                ‖heavisideHalf (![p.1, p.2] (Q 0))‖
              ≤ ‖dotSign α * (Equiv.Perm.sign Q : ℂ) * dqd.v (![m₁, m₂] (Q 0)) α *
                  dqd.couplingY (![m₁, m₂] (Q 1)) α s *
                  Complex.exp (Complex.I * dqd.twoBodyResEnergy *
                      ((![p.1, p.2] (Q 1) : ℂ) - t) -
                    Complex.I * dqd.oneBodyResEnergy s *
                      ((![p.1, p.2] (Q 1) : ℂ) - ![p.1, p.2] (Q 0)))‖ * 1 * 1 * 1 := by
                gcongr
            _ = _ := by ring
        exact hsum_le.trans ((le_abs_self _).trans (hC p hp))
      · have hp_ico : p.1 ∉ Set.Ico 0 t ∨ p.2 ∉ Set.Ico 0 t := by
          by_contra h
          push Not at h
          exact hp ⟨Set.Ico_subset_Icc_self h.1, Set.Ico_subset_Icc_self h.2⟩
        exact dqd.twoBodyResonantLead_eq_zero_of_notMem_Ico m₁ m₂ hp_ico
  · rcases le_or_gt t 0 with ht | ht
    · have hzero :
          (fun x : ℝ ↦
            Complex.normSq (dqd.twoBodyResonantWavefunction.leadDot m α x t)) = 0 := by
        ext x
        have hx : x ∉ Set.Ico 0 t := fun h ↦ absurd (h.1.trans_lt h.2) (not_lt.mpr ht)
        simp [dqd.twoBodyResonantLeadDot_eq_zero_of_notMem_Ico m α hx]
      rw [hzero]
      exact MeasureTheory.integrable_zero _ _ _
    · set S : Set ℝ := Set.Icc 0 t
      have hS_compact : IsCompact S := isCompact_Icc
      have hf_meas : Measurable (fun x : ℝ ↦ dqd.twoBodyResonantLeadDot m α x t) := by
        simp_rw [dqd.twoBodyResonantLeadDot_eq]
        have hexp : Continuous (fun x : ℝ ↦
            dotSign α * ∑ s : BranchSign, dqd.couplingY m α s *
              Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((x : ℂ) - t) -
                Complex.I * dqd.oneBodyResEnergy s * x)) := by
          fun_prop
        have hs1 : Measurable (fun x : ℝ ↦ (heavisideZero (t - x) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp
            (measurable_heavisideZero.comp (continuous_const.sub continuous_id).measurable)
        have hs2 : Measurable (fun x : ℝ ↦ (heavisideHalf x : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp measurable_heavisideHalf
        exact (hexp.measurable.mul hs1).mul hs2
      set boundFn : ℝ → ℝ := fun x ↦
        ‖dotSign α * ∑ s : BranchSign, dqd.couplingY m α s *
          Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((x : ℂ) - t) -
            Complex.I * dqd.oneBodyResEnergy s * x)‖
      have hbound_cont : Continuous boundFn := Continuous.norm (by fun_prop)
      obtain ⟨C, hC⟩ := hS_compact.exists_bound_of_continuousOn hbound_cont.continuousOn
      refine integrable_normSq_of_bound MeasureTheory.volume S hS_compact.measurableSet
        hS_compact.measure_lt_top (fun x : ℝ ↦ dqd.twoBodyResonantLeadDot m α x t)
        hf_meas C (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [dqd.twoBodyResonantLeadDot_eq, norm_mul, norm_mul, Complex.norm_real,
          Complex.norm_real]
        have h1 : ‖heavisideZero (t - x)‖ ≤ 1 := norm_heavisideZero_le_one _
        have h2 : ‖heavisideHalf x‖ ≤ 1 := norm_heavisideHalf_le_one _
        have hC' : boundFn x ≤ C := (le_abs_self _).trans (hC x hx)
        have hC0 : 0 ≤ C := (norm_nonneg _).trans hC'
        dsimp only [boundFn] at hC'
        calc
          ‖dotSign α * ∑ s : BranchSign, dqd.couplingY m α s *
              Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((x : ℂ) - t) -
                Complex.I * dqd.oneBodyResEnergy s * x)‖ *
              ‖heavisideZero (t - x)‖ * ‖heavisideHalf x‖
            ≤ C * 1 * 1 := by gcongr
          _ = C := by ring
      · exact dqd.twoBodyResonantLeadDot_eq_zero_of_notMem_Ico m α
          (fun h ↦ hx (Set.Ico_subset_Icc_self h))

private noncomputable def smoothResLeadDot
    (dqd : DoubleQuantumDot) (m α : Fin 2) (x : ℝ) : ℂ :=
  dotSign α * ∑ s : BranchSign, dqd.couplingY m α s *
    Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) * x)

private noncomputable def smoothResKernel
    (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2) (w : ℝ) : ℂ :=
  Complex.I * ∑ α : Fin 2, dqd.v m₁ α * dqd.smoothResLeadDot m₂ α w

private lemma smoothResLeadDot_eq (dqd : DoubleQuantumDot) (m α : Fin 2) (x : ℝ) :
    dqd.smoothResLeadDot m α x =
      dotSign α * ∑ s : BranchSign, dqd.couplingY m α s *
        Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) * x) := rfl

private lemma smoothResKernel_eq (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2) (w : ℝ) :
    dqd.smoothResKernel m₁ m₂ w =
      Complex.I * ∑ α : Fin 2, dqd.v m₁ α * dqd.smoothResLeadDot m₂ α w := rfl

private lemma continuous_smoothResLeadDot (dqd : DoubleQuantumDot) (m α : Fin 2) :
    Continuous (dqd.smoothResLeadDot m α) := by
  rw [show dqd.smoothResLeadDot m α = fun x : ℝ ↦
      dotSign α * ∑ s : BranchSign, dqd.couplingY m α s *
        Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) * x)
    from funext (smoothResLeadDot_eq dqd m α)]
  simp only [sum_branchSign]
  fun_prop

private lemma continuous_smoothResKernel (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2) :
    Continuous (dqd.smoothResKernel m₁ m₂) := by
  have h0 := dqd.continuous_smoothResLeadDot m₂ 0
  have h1 := dqd.continuous_smoothResLeadDot m₂ 1
  rw [show dqd.smoothResKernel m₁ m₂ = fun w : ℝ ↦
      Complex.I * ∑ α : Fin 2, dqd.v m₁ α * dqd.smoothResLeadDot m₂ α w
    from funext (smoothResKernel_eq dqd m₁ m₂)]
  simp only [sum_fin2]
  fun_prop

private lemma hasDerivAt_normSq {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y : ℝ ↦ Complex.normSq (f y)) (2 * (star (f x) * f').re) x := by
  have hre : HasDerivAt (fun y : ℝ ↦ (f y).re) f'.re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf
  have him : HasDerivAt (fun y : ℝ ↦ (f y).im) f'.im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf
  have hsum : HasDerivAt (fun y : ℝ ↦ (f y).re * (f y).re + (f y).im * (f y).im)
      (f'.re * (f x).re + (f x).re * f'.re + (f'.im * (f x).im + (f x).im * f'.im)) x :=
    (hre.mul hre).add (him.mul him)
  convert hsum using 1
  · ext y
    exact Complex.normSq_apply (f y)
  · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring

private lemma intervalIntegral_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Set.Ioo a b, f x = g x) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ x : ℝ ∂MeasureTheory.volume, x ≠ b :=
    MeasureTheory.ae_iff.mpr (by simp)
  filter_upwards [hne] with x hxb hxmem
  rw [Set.uIoc_of_le hab] at hxmem
  exact h x ⟨hxmem.1, lt_of_le_of_ne hxmem.2 hxb⟩

private lemma integral_fin2_fin2 {a b : ℝ} (f : Fin 2 → Fin 2 → ℝ → ℝ)
    (hf : ∀ i j : Fin 2, IntervalIntegrable (f i j) MeasureTheory.volume a b) :
    (∑ i : Fin 2, ∑ j : Fin 2, ∫ x in a..b, f i j x) =
      ∫ x in a..b, ∑ i : Fin 2, ∑ j : Fin 2, f i j x := by
  simp only [sum_fin2]
  rw [← intervalIntegral.integral_add (hf 0 0) (hf 0 1),
    ← intervalIntegral.integral_add (hf 1 0) (hf 1 1),
    ← intervalIntegral.integral_add ((hf 0 0).add (hf 0 1)) ((hf 1 0).add (hf 1 1))]

private lemma normSq_cexp_neg_I_twoBodyResEnergy (dqd : DoubleQuantumDot) (u : ℝ) :
    Complex.normSq (Complex.exp (-Complex.I * dqd.twoBodyResEnergy * u)) =
      Real.exp (-4 * dqd.gammaBar * u) := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1
  have hre : (-Complex.I * dqd.twoBodyResEnergy * (u : ℂ)).re = -2 * dqd.gammaBar * u := by
    rw [twoBodyResEnergy_eq]
    simp only [← Complex.ofReal_ofNat, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hre]
  ring

private lemma normSq_twoBodyResonantLeadDot_of_mem_Ioo
    (dqd : DoubleQuantumDot) (m α : Fin 2) {x t : ℝ} (hx : x ∈ Set.Ioo 0 t) :
    Complex.normSq (dqd.twoBodyResonantLeadDot m α x t) =
      Real.exp (-4 * dqd.gammaBar * t) * Complex.normSq (dqd.smoothResLeadDot m α x) := by
  have htx : 0 < t - x := sub_pos.mpr hx.2
  have hld :
      dqd.twoBodyResonantLeadDot m α x t =
        dqd.smoothResLeadDot m α x * Complex.exp (-Complex.I * dqd.twoBodyResEnergy * t) := by
    rw [dqd.twoBodyResonantLeadDot_eq, heavisideHalf_pos hx.1, heavisideZero_pos htx,
      Complex.ofReal_one, mul_one, mul_one]
    dsimp only [smoothResLeadDot]
    have hsum :
        (∑ s : BranchSign, dqd.couplingY m α s *
          Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) *
            (x : ℂ))) *
          Complex.exp (-Complex.I * dqd.twoBodyResEnergy * (t : ℂ)) =
        ∑ s : BranchSign, dqd.couplingY m α s *
          Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((x : ℂ) - t) -
            Complex.I * dqd.oneBodyResEnergy s * (x : ℂ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hexp :
          Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) * (x : ℂ)) *
              Complex.exp (-Complex.I * dqd.twoBodyResEnergy * (t : ℂ)) =
            Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((x : ℂ) - t) -
              Complex.I * dqd.oneBodyResEnergy s * (x : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        have h2 := dqd.twoBodyResEnergy_eq_add_branch s
        linear_combination -(x : ℂ) * Complex.I * h2
      rw [mul_assoc, hexp]
    rw [mul_assoc (dotSign α), hsum]
  rw [hld, Complex.normSq_mul, dqd.normSq_cexp_neg_I_twoBodyResEnergy t]
  ring

private lemma normSq_twoBodyResonantLead_of_mem_Ioo
    (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2) {x₁ x₂ t : ℝ}
    (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < t) :
    Complex.normSq (dqd.twoBodyResonantLead m₁ m₂ x₁ x₂ t) =
      Real.exp (-4 * dqd.gammaBar * (t - x₁)) *
        Complex.normSq (dqd.smoothResKernel m₁ m₂ (x₂ - x₁)) := by
  have hlead :
      dqd.twoBodyResonantLead m₁ m₂ x₁ x₂ t =
        Complex.exp (-Complex.I * dqd.twoBodyResEnergy * ((t - x₁ : ℝ) : ℂ)) *
          dqd.smoothResKernel m₁ m₂ (x₂ - x₁) := by
    rw [dqd.twoBodyResonantLead_eq]
    simp_rw [smoothResKernel_eq, smoothResLeadDot_eq]
    have hreord :
        (∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign,
          dotSign α * (Equiv.Perm.sign Q : ℂ) * dqd.v (![m₁, m₂] (Q 0)) α *
            dqd.couplingY (![m₁, m₂] (Q 1)) α s *
            Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((![x₁, x₂] (Q 1) : ℂ) - t) -
              Complex.I * dqd.oneBodyResEnergy s *
                ((![x₁, x₂] (Q 1) : ℂ) - ![x₁, x₂] (Q 0))) *
            heavisideZero (t - ![x₁, x₂] (Q 1)) *
            heavisideHalf (![x₁, x₂] (Q 1) - ![x₁, x₂] (Q 0)) *
            heavisideHalf (![x₁, x₂] (Q 0))) =
        ∑ Q : Equiv.Perm (Fin 2), (Equiv.Perm.sign Q : ℂ) *
          (∑ α : Fin 2, ∑ s : BranchSign,
            dotSign α * dqd.v (![m₁, m₂] (Q 0)) α * dqd.couplingY (![m₁, m₂] (Q 1)) α s *
              Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((![x₁, x₂] (Q 1) : ℂ) - t) -
                Complex.I * dqd.oneBodyResEnergy s *
                  ((![x₁, x₂] (Q 1) : ℂ) - ![x₁, x₂] (Q 0))) *
              heavisideZero (t - ![x₁, x₂] (Q 1)) *
              heavisideHalf (![x₁, x₂] (Q 1) - ![x₁, x₂] (Q 0)) *
              heavisideHalf (![x₁, x₂] (Q 0))) := by
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    rw [hreord, sum_perm_fin2_apply]
    have htx₂ : 0 < t - x₂ := sub_pos.mpr hx₂
    have hx₂₁ : 0 < x₂ - x₁ := sub_pos.mpr hx₁₂
    have hx₁₂_neg : x₁ - x₂ < 0 := sub_neg.mpr hx₁₂
    have hswap0 :
        (∑ α : Fin 2, ∑ s : BranchSign,
          dotSign α * dqd.v (![m₁, m₂] (Equiv.swap (0 : Fin 2) 1 0)) α *
            dqd.couplingY (![m₁, m₂] (Equiv.swap (0 : Fin 2) 1 1)) α s *
            Complex.exp (Complex.I * dqd.twoBodyResEnergy *
                ((![x₁, x₂] (Equiv.swap (0 : Fin 2) 1 1) : ℂ) - t) -
              Complex.I * dqd.oneBodyResEnergy s *
                ((![x₁, x₂] (Equiv.swap (0 : Fin 2) 1 1) : ℂ) -
                  ![x₁, x₂] (Equiv.swap (0 : Fin 2) 1 0))) *
            heavisideZero (t - ![x₁, x₂] (Equiv.swap (0 : Fin 2) 1 1)) *
            heavisideHalf (![x₁, x₂] (Equiv.swap (0 : Fin 2) 1 1) -
              ![x₁, x₂] (Equiv.swap (0 : Fin 2) 1 0)) *
            heavisideHalf (![x₁, x₂] (Equiv.swap (0 : Fin 2) 1 0))) = 0 := by
      simp [heavisideHalf_neg hx₁₂_neg]
    rw [hswap0, sub_zero]
    simp only [Equiv.Perm.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      heavisideZero_pos htx₂, heavisideHalf_pos hx₂₁, heavisideHalf_pos hx₁,
      Complex.ofReal_one, mul_one]
    have hexp : ∀ s : BranchSign,
        Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((x₂ : ℂ) - t) -
            Complex.I * dqd.oneBodyResEnergy s * ((x₂ : ℂ) - x₁)) =
          Complex.exp (-Complex.I * dqd.twoBodyResEnergy * ((t - x₁ : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) *
              ((x₂ - x₁ : ℝ) : ℂ)) := by
      intro s
      rw [← Complex.exp_add]
      congr 1
      have h2 := dqd.twoBodyResEnergy_eq_add_branch s
      push_cast
      linear_combination Complex.I * ((x₂ : ℂ) - x₁) * h2
    simp only [sum_fin2, sum_branchSign, hexp]
    ring
  rw [hlead, Complex.normSq_mul, dqd.normSq_cexp_neg_I_twoBodyResEnergy (t - x₁)]

private lemma smoothResLeadDot_ode (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0)
    (m α : Fin 2) (w : ℝ) :
    ∃ de : ℂ,
      HasDerivAt (dqd.smoothResLeadDot m α) de w ∧
      de =
        Complex.I * (dqd.twoBodyResEnergy - (dqd.epsD α : ℂ) + Complex.I * dqd.gamma α α) *
            dqd.smoothResLeadDot m α w -
          Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
            dqd.smoothResLeadDot m (otherDot α) w := by
  set A : BranchSign → ℂ := fun s ↦
    Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip)
  set de : ℂ := dotSign α *
    ∑ s : BranchSign, dqd.couplingY m α s * (A s * Complex.exp (A s * (w : ℂ)))
  refine ⟨de, ?_, ?_⟩
  · have hcexp : ∀ s : BranchSign,
        HasDerivAt (fun y : ℝ ↦ Complex.exp (A s * (y : ℂ)))
          (A s * Complex.exp (A s * (w : ℂ))) w := by
      intro s
      have hlin : HasDerivAt (fun z : ℂ ↦ A s * z) (A s) w := by
        simpa using (hasDerivAt_id (w : ℂ)).const_mul (A s)
      simpa [mul_comm] using hlin.cexp.comp_ofReal
    have hsum : HasDerivAt
        (fun y : ℝ ↦ ∑ s : BranchSign, dqd.couplingY m α s * Complex.exp (A s * (y : ℂ)))
        (∑ s : BranchSign, dqd.couplingY m α s * (A s * Complex.exp (A s * (w : ℂ)))) w := by
      simp_rw [sum_branchSign]
      exact ((hcexp .pos).const_mul (dqd.couplingY m α .pos)).add
        ((hcexp .neg).const_mul (dqd.couplingY m α .neg))
    convert hsum.const_smul (dotSign α) using 1
    ext y
    simp only [smoothResLeadDot_eq, Pi.smul_apply, smul_eq_mul, A]
  · have hcoeff : ∀ s : BranchSign,
        (dqd.twoBodyResEnergy - (dqd.epsD α : ℂ) + Complex.I * dqd.gamma α α +
          Complex.I * A s) = Complex.I * dqd.lambda α s := by
      intro s
      have h2 := dqd.twoBodyResEnergy_eq_add_branch s
      have h1 := dqd.oneBodyResEnergy_eq_lambda α s
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      simp only [A]
      linear_combination h2 + h1 + ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) * hI
    have hzero :
        (dqd.twoBodyResEnergy - (dqd.epsD α : ℂ) + Complex.I * dqd.gamma α α) *
            dqd.smoothResLeadDot m α w +
          Complex.I * de -
          (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
            dqd.smoothResLeadDot m (otherDot α) w = 0 := by
      simp only [smoothResLeadDot, de, dotSign_otherDot]
      have hsum_eq :
          (dqd.twoBodyResEnergy - (dqd.epsD α : ℂ) + Complex.I * dqd.gamma α α) *
              (dotSign α * ∑ s : BranchSign, dqd.couplingY m α s * Complex.exp (A s * (w : ℂ))) +
            Complex.I *
              (dotSign α *
                ∑ s : BranchSign, dqd.couplingY m α s * (A s * Complex.exp (A s * (w : ℂ)))) -
            (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
              (-dotSign α *
                ∑ s : BranchSign,
                  dqd.couplingY m (otherDot α) s * Complex.exp (A s * (w : ℂ))) =
          dotSign α * ∑ s : BranchSign,
            (Complex.I * dqd.lambda α s * dqd.couplingY m α s +
              (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
                dqd.couplingY m (otherDot α) s) *
            Complex.exp (A s * (w : ℂ)) := by
        rw [Finset.mul_sum]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← hcoeff s]
        ring
      rw [hsum_eq]
      have hrel : ∀ s : BranchSign,
          Complex.I * dqd.lambda α s * dqd.couplingY m α s +
            (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
              dqd.couplingY m (otherDot α) s = 0 := by
        intro s
        rw [dqd.couplingY_relation m α s hη]
        ring
      simp [hrel]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -Complex.I * hzero + de * hI2

private lemma gammaBar_eq_normSq_sum (dqd : DoubleQuantumDot) :
    dqd.gammaBar =
      (1 / 4 : ℝ) * (Complex.normSq (dqd.v 0 0) + Complex.normSq (dqd.v 1 0) +
        Complex.normSq (dqd.v 0 1) + Complex.normSq (dqd.v 1 1)) := by
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have hdiv2 : ∀ z : ℂ, z / 2 = z * ((1 / 2 : ℝ) : ℂ) := fun z ↦ by
    rw [← hhalf]
    ring
  have hgb_c : (dqd.gammaBar : ℂ) = (dqd.gamma 0 0 + dqd.gamma 1 1) / 2 := by
    simpa [otherDot_zero] using dqd.gammaBar_eq_alpha 0
  have hre : dqd.gammaBar = ((dqd.gamma 0 0 + dqd.gamma 1 1) / 2).re := by
    rw [← hgb_c, Complex.ofReal_re]
  rw [hre, hdiv2, gamma_eq, gamma_eq, sum_fin2, sum_fin2, hhalf]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma smoothResLeadDot_normSq_deriv_identity
    (dqd : DoubleQuantumDot) (_m : Fin 2) (e de : Fin 2 → ℂ)
    (hde : ∀ α : Fin 2, de α =
      Complex.I * (dqd.twoBodyResEnergy - (dqd.epsD α : ℂ) + Complex.I * dqd.gamma α α) * e α -
        Complex.I * (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
          e (otherDot α)) :
    (∑ α : Fin 2, 2 * (star (e α) * de α).re) =
      4 * dqd.gammaBar * (∑ α : Fin 2, Complex.normSq (e α)) -
        ∑ m₁ : Fin 2, Complex.normSq (Complex.I * ∑ α : Fin 2, dqd.v m₁ α * e α) := by
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have hgb := dqd.gammaBar_eq_normSq_sum
  rw [sum_fin2, hde 0, hde 1, twoBodyResEnergy_eq]
  simp only [gamma_eq, sum_fin2, otherDot_zero, otherDot_one, vPrimeDot_zero, vPrimeDot_one,
    epsBar_eq, hhalf]
  rw [hgb]
  simp only [Complex.normSq_apply, ← Complex.ofReal_ofNat, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Exact two-electron probability conservation: for $\eta \neq 0$ and all $t \ge 0$, the sum of
the two-lead probability $\sum_{m_1, m_2} \int_0^t dx_1 \int_{x_1}^t dx_2\,
|g_{m_1 m_2}(x_1, x_2, t)|^2$, the mixed lead-dot probability $\sum_{m, \alpha} \int_0^t dx\,
|e_{m,\alpha}(x, t)|^2$, and the double-occupancy probability $|f_{01}(t)|^2$ equals $1$. -/
theorem twoBodyResonantWavefunction_norm_conservation
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (∑ m₁ : Fin 2, ∑ m₂ : Fin 2,
      ∫ x₁ in (0 : ℝ)..t, ∫ x₂ in x₁..t,
        Complex.normSq (dqd.twoBodyResonantLead m₁ m₂ x₁ x₂ t)) +
    (∑ m : Fin 2, ∑ α : Fin 2,
      ∫ x in (0 : ℝ)..t,
        Complex.normSq (dqd.twoBodyResonantLeadDot m α x t)) +
    Complex.normSq (dqd.twoBodyResonantDoubleOcc 0 1 t) = 1 := by
  have h01 : twoBodyStationaryResDoubleOcc 0 1 = 1 := by
    simpa [otherDot_zero, dotSign_one] using twoBodyStationaryResDoubleOcc_otherDot 0
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [intervalIntegral.integral_same, twoBodyResonantDoubleOcc_eq, h01]
  · set S : ℝ → ℝ := fun w ↦
      ∑ m : Fin 2, ∑ α : Fin 2, Complex.normSq (dqd.smoothResLeadDot m α w)
    set K : ℝ → ℝ := fun w ↦
      ∑ m₁ : Fin 2, ∑ m₂ : Fin 2, Complex.normSq (dqd.smoothResKernel m₁ m₂ w)
    have hS_cont : Continuous S := by
      have hterm : ∀ m α : Fin 2, Continuous (fun w : ℝ ↦
          Complex.normSq (dqd.smoothResLeadDot m α w)) := by
        intro m α
        have hc := dqd.continuous_smoothResLeadDot m α
        simp_rw [Complex.normSq_apply]
        fun_prop
      dsimp only [S]
      simp_rw [sum_fin2]
      exact ((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1))
    have hK_cont : Continuous K := by
      have hterm : ∀ m₁ m₂ : Fin 2, Continuous (fun w : ℝ ↦
          Complex.normSq (dqd.smoothResKernel m₁ m₂ w)) := by
        intro m₁ m₂
        have hc := dqd.continuous_smoothResKernel m₁ m₂
        simp_rw [Complex.normSq_apply]
        fun_prop
      dsimp only [K]
      simp_rw [sum_fin2]
      exact ((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1))
    have hS_zero : S 0 = 4 * dqd.gammaBar := by
      have hterm0 : ∀ m α : Fin 2,
          Complex.normSq (dqd.smoothResLeadDot m α 0) =
            Complex.normSq (dqd.v m (otherDot α)) := by
        intro m α
        simp only [smoothResLeadDot, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
        rw [dqd.sum_couplingY m α hη]
        have h1 : Complex.normSq (dotSign α) = 1 := by
          fin_cases α <;> simp [Complex.normSq_apply]
        have h2 : Complex.normSq (-Complex.I) = 1 := by simp [Complex.normSq_apply]
        rw [Complex.normSq_mul, Complex.normSq_mul, h1, h2, one_mul, one_mul]
      dsimp only [S]
      simp_rw [hterm0, sum_fin2, otherDot_zero, otherDot_one]
      rw [dqd.gammaBar_eq_normSq_sum]
      ring
    have hS_deriv : ∀ w : ℝ, HasDerivAt S (4 * dqd.gammaBar * S w - K w) w := by
      intro w
      choose de hde_deriv hde_eq using fun m α ↦ dqd.smoothResLeadDot_ode hη m α w
      have hsum_deriv : HasDerivAt S
          (∑ m : Fin 2, ∑ α : Fin 2,
            2 * (star (dqd.smoothResLeadDot m α w) * de m α).re) w := by
        dsimp only [S]
        refine HasDerivAt.fun_sum fun m _ ↦ HasDerivAt.fun_sum fun α _ ↦ ?_
        exact hasDerivAt_normSq (hde_deriv m α)
      convert hsum_deriv using 1
      have hid : ∀ m : Fin 2,
          (∑ α : Fin 2, 2 * (star (dqd.smoothResLeadDot m α w) * de m α).re) =
            4 * dqd.gammaBar * (∑ α : Fin 2, Complex.normSq (dqd.smoothResLeadDot m α w)) -
              ∑ m₁ : Fin 2, Complex.normSq (dqd.smoothResKernel m₁ m w) :=
        fun m ↦ dqd.smoothResLeadDot_normSq_deriv_identity m
          (fun α ↦ dqd.smoothResLeadDot m α w) (de m) (hde_eq m)
      simp_rw [hid, Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp only [S, K]
      congr 1
      exact Finset.sum_comm
    set I : ℝ → ℝ := fun u ↦ ∫ w in (0 : ℝ)..u, S w
    have hI_deriv : ∀ u : ℝ, HasDerivAt I (S u) u := fun u ↦
      intervalIntegral.integral_hasDerivAt_right (hS_cont.intervalIntegrable 0 u)
        hS_cont.stronglyMeasurable.stronglyMeasurableAtFilter hS_cont.continuousAt
    have hK_int : ∀ u : ℝ, (∫ w in (0 : ℝ)..u, K w) =
        4 * dqd.gammaBar * I u - S u + 4 * dqd.gammaBar := by
      intro u
      have hint1 : IntervalIntegrable (fun w ↦ 4 * dqd.gammaBar * S w) MeasureTheory.volume 0 u :=
        (continuous_const.mul hS_cont).intervalIntegrable 0 u
      have hint2 : IntervalIntegrable K MeasureTheory.volume 0 u :=
        hK_cont.intervalIntegrable 0 u
      have hsub : S u - S 0 = ∫ w in (0 : ℝ)..u, (4 * dqd.gammaBar * S w - K w) :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ ↦ hS_deriv w)
          (hint1.sub hint2)).symm
      rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
        hS_zero] at hsub
      change S u - 4 * dqd.gammaBar = 4 * dqd.gammaBar * I u - ∫ w in (0 : ℝ)..u, K w at hsub
      linarith
    set H : ℝ → ℝ := fun u ↦
      -Real.exp (-4 * dqd.gammaBar * u) * I u - Real.exp (-4 * dqd.gammaBar * u)
    have hH_deriv : ∀ u : ℝ,
        HasDerivAt H (Real.exp (-4 * dqd.gammaBar * u) * ∫ w in (0 : ℝ)..u, K w) u := by
      intro u
      have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-4 * dqd.gammaBar * τ))
          (-4 * dqd.gammaBar * Real.exp (-4 * dqd.gammaBar * u)) u := by
        have hlin : HasDerivAt (fun τ : ℝ ↦ -4 * dqd.gammaBar * τ) (-4 * dqd.gammaBar) u := by
          simpa using (hasDerivAt_id u).const_mul (-4 * dqd.gammaBar)
        simpa [mul_comm] using hlin.exp
      have hmul : HasDerivAt (fun τ : ℝ ↦ -Real.exp (-4 * dqd.gammaBar * τ) * I τ)
          ((-(-4 * dqd.gammaBar * Real.exp (-4 * dqd.gammaBar * u))) * I u +
            (-Real.exp (-4 * dqd.gammaBar * u)) * S u) u :=
        hexp.neg.mul (hI_deriv u)
      convert hmul.sub hexp using 1
      rw [hK_int u]
      ring
    have hK_prim_cont : Continuous (fun u : ℝ ↦ ∫ w in (0 : ℝ)..u, K w) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hK_cont.intervalIntegrable a b) 0
    have h_double_eq :
        (∑ m₁ : Fin 2, ∑ m₂ : Fin 2,
          ∫ x₁ in (0 : ℝ)..t, ∫ x₂ in x₁..t,
            Complex.normSq (dqd.twoBodyResonantLead m₁ m₂ x₁ x₂ t)) =
          ∫ u in (0 : ℝ)..t, Real.exp (-4 * dqd.gammaBar * u) * ∫ w in (0 : ℝ)..u, K w := by
      have hterm : ∀ m₁ m₂ : Fin 2,
          (∫ x₁ in (0 : ℝ)..t, ∫ x₂ in x₁..t,
            Complex.normSq (dqd.twoBodyResonantLead m₁ m₂ x₁ x₂ t)) =
          ∫ u in (0 : ℝ)..t,
            Real.exp (-4 * dqd.gammaBar * u) *
              ∫ w in (0 : ℝ)..u, Complex.normSq (dqd.smoothResKernel m₁ m₂ w) := by
        intro m₁ m₂
        have h1 :
            (∫ x₁ in (0 : ℝ)..t, ∫ x₂ in x₁..t,
              Complex.normSq (dqd.twoBodyResonantLead m₁ m₂ x₁ x₂ t)) =
            ∫ x₁ in (0 : ℝ)..t,
              Real.exp (-4 * dqd.gammaBar * (t - x₁)) *
                ∫ w in (0 : ℝ)..(t - x₁), Complex.normSq (dqd.smoothResKernel m₁ m₂ w) := by
          refine intervalIntegral_congr_Ioo ht_pos.le fun x₁ hx₁ ↦ ?_
          have h2 :
              (∫ x₂ in x₁..t, Complex.normSq (dqd.twoBodyResonantLead m₁ m₂ x₁ x₂ t)) =
              ∫ x₂ in x₁..t,
                Real.exp (-4 * dqd.gammaBar * (t - x₁)) *
                  Complex.normSq (dqd.smoothResKernel m₁ m₂ (x₂ - x₁)) :=
            intervalIntegral_congr_Ioo hx₁.2.le fun x₂ hx₂ ↦
              dqd.normSq_twoBodyResonantLead_of_mem_Ioo m₁ m₂ hx₁.1 hx₂.1 hx₂.2
          rw [h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
            (fun w ↦ Complex.normSq (dqd.smoothResKernel m₁ m₂ w)) x₁, sub_self]
        rw [h1, intervalIntegral.integral_comp_sub_left
          (fun u ↦ Real.exp (-4 * dqd.gammaBar * u) *
            ∫ w in (0 : ℝ)..u, Complex.normSq (dqd.smoothResKernel m₁ m₂ w)) t,
          sub_self, sub_zero]
      simp_rw [hterm]
      have hcont_term : ∀ m₁ m₂ : Fin 2, Continuous (fun u : ℝ ↦
          Real.exp (-4 * dqd.gammaBar * u) *
            ∫ w in (0 : ℝ)..u, Complex.normSq (dqd.smoothResKernel m₁ m₂ w)) := by
        intro m₁ m₂
        have hc : Continuous (fun w : ℝ ↦ Complex.normSq (dqd.smoothResKernel m₁ m₂ w)) := by
          have hk := dqd.continuous_smoothResKernel m₁ m₂
          simp_rw [Complex.normSq_apply]
          fun_prop
        have hprim : Continuous (fun u : ℝ ↦
            ∫ w in (0 : ℝ)..u, Complex.normSq (dqd.smoothResKernel m₁ m₂ w)) :=
          intervalIntegral.continuous_primitive (fun a b ↦ hc.intervalIntegrable a b) 0
        exact Continuous.mul (by fun_prop) hprim
      rw [integral_fin2_fin2 _ (fun m₁ m₂ ↦ (hcont_term m₁ m₂).intervalIntegrable 0 t)]
      refine intervalIntegral.integral_congr (fun u _ ↦ ?_)
      simp_rw [← Finset.mul_sum]
      congr 1
      have hk_int : ∀ m₁ m₂ : Fin 2,
          IntervalIntegrable (fun w : ℝ ↦ Complex.normSq (dqd.smoothResKernel m₁ m₂ w))
            MeasureTheory.volume 0 u := by
        intro m₁ m₂
        have hk := dqd.continuous_smoothResKernel m₁ m₂
        simp_rw [Complex.normSq_apply]
        exact (by fun_prop : Continuous
          (fun w : ℝ ↦ Complex.normSq (dqd.smoothResKernel m₁ m₂ w))).intervalIntegrable 0 u
      dsimp only [K]
      exact integral_fin2_fin2 _ hk_int
    have h_double_val :
        (∑ m₁ : Fin 2, ∑ m₂ : Fin 2,
          ∫ x₁ in (0 : ℝ)..t, ∫ x₂ in x₁..t,
            Complex.normSq (dqd.twoBodyResonantLead m₁ m₂ x₁ x₂ t)) =
          -Real.exp (-4 * dqd.gammaBar * t) * I t - Real.exp (-4 * dqd.gammaBar * t) + 1 := by
      rw [h_double_eq]
      have hftc :
          (∫ u in (0 : ℝ)..t, Real.exp (-4 * dqd.gammaBar * u) * ∫ w in (0 : ℝ)..u, K w) =
            H t - H 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hH_deriv u)
          (((by fun_prop : Continuous (fun u : ℝ ↦ Real.exp (-4 * dqd.gammaBar * u))).mul
            hK_prim_cont).intervalIntegrable 0 t)
      have hH0 : H 0 = -1 := by
        simp [H, I, intervalIntegral.integral_same]
      rw [hftc, hH0]
      dsimp only [H]
      ring
    have h_single_val :
        (∑ m : Fin 2, ∑ α : Fin 2,
          ∫ x in (0 : ℝ)..t, Complex.normSq (dqd.twoBodyResonantLeadDot m α x t)) =
          Real.exp (-4 * dqd.gammaBar * t) * I t := by
      have hterm : ∀ m α : Fin 2,
          (∫ x in (0 : ℝ)..t, Complex.normSq (dqd.twoBodyResonantLeadDot m α x t)) =
            Real.exp (-4 * dqd.gammaBar * t) *
              ∫ x in (0 : ℝ)..t, Complex.normSq (dqd.smoothResLeadDot m α x) := by
        intro m α
        rw [intervalIntegral_congr_Ioo ht_pos.le fun x hx ↦
          dqd.normSq_twoBodyResonantLeadDot_of_mem_Ioo m α hx,
          intervalIntegral.integral_const_mul]
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      have hs_int : ∀ m α : Fin 2,
          IntervalIntegrable (fun x : ℝ ↦ Complex.normSq (dqd.smoothResLeadDot m α x))
            MeasureTheory.volume 0 t := by
        intro m α
        have hs := dqd.continuous_smoothResLeadDot m α
        simp_rw [Complex.normSq_apply]
        exact (by fun_prop : Continuous
          (fun x : ℝ ↦ Complex.normSq (dqd.smoothResLeadDot m α x))).intervalIntegrable 0 t
      exact integral_fin2_fin2 _ hs_int
    have h_doubleOcc_val :
        Complex.normSq (dqd.twoBodyResonantDoubleOcc 0 1 t) =
          Real.exp (-4 * dqd.gammaBar * t) := by
      rw [twoBodyResonantDoubleOcc_eq, h01, one_mul]
      exact dqd.normSq_cexp_neg_I_twoBodyResEnergy t
    rw [h_double_val, h_single_val, h_doubleOcc_val]
    ring

end DoubleQuantumDot

/-! ### Concrete intended-domain non-vacuity benchmark -/

/-- Non-vacuity benchmark: existence of an interacting double quantum-dot system with
$\eta \neq 0$, $U' \neq 0$, and $\overline{\Gamma} > 0$ whose time-evolving two-body resonant
wavefunction is antisymmetric, solves the two-electron Schrödinger equations, is
$L^2$-normalizable at all times $t \in \mathbb{R}$, and conserves total two-electron
probability for all $t \ge 0$. -/
theorem exists_nondegenerate_twoBodyResonantSol :
    ∃ dqd : DoubleQuantumDot,
      dqd.eta ≠ 0 ∧ dqd.uPrime ≠ 0 ∧ 0 < dqd.gammaBar ∧
      dqd.twoBodyResonantWavefunction.IsAntisymmetric ∧
      IsTwoElectronSchrodingerSol dqd dqd.twoBodyResonantWavefunction ∧
      (∀ t : ℝ, dqd.twoBodyResonantWavefunction.IsNormalizableAt t) ∧
      (∀ t : ℝ, 0 ≤ t →
        (∑ m₁ : Fin 2, ∑ m₂ : Fin 2,
          ∫ x₁ in (0 : ℝ)..t, ∫ x₂ in x₁..t,
            Complex.normSq (dqd.twoBodyResonantLead m₁ m₂ x₁ x₂ t)) +
        (∑ m : Fin 2, ∑ α : Fin 2,
          ∫ x in (0 : ℝ)..t,
            Complex.normSq (dqd.twoBodyResonantLeadDot m α x t)) +
        Complex.normSq (dqd.twoBodyResonantDoubleOcc 0 1 t) = 1) := by
  let dqd := parallelDQD 1 (1 / 2) 1
  have hη : dqd.eta ≠ 0 := by
    intro h
    have heq := (parallelDQD_eta_eq_zero_iff 1 (1 / 2) 1).mp h
    norm_num at heq
  have hg : 0 < dqd.gammaBar := by
    rw [parallelDQD_gammaBar]
    norm_num
  exact ⟨dqd, hη, one_ne_zero, hg, dqd.twoBodyResonantWavefunction_isSol hη |>.antisymm,
    dqd.twoBodyResonantWavefunction_isSol hη,
    fun t ↦ dqd.twoBodyResonantWavefunction_isNormalizableAt t,
    fun t ht ↦ dqd.twoBodyResonantWavefunction_norm_conservation hη ht⟩

end Papers.arxiv_2403_10251
