module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akinori Nishino, Naomichi Hatano, "Exact
   time-evolving scattering states in open quantum-dot systems with an interaction: Discovery of
   time-evolving resonant states", arXiv:2403.10251 (v3), https://arxiv.org/abs/2403.10251, DOI:
   https://doi.org/10.1088/1751-8121/ad4d31. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10251.DoubleQuantumDot
public import Papers.arxiv_2403_10251.Wavefunctions
public import Papers.arxiv_2403_10251.StationaryResonantStates
public import Papers.arxiv_2403_10251.OneElectronScattering
public import Papers.arxiv_2403_10251.TwoElectronScatteringDefs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Long-Time Asymptotics and Resonance-Pole Residues for Two-Electron Scattering

Long-time convergence ($t \to +\infty$, Section 3.2) and two-body resonance-pole residue extraction
($E \to E_R^{(2)}$, Appendix A.2) for the two-electron scattering states of the open double
quantum-dot (DQD) system with interdot Coulomb interaction $U'$ (`arXiv:2403.10251v3`).

## Main declarations

- `DoubleQuantumDot.tendsto_twoElectronScatteringCorr_atTop`,
  `DoubleQuantumDot.tendsto_twoElectronScatteringLead_atTop`,
  `DoubleQuantumDot.tendsto_twoElectronScatteringLeadDot_atTop`,
  `DoubleQuantumDot.tendsto_twoElectronScatteringDoubleOcc_atTop`: long-time limits $t \to +\infty$
  of $\e^{\mathrm{i}(k_1 + k_2)t} X_{\alpha, k_1 k_2}^{(\ell_1\ell_2)}(x - t)$ and $(g, e, f)$
  converging to the stationary two-electron scattering eigenstates when
  $|\mathrm{Re}(\eta)| / 2 < \overline{\Gamma}$.
- `DoubleQuantumDot.twoBodyPoleResidueCoeff`,
  `DoubleQuantumDot.tendsto_sub_mul_twoElectronStationaryZ_at_pole`,
  `DoubleQuantumDot.tendsto_sub_mul_twoElectronStationaryDoubleOcc_at_pole`,
  `DoubleQuantumDot.tendsto_sub_mul_twoElectronStationaryLeadDot_at_pole`,
  `DoubleQuantumDot.tendsto_sub_mul_twoElectronStationaryLead_at_pole`: residue extraction at
  $E = E_R^{(2)}$ with $k_2 = E - k_1$, recovering $(f_{\alpha\beta, R}, e_{m,\alpha, R}(x),
  g_{m_1 m_2, R}(x_1, x_2))$ up to `twoBodyPoleResidueCoeff`.
- `parallelDQD_twoBodyPoleResidueCoeff_ne_zero`,
  `exists_parallelDQD_nonzero_twoBodyPoleResidueCoeff`: intended-domain non-vacuity witnesses on
  `parallelDQD 1 (1 / 2) 1` verifying all pole hypotheses and strict nonvanishing of the residue.

## Source correspondence

In `t-dep-DQD_20240223_arXiv.tex` (`arXiv:2403.10251v3`):
- Section 3.2 (`\label{eq:2-scattering-eigenstate_GDQD_Z}`, lines 1731–1798): long-time limits
  $t \to \infty$.
- Appendix A.2 (`\label{sec:2-ResonantStates}`, lines 2874–2888): residue at $E = E_R^{(2)}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_10251

open scoped Matrix

/-! ### Private projection, asymptotic, and continuity helpers -/

private lemma twoBodyResEnergy_eq (dqd : DoubleQuantumDot) :
    dqd.twoBodyResEnergy = 2 * dqd.epsBar + dqd.uPrime - 2 * Complex.I * dqd.gammaBar := rfl

private lemma oneBodyResEnergy_eq (dqd : DoubleQuantumDot) (s : BranchSign) :
    dqd.oneBodyResEnergy s =
      dqd.epsBar - Complex.I * dqd.gammaBar + Complex.I * dqd.etaSigned s / 2 := rfl

private lemma oneElectronStationaryDot_eq (dqd : DoubleQuantumDot) (l α : Fin 2) (k : ℂ) :
    dqd.oneElectronStationaryDot l α k =
      (1 / Real.sqrt (2 * Real.pi)) *
        (((k - (dqd.epsD (otherDot α) : ℂ) +
            Complex.I * dqd.gamma (otherDot α) (otherDot α)) * star (dqd.v l α) +
          (dqd.vPrimeDot α - Complex.I * dqd.gamma α (otherDot α)) *
            star (dqd.v l (otherDot α))) /
          ((k - dqd.oneBodyResEnergy .pos) * (k - dqd.oneBodyResEnergy .neg))) := rfl

private lemma oneElectronStationaryLeadComplex_eq
    (dqd : DoubleQuantumDot) (l m : Fin 2) (k : ℂ) (x : ℝ) :
    dqd.oneElectronStationaryLeadComplex l m k x =
      (1 / Real.sqrt (2 * Real.pi)) *
        ((if m = l then (1 : ℂ) else 0) -
          Complex.I * Real.sqrt (2 * Real.pi) * heavisideHalf x *
            ∑ α : Fin 2, dqd.v m α * dqd.oneElectronStationaryDot l α k) *
        Complex.exp (Complex.I * k * x) := rfl

private lemma twoElectronStationaryZComplex_eq
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℂ) (α : Fin 2) :
    dqd.twoElectronStationaryZComplex l₁ l₂ k₁ k₂ α =
      ((dqd.uPrime : ℂ) / (k₁ + k₂ - dqd.twoBodyResEnergy)) *
        (dqd.oneElectronStationaryDot l₁ α k₁ *
            dqd.oneElectronStationaryDot l₂ (otherDot α) k₂ -
          dqd.oneElectronStationaryDot l₂ α k₂ *
            dqd.oneElectronStationaryDot l₁ (otherDot α) k₁) := rfl

private lemma twoElectronStationaryLeadComplex_eq
    (dqd : DoubleQuantumDot) (l₁ l₂ m₁ m₂ : Fin 2) (k₁ k₂ : ℂ) (x₁ x₂ : ℝ) :
    dqd.twoElectronStationaryLeadComplex l₁ l₂ m₁ m₂ k₁ k₂ x₁ x₂ =
      (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
        dqd.oneElectronStationaryLeadComplex (![l₁, l₂] (P 0)) m₁ (![k₁, k₂] (P 0)) x₁ *
        dqd.oneElectronStationaryLeadComplex (![l₁, l₂] (P 1)) m₂ (![k₁, k₂] (P 1)) x₂) -
      Complex.I * ∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign,
        (Equiv.Perm.sign Q : ℂ) * dqd.v (![m₁, m₂] (Q 0)) α *
          dqd.couplingY (![m₁, m₂] (Q 1)) α s *
          dqd.twoElectronStationaryZComplex l₁ l₂ k₁ k₂ α *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy s *
            ((![x₁, x₂] (Q 1) : ℂ) - ![x₁, x₂] (Q 0)) +
            Complex.I * (k₁ + k₂) * (![x₁, x₂] (Q 1) : ℂ)) *
          heavisideHalf (![x₁, x₂] (Q 1) - ![x₁, x₂] (Q 0)) *
          heavisideHalf (![x₁, x₂] (Q 0)) := rfl

private lemma twoElectronStationaryLeadDotComplex_eq
    (dqd : DoubleQuantumDot) (l₁ l₂ m α : Fin 2) (k₁ k₂ : ℂ) (x : ℝ) :
    dqd.twoElectronStationaryLeadDotComplex l₁ l₂ m α k₁ k₂ x =
      (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
        dqd.oneElectronStationaryLeadComplex (![l₁, l₂] (P 0)) m (![k₁, k₂] (P 0)) x *
        dqd.oneElectronStationaryDot (![l₁, l₂] (P 1)) α (![k₁, k₂] (P 1))) -
      (∑ s : BranchSign, dqd.couplingY m α s * dqd.twoElectronStationaryZComplex l₁ l₂ k₁ k₂ α *
        Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * (x : ℂ) +
          Complex.I * (k₁ + k₂) * (x : ℂ))) * heavisideHalf x := rfl

private lemma twoElectronStationaryDoubleOccComplex_eq
    (dqd : DoubleQuantumDot) (l₁ l₂ α β : Fin 2) (k₁ k₂ : ℂ) :
    dqd.twoElectronStationaryDoubleOccComplex l₁ l₂ α β k₁ k₂ =
      if α = β then 0
      else
        (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
          dqd.oneElectronStationaryDot (![l₁, l₂] (P 0)) α (![k₁, k₂] (P 0)) *
          dqd.oneElectronStationaryDot (![l₁, l₂] (P 1)) (otherDot α) (![k₁, k₂] (P 1))) +
        dqd.twoElectronStationaryZComplex l₁ l₂ k₁ k₂ α := rfl

private lemma twoElectronScatteringCorr_eq
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (α : Fin 2) (τ : ℝ) :
    dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α τ =
      heavisideZero (-τ) *
        ∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
          (((dqd.uPrime : ℂ) /
              ((![k₁, k₂] (P 0) : ℂ) + (![k₁, k₂] (P 1) : ℂ) - dqd.twoBodyResEnergy)) *
              dqd.oneElectronStationaryDot (![l₁, l₂] (P 0)) α (![k₁, k₂] (P 0)) *
              dqd.oneElectronStationaryDot (![l₁, l₂] (P 1)) (otherDot α) (![k₁, k₂] (P 1)) *
              (Complex.exp (Complex.I * ((![k₁, k₂] (P 0) : ℂ) + (![k₁, k₂] (P 1) : ℂ)) * τ) -
                Complex.exp (Complex.I * dqd.twoBodyResEnergy * τ)) -
            dqd.oneElectronStationaryDot (![l₁, l₂] (P 0)) α (![k₁, k₂] (P 0)) *
              dqd.oneElectronStationaryDot (![l₁, l₂] (P 1)) (otherDot α) (![k₁, k₂] (P 1)) *
              (Complex.exp (2 * Complex.I * ((dqd.epsBar : ℂ) - Complex.I * dqd.gammaBar) * τ) -
                Complex.exp (Complex.I * dqd.twoBodyResEnergy * τ)) +
            (1 / Real.sqrt (2 * Real.pi)) * ∑ β : Fin 2, ∑ s : BranchSign,
              dotSign α * dotSign β *
                ((Complex.I * dqd.conjCouplingY (![l₁, l₂] (P 0)) (otherDot β) s.flip *
                  (dqd.uPrime : ℂ)) /
                  (((![k₁, k₂] (P 0) : ℂ) - dqd.oneBodyResEnergy s.flip) *
                    ((![k₁, k₂] (P 0) : ℂ) - dqd.oneBodyResEnergy s.flip - (dqd.uPrime : ℂ)))) *
                dqd.oneElectronStationaryDot (![l₁, l₂] (P 1)) β (![k₁, k₂] (P 1)) *
                (Complex.exp (Complex.I * ((![k₁, k₂] (P 0) : ℂ) + dqd.oneBodyResEnergy s) * τ) -
                  Complex.exp (Complex.I * dqd.twoBodyResEnergy * τ))) := rfl

private lemma twoElectronScatteringLead_eq
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (m₁ m₂ : Fin 2) (x₁ x₂ t : ℝ) :
    dqd.twoElectronScatteringLead l₁ l₂ k₁ k₂ m₁ m₂ x₁ x₂ t =
      (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
        dqd.oneElectronScatteringLead (![l₁, l₂] (P 0)) (![k₁, k₂] (P 0)) m₁ x₁ t *
        dqd.oneElectronScatteringLead (![l₁, l₂] (P 1)) (![k₁, k₂] (P 1)) m₂ x₂ t) -
      Complex.I * ∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign,
        (Equiv.Perm.sign Q : ℂ) * dqd.v (![m₁, m₂] (Q 0)) α *
          dqd.couplingY (![m₁, m₂] (Q 1)) α s *
          dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α ((![x₁, x₂] (Q 1)) - t) *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy s *
            ((![x₁, x₂] (Q 1) : ℂ) - ![x₁, x₂] (Q 0))) *
          heavisideHalf (![x₁, x₂] (Q 1) - ![x₁, x₂] (Q 0)) *
          heavisideHalf (![x₁, x₂] (Q 0)) := rfl

private lemma twoElectronScatteringLeadDot_eq
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (m α : Fin 2) (x t : ℝ) :
    dqd.twoElectronScatteringLeadDot l₁ l₂ k₁ k₂ m α x t =
      (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
        dqd.oneElectronScatteringLead (![l₁, l₂] (P 0)) (![k₁, k₂] (P 0)) m x t *
        dqd.oneElectronScatteringDot (![l₁, l₂] (P 1)) (![k₁, k₂] (P 1)) α t) -
      (∑ s : BranchSign, dqd.couplingY m α s * dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α (x - t) *
        Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * (x : ℂ))) * heavisideHalf x := rfl

private lemma twoElectronScatteringDoubleOcc_eq
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (α β : Fin 2) (t : ℝ) :
    dqd.twoElectronScatteringDoubleOcc l₁ l₂ k₁ k₂ α β t =
      if α = β then 0
      else
        (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
          dqd.oneElectronScatteringDot (![l₁, l₂] (P 0)) (![k₁, k₂] (P 0)) α t *
          dqd.oneElectronScatteringDot (![l₁, l₂] (P 1)) (![k₁, k₂] (P 1)) (otherDot α) t) +
        dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α (-t) := rfl

private lemma twoBodyStationaryResLeadDot_eq (dqd : DoubleQuantumDot) (m α : Fin 2) (x : ℝ) :
    dqd.twoBodyStationaryResLeadDot m α x =
      dotSign α *
        (∑ s : BranchSign, dqd.couplingY m α s *
          Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) * x)) *
        heavisideHalf x := rfl

private lemma twoBodyStationaryResLead_eq
    (dqd : DoubleQuantumDot) (m₁ m₂ : Fin 2) (x₁ x₂ : ℝ) :
    dqd.twoBodyStationaryResLead m₁ m₂ x₁ x₂ =
      Complex.I * ∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign,
        dotSign α * (Equiv.Perm.sign Q : ℂ) * dqd.v (![m₁, m₂] (Q 0)) α *
          dqd.couplingY (![m₁, m₂] (Q 1)) α s *
          Complex.exp (Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) *
            ((![x₁, x₂] (Q 1)) - ![x₁, x₂] (Q 0)) +
            Complex.I * dqd.twoBodyResEnergy * ![x₁, x₂] (Q 0)) *
          heavisideHalf (![x₁, x₂] (Q 1) - ![x₁, x₂] (Q 0)) *
          heavisideHalf (![x₁, x₂] (Q 0)) := rfl

private lemma tendsto_finset_sum_aux {ι α : Type*} (s : Finset ι) {f : ι → α → ℂ}
    {g : ι → ℂ} {l : Filter α} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    {z₀ : ℂ} (hf : ∀ i ∈ s, ContinuousAt (f i) z₀) :
    ContinuousAt (fun z ↦ ∑ i ∈ s, f i z) z₀ :=
  tendsto_finset_sum_aux s hf

private lemma continuousAt_const_mul {f : ℂ → ℂ} {z₀ : ℂ} (c : ℂ) (hf : ContinuousAt f z₀) :
    ContinuousAt (fun z ↦ c * f z) z₀ :=
  continuousAt_const.mul hf

private lemma mul_I_triple_sum (c : ℂ) (f : Equiv.Perm (Fin 2) → Fin 2 → BranchSign → ℂ) :
    c * (Complex.I * ∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign, f Q α s) =
      Complex.I * ∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign, c * f Q α s := by
  rw [← mul_assoc, mul_comm c Complex.I, mul_assoc, Finset.mul_sum]
  refine congrArg (Complex.I * ·) (Finset.sum_congr rfl fun Q _ ↦ ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ by rw [Finset.mul_sum]

private lemma sum_perm_fin2_pair {M : Type*} [AddCommMonoid M] (a b : M) (P : Equiv.Perm (Fin 2)) :
    ![a, b] (P 0) + ![a, b] (P 1) = a + b := by
  have hne : P 1 ≠ P 0 := P.injective.ne (by decide)
  rcases Fin.exists_fin_two.mp ⟨P 0, rfl⟩ with h0 | h0 <;>
    rcases Fin.exists_fin_two.mp ⟨P 1, rfl⟩ with h1 | h1
  · exact absurd (h1.trans h0.symm) hne
  · simp [h0, h1]
  · simp [h0, h1, add_comm]
  · exact absurd (h1.trans h0.symm) hne

private lemma exp_sum_perm_fin2_mul (k₁ k₂ t : ℝ) (P : Equiv.Perm (Fin 2)) :
    Complex.exp (Complex.I * ((k₁ : ℂ) + k₂) * (t : ℂ)) =
      Complex.exp (Complex.I * (![k₁, k₂] (P 0) : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (![k₁, k₂] (P 1) : ℂ) * (t : ℂ)) := by
  have hsum : (![k₁, k₂] (P 0) : ℂ) + (![k₁, k₂] (P 1) : ℂ) = (k₁ : ℂ) + k₂ := by
    exact_mod_cast sum_perm_fin2_pair k₁ k₂ P
  rw [← Complex.exp_add]
  congr 1
  linear_combination Complex.I * (t : ℂ) * hsum.symm

private lemma tendsto_cexp_shift_sub_atTop (a b : ℂ) (x : ℝ)
    (h : 0 < (Complex.I * (a - b)).re) :
    Filter.Tendsto
      (fun t : ℝ ↦
        Complex.exp (Complex.I * b * (t : ℂ)) * Complex.exp (Complex.I * a * ((x : ℂ) - t)))
      Filter.atTop (nhds 0) := by
  have hlim := (tendsto_cexp_neg_re_mul_atTop h).const_mul (Complex.exp (Complex.I * a * (x : ℂ)))
  rw [mul_zero] at hlim
  refine hlim.congr fun t ↦ ?_
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

private lemma continuousAt_oneElectronStationaryDot_vec
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) {k₁ : ℂ}
    (hk₁ : ∀ s : BranchSign, k₁ ≠ dqd.oneBodyResEnergy s)
    (hk₂ : ∀ s : BranchSign, dqd.twoBodyResEnergy - k₁ ≠ dqd.oneBodyResEnergy s)
    (j α : Fin 2) :
    ContinuousAt
      (fun E : ℂ ↦ dqd.oneElectronStationaryDot (![l₁, l₂] j) α (![k₁, E - k₁] j))
      dqd.twoBodyResEnergy := by
  have hparam : ∀ (l : Fin 2) {f : ℂ → ℂ}, ContinuousAt f dqd.twoBodyResEnergy →
      (∀ s : BranchSign, f dqd.twoBodyResEnergy ≠ dqd.oneBodyResEnergy s) →
      ContinuousAt (fun E ↦ dqd.oneElectronStationaryDot l α (f E)) dqd.twoBodyResEnergy := by
    intro l f hf hpole
    have hden : (f dqd.twoBodyResEnergy - dqd.oneBodyResEnergy .pos) *
        (f dqd.twoBodyResEnergy - dqd.oneBodyResEnergy .neg) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (hpole .pos)) (sub_ne_zero.mpr (hpole .neg))
    simp_rw [oneElectronStationaryDot_eq]
    exact continuousAt_const.mul (ContinuousAt.div
      ((((hf.sub continuousAt_const).add continuousAt_const).mul continuousAt_const).add
        continuousAt_const)
      ((hf.sub continuousAt_const).mul (hf.sub continuousAt_const)) hden)
  fin_cases j
  · exact hparam l₁ continuousAt_const hk₁
  · exact hparam l₂ (continuousAt_id.sub continuousAt_const) hk₂

private lemma continuousAt_oneElectronStationaryLeadComplex_vec
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) {k₁ : ℂ}
    (hk₁ : ∀ s : BranchSign, k₁ ≠ dqd.oneBodyResEnergy s)
    (hk₂ : ∀ s : BranchSign, dqd.twoBodyResEnergy - k₁ ≠ dqd.oneBodyResEnergy s)
    (j m : Fin 2) (x : ℝ) :
    ContinuousAt
      (fun E : ℂ ↦ dqd.oneElectronStationaryLeadComplex (![l₁, l₂] j) m (![k₁, E - k₁] j) x)
      dqd.twoBodyResEnergy := by
  have hk_cont : ContinuousAt (fun E : ℂ ↦ ![k₁, E - k₁] j) dqd.twoBodyResEnergy := by
    fin_cases j
    · exact continuousAt_const
    · exact continuousAt_id.sub continuousAt_const
  have hsum := continuousAt_finset_sum_aux Finset.univ fun α _ ↦
    continuousAt_const_mul (dqd.v m α)
      (continuousAt_oneElectronStationaryDot_vec dqd l₁ l₂ hk₁ hk₂ j α)
  have hexp : ContinuousAt (fun E : ℂ ↦ Complex.exp (Complex.I * (![k₁, E - k₁] j) * (x : ℂ)))
      dqd.twoBodyResEnergy :=
    Complex.continuous_exp.continuousAt.comp
      ((continuousAt_const.mul hk_cont).mul continuousAt_const)
  simp_rw [oneElectronStationaryLeadComplex_eq]
  exact (continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul hsum))).mul hexp

private lemma tendsto_sub_mul_of_continuousAt {F : ℂ → ℂ} {E₀ : ℂ} (hF : ContinuousAt F E₀) :
    Filter.Tendsto (fun E : ℂ ↦ (E - E₀) * F E) (nhdsWithin E₀ {E₀}ᶜ) (nhds 0) := by
  have hc : ContinuousAt (fun E : ℂ ↦ E - E₀) E₀ := continuousAt_id.sub continuousAt_const
  have hsub : Filter.Tendsto (fun E : ℂ ↦ E - E₀) (nhdsWithin E₀ {E₀}ᶜ) (nhds 0) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  simpa using hsub.mul (hF.tendsto.mono_left nhdsWithin_le_nhds)

private lemma tendsto_cexp_twoBodyPole (c x E₀ k₁ : ℂ) :
    Filter.Tendsto (fun E : ℂ ↦ Complex.exp (c + Complex.I * (k₁ + (E - k₁)) * x))
      (nhdsWithin E₀ {E₀}ᶜ) (nhds (Complex.exp (c + Complex.I * E₀ * x))) := by
  have hc : ContinuousAt (fun E : ℂ ↦ Complex.exp (c + Complex.I * (k₁ + (E - k₁)) * x)) E₀ :=
    Complex.continuous_exp.continuousAt.comp (continuousAt_const.add
      ((continuousAt_const.mul (continuousAt_const.add
        (continuousAt_id.sub continuousAt_const))).mul continuousAt_const))
  simpa [add_sub_cancel] using hc.tendsto.mono_left nhdsWithin_le_nhds

namespace DoubleQuantumDot

/-! ### Section 3.2: Long-time asymptotics $t \to +\infty$ -/

/-- Long-time limit of the interaction amplitude $X_{\alpha, k_1 k_2}^{(\ell_1\ell_2)}(x - t)$:
when $|\mathrm{Re}(\eta)| / 2 < \overline{\Gamma}$, all resonance exponentials decay as
$t \to +\infty$, leaving $Z_{\alpha, k_1 k_2}^{(\ell_1\ell_2)} \e^{\mathrm{i}(k_1 + k_2)x}$. -/
theorem tendsto_twoElectronScatteringCorr_atTop
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (α : Fin 2) (x : ℝ)
    (hdecay : |dqd.eta.re| / 2 < dqd.gammaBar) :
    Filter.Tendsto
      (fun t : ℝ ↦
        Complex.exp (Complex.I * ((k₁ : ℂ) + k₂) * t) *
          dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α (x - t))
      Filter.atTop
      (nhds
        (dqd.twoElectronStationaryZ l₁ l₂ k₁ k₂ α *
          Complex.exp (Complex.I * ((k₁ : ℂ) + k₂) * x))) := by
  set l : Fin 2 → Fin 2 := ![l₁, l₂]
  set k : Fin 2 → ℝ := ![k₁, k₂]
  set E : ℂ := (k₁ : ℂ) + k₂
  have hgamma : 0 < dqd.gammaBar := lt_of_le_of_lt (by positivity) hdecay
  have hER2_lim : Filter.Tendsto (fun t : ℝ ↦ Complex.exp (Complex.I * E * t) *
      Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((x : ℂ) - t))) Filter.atTop (nhds 0) := by
    refine tendsto_cexp_shift_sub_atTop dqd.twoBodyResEnergy E x ?_
    have hre : (Complex.I * (dqd.twoBodyResEnergy - E)).re = 2 * dqd.gammaBar := by
      simp [twoBodyResEnergy_eq, E]
    linarith
  have hEbar_lim : Filter.Tendsto (fun t : ℝ ↦ Complex.exp (Complex.I * E * t) *
      Complex.exp (2 * Complex.I * ((dqd.epsBar : ℂ) - Complex.I * dqd.gammaBar) * ((x : ℂ) - t)))
      Filter.atTop (nhds 0) := by
    refine (tendsto_cexp_shift_sub_atTop (2 * ((dqd.epsBar : ℂ) - Complex.I * dqd.gammaBar)) E x
      ?_).congr fun t ↦ by congr 2; ring
    have hre : (Complex.I * (2 * ((dqd.epsBar : ℂ) - Complex.I * dqd.gammaBar) - E)).re =
        2 * dqd.gammaBar := by simp [E]
    linarith
  have hbranch_lim : ∀ (P : Equiv.Perm (Fin 2)) (s : BranchSign),
      Filter.Tendsto (fun t : ℝ ↦ Complex.exp (Complex.I * E * t) *
        Complex.exp (Complex.I * ((k (P 0) : ℂ) + dqd.oneBodyResEnergy s) * ((x : ℂ) - t)))
        Filter.atTop (nhds 0) := fun P s ↦ by
    refine tendsto_cexp_shift_sub_atTop ((k (P 0) : ℂ) + dqd.oneBodyResEnergy s) E x ?_
    have him := dqd.oneBodyResEnergy_im_neg_of_lt_gammaBar hdecay s
    have hre : (Complex.I * ((k (P 0) : ℂ) + dqd.oneBodyResEnergy s - E)).re =
        -(dqd.oneBodyResEnergy s).im := by simp [E]
    linarith
  set A₁ : Equiv.Perm (Fin 2) → ℂ := fun P ↦
    ((dqd.uPrime : ℂ) / ((k (P 0) : ℂ) + (k (P 1) : ℂ) - dqd.twoBodyResEnergy)) *
      dqd.oneElectronStationaryDot (l (P 0)) α (k (P 0)) *
      dqd.oneElectronStationaryDot (l (P 1)) (otherDot α) (k (P 1))
  set A₂ : Equiv.Perm (Fin 2) → ℂ := fun P ↦
    dqd.oneElectronStationaryDot (l (P 0)) α (k (P 0)) *
      dqd.oneElectronStationaryDot (l (P 1)) (otherDot α) (k (P 1))
  set A₃ : Equiv.Perm (Fin 2) → Fin 2 → BranchSign → ℂ := fun P β s ↦
    dotSign α * dotSign β *
      ((Complex.I * dqd.conjCouplingY (l (P 0)) (otherDot β) s.flip * (dqd.uPrime : ℂ)) /
        (((k (P 0) : ℂ) - dqd.oneBodyResEnergy s.flip) *
          ((k (P 0) : ℂ) - dqd.oneBodyResEnergy s.flip - (dqd.uPrime : ℂ)))) *
      dqd.oneElectronStationaryDot (l (P 1)) β (k (P 1))
  have hsum_lim := tendsto_finset_sum_aux Finset.univ fun (P : Equiv.Perm (Fin 2)) _ ↦ by
    have h1 : Filter.Tendsto (fun t : ℝ ↦ A₁ P * (Complex.exp (Complex.I * E * x) -
        Complex.exp (Complex.I * E * t) *
          Complex.exp (Complex.I * dqd.twoBodyResEnergy * ((x : ℂ) - t))))
        Filter.atTop (nhds (A₁ P * Complex.exp (Complex.I * E * x))) := by
      simpa using (tendsto_const_nhds.sub hER2_lim).const_mul (A₁ P)
    have h2 := (hEbar_lim.sub hER2_lim).const_mul (A₂ P)
    have h3 := (tendsto_finset_sum_aux Finset.univ fun β _ ↦
      tendsto_finset_sum_aux Finset.univ fun s _ ↦
        ((hbranch_lim P s).sub hER2_lim).const_mul (A₃ P β s)).const_mul
      (1 / (Real.sqrt (2 * Real.pi) : ℂ))
    exact ((h1.sub h2).add h3).const_mul (Equiv.Perm.sign P : ℂ)
  have htarget :
      (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
        ((A₁ P * Complex.exp (Complex.I * E * x) - A₂ P * (0 - 0)) +
          (1 / (Real.sqrt (2 * Real.pi) : ℂ)) *
            ∑ β : Fin 2, ∑ s : BranchSign, A₃ P β s * (0 - 0))) =
      dqd.twoElectronStationaryZ l₁ l₂ k₁ k₂ α * Complex.exp (Complex.I * E * x) := by
    simp only [sub_self, mul_zero, Finset.sum_const_zero, sub_zero, add_zero, ← mul_assoc,
      ← Finset.sum_mul, ← twoElectronStationaryZComplex_ofReal]
    congr 1
    have hcast : ∀ i : Fin 2, (k i : ℂ) = ![(k₁ : ℂ), (k₂ : ℂ)] i := fun i ↦ by fin_cases i <;> rfl
    simp_rw [A₁, hcast]
    simpa [mul_assoc] using dqd.twoElectronStationaryZComplex_eq_sum_perm l₁ l₂ k₁ k₂ α
  rw [htarget] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop x] with t ht
  have htx : 0 < -(x - t) := by linarith
  simp only [twoElectronScatteringCorr_eq, heavisideZero_pos htx, Complex.ofReal_one, one_mul,
    Complex.ofReal_sub]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hexpP : Complex.exp (Complex.I * E * t) *
      Complex.exp (Complex.I * ((k (P 0) : ℂ) + (k (P 1) : ℂ)) * ((x : ℂ) - t)) =
      Complex.exp (Complex.I * E * x) := by
    have hkp : (k (P 0) : ℂ) + (k (P 1) : ℂ) = E := by
      dsimp only [k, E]; exact_mod_cast sum_perm_fin2_pair k₁ k₂ P
    rw [hkp, ← Complex.exp_add]
    congr 1; ring
  dsimp only [A₁, A₂, A₃, l, k] at hexpP ⊢
  rw [← hexpP]
  set Et : ℂ := Complex.exp (Complex.I * E * t)
  simp only [mul_add, mul_sub, mul_assoc, sum_fin2, sum_branchSign]
  ring

/-- Long-time convergence of the time-evolving two-lead scattering wavefunction
$\e^{\mathrm{i}(k_1 + k_2)t} g_{m_1 m_2, k_1 k_2}^{(\ell_1\ell_2)}(x_1, x_2, t) \to
g_{m_1 m_2, k_1 k_2}^{(\ell_1\ell_2)}(x_1, x_2)$ as $t \to +\infty$ for $\eta \neq 0$ and
$|\mathrm{Re}(\eta)| / 2 < \overline{\Gamma}$. -/
theorem tendsto_twoElectronScatteringLead_atTop
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ)
    (m₁ m₂ : Fin 2) (x₁ x₂ : ℝ) (hdecay : |dqd.eta.re| / 2 < dqd.gammaBar) :
    Filter.Tendsto
      (fun t : ℝ ↦
        Complex.exp (Complex.I * ((k₁ : ℂ) + k₂) * t) *
          dqd.twoElectronScatteringLead l₁ l₂ k₁ k₂ m₁ m₂ x₁ x₂ t)
      Filter.atTop
      (nhds (dqd.twoElectronStationaryLead l₁ l₂ m₁ m₂ k₁ k₂ x₁ x₂)) := by
  set l : Fin 2 → Fin 2 := ![l₁, l₂]
  set k : Fin 2 → ℝ := ![k₁, k₂]
  set m : Fin 2 → Fin 2 := ![m₁, m₂]
  set x : Fin 2 → ℝ := ![x₁, x₂]
  have hslater := tendsto_finset_sum_aux Finset.univ fun (P : Equiv.Perm (Fin 2)) _ ↦
    (((dqd.tendsto_oneElectronScatteringLead_atTop hη (l (P 0)) m₁ (k (P 0)) x₁ hdecay).const_mul
      (Equiv.Perm.sign P : ℂ)).mul
      (dqd.tendsto_oneElectronScatteringLead_atTop hη (l (P 1)) m₂ (k (P 1)) x₂ hdecay))
  have hker := (tendsto_finset_sum_aux Finset.univ fun (Q : Equiv.Perm (Fin 2)) _ ↦
    tendsto_finset_sum_aux Finset.univ fun (α : Fin 2) _ ↦
      tendsto_finset_sum_aux Finset.univ fun (s : BranchSign) _ ↦
        ((((dqd.tendsto_twoElectronScatteringCorr_atTop l₁ l₂ k₁ k₂ α (x (Q 1)) hdecay).const_mul
          ((Equiv.Perm.sign Q : ℂ) * dqd.v (m (Q 0)) α * dqd.couplingY (m (Q 1)) α s)).mul_const
          (Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * ((x (Q 1) : ℂ) - x (Q 0))))).mul_const
          (heavisideHalf (x (Q 1) - x (Q 0)) : ℂ)).mul_const
          (heavisideHalf (x (Q 0)) : ℂ)).const_mul Complex.I
  have hlim := hslater.sub hker
  have hcast : ∀ j : Fin 2, (k j : ℂ) = ![(k₁ : ℂ), (k₂ : ℂ)] j := fun j ↦ by fin_cases j <;> rfl
  have htarget :
      (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
        dqd.oneElectronStationaryLead (l (P 0)) m₁ (k (P 0)) x₁ *
        dqd.oneElectronStationaryLead (l (P 1)) m₂ (k (P 1)) x₂) -
      Complex.I * ∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign,
        (Equiv.Perm.sign Q : ℂ) * dqd.v (m (Q 0)) α * dqd.couplingY (m (Q 1)) α s *
          (dqd.twoElectronStationaryZ l₁ l₂ k₁ k₂ α *
            Complex.exp (Complex.I * ((k₁ : ℂ) + k₂) * (x (Q 1) : ℂ))) *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * ((x (Q 1) : ℂ) - x (Q 0))) *
          (heavisideHalf (x (Q 1) - x (Q 0)) : ℂ) * (heavisideHalf (x (Q 0)) : ℂ) =
      dqd.twoElectronStationaryLead l₁ l₂ m₁ m₂ k₁ k₂ x₁ x₂ := by
    simp only [← twoElectronStationaryLeadComplex_ofReal, twoElectronStationaryLeadComplex_eq,
      ← oneElectronStationaryLeadComplex_ofReal, ← twoElectronStationaryZComplex_ofReal, l, m, x]
    simp_rw [hcast]
    congr 1
    refine congrArg (Complex.I * ·) (Finset.sum_congr rfl fun Q _ ↦
      Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_)
    rw [Complex.exp_add]; ring
  rw [htarget] at hlim
  refine hlim.congr fun t ↦ ?_
  simp only [twoElectronScatteringLead_eq, l, k, m, x]
  rw [mul_sub (Complex.exp _)]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [exp_sum_perm_fin2_mul k₁ k₂ t P]; ring
  · rw [mul_I_triple_sum]
    refine congrArg (Complex.I * ·) (Finset.sum_congr rfl fun Q _ ↦
      Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring)

/-- Long-time convergence of the time-evolving mixed lead-dot scattering wavefunction
$\e^{\mathrm{i}(k_1 + k_2)t} e_{m,\alpha, k_1 k_2}^{(\ell_1\ell_2)}(x, t) \to
e_{m,\alpha, k_1 k_2}^{(\ell_1\ell_2)}(x)$ as $t \to +\infty$ for $\eta \neq 0$ and
$|\mathrm{Re}(\eta)| / 2 < \overline{\Gamma}$. -/
theorem tendsto_twoElectronScatteringLeadDot_atTop
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ)
    (m α : Fin 2) (x : ℝ) (hdecay : |dqd.eta.re| / 2 < dqd.gammaBar) :
    Filter.Tendsto
      (fun t : ℝ ↦
        Complex.exp (Complex.I * ((k₁ : ℂ) + k₂) * t) *
          dqd.twoElectronScatteringLeadDot l₁ l₂ k₁ k₂ m α x t)
      Filter.atTop
      (nhds (dqd.twoElectronStationaryLeadDot l₁ l₂ m α k₁ k₂ x)) := by
  set l : Fin 2 → Fin 2 := ![l₁, l₂]
  set k : Fin 2 → ℝ := ![k₁, k₂]
  have hslater := tendsto_finset_sum_aux Finset.univ fun (P : Equiv.Perm (Fin 2)) _ ↦
    (((dqd.tendsto_oneElectronScatteringLead_atTop hη (l (P 0)) m (k (P 0)) x hdecay).const_mul
      (Equiv.Perm.sign P : ℂ)).mul
      (dqd.tendsto_oneElectronScatteringDot_atTop (l (P 1)) (k (P 1)) α hdecay))
  have hker := (tendsto_finset_sum_aux Finset.univ fun (s : BranchSign) _ ↦
    ((dqd.tendsto_twoElectronScatteringCorr_atTop l₁ l₂ k₁ k₂ α x hdecay).const_mul
      (dqd.couplingY m α s)).mul_const
      (Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * (x : ℂ)))).mul_const
      (heavisideHalf x : ℂ)
  have hlim := hslater.sub hker
  have hcast : ∀ j : Fin 2, (k j : ℂ) = ![(k₁ : ℂ), (k₂ : ℂ)] j := fun j ↦ by fin_cases j <;> rfl
  have htarget :
      (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
        dqd.oneElectronStationaryLead (l (P 0)) m (k (P 0)) x *
        dqd.oneElectronStationaryDot (l (P 1)) α (k (P 1))) -
      (∑ s : BranchSign, dqd.couplingY m α s *
        (dqd.twoElectronStationaryZ l₁ l₂ k₁ k₂ α *
          Complex.exp (Complex.I * ((k₁ : ℂ) + k₂) * (x : ℂ))) *
        Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * (x : ℂ))) *
        (heavisideHalf x : ℂ) =
      dqd.twoElectronStationaryLeadDot l₁ l₂ m α k₁ k₂ x := by
    simp only [← twoElectronStationaryLeadDotComplex_ofReal, twoElectronStationaryLeadDotComplex_eq,
      ← oneElectronStationaryLeadComplex_ofReal, ← twoElectronStationaryZComplex_ofReal, l]
    simp_rw [hcast]
    congr 2
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Complex.exp_add]; ring
  rw [htarget] at hlim
  refine hlim.congr fun t ↦ ?_
  simp only [twoElectronScatteringLeadDot_eq, l, k]
  rw [mul_sub (Complex.exp _)]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [exp_sum_perm_fin2_mul k₁ k₂ t P]; ring
  · rw [← mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ by ring

/-- Long-time convergence of the time-evolving double-occupancy scattering amplitude
$\e^{\mathrm{i}(k_1 + k_2)t} f_{\alpha\beta, k_1 k_2}^{(\ell_1\ell_2)}(t) \to
f_{\alpha\beta, k_1 k_2}^{(\ell_1\ell_2)}$ as $t \to +\infty$ when
$|\mathrm{Re}(\eta)| / 2 < \overline{\Gamma}$. -/
theorem tendsto_twoElectronScatteringDoubleOcc_atTop
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (α β : Fin 2)
    (hdecay : |dqd.eta.re| / 2 < dqd.gammaBar) :
    Filter.Tendsto
      (fun t : ℝ ↦
        Complex.exp (Complex.I * ((k₁ : ℂ) + k₂) * t) *
          dqd.twoElectronScatteringDoubleOcc l₁ l₂ k₁ k₂ α β t)
      Filter.atTop
      (nhds (dqd.twoElectronStationaryDoubleOcc l₁ l₂ α β k₁ k₂)) := by
  by_cases hαβ : α = β
  · subst hαβ
    simp [← twoElectronStationaryDoubleOccComplex_ofReal]
  · set l : Fin 2 → Fin 2 := ![l₁, l₂]
    set k : Fin 2 → ℝ := ![k₁, k₂]
    have hslater := tendsto_finset_sum_aux Finset.univ fun (P : Equiv.Perm (Fin 2)) _ ↦
      (((dqd.tendsto_oneElectronScatteringDot_atTop (l (P 0)) (k (P 0)) α hdecay).const_mul
        (Equiv.Perm.sign P : ℂ)).mul
        (dqd.tendsto_oneElectronScatteringDot_atTop (l (P 1)) (k (P 1)) (otherDot α) hdecay))
    have hcorr : Filter.Tendsto
        (fun t : ℝ ↦ Complex.exp (Complex.I * ((k₁ : ℂ) + k₂) * t) *
          dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α (-t))
        Filter.atTop (nhds (dqd.twoElectronStationaryZComplex l₁ l₂ k₁ k₂ α)) := by
      simpa only [zero_sub, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
        twoElectronStationaryZComplex_ofReal] using
        dqd.tendsto_twoElectronScatteringCorr_atTop l₁ l₂ k₁ k₂ α 0 hdecay
    have hlim := hslater.add hcorr
    have hcast : ∀ j : Fin 2, (k j : ℂ) = ![(k₁ : ℂ), (k₂ : ℂ)] j := fun j ↦ by fin_cases j <;> rfl
    have htarget :
        (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
          dqd.oneElectronStationaryDot (l (P 0)) α (k (P 0)) *
          dqd.oneElectronStationaryDot (l (P 1)) (otherDot α) (k (P 1))) +
        dqd.twoElectronStationaryZComplex l₁ l₂ k₁ k₂ α =
        dqd.twoElectronStationaryDoubleOcc l₁ l₂ α β k₁ k₂ := by
      simp only [← twoElectronStationaryDoubleOccComplex_ofReal,
        twoElectronStationaryDoubleOccComplex_eq, hαβ, ↓reduceIte, l]
      simp_rw [hcast]
    rw [htarget] at hlim
    refine hlim.congr fun t ↦ ?_
    simp only [twoElectronScatteringDoubleOcc_eq, hαβ, ↓reduceIte, l, k]
    rw [mul_add (Complex.exp _)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [exp_sum_perm_fin2_mul k₁ k₂ t P]; ring

/-! ### Appendix A.2: Two-body resonance-pole residue extraction at $E = E_R^{(2)}$ -/

/-- Common residue prefactor
$U' \bigl(e_{0, k_1}^{(\ell_1)} e_{1, E_R^{(2)} - k_1}^{(\ell_2)} -
e_{0, E_R^{(2)} - k_1}^{(\ell_2)} e_{1, k_1}^{(\ell_1)}\bigr)$
multiplying the two-body stationary resonant state when taking the residue of the stationary
two-electron scattering eigenstates at $E = E_R^{(2)}$ with $k_2 = E - k_1$. -/
noncomputable def twoBodyPoleResidueCoeff
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ : ℂ) : ℂ :=
  (dqd.uPrime : ℂ) *
    (dqd.oneElectronStationaryDot l₁ 0 k₁ *
        dqd.oneElectronStationaryDot l₂ 1 (dqd.twoBodyResEnergy - k₁) -
      dqd.oneElectronStationaryDot l₂ 0 (dqd.twoBodyResEnergy - k₁) *
        dqd.oneElectronStationaryDot l₁ 1 k₁)

/-- Defining formula for `DoubleQuantumDot.twoBodyPoleResidueCoeff`. -/
theorem twoBodyPoleResidueCoeff_def
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ : ℂ) :
    dqd.twoBodyPoleResidueCoeff l₁ l₂ k₁ =
      (dqd.uPrime : ℂ) *
        (dqd.oneElectronStationaryDot l₁ 0 k₁ *
            dqd.oneElectronStationaryDot l₂ 1 (dqd.twoBodyResEnergy - k₁) -
          dqd.oneElectronStationaryDot l₂ 0 (dqd.twoBodyResEnergy - k₁) *
            dqd.oneElectronStationaryDot l₁ 1 k₁) :=
  rfl

/-- Residue of the interaction-induced double-occupancy amplitude
$Z_{\alpha, k_1, E - k_1}^{(\ell_1\ell_2)}$ at the two-body resonance pole $E = E_R^{(2)}$,
yielding $(-1)^{\overline{\alpha}}$ times `twoBodyPoleResidueCoeff`. -/
theorem tendsto_sub_mul_twoElectronStationaryZ_at_pole
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ : ℂ) (α : Fin 2)
    (hk₁ : ∀ s : BranchSign, k₁ ≠ dqd.oneBodyResEnergy s)
    (hk₂ : ∀ s : BranchSign, dqd.twoBodyResEnergy - k₁ ≠ dqd.oneBodyResEnergy s) :
    Filter.Tendsto
      (fun E : ℂ ↦
        (E - dqd.twoBodyResEnergy) *
          dqd.twoElectronStationaryZComplex l₁ l₂ k₁ (E - k₁) α)
      (nhdsWithin dqd.twoBodyResEnergy {dqd.twoBodyResEnergy}ᶜ)
      (nhds (dqd.twoBodyPoleResidueCoeff l₁ l₂ k₁ * dotSign (otherDot α))) := by
  set F : ℂ → ℂ := fun E ↦
    (dqd.uPrime : ℂ) *
      (dqd.oneElectronStationaryDot (![l₁, l₂] 0) α (![k₁, E - k₁] 0) *
          dqd.oneElectronStationaryDot (![l₁, l₂] 1) (otherDot α) (![k₁, E - k₁] 1) -
        dqd.oneElectronStationaryDot (![l₁, l₂] 1) α (![k₁, E - k₁] 1) *
          dqd.oneElectronStationaryDot (![l₁, l₂] 0) (otherDot α) (![k₁, E - k₁] 0))
  have hcont : ContinuousAt F dqd.twoBodyResEnergy :=
    continuousAt_const.mul (((continuousAt_oneElectronStationaryDot_vec dqd l₁ l₂
      hk₁ hk₂ 0 α).mul (continuousAt_oneElectronStationaryDot_vec dqd l₁ l₂ hk₁ hk₂ 1
      (otherDot α))).sub ((continuousAt_oneElectronStationaryDot_vec dqd l₁ l₂ hk₁ hk₂ 1 α).mul
      (continuousAt_oneElectronStationaryDot_vec dqd l₁ l₂ hk₁ hk₂ 0 (otherDot α))))
  have hval : F dqd.twoBodyResEnergy =
      dqd.twoBodyPoleResidueCoeff l₁ l₂ k₁ * dotSign (otherDot α) := by
    fin_cases α
    · simp [F, twoBodyPoleResidueCoeff_def]
    · simp [F, twoBodyPoleResidueCoeff_def]; ring
  have hlim : Filter.Tendsto F (nhdsWithin dqd.twoBodyResEnergy {dqd.twoBodyResEnergy}ᶜ)
      (nhds (dqd.twoBodyPoleResidueCoeff l₁ l₂ k₁ * dotSign (otherDot α))) := by
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun E hE ↦ ?_)
  have hne : E - dqd.twoBodyResEnergy ≠ 0 := sub_ne_zero.mpr hE
  have hadd : k₁ + (E - k₁) - dqd.twoBodyResEnergy = E - dqd.twoBodyResEnergy := by ring
  simp only [F, twoElectronStationaryZComplex_eq, Matrix.cons_val_zero, Matrix.cons_val_one, hadd]
  field_simp [hne]

/-- Residue of the stationary double-occupancy scattering amplitude
$f_{\alpha\beta, k_1, E - k_1}^{(\ell_1\ell_2)}$ at the two-body resonance pole $E = E_R^{(2)}$,
recovering $f_{\alpha\beta, R}$ multiplied by `twoBodyPoleResidueCoeff`. -/
theorem tendsto_sub_mul_twoElectronStationaryDoubleOcc_at_pole
    (dqd : DoubleQuantumDot) (l₁ l₂ α β : Fin 2) (k₁ : ℂ)
    (hk₁ : ∀ s : BranchSign, k₁ ≠ dqd.oneBodyResEnergy s)
    (hk₂ : ∀ s : BranchSign, dqd.twoBodyResEnergy - k₁ ≠ dqd.oneBodyResEnergy s) :
    Filter.Tendsto
      (fun E : ℂ ↦
        (E - dqd.twoBodyResEnergy) *
          dqd.twoElectronStationaryDoubleOccComplex l₁ l₂ α β k₁ (E - k₁))
      (nhdsWithin dqd.twoBodyResEnergy {dqd.twoBodyResEnergy}ᶜ)
      (nhds (dqd.twoBodyPoleResidueCoeff l₁ l₂ k₁ * twoBodyStationaryResDoubleOcc α β)) := by
  by_cases hαβ : α = β
  · subst hαβ; simp
  · have hβ : β = otherDot α := by fin_cases α <;> fin_cases β <;> simp at hαβ ⊢
    subst hβ
    have hslater := tendsto_sub_mul_of_continuousAt
      (continuousAt_finset_sum_aux Finset.univ fun (P : Equiv.Perm (Fin 2)) _ ↦
        (continuousAt_const_mul (Equiv.Perm.sign P : ℂ)
          (continuousAt_oneElectronStationaryDot_vec dqd l₁ l₂ hk₁ hk₂ (P 0) α)).mul
          (continuousAt_oneElectronStationaryDot_vec dqd l₁ l₂ hk₁ hk₂ (P 1) (otherDot α)))
    have hlim := hslater.add (dqd.tendsto_sub_mul_twoElectronStationaryZ_at_pole l₁ l₂ k₁ α hk₁ hk₂)
    rw [zero_add, ← twoBodyStationaryResDoubleOcc_otherDot] at hlim
    refine hlim.congr fun E ↦ ?_
    simp [twoElectronStationaryDoubleOccComplex_eq, hαβ, mul_add]

/-- Residue of the stationary mixed lead-dot scattering eigenstate
$e_{m,\alpha, k_1, E - k_1}^{(\ell_1\ell_2)}(x)$ at the two-body resonance pole $E = E_R^{(2)}$,
recovering $e_{m,\alpha, R}(x)$ multiplied by `twoBodyPoleResidueCoeff`. -/
theorem tendsto_sub_mul_twoElectronStationaryLeadDot_at_pole
    (dqd : DoubleQuantumDot) (l₁ l₂ m α : Fin 2) (k₁ : ℂ) (x : ℝ)
    (hk₁ : ∀ s : BranchSign, k₁ ≠ dqd.oneBodyResEnergy s)
    (hk₂ : ∀ s : BranchSign, dqd.twoBodyResEnergy - k₁ ≠ dqd.oneBodyResEnergy s) :
    Filter.Tendsto
      (fun E : ℂ ↦
        (E - dqd.twoBodyResEnergy) *
          dqd.twoElectronStationaryLeadDotComplex l₁ l₂ m α k₁ (E - k₁) x)
      (nhdsWithin dqd.twoBodyResEnergy {dqd.twoBodyResEnergy}ᶜ)
      (nhds (dqd.twoBodyPoleResidueCoeff l₁ l₂ k₁ * dqd.twoBodyStationaryResLeadDot m α x)) := by
  have hslater := tendsto_sub_mul_of_continuousAt
    (continuousAt_finset_sum_aux Finset.univ fun (P : Equiv.Perm (Fin 2)) _ ↦
      (continuousAt_const_mul (Equiv.Perm.sign P : ℂ)
        (continuousAt_oneElectronStationaryLeadComplex_vec dqd l₁ l₂ hk₁ hk₂ (P 0) m x)).mul
        (continuousAt_oneElectronStationaryDot_vec dqd l₁ l₂ hk₁ hk₂ (P 1) α))
  have hker := (tendsto_finset_sum_aux Finset.univ fun (s : BranchSign) _ ↦
    ((dqd.tendsto_sub_mul_twoElectronStationaryZ_at_pole l₁ l₂ k₁ α hk₁ hk₂).const_mul
      (dqd.couplingY m α s)).mul
      (tendsto_cexp_twoBodyPole (-Complex.I * dqd.oneBodyResEnergy s * (x : ℂ)) (x : ℂ)
        dqd.twoBodyResEnergy k₁)).mul_const (heavisideHalf x : ℂ)
  have hlim := hslater.sub hker
  have htarget :
      0 - (∑ s : BranchSign, dqd.couplingY m α s *
        (dqd.twoBodyPoleResidueCoeff l₁ l₂ k₁ * dotSign (otherDot α)) *
        Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * (x : ℂ) +
          Complex.I * dqd.twoBodyResEnergy * (x : ℂ))) * (heavisideHalf x : ℂ) =
      dqd.twoBodyPoleResidueCoeff l₁ l₂ k₁ * dqd.twoBodyStationaryResLeadDot m α x := by
    have hexp_eq : ∀ s : BranchSign,
        -Complex.I * dqd.oneBodyResEnergy s * (x : ℂ) +
          Complex.I * dqd.twoBodyResEnergy * (x : ℂ) =
        Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) * (x : ℂ) := fun s ↦ by
      rw [dqd.twoBodyResEnergy_eq_add_branch s]; ring
    simp only [twoBodyStationaryResLeadDot_eq, dotSign_otherDot, hexp_eq, zero_sub, sum_branchSign]
    ring
  rw [htarget] at hlim
  refine hlim.congr fun E ↦ ?_
  simp only [twoElectronStationaryLeadDotComplex_eq]
  rw [mul_sub (E - dqd.twoBodyResEnergy)]
  congr 1
  rw [← mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ by ring

/-- Residue of the stationary two-lead scattering eigenstate
$g_{m_1 m_2, k_1, E - k_1}^{(\ell_1\ell_2)}(x_1, x_2)$ at the two-body resonance pole
$E = E_R^{(2)}$, recovering $g_{m_1 m_2, R}(x_1, x_2)$ multiplied by `twoBodyPoleResidueCoeff`. -/
theorem tendsto_sub_mul_twoElectronStationaryLead_at_pole
    (dqd : DoubleQuantumDot) (l₁ l₂ m₁ m₂ : Fin 2) (k₁ : ℂ) (x₁ x₂ : ℝ)
    (hk₁ : ∀ s : BranchSign, k₁ ≠ dqd.oneBodyResEnergy s)
    (hk₂ : ∀ s : BranchSign, dqd.twoBodyResEnergy - k₁ ≠ dqd.oneBodyResEnergy s) :
    Filter.Tendsto
      (fun E : ℂ ↦
        (E - dqd.twoBodyResEnergy) *
          dqd.twoElectronStationaryLeadComplex l₁ l₂ m₁ m₂ k₁ (E - k₁) x₁ x₂)
      (nhdsWithin dqd.twoBodyResEnergy {dqd.twoBodyResEnergy}ᶜ)
      (nhds (dqd.twoBodyPoleResidueCoeff l₁ l₂ k₁ * dqd.twoBodyStationaryResLead m₁ m₂ x₁ x₂)) := by
  set m : Fin 2 → Fin 2 := ![m₁, m₂]
  set x : Fin 2 → ℝ := ![x₁, x₂]
  have hslater := tendsto_sub_mul_of_continuousAt
    (continuousAt_finset_sum_aux Finset.univ fun (P : Equiv.Perm (Fin 2)) _ ↦
      (continuousAt_const_mul (Equiv.Perm.sign P : ℂ)
        (continuousAt_oneElectronStationaryLeadComplex_vec dqd l₁ l₂ hk₁ hk₂ (P 0) m₁ x₁)).mul
        (continuousAt_oneElectronStationaryLeadComplex_vec dqd l₁ l₂ hk₁ hk₂ (P 1) m₂ x₂))
  have hker := (tendsto_finset_sum_aux Finset.univ fun (Q : Equiv.Perm (Fin 2)) _ ↦
    tendsto_finset_sum_aux Finset.univ fun (α : Fin 2) _ ↦
      tendsto_finset_sum_aux Finset.univ fun (s : BranchSign) _ ↦
        ((((dqd.tendsto_sub_mul_twoElectronStationaryZ_at_pole l₁ l₂ k₁ α hk₁ hk₂).const_mul
          ((Equiv.Perm.sign Q : ℂ) * dqd.v (m (Q 0)) α * dqd.couplingY (m (Q 1)) α s)).mul
          (tendsto_cexp_twoBodyPole
            (-Complex.I * dqd.oneBodyResEnergy s * ((x (Q 1) : ℂ) - x (Q 0))) (x (Q 1) : ℂ)
            dqd.twoBodyResEnergy k₁)).mul_const
          (heavisideHalf (x (Q 1) - x (Q 0)) : ℂ)).mul_const
          (heavisideHalf (x (Q 0)) : ℂ)).const_mul Complex.I
  have hlim := hslater.sub hker
  have htarget :
      0 - Complex.I * ∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign,
        (Equiv.Perm.sign Q : ℂ) * dqd.v (m (Q 0)) α * dqd.couplingY (m (Q 1)) α s *
          (dqd.twoBodyPoleResidueCoeff l₁ l₂ k₁ * dotSign (otherDot α)) *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * ((x (Q 1) : ℂ) - x (Q 0)) +
            Complex.I * dqd.twoBodyResEnergy * (x (Q 1) : ℂ)) *
          (heavisideHalf (x (Q 1) - x (Q 0)) : ℂ) * (heavisideHalf (x (Q 0)) : ℂ) =
      dqd.twoBodyPoleResidueCoeff l₁ l₂ k₁ * dqd.twoBodyStationaryResLead m₁ m₂ x₁ x₂ := by
    have hexp_eq : ∀ (Q : Equiv.Perm (Fin 2)) (s : BranchSign),
        -Complex.I * dqd.oneBodyResEnergy s * ((x (Q 1) : ℂ) - x (Q 0)) +
          Complex.I * dqd.twoBodyResEnergy * (x (Q 1) : ℂ) =
        Complex.I * ((dqd.uPrime : ℂ) + dqd.oneBodyResEnergy s.flip) *
          ((x (Q 1) : ℂ) - x (Q 0)) + Complex.I * dqd.twoBodyResEnergy * (x (Q 0) : ℂ) := by
      intro Q s; rw [dqd.twoBodyResEnergy_eq_add_branch s]; ring
    simp only [twoBodyStationaryResLead_eq, m, x]
    rw [zero_sub, mul_I_triple_sum, ← mul_neg]
    refine congrArg (Complex.I * ·) ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hexp_eq Q s, dotSign_otherDot]; ring
  rw [htarget] at hlim
  refine hlim.congr fun E ↦ ?_
  simp only [twoElectronStationaryLeadComplex_eq, m, x]
  rw [mul_sub, mul_I_triple_sum]
  congr 1
  refine congrArg (Complex.I * ·) (Finset.sum_congr rfl fun Q _ ↦
    Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring)

end DoubleQuantumDot

/-! ### Non-vacuity witnesses for two-body pole residue extraction -/

/-- On `parallelDQD 1 (1 / 2) 1` at incoming channels $\ell_1 = \ell_2 = 0$ and wavenumber
$k_1 = 0$, both pole non-coincidence hypotheses hold and `twoBodyPoleResidueCoeff 0 0 0 ≠ 0`. -/
theorem parallelDQD_twoBodyPoleResidueCoeff_ne_zero :
    let dqd := parallelDQD 1 (1 / 2) 1
    (∀ s : BranchSign, (0 : ℂ) ≠ dqd.oneBodyResEnergy s) ∧
      (∀ s : BranchSign, dqd.twoBodyResEnergy - 0 ≠ dqd.oneBodyResEnergy s) ∧
      dqd.twoBodyPoleResidueCoeff 0 0 0 ≠ 0 := by
  dsimp only
  set dqd := parallelDQD 1 (1 / 2) 1
  have hdecay : |dqd.eta.re| / 2 < dqd.gammaBar :=
    parallelDQD_strict_decay 1 (1 / 2) 1 one_ne_zero (by norm_num)
  have heps0 : dqd.epsD 0 = 1 / 2 := rfl
  have heps1 : dqd.epsD 1 = -(1 / 2) := rfl
  have hu : dqd.uPrime = 1 := rfl
  have hvp : dqd.vPrime = 0 := rfl
  have hv : ∀ m α : Fin 2, dqd.v m α = 1 := fun _ _ ↦ rfl
  have hepsBar : dqd.epsBar = 0 := by
    rw [dqd.epsBar_eq_alpha 0, otherDot_zero, heps0, heps1]; ring
  have hgammaBar : dqd.gammaBar = 1 := by rw [parallelDQD_gammaBar]; norm_num
  have hER2 : dqd.twoBodyResEnergy = 1 - 2 * Complex.I := by
    rw [twoBodyResEnergy_eq, hepsBar, hgammaBar, hu]; simp
  have heta : dqd.eta = (2 * Real.sqrt (1 ^ 4 - (1 / 2 : ℝ) ^ 2) : ℂ) :=
    parallelDQD_eta_of_le 1 (1 / 2) 1 (by norm_num)
  have hk₁ : ∀ s : BranchSign, (0 : ℂ) ≠ dqd.oneBodyResEnergy s := fun s ↦ by
    simpa using (dqd.oneBodyResEnergy_ne_of_lt_gammaBar s 0 hdecay).symm
  have hk₂ : ∀ s : BranchSign, dqd.twoBodyResEnergy - 0 ≠ dqd.oneBodyResEnergy s := by
    intro s heq
    have hre := congr_arg Complex.re heq
    have hre1 : (dqd.twoBodyResEnergy - 0).re = 1 := by rw [sub_zero, hER2]; norm_num
    have hre2 : (dqd.oneBodyResEnergy s).re = 0 := by
      cases s <;> simp [oneBodyResEnergy_eq, hepsBar, hgammaBar, heta, div_eq_mul_inv]
    linarith
  refine ⟨hk₁, hk₂, ?_⟩
  set D₀ : ℂ := ((0 : ℂ) - dqd.oneBodyResEnergy .pos) * ((0 : ℂ) - dqd.oneBodyResEnergy .neg)
  set D₂ : ℂ := (dqd.twoBodyResEnergy - 0 - dqd.oneBodyResEnergy .pos) *
    (dqd.twoBodyResEnergy - 0 - dqd.oneBodyResEnergy .neg)
  have hD₀ : D₀ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (hk₁ .pos)) (sub_ne_zero.mpr (hk₁ .neg))
  have hD₂ : D₂ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (hk₂ .pos)) (sub_ne_zero.mpr (hk₂ .neg))
  have hpi : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  have hg : ∀ α β : Fin 2, dqd.gamma α β = 1 := fun α β ↦ by
    simpa [dqd] using parallelDQD_gamma 1 (1 / 2) 1 α β
  have hdot0 : ∀ k : ℂ, dqd.oneElectronStationaryDot 0 0 k =
      (1 / (Real.sqrt (2 * Real.pi) : ℂ)) *
        ((k + (1 / 2 : ℂ)) /
          ((k - dqd.oneBodyResEnergy .pos) * (k - dqd.oneBodyResEnergy .neg))) := fun k ↦ by
    rw [oneElectronStationaryDot_eq, otherDot_zero, dqd.vPrimeDot_zero, hvp, heps1, hv, hv, hg, hg]
    push_cast; simp only [star_one]; congr 2; ring
  have hdot1 : ∀ k : ℂ, dqd.oneElectronStationaryDot 0 1 k =
      (1 / (Real.sqrt (2 * Real.pi) : ℂ)) *
        ((k - (1 / 2 : ℂ)) /
          ((k - dqd.oneBodyResEnergy .pos) * (k - dqd.oneBodyResEnergy .neg))) := fun k ↦ by
    rw [oneElectronStationaryDot_eq, otherDot_one, dqd.vPrimeDot_one, hvp, heps0, hv, hv, hg, hg]
    push_cast; simp only [star_zero, star_one]; congr 2; ring
  have hval : dqd.twoBodyPoleResidueCoeff 0 0 0 =
      (dqd.twoBodyResEnergy - 0) / ((Real.sqrt (2 * Real.pi) : ℂ) ^ 2 * (D₀ * D₂)) := by
    rw [DoubleQuantumDot.twoBodyPoleResidueCoeff_def, hu, Complex.ofReal_one, one_mul, hdot0 0,
      hdot1 (dqd.twoBodyResEnergy - 0), hdot0 (dqd.twoBodyResEnergy - 0), hdot1 0]
    dsimp only [D₀, D₂]; field_simp [hpi, hD₀, hD₂]; ring
  rw [hval]
  refine div_ne_zero ?_ (mul_ne_zero (pow_ne_zero 2 hpi) (mul_ne_zero hD₀ hD₂))
  rw [sub_zero, hER2]
  intro h0
  have hre := congr_arg Complex.re h0
  norm_num at hre

/-- Intended-domain non-vacuity witness: `parallelDQD 1 (1 / 2) 1` satisfies $\eta \neq 0$,
$|\mathrm{Re}(\eta)| / 2 < \overline{\Gamma}$, and all two-body pole non-coincidence hypotheses at
$(\ell_1, \ell_2, k_1) = (0, 0, 0)$ with `twoBodyPoleResidueCoeff 0 0 0 ≠ 0`. -/
theorem exists_parallelDQD_nonzero_twoBodyPoleResidueCoeff :
    ∃ (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ : ℂ),
      dqd.IsParallel ∧
      dqd.eta ≠ 0 ∧
      |dqd.eta.re| / 2 < dqd.gammaBar ∧
      (∀ s : BranchSign, k₁ ≠ dqd.oneBodyResEnergy s) ∧
      (∀ s : BranchSign, dqd.twoBodyResEnergy - k₁ ≠ dqd.oneBodyResEnergy s) ∧
      dqd.twoBodyPoleResidueCoeff l₁ l₂ k₁ ≠ 0 := by
  obtain ⟨hk₁, hk₂, hres⟩ := parallelDQD_twoBodyPoleResidueCoeff_ne_zero
  refine ⟨parallelDQD 1 (1 / 2) 1, 0, 0, 0, parallelDQD_isParallel 1 (1 / 2) 1, ?_,
    parallelDQD_strict_decay 1 (1 / 2) 1 one_ne_zero (by norm_num), hk₁, hk₂, hres⟩
  intro h
  have heq := (parallelDQD_eta_eq_zero_iff 1 (1 / 2) 1).mp h
  norm_num at heq

end Papers.arxiv_2403_10251
