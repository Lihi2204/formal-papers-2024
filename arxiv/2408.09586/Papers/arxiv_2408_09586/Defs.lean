module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua M. Siktar, "Existence of Solutions
   for Fractional Optimal Control Problems with Superlinear-subcritical Controls",
   arXiv:2408.09586, https://arxiv.org/abs/2408.09586. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.CylinderMorrey
public import PaperLib.Analysis.Sobolev.GagliardoWsp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Section 2 Definitions, Function Spaces, and Control Problems (`arXiv:2408.09586v2`)

Foundational notation, function spaces, admissible control sets, energy functionals, Fréchet
derivatives, cost functionals, and admissible state-control sets of Section 2 (Subsections 2.1–2.2)
of Joshua M. Siktar, *Existence of Solutions for Fractional Optimal Control Problems with
Superlinear-subcritical Controls* (`arXiv:2408.09586v2`), under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_09586

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval NNReal Topology

/-! ### 1. Nonlocal Cylinder, Critical Exponents, Kernels, and Nonlocal Operator -/

section Kernels

/-- The nonlocal interaction domain `Q := (Ω × ℝ^n) ∪ (ℝ^n × Ω)`. -/
@[expose] def nonlocalCylinder {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  (Ω ×ˢ Set.univ) ∪ (Set.univ ×ˢ Ω)

theorem nonlocalCylinder_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    nonlocalCylinder Ω = (Ω ×ˢ Set.univ) ∪ (Set.univ ×ˢ Ω) := rfl

@[simp, grind =]
theorem mem_nonlocalCylinder {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    z ∈ nonlocalCylinder Ω ↔ z.1 ∈ Ω ∨ z.2 ∈ Ω := by simp [nonlocalCylinder]

theorem nonlocalCylinder_eq_compl {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    nonlocalCylinder Ω = (Ωᶜ ×ˢ Ωᶜ)ᶜ := by ext z; simp [or_iff_not_imp_left]

/-- Critical fractional Sobolev exponent `2^*_s := 2n / (n - 2s)`. -/
@[expose] def sobolevCritFrac (n : ℕ) (s : ℝ) : ℝ := 2 * (n : ℝ) / ((n : ℝ) - 2 * s)

theorem sobolevCritFrac_def (n : ℕ) (s : ℝ) :
    sobolevCritFrac n s = 2 * (n : ℝ) / ((n : ℝ) - 2 * s) := rfl

theorem two_lt_sobolevCritFrac {n : ℕ} (hn : 2 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    2 < sobolevCritFrac n s := by
  have hn' : (2 : ℝ) < n := Nat.cast_lt.mpr hn
  rw [sobolevCritFrac_def, lt_div_iff₀ (by linarith)]; linarith

/-- Critical classical Sobolev exponent `2^*_1 := 2n / (n - 2)`. -/
@[expose] def sobolevCritLoc (n : ℕ) : ℝ := 2 * (n : ℝ) / ((n : ℝ) - 2)

theorem sobolevCritLoc_def (n : ℕ) : sobolevCritLoc n = 2 * (n : ℝ) / ((n : ℝ) - 2) := rfl

theorem two_lt_sobolevCritLoc {n : ℕ} (hn : 2 < n) : 2 < sobolevCritLoc n := by
  have hn' : (2 : ℝ) < n := Nat.cast_lt.mpr hn
  rw [sobolevCritLoc_def, lt_div_iff₀ (by linarith)]; linarith

/-- Prototypical fractional Laplacian kernel `K_s(x) = ‖x‖^{-(n + 2s)}`. -/
@[expose] def fractionalKernel (n : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x‖ ^ (-((n : ℝ) + 2 * s))

theorem fractionalKernel_def (n : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fractionalKernel n s x = ‖x‖ ^ (-((n : ℝ) + 2 * s)) := rfl

theorem fractionalKernel_nonneg (n : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ fractionalKernel n s x := Real.rpow_nonneg (norm_nonneg x) _

theorem fractionalKernel_pos {n : ℕ} (s : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < fractionalKernel n s x := Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _

@[simp]
theorem fractionalKernel_neg (n : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fractionalKernel n s (-x) = fractionalKernel n s x := by simp [fractionalKernel_def]

/-- Admissibility assumptions `K1`–`K3` on a nonlocal interaction kernel `K : ℝ^n → ℝ`. -/
structure IsAdmissibleKernel (n : ℕ) (s : ℝ) (K : EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  nonneg : ∀ x ≠ 0, 0 ≤ K x
  integrable_min :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ min (‖x‖ ^ 2) 1 * K x) volume
  lower_bound : ∃ lam : ℝ, 0 < lam ∧ ∀ x ≠ 0, lam * ‖x‖ ^ (-((n : ℝ) + 2 * s)) ≤ K x
  even : ∀ x ≠ 0, K (-x) = K x

@[simp, grind =]
theorem isAdmissibleKernel_iff {n : ℕ} {s : ℝ} {K : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsAdmissibleKernel n s K ↔
      (∀ x ≠ 0, 0 ≤ K x) ∧
        Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ min (‖x‖ ^ 2) 1 * K x) volume ∧
        (∃ lam : ℝ, 0 < lam ∧ ∀ x ≠ 0, lam * ‖x‖ ^ (-((n : ℝ) + 2 * s)) ≤ K x) ∧
        (∀ x ≠ 0, K (-x) = K x) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

theorem IsAdmissibleKernel.pos_of_ne_zero {n : ℕ} {s : ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsAdmissibleKernel n s K)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) : 0 < K x := by
  obtain ⟨lam, hlam, hlb⟩ := hK.lower_bound
  exact lt_of_lt_of_le (mul_pos hlam (fractionalKernel_pos s hx)) (hlb x hx)

/-- The fractional kernel `‖x‖^{-(n + 2s)}` satisfies `IsAdmissibleKernel n s` for `0 < n`
and `0 < s < 1`. -/
theorem isAdmissibleKernel_fractionalKernel {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) : IsAdmissibleKernel n s (fractionalKernel n s) where
  nonneg x _ := fractionalKernel_nonneg n s x
  integrable_min := by
    have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
      rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace, Fintype.card_fin]; exact hn
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp [finrank_euclideanSpace]
    have haesm : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin n) ↦ min (‖x‖ ^ 2) 1 * fractionalKernel n s x) volume :=
      (((continuous_norm.pow 2).min continuous_const).measurable.mul
        (continuous_norm.measurable.pow_const _)).aestronglyMeasurable
    have h0_ae : ∀ᵐ x ∂(volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)), x ≠ 0 :=
      compl_mem_ae_iff.mpr
        (measure_singleton (μ := volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) 0)
    have h_in : IntegrableOn
        (fun x : EuclideanSpace ℝ (Fin n) ↦ min (‖x‖ ^ 2) 1 * fractionalKernel n s x)
        (closedBall 0 1) volume := by
      have hlt : ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖(0 : EuclideanSpace ℝ (Fin n)) - x‖ₑ ^ ((2 : ℝ) - ((n : ℝ) + 2 * s)) ∂volume < ⊤ := by
        rw [TauCeti.setLIntegral_closedBall_enorm_sub_rpow (by rw [hfin]; linarith) zero_le_one 0]
        exact ENNReal.ofReal_lt_top
      have hdom : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖(0 : EuclideanSpace ℝ (Fin n)) - x‖ ^ ((2 : ℝ) - ((n : ℝ) + 2 * s)))
          (closedBall 0 1) volume := by
        refine ⟨((continuous_const.sub continuous_id).norm.measurable.pow_const
          _).aestronglyMeasurable, (lintegral_congr_ae ?_).trans_lt hlt⟩
        filter_upwards [h0_ae] with x hx
        have hx0 : 0 < ‖(0 : EuclideanSpace ℝ (Fin n)) - x‖ := by
          simpa [sub_eq_add_neg] using norm_pos_iff.mpr hx
        rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _),
          ← ofReal_norm, ← ENNReal.ofReal_rpow_of_pos hx0]
      refine hdom.mono' haesm.restrict ?_
      filter_upwards [h0_ae] with x hx0
      rw [Real.norm_of_nonneg (mul_nonneg (le_min (sq_nonneg _) zero_le_one)
        (fractionalKernel_nonneg n s x)), zero_sub, norm_neg, fractionalKernel_def]
      calc min (‖x‖ ^ 2) 1 * ‖x‖ ^ (-((n : ℝ) + 2 * s))
          ≤ ‖x‖ ^ 2 * ‖x‖ ^ (-((n : ℝ) + 2 * s)) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (norm_nonneg x) _)
        _ = ‖x‖ ^ ((2 : ℝ) - ((n : ℝ) + 2 * s)) := by
            rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add (norm_pos_iff.mpr hx0)]; congr 1
    have h_out : IntegrableOn
        (fun x : EuclideanSpace ℝ (Fin n) ↦ min (‖x‖ ^ 2) 1 * fractionalKernel n s x)
        (closedBall 0 1)ᶜ volume := by
      have hdom : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ (-((n : ℝ) + 2 * s)))
          (closedBall 0 1)ᶜ volume := by
        rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff zero_lt_one, hfin]; linarith
      refine hdom.mono' haesm.restrict ?_
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with x _
      rw [Real.norm_of_nonneg (mul_nonneg (le_min (sq_nonneg _) zero_le_one)
        (fractionalKernel_nonneg n s x)), fractionalKernel_def]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg x) _) (min_le_right _ _)
    rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)]
    exact h_in.union h_out
  lower_bound := ⟨1, zero_lt_one, fun x _ ↦ by simp [fractionalKernel_def]⟩
  even x _ := fractionalKernel_neg n s x

/-- Pointwise nonlocal operator
`ℒ_K u(x) := (1 / 2) ∫_{ℝ^n} (u(x + y) + u(x - y) - 2 u(x)) K(y) dy`. -/
@[expose] def nonlocalOperator {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ∫ y : EuclideanSpace ℝ (Fin n), (u (x + y) + u (x - y) - 2 * u x) * K y

theorem nonlocalOperator_def {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    nonlocalOperator K u x =
      (1 / 2 : ℝ) * ∫ y : EuclideanSpace ℝ (Fin n),
        (u (x + y) + u (x - y) - 2 * u x) * K y := rfl

@[simp]
theorem nonlocalOperator_zero {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : nonlocalOperator K 0 x = 0 := by simp [nonlocalOperator_def]

end Kernels

/-! ### 2. Fractional Sobolev Spaces and Kernel Spaces -/

section FractionalAndKernelSpaces

/-- Fractional Gagliardo seminorm `[u]_{H^s(Ω)}` for `p = 2`. -/
@[expose] def hsSeminorm {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ := TauCeti.gagliardoSeminorm 2 s Ω u

theorem hsSeminorm_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : hsSeminorm Ω s u = TauCeti.gagliardoSeminorm 2 s Ω u := rfl

/-- Fractional Sobolev norm `‖u‖_{H^s(Ω)} := ‖u‖_{L^2(Ω)} + [u]_{H^s(Ω)}`. -/
@[expose] def hsNorm {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (eLpNorm u 2 (volume.restrict Ω)).toReal + hsSeminorm Ω s u

theorem hsNorm_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    hsNorm Ω s u = (eLpNorm u 2 (volume.restrict Ω)).toReal + hsSeminorm Ω s u := rfl

/-- Classical fractional Sobolev space `H^s(Ω)` as a real subspace of `ℝ^n → ℝ`. -/
@[expose] def HsSpace {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (s : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ) where
  carrier := {u | TauCeti.MemWsp 2 s Ω u}
  add_mem' hu hv := hu.add one_le_two hv
  zero_mem' := TauCeti.memWsp_zero zero_lt_two s Ω
  smul_mem' c _ hu := hu.smul zero_le_two c

@[simp, grind =]
theorem mem_hsSpace_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} : u ∈ HsSpace Ω s ↔ TauCeti.MemWsp 2 s Ω u := Iff.rfl

/-- Zero-exterior fractional Sobolev space `\widetilde{H^s}(ℝ^n)` as a real subspace
of `ℝ^n → ℝ`. -/
@[expose] def HsZeroSpace {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (s : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ) where
  carrier := {u | TauCeti.MemWsp 2 s Ω u ∧ ∀ x ∉ Ω, u x = 0}
  add_mem' hu hv := ⟨hu.1.add one_le_two hv.1, fun x hx ↦ by simp [hu.2 x hx, hv.2 x hx]⟩
  zero_mem' := ⟨TauCeti.memWsp_zero zero_lt_two s Ω, fun _ _ ↦ rfl⟩
  smul_mem' c _ hu := ⟨hu.1.smul zero_le_two c, fun x hx ↦ by simp [hu.2 x hx]⟩

@[simp, grind =]
theorem mem_hsZeroSpace_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    u ∈ HsZeroSpace Ω s ↔ TauCeti.MemWsp 2 s Ω u ∧ ∀ x ∉ Ω, u x = 0 := Iff.rfl

/-- Extended-real kernel Gagliardo energy `∬_Q K(x - y) |u(x) - u(y)|^2 dx dy`. -/
@[expose] def kernelGagliardoEnergy {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  ∫⁻ z in nonlocalCylinder Ω,
    ENNReal.ofReal (K (z.1 - z.2)) * ‖u z.1 - u z.2‖ₑ ^ (2 : ℝ) ∂(volume.prod volume)

theorem kernelGagliardoEnergy_def {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    kernelGagliardoEnergy K Ω u =
      ∫⁻ z in nonlocalCylinder Ω,
        ENNReal.ofReal (K (z.1 - z.2)) * ‖u z.1 - u z.2‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) := rfl

/-- Kernel Gagliardo seminorm `[u]_{X(Ω)} := (∬_Q K(x - y) |u(x) - u(y)|^2 dx dy)^{1/2}`. -/
@[expose] def xSeminorm {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (kernelGagliardoEnergy K Ω u).toReal ^ (1 / (2 : ℝ))

theorem xSeminorm_def {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    xSeminorm K Ω u = (kernelGagliardoEnergy K Ω u).toReal ^ (1 / (2 : ℝ)) := rfl

/-- Kernel space norm `‖u‖_{X(Ω)} := ‖u‖_{L^2(Ω)} + [u]_{X(Ω)}`. -/
@[expose] def xNorm {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (eLpNorm u 2 (volume.restrict Ω)).toReal + xSeminorm K Ω u

theorem xNorm_def {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    xNorm K Ω u = (eLpNorm u 2 (volume.restrict Ω)).toReal + xSeminorm K Ω u := rfl

/-- Membership predicate for `X(Ω)`: `u` measurable on `ℝ^n`, `u|_Ω ∈ L^2(Ω)`, and
`kernelGagliardoEnergy K Ω u < ∞`. -/
@[expose] def MemXSpace {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  AEStronglyMeasurable u volume ∧ MemLp u 2 (volume.restrict Ω) ∧
    kernelGagliardoEnergy K Ω u ≠ ⊤

@[simp, grind =]
theorem memXSpace_iff {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemXSpace K Ω u ↔
      AEStronglyMeasurable u volume ∧ MemLp u 2 (volume.restrict Ω) ∧
        kernelGagliardoEnergy K Ω u ≠ ⊤ := Iff.rfl

/-- Kernel function space `X(Ω)` as a real submodule of `ℝ^n → ℝ`. -/
@[expose] def XSpace {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℝ) (hK : Measurable K)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ) where
  carrier := {u | MemXSpace K Ω u}
  add_mem' {u v} hu hv := by
    refine ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, ?_⟩
    have hpt : ∀ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (K (z.1 - z.2)) * ‖(u + v) z.1 - (u + v) z.2‖ₑ ^ (2 : ℝ) ≤
          (4 : ℝ≥0∞) * (ENNReal.ofReal (K (z.1 - z.2)) * ‖u z.1 - u z.2‖ₑ ^ (2 : ℝ) +
            ENNReal.ofReal (K (z.1 - z.2)) * ‖v z.1 - v z.2‖ₑ ^ (2 : ℝ)) := fun z ↦ by
      have hsub : |(u z.1 - u z.2) + (v z.1 - v z.2)| ^ 2 ≤
          4 * (|u z.1 - u z.2| ^ 2 + |v z.1 - v z.2| ^ 2) := by
        rw [sq_abs]; nlinarith [sq_nonneg (u z.1 - u z.2 - (v z.1 - v z.2)),
          sq_abs (u z.1 - u z.2), sq_abs (v z.1 - v z.2)]
      have he : ‖(u + v) z.1 - (u + v) z.2‖ₑ ^ (2 : ℝ) ≤
          (4 : ℝ≥0∞) * (‖u z.1 - u z.2‖ₑ ^ (2 : ℝ) + ‖v z.1 - v z.2‖ₑ ^ (2 : ℝ)) := by
        have hrew : (u + v) z.1 - (u + v) z.2 = (u z.1 - u z.2) + (v z.1 - v z.2) := by
          simp only [Pi.add_apply]; ring
        rw [hrew]; simp only [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
        have h4 : ENNReal.ofReal (|u z.1 - u z.2 + (v z.1 - v z.2)| ^ 2) ≤
            ENNReal.ofReal 4 * ENNReal.ofReal (|u z.1 - u z.2| ^ 2 + |v z.1 - v z.2| ^ 2) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal hsub
        simpa using h4
      calc ENNReal.ofReal (K (z.1 - z.2)) * ‖(u + v) z.1 - (u + v) z.2‖ₑ ^ (2 : ℝ)
          ≤ ENNReal.ofReal (K (z.1 - z.2)) *
              ((4 : ℝ≥0∞) * (‖u z.1 - u z.2‖ₑ ^ (2 : ℝ) + ‖v z.1 - v z.2‖ₑ ^ (2 : ℝ))) :=
            mul_le_mul_right he _
        _ = _ := by ring
    have haemu : AEMeasurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (K (z.1 - z.2)) * ‖u z.1 - u z.2‖ₑ ^ (2 : ℝ))
        ((volume.prod volume).restrict (nonlocalCylinder Ω)) := by
      refine ((ENNReal.measurable_ofReal.comp
        (hK.comp (measurable_fst.sub measurable_snd))).aemeasurable.mul ?_).mono_measure
        Measure.restrict_le_self
      exact (((hu.1.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
        (hu.1.aemeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)).eNorm).pow_const 2
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)
      (ENNReal.add_ne_top.mpr ⟨hu.2.2, hv.2.2⟩)) ?_
    calc kernelGagliardoEnergy K Ω (u + v)
        ≤ ∫⁻ z in nonlocalCylinder Ω,
            (4 : ℝ≥0∞) * (ENNReal.ofReal (K (z.1 - z.2)) * ‖u z.1 - u z.2‖ₑ ^ (2 : ℝ) +
              ENNReal.ofReal (K (z.1 - z.2)) * ‖v z.1 - v z.2‖ₑ ^ (2 : ℝ))
            ∂(volume.prod volume) := lintegral_mono hpt
      _ = (4 : ℝ≥0∞) * (kernelGagliardoEnergy K Ω u + kernelGagliardoEnergy K Ω v) := by
          rw [lintegral_const_mul' (4 : ℝ≥0∞) _ (by norm_num),
            lintegral_add_left' haemu _, kernelGagliardoEnergy_def, kernelGagliardoEnergy_def]
  zero_mem' := ⟨aestronglyMeasurable_zero, MemLp.zero, by simp [kernelGagliardoEnergy_def]⟩
  smul_mem' c u hu := by
    refine ⟨hu.1.const_smul c, hu.2.1.const_smul c, ?_⟩
    have hc : ‖c‖ₑ ^ (2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg zero_le_two eNorm_lt_top.ne
    have hcongr : kernelGagliardoEnergy K Ω (c • u) =
        ‖c‖ₑ ^ (2 : ℝ) * kernelGagliardoEnergy K Ω u := by
      rw [kernelGagliardoEnergy_def, kernelGagliardoEnergy_def, ← lintegral_const_mul' _ _ hc]
      refine lintegral_congr fun z ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, eNorm_mul,
        ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]; ring
    rw [hcongr]; exact ENNReal.mul_ne_top hc hu.2.2

@[simp, grind =]
theorem mem_xSpace_iff {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℝ} {hK : Measurable K}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    u ∈ XSpace K hK Ω ↔ MemXSpace K Ω u := Iff.rfl

/-- Zero-exterior kernel space `\widetilde{X}(ℝ^n)` as a real Hilbert space of `L^2`-equivalence
classes vanishing a.e. outside `Ω` with square-integrable weighted increments
`√K(x - y)(u(x) - u(y))` on `ℝ^{2n}`. -/
structure XZeroSpace {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) → ℝ) where
  /-- The underlying `L^2(ℝ^n)` equivalence class of the function. -/
  val : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))
  /-- The `L^2(ℝ^{2n})` equivalence class of weighted increments `√K(x - y)(u(x) - u(y))`. -/
  diff : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod
    (volume : Measure (EuclideanSpace ℝ (Fin n))))
  ae_zero_compl : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ωᶜ, val x = 0
  diff_ae : diff =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin n))).prod
    (volume : Measure (EuclideanSpace ℝ (Fin n)))]
    fun z ↦ Real.sqrt (K (z.1 - z.2)) * (val z.1 - val z.2)

theorem XZeroSpace.ext {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} {u v : XZeroSpace Ω K}
    (hval : u.val = v.val) (hdiff : u.diff = v.diff) : u = v := by
  cases u; cases v; simp only [XZeroSpace.mk.injEq]; exact ⟨hval, hdiff⟩

section XZeroInstances

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {K : EuclideanSpace ℝ (Fin n) → ℝ}

instance : Zero (XZeroSpace Ω K) where
  zero := ⟨0, 0,
    by filter_upwards [ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 (volume : Measure _))] with x hx
       rw [hx, Pi.zero_apply],
    by have h0 := Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))
       filter_upwards [Lp.coeFn_zero ℝ 2 ((volume : Measure _) : Measure (_ × _)),
         Measure.quasiMeasurePreserving_fst.ae h0,
         Measure.quasiMeasurePreserving_snd.ae h0] with z hzd hz1 hz2
       rw [hzd, hz1, hz2]; simp⟩

instance : Add (XZeroSpace Ω K) where
  add u v := ⟨u.val + v.val, u.diff + v.diff,
    by filter_upwards [u.ae_zero_compl, v.ae_zero_compl,
         ae_restrict_of_ae (Lp.coeFn_add u.val v.val)] with x h1 h2 h3
       rw [h3, Pi.add_apply, h1, h2, add_zero],
    by have hadd := Lp.coeFn_add u.val v.val
       filter_upwards [u.diff_ae, v.diff_ae, Lp.coeFn_add u.diff v.diff,
         Measure.quasiMeasurePreserving_fst.ae hadd,
         Measure.quasiMeasurePreserving_snd.ae hadd] with z h1 h2 h3 hz1 hz2
       simp only [Pi.add_apply] at h3 hz1 hz2; rw [h3, h1, h2, hz1, hz2]; ring⟩

instance : Neg (XZeroSpace Ω K) where
  neg u := ⟨-u.val, -u.diff,
    by filter_upwards [u.ae_zero_compl, ae_restrict_of_ae (Lp.coeFn_neg u.val)] with x h1 h2
       rw [h2, Pi.neg_apply, h1, neg_zero],
    by have hneg := Lp.coeFn_neg u.val
       filter_upwards [u.diff_ae, Lp.coeFn_neg u.diff,
         Measure.quasiMeasurePreserving_fst.ae hneg,
         Measure.quasiMeasurePreserving_snd.ae hneg] with z h1 h2 hz1 hz2
       simp only [Pi.neg_apply] at h2 hz1 hz2; rw [h2, h1, hz1, hz2]; ring⟩

instance : Sub (XZeroSpace Ω K) where
  sub u v := ⟨u.val - v.val, u.diff - v.diff,
    by filter_upwards [u.ae_zero_compl, v.ae_zero_compl,
         ae_restrict_of_ae (Lp.coeFn_sub u.val v.val)] with x h1 h2 h3
       rw [h3, Pi.sub_apply, h1, h2, sub_zero],
    by have hsub := Lp.coeFn_sub u.val v.val
       filter_upwards [u.diff_ae, v.diff_ae, Lp.coeFn_sub u.diff v.diff,
         Measure.quasiMeasurePreserving_fst.ae hsub,
         Measure.quasiMeasurePreserving_snd.ae hsub] with z h1 h2 h3 hz1 hz2
       simp only [Pi.sub_apply] at h3 hz1 hz2; rw [h3, h1, h2, hz1, hz2]; ring⟩

instance : SMul ℝ (XZeroSpace Ω K) where
  smul c u := ⟨c • u.val, c • u.diff,
    by filter_upwards [u.ae_zero_compl, ae_restrict_of_ae (Lp.coeFn_smul c u.val)] with x h1 h2
       rw [h2, Pi.smul_apply, h1, smul_zero],
    by have hsm := Lp.coeFn_smul c u.val
       filter_upwards [u.diff_ae, Lp.coeFn_smul c u.diff,
         Measure.quasiMeasurePreserving_fst.ae hsm,
         Measure.quasiMeasurePreserving_snd.ae hsm] with z h1 h2 hz1 hz2
       simp only [Pi.smul_apply, smul_eq_mul] at h2 hz1 hz2; rw [h2, h1, hz1, hz2]; ring⟩

@[simp] theorem XZeroSpace.val_zero : (0 : XZeroSpace Ω K).val = 0 := rfl
@[simp] theorem XZeroSpace.diff_zero : (0 : XZeroSpace Ω K).diff = 0 := rfl
@[simp] theorem XZeroSpace.val_add (u v : XZeroSpace Ω K) : (u + v).val = u.val + v.val := rfl
@[simp] theorem XZeroSpace.diff_add (u v : XZeroSpace Ω K) : (u + v).diff = u.diff + v.diff := rfl
@[simp] theorem XZeroSpace.val_neg (u : XZeroSpace Ω K) : (-u).val = -u.val := rfl
@[simp] theorem XZeroSpace.diff_neg (u : XZeroSpace Ω K) : (-u).diff = -u.diff := rfl
@[simp] theorem XZeroSpace.val_sub (u v : XZeroSpace Ω K) : (u - v).val = u.val - v.val := rfl
@[simp] theorem XZeroSpace.diff_sub (u v : XZeroSpace Ω K) : (u - v).diff = u.diff - v.diff := rfl
@[simp] theorem XZeroSpace.val_smul (c : ℝ) (u : XZeroSpace Ω K) : (c • u).val = c • u.val := rfl
@[simp] theorem XZeroSpace.diff_smul (c : ℝ) (u : XZeroSpace Ω K) : (c • u).diff = c • u.diff := rfl

instance : AddCommGroup (XZeroSpace Ω K) where
  add_assoc _ _ _ := XZeroSpace.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := XZeroSpace.ext (zero_add _) (zero_add _)
  add_zero _ := XZeroSpace.ext (add_zero _) (add_zero _)
  neg_add_cancel _ := XZeroSpace.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := XZeroSpace.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := XZeroSpace.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℝ (XZeroSpace Ω K) where
  one_smul _ := XZeroSpace.ext (one_smul ℝ _) (one_smul ℝ _)
  mul_smul c d _ := XZeroSpace.ext (mul_smul c d _) (mul_smul c d _)
  smul_zero c := XZeroSpace.ext (smul_zero c) (smul_zero c)
  smul_add c _ _ := XZeroSpace.ext (smul_add c _ _) (smul_add c _ _)
  add_smul c d _ := XZeroSpace.ext (add_smul c d _) (add_smul c d _)
  zero_smul _ := XZeroSpace.ext (zero_smul ℝ _) (zero_smul ℝ _)

/-- Bundled `Fact` packaging the Hilbert-space regularity hypotheses on `(n, Ω, K)`. -/
theorem XZeroSpace.fact_hilbert (hn : 0 < n) (hΩ_meas : MeasurableSet Ω) (hΩ : IsBounded Ω)
    {s : ℝ} (hs0 : 0 < s) (hK : IsAdmissibleKernel n s K) :
    Fact (0 < n ∧ MeasurableSet Ω ∧ IsBounded Ω ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K) := ⟨⟨hn, hΩ_meas, hΩ, s, hs0, hK⟩⟩

/-- Nonlocal Poincaré inequality `‖u.val‖_{L^2(ℝ^n)} ≤ C ‖u.diff‖_{L^2(ℝ^{2n})}` on bounded
measurable `Ω`. -/
theorem XZeroSpace.exists_norm_val_le_norm_diff (hn : 0 < n) (hΩ_meas : MeasurableSet Ω)
    (hΩ : IsBounded Ω) {s : ℝ} (hs0 : 0 < s) (hK : IsAdmissibleKernel n s K) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : XZeroSpace Ω K, ‖u.val‖ ≤ C * ‖u.diff‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure E := volume
  have _ : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace, Fintype.card_fin]; exact hn
  obtain ⟨lam, hlam, hlb⟩ := hK.lower_bound
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall 0
  let R₀ : ℝ := max R 0
  have hR₀ : 0 ≤ R₀ := le_max_right R 0
  have hΩR₀ : Ω ⊆ closedBall 0 R₀ := hR.trans (closedBall_subset_closedBall (le_max_left R 0))
  obtain ⟨e₀, he₀⟩ := exists_norm_eq (E := E) (by positivity : 0 ≤ R₀ + 2)
  let B : Set E := ball e₀ 1
  have hB_compl : B ⊆ Ωᶜ := fun y hy hyΩ ↦ by
    have hy1 : ‖y - e₀‖ < 1 := by simpa [B, dist_eq_norm] using hy
    have hy2 : R₀ + 1 < ‖y‖ := by
      have := norm_sub_norm_le e₀ y; rw [norm_sub_rev, he₀] at this; linarith
    have hy3 : ‖y‖ ≤ R₀ := by simpa [mem_closedBall_zero_iff] using hΩR₀ hyΩ
    linarith
  have hB_pos : 0 < μ.real B := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume e₀ one_pos).ne' measure_ball_lt_top.ne
  have _ : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have _ : IsFiniteMeasure (μ.restrict Ω) := isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  let c₀ : ℝ := lam * (2 * R₀ + 3) ^ (-((n : ℝ) + 2 * s))
  have hc₀ : 0 < c₀ := mul_pos hlam (Real.rpow_pos_of_pos (by linarith) _)
  have hL2_sq : ∀ {α : Type} [MeasurableSpace α] (ν : Measure α) (f : Lp ℝ 2 ν),
      ∫ x, f x ^ 2 ∂ν = ‖f‖ ^ 2 := fun ν f ↦ by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [sq])
  refine ⟨Real.sqrt ((c₀ * μ.real B)⁻¹),
    Real.sqrt_pos.mpr (inv_pos.mpr (mul_pos hc₀ hB_pos)), fun u ↦ ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), mul_pow,
    Real.sq_sqrt (inv_nonneg.mpr (mul_nonneg hc₀.le hB_pos.le)),
    le_inv_mul_iff₀ (mul_pos hc₀ hB_pos), ← hL2_sq (volume.prod volume) u.diff]
  have hval_sq : ‖u.val‖ ^ 2 = ∫ x in Ω, u.val x ^ 2 ∂μ := by
    rw [← hL2_sq volume u.val, ← integral_add_compl hΩ_meas (Lp.memLp u.val).integrable_sq,
      integral_eq_zero_of_ae (u.ae_zero_compl.mono fun x hx ↦ by simp [hx]), add_zero]
  have hdiag : ∀ᵐ z ∂((volume : Measure E).prod volume), z.1 ≠ z.2 := by
    rw [ae_iff]; push Not
    change (volume.prod volume) (diagonal E) = 0
    rw [Measure.prod_apply isClosed_diagonal.measurableSet]
    refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun x ↦ ?_)
    have hpre : Prod.mk x ⁻¹' diagonal E = {x} := by ext y; simp [diagonal, eq_comm]
    dsimp only; rw [hpre]; exact measure_singleton x
  let F : E × E → ℝ := fun z ↦ K (z.1 - z.2) * (u.val z.1 - u.val z.2) ^ 2
  have hF_ae : F =ᵐ[volume.prod volume] fun z ↦ u.diff z ^ 2 := by
    filter_upwards [u.diff_ae, hdiag] with z hzd hne
    rw [hzd, mul_pow, Real.sq_sqrt (hK.nonneg _ (sub_ne_zero.mpr hne))]
  have hF_int : Integrable F (volume.prod volume) :=
    (Lp.memLp u.diff).integrable_sq.congr hF_ae.symm
  have hF_on : Integrable F ((μ.restrict Ω).prod (μ.restrict B)) := by
    rw [Measure.prod_restrict]; exact hF_int.integrableOn
  have hprod_int := (MeasureTheory.integrable_prod_iff hF_on.aestronglyMeasurable).mp hF_on
  have hinner_le : ∀ᵐ x ∂μ.restrict Ω,
      c₀ * μ.real B * u.val x ^ 2 ≤ ∫ y in B, K (x - y) * (u.val x - u.val y) ^ 2 ∂μ := by
    filter_upwards [ae_restrict_mem hΩ_meas, hprod_int.1] with x hxΩ hx_int
    have hconst_eq : c₀ * μ.real B * u.val x ^ 2 = ∫ _ in B, c₀ * u.val x ^ 2 ∂μ := by
      rw [setIntegral_const, smul_eq_mul]; ring
    rw [hconst_eq]
    refine integral_mono_ae (integrable_const _) hx_int ?_
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae_restrict_of_subset hB_compl u.ae_zero_compl] with y hyB hy0
    have hne : x - y ≠ 0 := sub_ne_zero.mpr fun hxy ↦ hB_compl hyB (hxy ▸ hxΩ)
    have hx_norm : ‖x‖ ≤ R₀ := by simpa [mem_closedBall_zero_iff] using hΩR₀ hxΩ
    have hy1 : ‖y - e₀‖ < 1 := by simpa [B, dist_eq_norm] using hyB
    have hy_hi : ‖y‖ ≤ R₀ + 3 := by
      have := norm_sub_norm_le y e₀; rw [he₀] at this; linarith
    have hK_ge : c₀ ≤ K (x - y) := by
      have hrpow := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hne)
        ((norm_sub_le x y).trans (by linarith : ‖x‖ + ‖y‖ ≤ 2 * R₀ + 3))
        (by linarith [Nat.cast_nonneg (α := ℝ) n] : -((n : ℝ) + 2 * s) ≤ 0)
      exact (mul_le_mul_of_nonneg_left hrpow hlam.le).trans (hlb (x - y) hne)
    rw [hy0, sub_zero]; exact mul_le_mul_of_nonneg_right hK_ge (sq_nonneg _)
  calc c₀ * μ.real B * ‖u.val‖ ^ 2
      = ∫ x in Ω, c₀ * μ.real B * u.val x ^ 2 ∂μ := by rw [hval_sq, integral_const_mul]
    _ ≤ ∫ x in Ω, ∫ y in B, K (x - y) * (u.val x - u.val y) ^ 2 ∂μ ∂μ :=
          integral_mono_ae (((Lp.memLp u.val).integrable_sq.integrableOn).const_mul _)
            hF_on.integral_prod_left hinner_le
    _ = ∫ z in Ω ×ˢ B, F z ∂(volume.prod volume) := by
          simpa [Measure.prod_restrict] using
            (MeasureTheory.setIntegral_prod F (hF_int.integrableOn (s := Ω ×ˢ B))).symm
    _ ≤ ∫ z, u.diff z ^ 2 ∂(volume.prod volume) :=
          (setIntegral_le_integral hF_int (hF_ae.mono fun _ hz ↦ hz ▸ sq_nonneg _)).trans_eq
            (integral_congr_ae hF_ae)

/-- Definiteness of `‖u.diff‖` on `\widetilde{X}(ℝ^n)` on bounded measurable `Ω`. -/
theorem XZeroSpace.eq_zero_of_norm_diff_eq_zero (hn : 0 < n) (hΩ_meas : MeasurableSet Ω)
    (hΩ : IsBounded Ω) {s : ℝ} (hs0 : 0 < s) (hK : IsAdmissibleKernel n s K)
    {u : XZeroSpace Ω K} (hu : ‖u.diff‖ = 0) : u = 0 := by
  obtain ⟨C, _, hC⟩ := XZeroSpace.exists_norm_val_le_norm_diff hn hΩ_meas hΩ hs0 hK
  exact XZeroSpace.ext
    (norm_eq_zero.mp (le_antisymm ((hC u).trans (by simp [hu])) (norm_nonneg _)))
    (norm_eq_zero.mp hu)

/-- Every `u : XZeroSpace Ω K` has `u.val ∈ MemXSpace K Ω`. -/
theorem XZeroSpace.memXSpace_val (hn : 0 < n) {s : ℝ} (hK : IsAdmissibleKernel n s K)
    (u : XZeroSpace Ω K) :
    MemXSpace K Ω (u.val : EuclideanSpace ℝ (Fin n) → ℝ) := by
  let E := EuclideanSpace ℝ (Fin n)
  have _ : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace, Fintype.card_fin]; exact hn
  refine ⟨Lp.aestronglyMeasurable u.val, (Lp.memLp u.val).restrict Ω, ?_⟩
  have hdiag : ∀ᵐ z ∂((volume : Measure E).prod volume), z.1 ≠ z.2 := by
    rw [ae_iff]; push Not
    change (volume.prod volume) (diagonal E) = 0
    rw [Measure.prod_apply isClosed_diagonal.measurableSet]
    refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun x ↦ ?_)
    have hpre : Prod.mk x ⁻¹' diagonal E = {x} := by ext y; simp [diagonal, eq_comm]
    dsimp only; rw [hpre]; exact measure_singleton x
  have hae : (fun z : E × E ↦ ENNReal.ofReal (K (z.1 - z.2)) *
        ‖u.val z.1 - u.val z.2‖ₑ ^ (2 : ℝ)) =ᵐ[volume.prod volume]
      fun z ↦ ‖u.diff z‖ₑ ^ (2 : ℝ) := by
    filter_upwards [u.diff_ae, hdiag] with z hzd hne
    have hsqrt : ‖Real.sqrt (K (z.1 - z.2))‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (K (z.1 - z.2)) := by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
        Real.sq_sqrt (hK.nonneg _ (sub_ne_zero.mpr hne))]
    rw [hzd, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, hsqrt]
  have hle : kernelGagliardoEnergy K Ω (u.val : E → ℝ) ≤
      ∫⁻ z, ‖u.diff z‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) := by
    rw [kernelGagliardoEnergy_def, ← lintegral_congr_ae hae]
    exact setLIntegral_le_lintegral _ _
  have he := (Lp.memLp u.diff).eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable u.diff), ENNReal.toReal_ofNat] at he
  by_contra htop
  rw [htop] at hle
  rw [top_le_iff.mp hle, ENNReal.top_rpow_of_pos (by norm_num)] at he
  exact lt_irrefl ⊤ he

/-- `InnerProductSpace.Core` for `\widetilde{X}(ℝ^n)` when `(n, Ω, K)` is admissible. -/
@[expose, instance_reducible]
def xZeroCore [h : Fact (0 < n ∧ MeasurableSet Ω ∧ IsBounded Ω ∧
    ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)] :
    InnerProductSpace.Core ℝ (XZeroSpace Ω K) where
  inner u v := inner ℝ u.diff v.diff
  conj_inner_symm u v := inner_conj_symm (𝕜 := ℝ) u.diff v.diff
  re_inner_nonneg u := real_inner_self_nonneg (F := Lp ℝ 2 _)
  add_left u v w := inner_add_left (𝕜 := ℝ) u.diff v.diff w.diff
  smul_left u v c := inner_smul_left (𝕜 := ℝ) u.diff v.diff c
  definite u hu := by
    obtain ⟨hn, hΩm, hΩ, _, hs0, hK⟩ := h.out
    exact XZeroSpace.eq_zero_of_norm_diff_eq_zero hn hΩm hΩ hs0 hK
      (sq_eq_zero_iff.mp ((norm_sq_eq_re_inner (𝕜 := ℝ) u.diff).trans hu))

instance [h : Fact (0 < n ∧ MeasurableSet Ω ∧ IsBounded Ω ∧
    ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)] :
    NormedAddCommGroup (XZeroSpace Ω K) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (XZeroSpace Ω K) _ _ _ xZeroCore

instance [h : Fact (0 < n ∧ MeasurableSet Ω ∧ IsBounded Ω ∧
    ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)] :
    NormedSpace ℝ (XZeroSpace Ω K) :=
  @InnerProductSpace.Core.toNormedSpace ℝ (XZeroSpace Ω K) _ _ _ xZeroCore.toCore

instance [h : Fact (0 < n ∧ MeasurableSet Ω ∧ IsBounded Ω ∧
    ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)] :
    InnerProductSpace ℝ (XZeroSpace Ω K) :=
  InnerProductSpace.ofCore xZeroCore.toCore

section HilbertProps

variable [h : Fact (0 < n ∧ MeasurableSet Ω ∧ IsBounded Ω ∧
  ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]

theorem XZeroSpace.inner_def (u v : XZeroSpace Ω K) : inner ℝ u v = inner ℝ u.diff v.diff := rfl

theorem XZeroSpace.norm_eq_norm_diff (u : XZeroSpace Ω K) : ‖u‖ = ‖u.diff‖ := by
  have h1 : ‖u‖ ^ 2 = ‖u.diff‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), norm_sq_eq_re_inner (𝕜 := ℝ), XZeroSpace.inner_def]
  nlinarith [norm_nonneg u, norm_nonneg u.diff]

/-- Integral formula `⟪u, v⟫ = ∬_{ℝ^{2n}} K(x - y)(u(x) - u(y))(v(x) - v(y)) dx dy`. -/
theorem XZeroSpace.inner_eq_integral (u v : XZeroSpace Ω K) :
    inner ℝ u v =
      ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        K (z.1 - z.2) * (u.val z.1 - u.val z.2) * (v.val z.1 - v.val z.2)
          ∂(volume.prod volume) := by
  obtain ⟨hn, _, _, _, _, hK⟩ := h.out
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace, Fintype.card_fin]; exact hn
  rw [XZeroSpace.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  have hdiag : ∀ᵐ z ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume), z.1 ≠ z.2 := by
    rw [ae_iff]; push Not
    change (volume.prod volume) (diagonal (EuclideanSpace ℝ (Fin n))) = 0
    rw [Measure.prod_apply isClosed_diagonal.measurableSet]
    refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun x ↦ ?_)
    have hpre : Prod.mk x ⁻¹' diagonal (EuclideanSpace ℝ (Fin n)) = {x} := by
      ext y; simp [diagonal, eq_comm]
    dsimp only; rw [hpre]; exact measure_singleton x
  filter_upwards [u.diff_ae, v.diff_ae, hdiag] with z hzu hzv hne
  rw [RCLike.inner_apply, conj_trivial, mul_comm, hzu, hzv]
  calc (Real.sqrt (K (z.1 - z.2)) * (u.val z.1 - u.val z.2)) *
        (Real.sqrt (K (z.1 - z.2)) * (v.val z.1 - v.val z.2))
      = (Real.sqrt (K (z.1 - z.2)) * Real.sqrt (K (z.1 - z.2))) *
          (u.val z.1 - u.val z.2) * (v.val z.1 - v.val z.2) := by ring
    _ = K (z.1 - z.2) * (u.val z.1 - u.val z.2) * (v.val z.1 - v.val z.2) := by
          rw [Real.mul_self_sqrt (hK.nonneg _ (sub_ne_zero.mpr hne))]

/-- Squared Hilbert norm `‖u‖^2 = ∬_{ℝ^{2n}} K(x - y)(u(x) - u(y))^2 dx dy`. -/
theorem XZeroSpace.norm_sq_eq_integral (u : XZeroSpace Ω K) :
    ‖u‖ ^ 2 =
      ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        K (z.1 - z.2) * (u.val z.1 - u.val z.2) ^ 2 ∂(volume.prod volume) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ) u, RCLike.re_to_real, XZeroSpace.inner_eq_integral u u]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)

instance : CompleteSpace (XZeroSpace Ω K) := by
  obtain ⟨hn, hΩm, hΩ, _, hs0, hK⟩ := h.out
  obtain ⟨C, hC_pos, hC⟩ := XZeroSpace.exists_norm_val_le_norm_diff hn hΩm hΩ hs0 hK
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  let μ₂ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := μ.prod μ
  have hu_diff : CauchySeq (fun k ↦ (u k).diff) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    exact fun ε hε ↦ (hu ε hε).imp fun N hN j hj k hk ↦ by
      simpa [dist_eq_norm, ← XZeroSpace.diff_sub, ← XZeroSpace.norm_eq_norm_diff] using hN j hj k hk
  have hu_val : CauchySeq (fun k ↦ (u k).val) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    refine fun ε hε ↦ (hu (ε / C) (div_pos hε hC_pos)).imp fun N hN j hj k hk ↦ ?_
    rw [dist_eq_norm, ← XZeroSpace.val_sub]
    calc ‖(u j - u k).val‖ ≤ C * ‖(u j - u k).diff‖ := hC (u j - u k)
      _ = C * dist (u j) (u k) := by rw [← XZeroSpace.norm_eq_norm_diff, dist_eq_norm]
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (hN j hj k hk) hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  obtain ⟨v_lim, hv_lim⟩ := cauchySeq_tendsto_of_complete hu_val
  obtain ⟨d_lim, hd_lim⟩ := cauchySeq_tendsto_of_complete hu_diff
  have hv_meas : TendstoInMeasure μ (fun k x ↦ (u k).val x) atTop (fun x ↦ v_lim x) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero ?_
    have hv0 : Tendsto (fun k ↦ eLpNorm ((u k).val - v_lim) 2 volume) atTop (𝓝 0) := by
      have h1 := ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.mp hv_lim)
      simp only [Lp.norm_def, ENNReal.ofReal_zero] at h1
      simpa only [ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)] using h1
    exact hv0.congr fun k ↦ eLpNorm_congr_ae (Lp.coeFn_sub (u k).val v_lim)
  obtain ⟨φ₁, hφ₁, hv_ae⟩ := hv_meas.exists_seq_tendsto_ae
  have hd_meas : TendstoInMeasure μ₂ (fun j z ↦ (u (φ₁ j)).diff z) atTop (fun z ↦ d_lim z) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero ?_
    have hd0 : Tendsto (fun j ↦ eLpNorm ((u (φ₁ j)).diff - d_lim) 2 (volume.prod volume))
        atTop (𝓝 0) := by
      have h1 := ENNReal.tendsto_ofReal
        (tendsto_iff_norm_sub_tendsto_zero.mp (hd_lim.comp hφ₁.tendsto_atTop))
      simp only [Lp.norm_def, ENNReal.ofReal_zero] at h1
      simp_rw [ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)] at h1
      exact h1
    exact hd0.congr fun j ↦ eLpNorm_congr_ae (Lp.coeFn_sub (u (φ₁ j)).diff d_lim)
  obtain ⟨φ₂, hφ₂, hd_ae⟩ := hd_meas.exists_seq_tendsto_ae
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hv_ae' : ∀ᵐ x ∂μ, Tendsto (fun m ↦ (u (φ m)).val x) atTop (𝓝 (v_lim x)) :=
    hv_ae.mono fun _ hx ↦ hx.comp hφ₂.tendsto_atTop
  have hv_compl : ∀ᵐ x ∂μ.restrict Ωᶜ, v_lim x = 0 := by
    filter_upwards [ae_all_iff.mpr fun m ↦ (u (φ m)).ae_zero_compl,
      ae_restrict_of_ae hv_ae'] with x hxm hx_lim
    exact tendsto_nhds_unique hx_lim (tendsto_const_nhds.congr fun m ↦ (hxm m).symm)
  have hd_compat : d_lim =ᵐ[μ₂] fun z ↦ Real.sqrt (K (z.1 - z.2)) * (v_lim z.1 - v_lim z.2) := by
    filter_upwards [ae_all_iff.mpr fun m ↦ (u (φ m)).diff_ae, hd_ae,
      Measure.quasiMeasurePreserving_fst.ae hv_ae',
      Measure.quasiMeasurePreserving_snd.ae hv_ae'] with z hzm hzd hz1 hz2
    exact tendsto_nhds_unique hzd
      ((tendsto_const_nhds.mul (hz1.sub hz2)).congr fun m ↦ (hzm m).symm)
  refine ⟨⟨v_lim, d_lim, hv_compl, hd_compat⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [XZeroSpace.norm_eq_norm_diff, XZeroSpace.diff_sub]
  exact tendsto_iff_norm_sub_tendsto_zero.mp hd_lim

end HilbertProps

end XZeroInstances

end FractionalAndKernelSpaces

/-! ### 3. Local Sobolev Spaces `H^1(Ω)` and `\widetilde{H^1}(ℝ^n)` -/

section LocalSpaces

/-- Classical first-order Sobolev space `H^1(Ω) = W^{1,2}(Ω)` on an open set `Ω ⊆ ℝ^n`. -/
abbrev H1Space {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) := TauCeti.W1p volume Ω 2

/-- Zero-boundary first-order Sobolev submodule `H_0^1(Ω) = W_0^{1,2}(Ω)` inside `H^1(Ω)`. -/
def H1ZeroSubmodule {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    ClosedSubmodule ℝ (H1Space Ω) := TauCeti.w1p0Submodule volume Ω 2

/-- Zero-boundary first-order Sobolev space `H_0^1(Ω) = W_0^{1,2}(Ω)` as a Hilbert space. -/
abbrev H1ZeroSpace {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) := TauCeti.W1p0 volume Ω 2

/-- Normed additive commutative group instance on `H_0^1(Ω)`. -/
scoped instance instNormedAddCommGroupH1ZeroSpace {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) : NormedAddCommGroup (H1ZeroSpace Ω) := inferInstance

/-- Real inner product space instance on `H_0^1(Ω)`. -/
scoped instance instInnerProductSpaceH1ZeroSpace {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) : InnerProductSpace ℝ (H1ZeroSpace Ω) := inferInstance

/-- Classical `H^1(Ω)` seminorm `[u]_{H^1(Ω)} := (∫_Ω |∇u(x)|^2 dx)^{1/2}`. -/
@[expose] def h1Seminorm {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : H1Space Ω) : ℝ :=
  ‖TauCeti.W1p.gradient u‖

theorem h1Seminorm_def {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : H1Space Ω) :
    h1Seminorm u = ‖TauCeti.W1p.gradient u‖ := rfl

/-- Classical `H^1(Ω)` norm `‖u‖_{H^1(Ω)} := ‖u‖_{L^2(Ω)} + [u]_{H^1(Ω)}`. -/
@[expose] def h1Norm {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : H1Space Ω) : ℝ :=
  ‖TauCeti.W1p.value u‖ + h1Seminorm u

theorem h1Norm_def {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : H1Space Ω) :
    h1Norm u = ‖TauCeti.W1p.value u‖ + h1Seminorm u := rfl

end LocalSpaces

/-! ### 4. Admissible Control Sets (Literal and Repaired) -/

section AdmissibleControls

/-- Condition `A1`: for every `M > 0`, `g` is represented on `Ω × (-M, M)` by an element of
`W^{1,r}(Ω × (-M, M))` with norm at most `C(M)`. -/
@[expose] def HasCylinderW1rBound {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (r : ℝ) (hr : 1 ≤ r) (C : ℝ → ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  let _ : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr hr⟩
  ∀ M : ℝ, 0 < M →
    ∃ w : TauCeti.W1p volume (MeasureTheory.cylinderOpen Ω M) (ENNReal.ofReal r),
      ‖w‖ ≤ C M ∧
      TauCeti.W1p.value w =ᵐ[volume.restrict (MeasureTheory.cylinderOpen Ω M : Set _)]
        fun z ↦ g z.fst z.snd

/-- Nonlinearity primitive `G(x, t) := ∫ τ in 0..t, g(x, τ)`. -/
@[expose] def antiderivG {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, g x τ

theorem antiderivG_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    antiderivG g x t = ∫ τ in (0 : ℝ)..t, g x τ := rfl

@[simp]
theorem antiderivG_zero {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : antiderivG g x 0 = 0 := intervalIntegral.integral_same

/-- Shared structural conditions (`A1`, `A2`, `A3`) for admissible controls on `Ω × ℝ`. -/
@[expose] def IsControlCore {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (a₁ a₂ μ r q : ℝ) (C : ℝ → ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  0 < a₁ ∧ 0 < a₂ ∧ 2 < μ ∧ (n : ℝ) + 1 < r ∧ 2 < q ∧ (∀ M > 0, 0 < C M) ∧
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ g p.1 p.2)
      ((Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Set.univ) ∧
    (∀ hr1 : 1 ≤ r, HasCylinderW1rBound Ω r hr1 C g) ∧
    (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, |g x t| ≤ a₁ + a₂ * |t| ^ (q - 1)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, t ≠ 0 → |t| < δ → |g x t / t| < ε)

/-- Literal nonlocal admissible control predicate `Z_{ad}`. -/
@[expose] def IsAdmissibleControl {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (s a₁ a₂ μ r q : ℝ) (C : ℝ → ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  q < sobolevCritFrac n s ∧ IsControlCore Ω a₁ a₂ μ r q C g ∧
    ∃ ω : ℝ, 0 < ω ∧ ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, ω ≤ |t| →
      0 < μ * antiderivG g x t ∧ μ * antiderivG g x t ≤ t * g x t

@[simp, grind =]
theorem isAdmissibleControl_iff {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {s a₁ a₂ μ r q : ℝ} {C : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    IsAdmissibleControl Ω s a₁ a₂ μ r q C g ↔
      q < sobolevCritFrac n s ∧ IsControlCore Ω a₁ a₂ μ r q C g ∧
        ∃ ω : ℝ, 0 < ω ∧ ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, ω ≤ |t| →
          0 < μ * antiderivG g x t ∧ μ * antiderivG g x t ≤ t * g x t := Iff.rfl

/-- Repaired nonlocal admissible control predicate `Z_{ad}` with fixed small-`t` modulus
`δ : ℝ → ℝ` (`|g(x, t) / t| ≤ ε` for `0 < |t| < δ(ε)`), fixed threshold `ω > 0`, and uniform
coercivity floor `c₀ > 0` (`c₀ ≤ μ G(x, t)` for `|t| ≥ ω`). -/
@[expose] def IsAdmissibleControlRepaired {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (s a₁ a₂ μ r q ω c₀ : ℝ) (δ C : ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  q < sobolevCritFrac n s ∧ 0 < ω ∧ 0 < c₀ ∧ IsControlCore Ω a₁ a₂ μ r q C g ∧
    (∀ ε : ℝ, 0 < ε → 0 < δ ε ∧
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ,
        t ≠ 0 → |t| < δ ε → |g x t / t| ≤ ε) ∧
    ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, ω ≤ |t| →
      c₀ ≤ μ * antiderivG g x t ∧ μ * antiderivG g x t ≤ t * g x t

@[simp, grind =]
theorem isAdmissibleControlRepaired_iff {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {s a₁ a₂ μ r q ω c₀ : ℝ} {δ C : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    IsAdmissibleControlRepaired Ω s a₁ a₂ μ r q ω c₀ δ C g ↔
      q < sobolevCritFrac n s ∧ 0 < ω ∧ 0 < c₀ ∧ IsControlCore Ω a₁ a₂ μ r q C g ∧
        (∀ ε : ℝ, 0 < ε → 0 < δ ε ∧
          ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ,
            t ≠ 0 → |t| < δ ε → |g x t / t| ≤ ε) ∧
        ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, ω ≤ |t| →
          c₀ ≤ μ * antiderivG g x t ∧ μ * antiderivG g x t ≤ t * g x t := Iff.rfl

theorem IsAdmissibleControlRepaired.toIsAdmissibleControl {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {s a₁ a₂ μ r q ω c₀ : ℝ}
    {δ C : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hg : IsAdmissibleControlRepaired Ω s a₁ a₂ μ r q ω c₀ δ C g) :
    IsAdmissibleControl Ω s a₁ a₂ μ r q C g := by
  rcases hg with ⟨hqs, hω, hc0, hcore, _, har⟩
  exact ⟨hqs, hcore, ω, hω, fun x hx t ht ↦
    ⟨lt_of_lt_of_le hc0 (har x hx t ht).1, (har x hx t ht).2⟩⟩

/-- Literal local admissible control predicate `Z^{loc}_{ad}`. -/
@[expose] def IsLocalAdmissibleControl {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (a₁ a₂ μ r q : ℝ) (C : ℝ → ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  q < sobolevCritLoc n ∧ IsControlCore Ω a₁ a₂ μ r q C g ∧
    ∃ ω : ℝ, 0 < ω ∧ ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, ω ≤ |t| →
      0 < μ * antiderivG g x t ∧ μ * antiderivG g x t ≤ t * g x t

@[simp, grind =]
theorem isLocalAdmissibleControl_iff {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {a₁ a₂ μ r q : ℝ} {C : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    IsLocalAdmissibleControl Ω a₁ a₂ μ r q C g ↔
      q < sobolevCritLoc n ∧ IsControlCore Ω a₁ a₂ μ r q C g ∧
        ∃ ω : ℝ, 0 < ω ∧ ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, ω ≤ |t| →
          0 < μ * antiderivG g x t ∧ μ * antiderivG g x t ≤ t * g x t := Iff.rfl

/-- Repaired local admissible control predicate `Z^{loc}_{ad}` with fixed small-`t` modulus
`δ : ℝ → ℝ`, fixed threshold `ω > 0`, and uniform coercivity floor `c₀ > 0`
(`c₀ ≤ μ G(x, t)` for `|t| ≥ ω`). -/
@[expose] def IsLocalAdmissibleControlRepaired {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (a₁ a₂ μ r q ω c₀ : ℝ) (δ C : ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  q < sobolevCritLoc n ∧ 0 < ω ∧ 0 < c₀ ∧ IsControlCore Ω a₁ a₂ μ r q C g ∧
    (∀ ε : ℝ, 0 < ε → 0 < δ ε ∧
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ,
        t ≠ 0 → |t| < δ ε → |g x t / t| ≤ ε) ∧
    ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, ω ≤ |t| →
      c₀ ≤ μ * antiderivG g x t ∧ μ * antiderivG g x t ≤ t * g x t

@[simp, grind =]
theorem isLocalAdmissibleControlRepaired_iff {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {a₁ a₂ μ r q ω c₀ : ℝ} {δ C : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    IsLocalAdmissibleControlRepaired Ω a₁ a₂ μ r q ω c₀ δ C g ↔
      q < sobolevCritLoc n ∧ 0 < ω ∧ 0 < c₀ ∧ IsControlCore Ω a₁ a₂ μ r q C g ∧
        (∀ ε : ℝ, 0 < ε → 0 < δ ε ∧
          ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ,
            t ≠ 0 → |t| < δ ε → |g x t / t| ≤ ε) ∧
        ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, ω ≤ |t| →
          c₀ ≤ μ * antiderivG g x t ∧ μ * antiderivG g x t ≤ t * g x t := Iff.rfl

theorem IsLocalAdmissibleControlRepaired.toIsLocalAdmissibleControl {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {a₁ a₂ μ r q ω c₀ : ℝ}
    {δ C : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hg : IsLocalAdmissibleControlRepaired Ω a₁ a₂ μ r q ω c₀ δ C g) :
    IsLocalAdmissibleControl Ω a₁ a₂ μ r q C g := by
  rcases hg with ⟨hql, hω, hc0, hcore, _, har⟩
  exact ⟨hql, hcore, ω, hω, fun x hx t ht ↦
    ⟨lt_of_lt_of_le hc0 (har x hx t ht).1, (har x hx t ht).2⟩⟩

end AdmissibleControls

/-! ### 5. Energy Functionals, Fréchet Derivatives, Cost Functionals, and Admissible Pairs -/

section VariationalAndControlProblems

variable {n : ℕ}

/-- Literal nonlocal energy functional (Eq. (2.18)) with integrand `g(x, u(x)) u(x)`. -/
@[expose] def nonlocalEnergyLiteral {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → ℝ}
    [Fact (0 < n ∧ MeasurableSet Ω ∧ IsBounded Ω ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (u : XZeroSpace Ω K) : ℝ :=
  (1 / 2 : ℝ) * ‖u‖ ^ 2 - ∫ x in Ω, g x (u.val x) * u.val x

theorem nonlocalEnergyLiteral_def {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → ℝ}
    [Fact (0 < n ∧ MeasurableSet Ω ∧ IsBounded Ω ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (u : XZeroSpace Ω K) :
    nonlocalEnergyLiteral g u =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 - ∫ x in Ω, g x (u.val x) * u.val x := rfl

/-- Repaired nonlocal Euler–Lagrange energy `J^K_g(u) = (1/2) ‖u‖^2 - ∫_Ω G(x, u(x)) dx`. -/
@[expose] def nonlocalEnergy {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → ℝ}
    [Fact (0 < n ∧ MeasurableSet Ω ∧ IsBounded Ω ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (u : XZeroSpace Ω K) : ℝ :=
  (1 / 2 : ℝ) * ‖u‖ ^ 2 - ∫ x in Ω, antiderivG g x (u.val x)

theorem nonlocalEnergy_def {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → ℝ}
    [Fact (0 < n ∧ MeasurableSet Ω ∧ IsBounded Ω ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (u : XZeroSpace Ω K) :
    nonlocalEnergy g u =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 - ∫ x in Ω, antiderivG g x (u.val x) := rfl

/-- First Fréchet derivative `(J^K_g)'(u)(v)`. -/
@[expose] def nonlocalEnergyFrechet {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → ℝ}
    [Fact (0 < n ∧ MeasurableSet Ω ∧ IsBounded Ω ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (u v : XZeroSpace Ω K) : ℝ :=
  inner ℝ u v - ∫ x in Ω, g x (u.val x) * v.val x

theorem nonlocalEnergyFrechet_def {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → ℝ}
    [Fact (0 < n ∧ MeasurableSet Ω ∧ IsBounded Ω ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (u v : XZeroSpace Ω K) :
    nonlocalEnergyFrechet g u v =
      inner ℝ u v - ∫ x in Ω, g x (u.val x) * v.val x := rfl

/-- Literal local energy functional (Eq. (2.22)) with integrand `g(x, u(x)) u(x)`. -/
@[expose] def localEnergyLiteral {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (u : H1ZeroSpace Ω) : ℝ :=
  (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (u : H1Space Ω)‖ ^ 2 -
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      g x (TauCeti.W1p.value (u : H1Space Ω) x) * TauCeti.W1p.value (u : H1Space Ω) x

theorem localEnergyLiteral_def {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (u : H1ZeroSpace Ω) :
    localEnergyLiteral g u =
      (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (u : H1Space Ω)‖ ^ 2 -
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          g x (TauCeti.W1p.value (u : H1Space Ω) x) * TauCeti.W1p.value (u : H1Space Ω) x := rfl

/-- Repaired local Euler–Lagrange energy
`J^{loc}_g(u) = (1/2) [u]^2_{H^1(Ω)} - ∫_Ω G(x, u(x)) dx`. -/
@[expose] def localEnergy {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (u : H1ZeroSpace Ω) : ℝ :=
  (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (u : H1Space Ω)‖ ^ 2 -
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      antiderivG g x (TauCeti.W1p.value (u : H1Space Ω) x)

theorem localEnergy_def {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (u : H1ZeroSpace Ω) :
    localEnergy g u =
      (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (u : H1Space Ω)‖ ^ 2 -
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          antiderivG g x (TauCeti.W1p.value (u : H1Space Ω) x) := rfl

/-- First Fréchet derivative `(J^{loc}_g)'(u)(v)`. -/
@[expose] def localEnergyFrechet {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (u v : H1ZeroSpace Ω) : ℝ :=
  inner ℝ (TauCeti.W1p.gradient (u : H1Space Ω)) (TauCeti.W1p.gradient (v : H1Space Ω)) -
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      g x (TauCeti.W1p.value (u : H1Space Ω) x) * TauCeti.W1p.value (v : H1Space Ω) x

theorem localEnergyFrechet_def {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (u v : H1ZeroSpace Ω) :
    localEnergyFrechet g u v =
      inner ℝ (TauCeti.W1p.gradient (u : H1Space Ω)) (TauCeti.W1p.gradient (v : H1Space Ω)) -
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          g x (TauCeti.W1p.value (u : H1Space Ω) x) * TauCeti.W1p.value (v : H1Space Ω) x := rfl

/-- Nonlocal optimal control cost functional `I_s(u, g)`. -/
@[expose] def nonlocalCost {Ω : Set (EuclideanSpace ℝ (Fin n))} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    (u_des : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) (S : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : XZeroSpace Ω K) (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : ℝ :=
  xSeminorm K Ω (fun x ↦ u.val x - u_des x) ^ 2 + lam * ∫ x in Ω, |g x (S x)|

theorem nonlocalCost_def {Ω : Set (EuclideanSpace ℝ (Fin n))} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    (u_des : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) (S : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : XZeroSpace Ω K) (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    nonlocalCost u_des lam S u g =
      xSeminorm K Ω (fun x ↦ u.val x - u_des x) ^ 2 + lam * ∫ x in Ω, |g x (S x)| := rfl

/-- Fractional `H^s(Ω)` optimal control cost functional
`[u - u_des]_{H^s(Ω)}^2 + λ ∫_Ω |g(x, S(x))| dx` (Corollary 4.3). -/
@[expose] def hsCost {Ω : Set (EuclideanSpace ℝ (Fin n))} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    (s : ℝ) (u_des : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ)
    (S : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : XZeroSpace Ω K) (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : ℝ :=
  hsSeminorm Ω s (fun x ↦ u.val x - u_des x) ^ 2 + lam * ∫ x in Ω, |g x (S x)|

theorem hsCost_def {Ω : Set (EuclideanSpace ℝ (Fin n))} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    (s : ℝ) (u_des : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ)
    (S : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : XZeroSpace Ω K) (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    hsCost s u_des lam S u g =
      hsSeminorm Ω s (fun x ↦ u.val x - u_des x) ^ 2 + lam * ∫ x in Ω, |g x (S x)| := rfl

/-- Local optimal control cost functional `I_{loc}(u, g)`. -/
@[expose] def localCost {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u_des : H1Space Ω) (lam : ℝ) (S : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : H1ZeroSpace Ω) (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : ℝ :=
  ‖TauCeti.W1p.gradient ((u : H1Space Ω) - u_des)‖ ^ 2 +
    lam * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |g x (S x)|

theorem localCost_def {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u_des : H1Space Ω) (lam : ℝ) (S : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : H1ZeroSpace Ω) (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    localCost u_des lam S u g =
      ‖TauCeti.W1p.gradient ((u : H1Space Ω) - u_des)‖ ^ 2 +
        lam * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |g x (S x)| := rfl

/-- Admissible nonlocal state-control pairs `\mathcal{A}`. -/
@[expose] def NonlocalAdmissiblePairs (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) → ℝ)
    [Fact (0 < n ∧ MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    (s a₁ a₂ μ r q ω c₀ : ℝ) (δ C : ℝ → ℝ) :
    Set (XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K ×
      (EuclideanSpace ℝ (Fin n) → ℝ → ℝ)) :=
  {p | IsAdmissibleControlRepaired Ω s a₁ a₂ μ r q ω c₀ δ C p.2 ∧
    ∀ v : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K, nonlocalEnergyFrechet p.2 p.1 v = 0}

@[simp, grind =]
theorem mem_nonlocalAdmissiblePairs_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → ℝ}
    [Fact (0 < n ∧ MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    {s a₁ a₂ μ r q ω c₀ : ℝ} {δ C : ℝ → ℝ}
    {p : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K ×
      (EuclideanSpace ℝ (Fin n) → ℝ → ℝ)} :
    p ∈ NonlocalAdmissiblePairs Ω K s a₁ a₂ μ r q ω c₀ δ C ↔
      IsAdmissibleControlRepaired Ω s a₁ a₂ μ r q ω c₀ δ C p.2 ∧
        ∀ v : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K,
          nonlocalEnergyFrechet p.2 p.1 v = 0 := Iff.rfl

/-- Admissible local state-control pairs `\mathcal{A}^{loc}`. -/
@[expose] def LocalAdmissiblePairs (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (a₁ a₂ μ r q ω c₀ : ℝ) (δ C : ℝ → ℝ) :
    Set (H1ZeroSpace Ω × (EuclideanSpace ℝ (Fin n) → ℝ → ℝ)) :=
  {p | IsLocalAdmissibleControlRepaired Ω a₁ a₂ μ r q ω c₀ δ C p.2 ∧
    ∀ v : H1ZeroSpace Ω, localEnergyFrechet p.2 p.1 v = 0}

@[simp, grind =]
theorem mem_localAdmissiblePairs_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {a₁ a₂ μ r q ω c₀ : ℝ} {δ C : ℝ → ℝ}
    {p : H1ZeroSpace Ω × (EuclideanSpace ℝ (Fin n) → ℝ → ℝ)} :
    p ∈ LocalAdmissiblePairs Ω a₁ a₂ μ r q ω c₀ δ C ↔
      IsLocalAdmissibleControlRepaired Ω a₁ a₂ μ r q ω c₀ δ C p.2 ∧
        ∀ v : H1ZeroSpace Ω, localEnergyFrechet p.2 p.1 v = 0 := Iff.rfl

/-- Literal global-minimizer pair predicate used in Lemma 3.4. -/
@[expose] def LocalAdmissiblePairsLiteral (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (a₁ a₂ μ r q : ℝ) (C : ℝ → ℝ) :
    Set (H1ZeroSpace Ω × (EuclideanSpace ℝ (Fin n) → ℝ → ℝ)) :=
  {p | IsLocalAdmissibleControl Ω a₁ a₂ μ r q C p.2 ∧
    ∀ v : H1ZeroSpace Ω, localEnergy p.2 p.1 ≤ localEnergy p.2 v}

@[simp, grind =]
theorem mem_localAdmissiblePairsLiteral_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {a₁ a₂ μ r q : ℝ} {C : ℝ → ℝ}
    {p : H1ZeroSpace Ω × (EuclideanSpace ℝ (Fin n) → ℝ → ℝ)} :
    p ∈ LocalAdmissiblePairsLiteral Ω a₁ a₂ μ r q C ↔
      IsLocalAdmissibleControl Ω a₁ a₂ μ r q C p.2 ∧
        ∀ v : H1ZeroSpace Ω, localEnergy p.2 p.1 ≤ localEnergy p.2 v := Iff.rfl

end VariationalAndControlProblems

end Papers.arxiv_2408_09586

end
