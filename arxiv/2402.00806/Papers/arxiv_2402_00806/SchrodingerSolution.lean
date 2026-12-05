module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. N. Makarov, K. A. Makarova, "Linearly
   coupled quantum harmonic oscillators and their quantum entanglement", arXiv:2402.00806 (v1),
   https://arxiv.org/abs/2402.00806. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2402_00806.Hamiltonian
public import Papers.arxiv_2402_00806.JacobiSU2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact RWA Schrödinger Time Evolution, SU(2) Fock Propagator, and Two-Angle Overlap Composition

Formalizes the rotating-wave-approximation (RWA) spatial differential operator `rwaHamiltonianOp`,
the exact spin-`S/2` SU(2) evaluation of `NormedSpace.exp ((-I * t / ħ) • rwaFockMatrix ...)`,
the nonstationary Schrödinger equation `i ħ ∂_t Ψ = H_RWA Ψ`, the exact Schmidt-mode and
`transitionCoeff` probability laws, and the Appendix two-angle overlap composition laws under
standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2402_00806
open Finset
open scoped Matrix

/-! ## RWA Differential Operator and Fock-Basis Action -/

/-- Rotating-wave-approximation (RWA) spatial differential operator (`α = δ = 0`). -/
def rwaHamiltonianOp (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (φ : ℝ × ℝ → ℂ) (y : ℝ × ℝ) : ℂ :=
  ((ħ * ω₁ : ℝ) : ℂ) * createOp₁ (annihilOp₁ φ) y + ((ħ * ω₂ : ℝ) : ℂ) *
    createOp₂ (annihilOp₂ φ) y + ((ħ * (ω₁ + ω₂) / 2 : ℝ) : ℂ) * φ y + rwaBeta A₁₂ A₂₁ B C *
    annihilOp₁ (createOp₂ φ) y + rwaGamma A₁₂ A₂₁ B C * createOp₁ (annihilOp₂ φ) y
theorem rwaHamiltonianOp_def : rwaHamiltonianOp = fun ω₁ ω₂ ħ A₁₂ A₂₁ B C φ y ↦ ((ħ * ω₁ : ℝ) :
    ℂ) * createOp₁ (annihilOp₁ φ) y + ((ħ * ω₂ : ℝ) : ℂ) * createOp₂ (annihilOp₂ φ) y +
    ((ħ * (ω₁ + ω₂) / 2 : ℝ) : ℂ) * φ y + rwaBeta A₁₂ A₂₁ B C * annihilOp₁ (createOp₂ φ) y +
    rwaGamma A₁₂ A₂₁ B C * createOp₁ (annihilOp₂ φ) y := (rfl)
@[simp] theorem rwaHamiltonianOp_apply (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (φ : ℝ × ℝ → ℂ)
    (y : ℝ × ℝ) : rwaHamiltonianOp ω₁ ω₂ ħ A₁₂ A₂₁ B C φ y = ((ħ * ω₁ : ℝ) : ℂ) *
    createOp₁ (annihilOp₁ φ) y + ((ħ * ω₂ : ℝ) : ℂ) * createOp₂ (annihilOp₂ φ) y +
    ((ħ * (ω₁ + ω₂) / 2 : ℝ) : ℂ) * φ y + rwaBeta A₁₂ A₂₁ B C * annihilOp₁ (createOp₂ φ) y +
    rwaGamma A₁₂ A₂₁ B C * createOp₁ (annihilOp₂ φ) y := (rfl)

/-- On `C²` wave functions, `rwaHamiltonianOp` coincides with `dimlessHamiltonianOp` when the
counter-rotating couplings `rwaAlpha` and `rwaDelta` vanish. -/
theorem rwaHamiltonianOp_eq_dimless_of_counterRotating_zero (ω₁ ω₂ ħ : ℝ) {A₁₂ A₂₁ B C : ℂ}
    (hα : rwaAlpha A₁₂ A₂₁ B C = 0) (hδ : rwaDelta A₁₂ A₂₁ B C = 0)
    {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (y : ℝ × ℝ) :
    rwaHamiltonianOp ω₁ ω₂ ħ A₁₂ A₂₁ B C φ y = dimlessHamiltonianOp ω₁ ω₂ ħ A₁₂ A₂₁ B C φ y := by
  rw [dimlessHamiltonianOp_eq_ladder _ _ _ _ _ _ _ hφ y, ladderHamiltonianOp_apply, hα, hδ,
    rwaHamiltonianOp_apply]; ring

private lemma p₁_sum {ι : Type*} [Fintype ι] (c : ι → ℂ) {f : ι → ℝ × ℝ → ℂ}
    (hf : ∀ i, Differentiable ℝ (f i)) (x : ℝ × ℝ) :
    partial₁ (fun q ↦ ∑ i, c i * f i q) x = ∑ i, c i * partial₁ (f i) x := by
  have hd : ∀ i ∈ univ, HasDerivAt (fun u ↦ c i * f i (u, x.2)) (c i * partial₁ (f i) x) x.1 :=
    fun i _ ↦ by rw [partial₁_apply]; exact (((hf i x).comp x.1
      (differentiableAt_id.prodMk (differentiableAt_const x.2))).hasDerivAt).const_mul (c i)
  simpa [partial₁_apply] using (HasDerivAt.fun_sum hd).deriv
private lemma p₂_sum {ι : Type*} [Fintype ι] (c : ι → ℂ) {f : ι → ℝ × ℝ → ℂ}
    (hf : ∀ i, Differentiable ℝ (f i)) (x : ℝ × ℝ) :
    partial₂ (fun q ↦ ∑ i, c i * f i q) x = ∑ i, c i * partial₂ (f i) x := by
  have hd : ∀ i ∈ univ, HasDerivAt (fun v ↦ c i * f i (x.1, v)) (c i * partial₂ (f i) x) x.2 :=
    fun i _ ↦ by rw [partial₂_apply]; exact (((hf i x).comp x.2
      ((differentiableAt_const x.1).prodMk differentiableAt_id)).hasDerivAt).const_mul (c i)
  simpa [partial₂_apply] using (HasDerivAt.fun_sum hd).deriv
private lemma op₁_lin {d : (ℝ × ℝ → ℂ) → ℝ × ℝ → ℂ} (σ : ℂ)
    (hd : ∀ h q, d h q = ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((q.1 : ℂ) * h q + σ * partial₁ h q)) :
    (∀ {ι : Type} [Fintype ι] (c : ι → ℂ) (f : ι → ℝ × ℝ → ℂ), (∀ i, Differentiable ℝ (f i)) →
      d (fun q ↦ ∑ i, c i * f i q) = fun q ↦ ∑ i, c i * d (f i) q) ∧
    (∀ c φ q, d (fun z ↦ c * φ z) q = c * d φ q) :=
  ⟨fun c f hf ↦ funext fun q ↦ by
      simp only [hd, p₁_sum c hf q, mul_sum, mul_add, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ by ring,
   fun c φ q ↦ by simp only [hd, partial₁_apply, deriv_const_mul_field]; ring⟩
private lemma op₂_lin {d : (ℝ × ℝ → ℂ) → ℝ × ℝ → ℂ} (σ : ℂ)
    (hd : ∀ h q, d h q = ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((q.2 : ℂ) * h q + σ * partial₂ h q)) :
    (∀ {ι : Type} [Fintype ι] (c : ι → ℂ) (f : ι → ℝ × ℝ → ℂ), (∀ i, Differentiable ℝ (f i)) →
      d (fun q ↦ ∑ i, c i * f i q) = fun q ↦ ∑ i, c i * d (f i) q) ∧
    (∀ c φ q, d (fun z ↦ c * φ z) q = c * d φ q) :=
  ⟨fun c f hf ↦ funext fun q ↦ by
      simp only [hd, p₂_sum c hf q, mul_sum, mul_add, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ by ring,
   fun c φ q ↦ by simp only [hd, partial₂_apply, deriv_const_mul_field]; ring⟩
private lemma rwaFockMatrix_entry_eq' (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (S : ℕ)
    (i j : Fin (S + 1)) : rwaFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C S i j = (if i = j then ((ħ * ω₁ *
      ((j.1 : ℝ) + 1 / 2) + ħ * ω₂ * ((S - j.1 : ℕ) + 1 / 2) : ℝ) : ℂ) else 0) +
      (if i.1 + 1 = j.1 then rwaBeta A₁₂ A₂₁ B C * (Real.sqrt ((j.1 : ℝ) *
        ((S - j.1 : ℕ) + 1)) : ℂ) else 0) + (if i.1 = j.1 + 1 then rwaGamma A₁₂ A₂₁ B C *
        (Real.sqrt (((j.1 : ℝ) + 1) * (S - j.1 : ℕ)) : ℂ) else 0) := by
  rw [rwaFockMatrix_apply, fockMatrixElem_apply]
  have hi := Nat.lt_succ_iff.mp i.2; have hj := Nat.lt_succ_iff.mp j.2
  rw [show (if i.1 = j.1 - 1 ∧ S - i.1 = S - j.1 - 1 then rwaAlpha A₁₂ A₂₁ B C * (Real.sqrt
      ((j.1 : ℝ) * ((S - j.1 : ℕ) : ℝ)) : ℂ) else 0) = 0 by split_ifs <;>
      [rcases (show j.1 = 0 ∨ S - j.1 = 0 by omega) with h0 | h0 <;> simp [h0]; rfl],
    show (if i.1 = j.1 + 1 ∧ S - i.1 = S - j.1 + 1 then rwaDelta A₁₂ A₂₁ B C * (Real.sqrt
      (((j.1 : ℝ) + 1) * (((S - j.1 : ℕ) : ℝ) + 1)) : ℂ) else 0) = 0 by
      split_ifs <;> [omega; rfl], add_zero, add_zero]
  simp only [(⟨fun ⟨h, _⟩ ↦ Fin.ext h, (· ▸ ⟨rfl, rfl⟩)⟩ :
    (i.1 = j.1 ∧ S - i.1 = S - j.1) ↔ i = j),
    (by omega : (i.1 = j.1 - 1 ∧ S - i.1 = S - j.1 + 1) ↔ i.1 + 1 = j.1),
    (by omega : (i.1 = j.1 + 1 ∧ S - i.1 = S - j.1 - 1) ↔ i.1 = j.1 + 1)]

/-- Action of `rwaHamiltonianOp` on a total-quantum-number Fock basis state `|j, S - j⟩`. -/
theorem rwaHamiltonianOp_hermiteTensor (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (S : ℕ)
    (j : Fin (S + 1)) (y : ℝ × ℝ) :
    rwaHamiltonianOp ω₁ ω₂ ħ A₁₂ A₂₁ B C (hermiteTensor j.1 (S - j.1)) y =
      ∑ i : Fin (S + 1), rwaFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C S i j *
        hermiteTensor i.1 (S - i.1) y := by
  have hj := Nat.lt_succ_iff.mp j.2
  let β := rwaBeta A₁₂ A₂₁ B C; let γ := rwaGamma A₁₂ A₂₁ B C
  have hβ : rwaBeta ((γ - β) / 2) ((β - γ) / 2) ((β + γ) / 2) (-(β + γ) / 2) = β := by simp; ring
  have hγ : rwaGamma ((γ - β) / 2) ((β - γ) / 2) ((β + γ) / 2) (-(β + γ) / 2) = γ := by simp; ring
  have hα : rwaAlpha ((γ - β) / 2) ((β - γ) / 2) ((β + γ) / 2) (-(β + γ) / 2) = 0 := by simp; ring
  have hδ : rwaDelta ((γ - β) / 2) ((β - γ) / 2) ((β + γ) / 2) (-(β + γ) / 2) = 0 := by simp; ring
  have hact := rwaHamiltonianOp_eq_dimless_of_counterRotating_zero ω₁ ω₂ ħ hα hδ
    ((contDiff_hermiteTensor j.1 (S - j.1)).of_le (by simp)) y
  rw [rwaHamiltonianOp_apply, hβ, hγ, ← rwaHamiltonianOp_apply,
    dimlessHamiltonianOp_hermiteTensor] at hact
  rw [hact, hα, hδ, hβ, hγ]; simp only [zero_mul, add_zero]; dsimp [β, γ]
  simp_rw [rwaFockMatrix_entry_eq', fun a b c d : ℂ ↦ (by ring : (a + b + c) * d = a * d + b * d +
    c * d), sum_add_distrib]
  have hs : ∀ {P : Fin (S + 1) → Prop} [DecidablePred P] {c : ℂ} {k : Fin (S + 1)},
      (∀ i, P i ↔ i = k) → ∑ i : Fin (S + 1), (if P i then c else 0) * hermiteTensor i.1
        (S - i.1) y = c * hermiteTensor k.1 (S - k.1) y := fun {P} _ {c} {k} hP ↦ by
    rw [sum_eq_single k (fun i _ hik ↦ by simp [(hP i).not.mpr hik])
      (fun h ↦ absurd (mem_univ k) h), ite_eq_left_iff.mpr fun h ↦ absurd ((hP k).mpr rfl) h]
  rw [hs (k := j) (fun _ ↦ Iff.rfl)]; congr 1
  · congr 1; by_cases hj0 : j.1 = 0; · simp [hj0]
    · rw [hs (k := ⟨j.1 - 1, by omega⟩) (fun i ↦ ⟨fun h ↦ Fin.ext (by dsimp; omega),
        fun h ↦ by rw [h]; dsimp; omega⟩)]; simp [show S - (j.1 - 1) = S - j.1 + 1 by omega]
  · by_cases hjS : j.1 = S; · simp [hjS]
    · rw [hs (k := ⟨j.1 + 1, by omega⟩) (fun i ↦ ⟨fun h ↦ Fin.ext (by dsimp; omega),
        fun h ↦ by rw [h]⟩)]; dsimp; rw [show S - (j.1 + 1) = S - j.1 - 1 by omega]

/-- Action of `rwaHamiltonianOp` on a fixed-excitation Fock sum via `rwaFockMatrix`. -/
theorem rwaHamiltonianOp_sum_hermiteTensor (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (S : ℕ)
    (v : Fin (S + 1) → ℂ) (y : ℝ × ℝ) :
    rwaHamiltonianOp ω₁ ω₂ ħ A₁₂ A₂₁ B C
        (fun q ↦ ∑ j : Fin (S + 1), v j * hermiteTensor j.1 (S - j.1) q) y =
      ∑ n : Fin (S + 1), (rwaFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C S *ᵥ v) n *
        hermiteTensor n.1 (S - n.1) y := by
  have hd : ∀ a b, Differentiable ℝ (hermiteTensor a b) :=
    fun a b ↦ (contDiff_hermiteTensor a b).differentiable (by norm_num)
  obtain ⟨hc₁, hm₁⟩ := op₁_lin (d := createOp₁) (-1) fun _ _ ↦ by simp [createOp₁_apply]; ring
  obtain ⟨ha₁, hma₁⟩ := op₁_lin (d := annihilOp₁) 1 fun _ _ ↦ by simp [annihilOp₁_apply]
  obtain ⟨hc₂, hm₂⟩ := op₂_lin (d := createOp₂) (-1) fun _ _ ↦ by simp [createOp₂_apply]; ring
  obtain ⟨ha₂, _⟩ := op₂_lin (d := annihilOp₂) 1 fun _ _ ↦ by simp [annihilOp₂_apply]
  let SumLin (d : (ℝ × ℝ → ℂ) → ℝ × ℝ → ℂ) := ∀ (c : Fin (S + 1) → ℂ)
    (g : Fin (S + 1) → ℝ × ℝ → ℂ), (∀ j, Differentiable ℝ (g j)) →
      d (fun q ↦ ∑ j, c j * g j q) = fun q ↦ ∑ j, c j * d (g j) q
  have hop (d₁ d₂ : (ℝ × ℝ → ℂ) → ℝ × ℝ → ℂ) {k : Fin (S + 1) → ℂ} {a b : Fin (S + 1) → ℕ}
      (hs1 : SumLin d₁) (hs2 : SumLin d₂)
      (hcm : ∀ c (φ : ℝ × ℝ → ℂ) q, d₁ (fun z ↦ c * φ z) q = c * d₁ φ q)
      (hact : ∀ j q, d₂ (hermiteTensor j.1 (S - j.1)) q = k j * hermiteTensor (a j) (b j) q) :
      d₁ (d₂ (fun q ↦ ∑ j : Fin (S + 1), v j * hermiteTensor j.1 (S - j.1) q)) y =
        ∑ j : Fin (S + 1), v j * d₁ (d₂ (hermiteTensor j.1 (S - j.1))) y := by
    rw [hs2 v _ (fun j ↦ hd _ _)]; simp_rw [hact, ← mul_assoc]
    rw [hs1 _ _ (fun j ↦ hd _ _)]; refine sum_congr rfl fun j _ ↦ ?_
    rw [funext (hact j), hcm]; ring
  rw [rwaHamiltonianOp_apply,
    hop createOp₁ annihilOp₁ hc₁ ha₁ hm₁ (fun _ _ ↦ annihilOp₁_hermiteTensor _ _ _),
    hop createOp₂ annihilOp₂ hc₂ ha₂ hm₂ (fun _ _ ↦ annihilOp₂_hermiteTensor _ _ _),
    hop annihilOp₁ createOp₂ ha₁ hc₂ hma₁ (fun _ _ ↦ createOp₂_hermiteTensor _ _ _),
    hop createOp₁ annihilOp₂ hc₁ ha₂ hm₁ (fun _ _ ↦ annihilOp₂_hermiteTensor _ _ _)]
  trans ∑ j : Fin (S + 1), v j * rwaHamiltonianOp ω₁ ω₂ ħ A₁₂ A₂₁ B C
      (hermiteTensor j.1 (S - j.1)) y
  · simp only [rwaHamiltonianOp_apply, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  simp_rw [rwaHamiltonianOp_hermiteTensor, mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, sum_mul]; exact sum_congr rfl fun j _ ↦ by ring

/-! ## RWA SU(2) Parameters and Spin-`S/2` Exponential Theorem -/

/-- Exact `SU(2)` 2×2 evolution parameters `(u₁₁(t), u₁₂(t))` for the RWA Fock block. -/
def rwaSU2Param (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (t : ℝ) : ℂ × ℂ :=
  let α₀ := (ω₂ - ω₁) / 2; let η := -Complex.I * (rwaBeta A₁₂ A₂₁ B C / (ħ : ℂ))
  let ωR := Real.sqrt (α₀ ^ 2 + ‖η‖ ^ 2)
  if ωR = 0 then (1, 0) else ((Real.cos (ωR * t) : ℂ) + Complex.I *
    ((α₀ / ωR * Real.sin (ωR * t) : ℝ) : ℂ), η * ((Real.sin (ωR * t) / ωR : ℝ) : ℂ))
theorem rwaSU2Param_def : rwaSU2Param = fun (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (t : ℝ) ↦
    let α₀ := (ω₂ - ω₁) / 2; let η := -Complex.I * (rwaBeta A₁₂ A₂₁ B C / (ħ : ℂ))
    let ωR := Real.sqrt (α₀ ^ 2 + ‖η‖ ^ 2)
    if ωR = 0 then (1, 0) else ((Real.cos (ωR * t) : ℂ) + Complex.I *
      ((α₀ / ωR * Real.sin (ωR * t) : ℝ) : ℂ), η * ((Real.sin (ωR * t) / ωR : ℝ) : ℂ)) := (rfl)
@[simp] theorem rwaSU2Param_apply (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (t : ℝ) :
    rwaSU2Param ω₁ ω₂ ħ A₁₂ A₂₁ B C t = let α₀ := (ω₂ - ω₁) / 2
      let η := -Complex.I * (rwaBeta A₁₂ A₂₁ B C / (ħ : ℂ))
      let ωR := Real.sqrt (α₀ ^ 2 + ‖η‖ ^ 2)
      if ωR = 0 then (1, 0) else ((Real.cos (ωR * t) : ℂ) + Complex.I *
        ((α₀ / ωR * Real.sin (ωR * t) : ℝ) : ℂ),
        η * ((Real.sin (ωR * t) / ωR : ℝ) : ℂ)) := (rfl)

/-- Identity initial condition `rwaSU2Param ... 0 = (1, 0)`. -/
theorem rwaSU2Param_zero (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) :
    rwaSU2Param ω₁ ω₂ ħ A₁₂ A₂₁ B C 0 = (1, 0) := by
  rw [rwaSU2Param_apply]; dsimp only; split_ifs <;> simp

/-- `SU(2)` group-homomorphism law for `rwaSU2Param` under time addition. -/
theorem rwaSU2Param_comp (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (t h : ℝ) :
    let u₁₁ := fun τ ↦ (rwaSU2Param ω₁ ω₂ ħ A₁₂ A₂₁ B C τ).1
    let u₁₂ := fun τ ↦ (rwaSU2Param ω₁ ω₂ ħ A₁₂ A₂₁ B C τ).2
    u₁₁ h * u₁₁ t - u₁₂ h * star (u₁₂ t) = u₁₁ (t + h) ∧
    u₁₁ h * u₁₂ t + u₁₂ h * star (u₁₁ t) = u₁₂ (t + h) := by
  dsimp only; simp only [rwaSU2Param_apply]
  set α₀ := (ω₂ - ω₁) / 2; set η := -Complex.I * (rwaBeta A₁₂ A₂₁ B C / (ħ : ℂ))
  set ωR := Real.sqrt (α₀ ^ 2 + ‖η‖ ^ 2)
  split_ifs with hω; · simp
  · have hη : η * starRingEnd ℂ η = (‖η‖ ^ 2 : ℝ) := by rw [Complex.mul_conj']; push_cast; rfl
    have hωC : (ωR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    simp only [star_mul, star_add, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    simp_rw [mul_add ωR t h, Real.cos_add, Real.sin_add]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div]
    refine ⟨?_, by field_simp [hωC]; ring⟩
    field_simp [hωC]; rw [mul_assoc _ η ((starRingEnd ℂ) η), hη]; ring_nf
    rw [(by exact_mod_cast Real.sq_sqrt (by positivity) :
      (ωR : ℂ) ^ 2 = (α₀ : ℂ) ^ 2 + (‖η‖ ^ 2 : ℝ))]; ring_nf; rw [Complex.I_sq]; ring

/-- Unitarity `‖u₁₁‖² + ‖u₁₂‖² = 1` of the `rwaSU2Param` parameters. -/
theorem rwaSU2Param_normSq (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (t : ℝ) :
    ‖(rwaSU2Param ω₁ ω₂ ħ A₁₂ A₂₁ B C t).1‖ ^ 2 +
      ‖(rwaSU2Param ω₁ ω₂ ħ A₁₂ A₂₁ B C t).2‖ ^ 2 = 1 := by
  rw [rwaSU2Param_apply]; dsimp only
  set α₀ := (ω₂ - ω₁) / 2; set η := -Complex.I * (rwaBeta A₁₂ A₂₁ B C / (ħ : ℂ))
  set ωR := Real.sqrt (α₀ ^ 2 + ‖η‖ ^ 2)
  split_ifs with hω; · norm_num
  · dsimp only; have hsq : ωR ^ 2 = α₀ ^ 2 + ‖η‖ ^ 2 := Real.sq_sqrt (by positivity)
    rw [mul_comm Complex.I _, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, div_pow, div_pow, div_pow]
    field_simp [pow_ne_zero 2 hω]; dsimp [α₀] at hsq; rw [hsq]; ring_nf; rw [Real.cos_sq']; ring

private lemma star_rwaGamma_eq_rwaBeta {A₁₂ A₂₁ B C : ℂ} (hA : A₁₂.re = A₂₁.re)
    (hBC : B.im = C.im) : star (rwaGamma A₁₂ A₂₁ B C) = rwaBeta A₁₂ A₂₁ B C := by
  simp only [rwaGamma_apply, rwaBeta_apply, Complex.star_def, Complex.ext_iff, Complex.add_re,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
    Complex.neg_re, Complex.add_im, Complex.sub_im, Complex.neg_im]
  exact ⟨by linarith, by linarith⟩
private lemma two_norm_rwaBeta_eq_rabi (A₁₂ A₂₁ B C : ℂ) (hA : A₁₂.re = A₂₁.re)
    (hBC : B.im = C.im) :
    2 * ‖rwaBeta A₁₂ A₂₁ B C‖ = Real.sqrt (‖B - C‖ ^ 2 + ‖A₁₂ - A₂₁‖ ^ 2) := by
  have hg : ‖rwaGamma A₁₂ A₂₁ B C‖ = ‖rwaBeta A₁₂ A₂₁ B C‖ := by
    rw [← star_rwaGamma_eq_rwaBeta hA hBC, norm_star]
  rw [rabiFreq_eq_rwaBetaGamma, hg, ← two_mul, ← Real.sqrt_mul (by norm_num),
    show (2 : ℝ) * (2 * ‖rwaBeta A₁₂ A₂₁ B C‖ ^ 2) = (2 * ‖rwaBeta A₁₂ A₂₁ B C‖) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
private lemma rabiFreq_pos_ħ {ħ : ℝ} {A₁₂ A₂₁ B C : ℂ} (hΩ : 0 < rabiFreq ħ A₁₂ A₂₁ B C) :
    0 < ħ := by_contra fun h ↦ by
  rw [rabiFreq_apply] at hΩ
  exact absurd (div_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (not_lt.mp h)) hΩ.not_ge
private lemma rwaBeta_eq_zero_of_rabiFreq_eq_zero {ħ : ℝ} (hħ : ħ ≠ 0) {A₁₂ A₂₁ B C : ℂ}
    (hA : A₁₂.re = A₂₁.re) (hBC : B.im = C.im) (hΩ : rabiFreq ħ A₁₂ A₂₁ B C = 0) :
    rwaBeta A₁₂ A₂₁ B C = 0 := norm_eq_zero.mp (by
  rw [rabiFreq_apply, div_eq_zero_iff] at hΩ
  linarith [hΩ.resolve_right hħ, two_norm_rwaBeta_eq_rabi A₁₂ A₂₁ B C hA hBC])
private lemma two_norm_eta_eq_rabi {ħ : ℝ} {A₁₂ A₂₁ B C : ℂ} (hA : A₁₂.re = A₂₁.re)
    (hBC : B.im = C.im) (hΩ : 0 < rabiFreq ħ A₁₂ A₂₁ B C) :
    2 * ‖-Complex.I * (rwaBeta A₁₂ A₂₁ B C / (ħ : ℂ))‖ = rabiFreq ħ A₁₂ A₂₁ B C := by
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (rabiFreq_pos_ħ hΩ).le, mul_div_assoc',
    two_norm_rwaBeta_eq_rabi A₁₂ A₂₁ B C hA hBC, ← rabiFreq_apply]

/-- Effective SU(2) oscillation frequency `2 ωR` in terms of `rabiFreq` and `detuningParam`. -/
theorem rwaSU2Param_freq_eq (ω₁ ω₂ ħ : ℝ) {A₁₂ A₂₁ B C : ℂ} (hA : A₁₂.re = A₂₁.re)
    (hBC : B.im = C.im) (hΩ : 0 < rabiFreq ħ A₁₂ A₂₁ B C) :
    2 * Real.sqrt (((ω₂ - ω₁) / 2) ^ 2 + ‖-Complex.I * (rwaBeta A₁₂ A₂₁ B C / (ħ : ℂ))‖ ^ 2) =
      rabiFreq ħ A₁₂ A₂₁ B C *
        Real.sqrt (1 + detuningParam ω₁ ω₂ (rabiFreq ħ A₁₂ A₂₁ B C) ^ 2) := by
  set Ω := rabiFreq ħ A₁₂ A₂₁ B C
  have h2 := congrArg (· ^ 2) (two_norm_eta_eq_rabi hA hBC hΩ); rw [mul_pow] at h2
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    (by linarith : ‖-Complex.I * (rwaBeta A₁₂ A₂₁ B C / (ħ : ℂ))‖ ^ 2 = Ω ^ 2 / 4),
    detuningParam_apply]; field_simp [hΩ.ne']; ring

/-- Zero-coupling specialization: when `rabiFreq = 0`, `ωR = |ω₂ - ω₁| / 2`. -/
theorem rwaSU2Param_freq_eq_of_rabiFreq_eq_zero (ω₁ ω₂ : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0)
    {A₁₂ A₂₁ B C : ℂ} (hA : A₁₂.re = A₂₁.re) (hBC : B.im = C.im)
    (hΩ : rabiFreq ħ A₁₂ A₂₁ B C = 0) :
    Real.sqrt (((ω₂ - ω₁) / 2) ^ 2 + ‖-Complex.I * (rwaBeta A₁₂ A₂₁ B C / (ħ : ℂ))‖ ^ 2) =
      |ω₂ - ω₁| / 2 := by
  rw [rwaBeta_eq_zero_of_rabiFreq_eq_zero hħ hA hBC hΩ, zero_div, mul_zero, norm_zero,
    zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_div, abs_two]

private lemma normAlg_ode_eq_exp {F : Type*} [NormedRing F] [NormedAlgebra ℝ F] [CompleteSpace F]
    (A : F) (W : ℝ → F) (hW0 : W 0 = 1) (hWadd : ∀ τ h : ℝ, W (τ + h) = W h * W τ)
    (hd0 : HasDerivAt W A 0) (t : ℝ) : NormedSpace.exp (t • (-A)) * W t = 1 := by
  have hd_all : ∀ τ : ℝ, HasDerivAt W (A * W τ) τ := fun τ ↦
    (((hd0.mul_const (W τ)).scomp_of_eq τ ((hasDerivAt_id' τ).sub_const τ)
      (sub_self τ).symm).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
        dsimp; rw [← hWadd, show τ + (x - τ) = x by ring])).congr_deriv (one_smul ℝ _)
  have hG : ∀ τ : ℝ, HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (-A)) * W u) 0 τ := fun τ ↦ by
    convert (hasDerivAt_exp_smul_const (-A) τ).fun_mul (hd_all τ) using 1; noncomm_ring
  simpa [NormedSpace.exp_zero, hW0] using
    is_const_of_deriv_eq_zero (fun τ ↦ (hG τ).differentiableAt) (fun τ ↦ (hG τ).deriv) t 0
private lemma hasDerivAt_su2Monomial_zero {u₁ u₂ v₁ v₂ : ℝ → ℂ} {u₁' u₂' v₁' v₂' : ℂ}
    (hu₁0 : u₁ 0 = 1) (hu₂0 : u₂ 0 = 0) (hv₁0 : v₁ 0 = 0) (hv₂0 : v₂ 0 = 1)
    (hu₁ : HasDerivAt u₁ u₁' 0) (hu₂ : HasDerivAt u₂ u₂' 0)
    (hv₁ : HasDerivAt v₁ v₁' 0) (hv₂ : HasDerivAt v₂ v₂' 0) (k a b l : ℕ) :
    HasDerivAt (fun τ ↦ u₁ τ ^ k * u₂ τ ^ a * v₁ τ ^ b * v₂ τ ^ l)
      (if a = 0 ∧ b = 0 then (k : ℂ) * u₁' + (l : ℂ) * v₂'
        else if a = 1 ∧ b = 0 then u₂' else if a = 0 ∧ b = 1 then v₁' else 0) 0 := by
  have hp : ∀ (w : ℝ → ℂ) (w' : ℂ), w 0 = 0 → HasDerivAt w w' 0 → ∀ m : ℕ,
      HasDerivAt (fun τ ↦ w τ ^ m) (if m = 1 then w' else 0) 0 := fun w w' hw0 hw m ↦ by
    rcases m with _ | _ | m <;> [simp [hasDerivAt_const]; simpa using hw;
      simpa [hw0, Nat.succ_ne_zero] using hw.fun_pow (m + 2)]
  have hfull := (by simpa [hu₁0, hv₂0, one_pow] using (hu₁.fun_pow k).fun_mul (hv₂.fun_pow l) :
    HasDerivAt (fun τ ↦ u₁ τ ^ k * v₂ τ ^ l) ((k : ℂ) * u₁' + (l : ℂ) * v₂') 0).fun_mul
      ((hp u₂ u₂' hu₂0 hu₂ a).fun_mul (hp v₁ v₁' hv₁0 hv₁ b))
  rw [show (fun τ ↦ u₁ τ ^ k * v₂ τ ^ l * (u₂ τ ^ a * v₁ τ ^ b)) =
      (fun τ ↦ u₁ τ ^ k * u₂ τ ^ a * v₁ τ ^ b * v₂ τ ^ l) from funext fun _ ↦ by ring] at hfull
  convert hfull using 1
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp [hu₁0, hu₂0, hv₁0, hv₂0]
private lemma sqrt_ratio_mul_nat {a b c d : ℕ} (ha : a = c + 1) (hb : d = b + 1) :
    Real.sqrt (((c.factorial * d.factorial : ℕ) : ℝ) /
      ((a.factorial * b.factorial : ℕ) : ℝ)) * (a : ℝ) = Real.sqrt ((a : ℝ) * (d : ℝ)) := by
  rw [Nat.cast_mul, Nat.cast_mul, ha, hb, Nat.factorial_succ, Nat.factorial_succ]; push_cast
  rw [show (c.factorial : ℝ) * (((b : ℝ) + 1) * b.factorial) / (((c : ℝ) + 1) * c.factorial *
      b.factorial) = ((b : ℝ) + 1) / ((c : ℝ) + 1) by field_simp,
    Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (c : ℝ) + 1)).ne']
  rw [Real.sq_sqrt (by positivity)]
private lemma hasDerivAt_su2MatrixEntry_zero {u₁₁ u₁₂ : ℝ → ℂ} {u₁₁' u₁₂' : ℂ}
    (h10 : u₁₁ 0 = 1) (h20 : u₁₂ 0 = 0) (hu₁₁ : HasDerivAt u₁₁ u₁₁' 0)
    (hu₁₂ : HasDerivAt u₁₂ u₁₂' 0) {S : ℕ} (n j : Fin (S + 1)) :
    HasDerivAt (fun τ ↦ su2MatrixEntry (u₁₁ τ) (u₁₂ τ) j.1 (S - j.1) n.1)
      ((if n = j then (j.1 : ℂ) * u₁₁' + ((S - j.1 : ℕ) : ℂ) * star u₁₁' else 0) +
        (if n.1 + 1 = j.1 then (Real.sqrt ((j.1 : ℝ) * ((S - j.1 : ℕ) + 1)) : ℂ) * u₁₂' else 0)
        + (if n.1 = j.1 + 1 then (Real.sqrt (((j.1 : ℝ) + 1) * (S - j.1 : ℕ)) : ℂ) * (-star u₁₂')
          else 0)) 0 := by
  have hjS := Nat.lt_succ_iff.mp j.2
  have hnS : n.1 ≤ j.1 + (S - j.1) := by have := Nat.lt_succ_iff.mp n.2; omega
  rw [show (fun τ ↦ su2MatrixEntry (u₁₁ τ) (u₁₂ τ) j.1 (S - j.1) n.1) = fun τ ↦
      (Real.sqrt (((Nat.factorial n.1 * Nat.factorial (S - n.1) : ℕ) : ℝ) /
        ((Nat.factorial j.1 * Nat.factorial (S - j.1) : ℕ) : ℝ)) : ℂ) *
        ∑ k ∈ range (min j.1 n.1 + 1), (j.1.choose k : ℂ) * ((S - j.1).choose (n.1 - k) : ℂ) *
          (u₁₁ τ ^ k * u₁₂ τ ^ (j.1 - k) * (-star (u₁₂ τ)) ^ (n.1 - k) *
            star (u₁₁ τ) ^ (S - j.1 - (n.1 - k))) from ?_]
  · refine ((HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_su2Monomial_zero h10 h20 (by simp [h20])
        (by simp [h10]) hu₁₁ hu₁₂ hu₁₂.star.neg hu₁₁.star k (j.1 - k) (n.1 - k)
        (S - j.1 - (n.1 - k))).const_mul _).const_mul _).congr_deriv ?_
    rw [sum_eq_single (min j.1 n.1) (fun k hk _ ↦ by
          have := Nat.lt_succ_iff.mp (mem_range.mp hk)
          simp only [show ¬(j.1 - k = 0 ∧ n.1 - k = 0) by omega,
            show ¬(j.1 - k = 1 ∧ n.1 - k = 0) by omega,
            show ¬(j.1 - k = 0 ∧ n.1 - k = 1) by omega, ↓reduceIte, mul_zero])
        (fun h ↦ absurd (mem_range.mpr (Nat.lt_succ_self _)) h)]
    by_cases hnj : n = j; · subst hnj; rw [div_self (by positivity)]; simp
    · by_cases h1 : n.1 + 1 = j.1
      · have hSn : S - n.1 = S - j.1 + 1 := by omega
        have hsr := sqrt_ratio_mul_nat (show j.1 = n.1 + 1 by omega) hSn
        rw [hSn, Nat.cast_add, Nat.cast_one] at hsr
        rw [min_eq_right (by omega : n.1 ≤ j.1), hSn, show j.1 - n.1 = 1 by omega, Nat.sub_self,
          show j.1.choose n.1 = j.1 by rw [← h1, Nat.choose_succ_self_right]]
        simp only [hnj, h1, show ¬(n.1 = j.1 + 1) by omega, ↓reduceIte, zero_add, add_zero,
          Nat.choose_zero_right, Nat.cast_one, mul_one, one_ne_zero, and_self, false_and]
        rw [← mul_assoc]; congr 1; exact_mod_cast hsr
      · by_cases h2 : n.1 = j.1 + 1
        · have hsr := sqrt_ratio_mul_nat (show S - j.1 = S - n.1 + 1 by omega) h2
          rw [mul_comm (S - n.1).factorial, mul_comm (S - j.1).factorial, h2, Nat.cast_add,
            Nat.cast_one, mul_comm ((S - j.1 : ℕ) : ℝ) _] at hsr
          rw [h2, min_eq_left (Nat.le_succ _), Nat.sub_self, show j.1 + 1 - j.1 = 1 by omega]
          simp only [hnj, show ¬(j.1 + 1 + 1 = j.1) by omega, ↓reduceIte, zero_add, add_zero,
            Nat.choose_self, Nat.choose_one_right, Nat.cast_one, one_mul, one_ne_zero, and_false,
            and_self]; rw [← mul_assoc]; congr 1; exact_mod_cast hsr
        · simp [hnj, h1, h2, show ¬(j.1 - min j.1 n.1 = 0 ∧ n.1 - min j.1 n.1 = 0) by omega,
            show ¬(j.1 - min j.1 n.1 = 1 ∧ n.1 - min j.1 n.1 = 0) by omega,
            show ¬(j.1 - min j.1 n.1 = 0 ∧ n.1 - min j.1 n.1 = 1) by omega]
  · ext τ; rw [su2MatrixEntry_apply, su2SpinCoeff_eq_sum _ _ _ _ hnS, Nat.add_sub_cancel' hjS]
    congr 1; exact sum_congr rfl fun _ _ ↦ by ring
private lemma hasDerivAt_rwaSU2Param_zero (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) :
    HasDerivAt (fun τ ↦ (rwaSU2Param ω₁ ω₂ ħ A₁₂ A₂₁ B C τ).1)
      (Complex.I * (((ω₂ - ω₁) / 2 : ℝ) : ℂ)) 0 ∧
    HasDerivAt (fun τ ↦ (rwaSU2Param ω₁ ω₂ ħ A₁₂ A₂₁ B C τ).2)
      (-Complex.I * (rwaBeta A₁₂ A₂₁ B C / (ħ : ℂ))) 0 := by
  simp_rw [rwaSU2Param_apply]
  set α₀ := (ω₂ - ω₁) / 2; set η := -Complex.I * (rwaBeta A₁₂ A₂₁ B C / (ħ : ℂ))
  set ωR := Real.sqrt (α₀ ^ 2 + ‖η‖ ^ 2)
  by_cases hω : ωR = 0
  · have hsq := (Real.sqrt_eq_zero (by positivity)).mp hω
    simp only [hω, ↓reduceIte, (by nlinarith : α₀ = 0), Complex.ofReal_zero, mul_zero,
      norm_eq_zero.mp (by nlinarith : ‖η‖ = 0)]
    exact ⟨hasDerivAt_const (0 : ℝ) (1 : ℂ), hasDerivAt_const (0 : ℝ) (0 : ℂ)⟩
  · have hlin : HasDerivAt (fun τ : ℝ ↦ ωR * τ) ωR 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul ωR
    have hcos : HasDerivAt (fun τ ↦ Real.cos (ωR * τ)) 0 0 := by simpa using hlin.cos
    have hsin : HasDerivAt (fun τ ↦ Real.sin (ωR * τ)) ωR 0 := by simpa using hlin.sin
    simp only [hω, ↓reduceIte]
    refine ⟨(hcos.ofReal_comp.fun_add ((hsin.const_mul (α₀ / ωR)).ofReal_comp.const_mul
        Complex.I)).congr_deriv ?_, ((hsin.div_const ωR).ofReal_comp.const_mul η).congr_deriv ?_⟩
    · simp only [Complex.ofReal_zero, zero_add]; congr 1
      exact_mod_cast (by field_simp [hω] : α₀ / ωR * ωR = α₀)
    · rw [show (ωR / ωR : ℝ) = 1 by field_simp [hω]]; simp

/-- Exact spin-`S/2` SU(2) representation of the RWA Fock-block propagator matrix exponential. -/
theorem exp_rwaFockMatrix_eq_su2MatrixEntry (ω₁ ω₂ : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0)
    {A₁₂ A₂₁ B C : ℂ} (hA : A₁₂.re = A₂₁.re) (hBC : B.im = C.im)
    (S : ℕ) (n j : Fin (S + 1)) (t : ℝ) :
    NormedSpace.exp
        (((-Complex.I * (t : ℂ) / (ħ : ℂ)) • rwaFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C S)) n j =
      Complex.exp (-Complex.I * (((ω₁ + ω₂) / 2 * ((S : ℝ) + 1) * t : ℝ) : ℂ)) *
        su2MatrixEntry (rwaSU2Param ω₁ ω₂ ħ A₁₂ A₂₁ B C t).1
          (rwaSU2Param ω₁ ω₂ ħ A₁₂ A₂₁ B C t).2 j.1 (S - j.1) n.1 := by
  let c₀ := (ω₁ + ω₂) / 2 * ((S : ℝ) + 1); set u := rwaSU2Param ω₁ ω₂ ħ A₁₂ A₂₁ B C
  let A : Matrix (Fin (S + 1)) (Fin (S + 1)) ℂ :=
    (-Complex.I / (ħ : ℂ)) • rwaFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C S
  let W : ℝ → Matrix (Fin (S + 1)) (Fin (S + 1)) ℂ := fun τ ↦ Matrix.of fun a b ↦
    Complex.exp (-Complex.I * ((c₀ * τ : ℝ) : ℂ)) *
      su2MatrixEntry (u τ).1 (u τ).2 b.1 (S - b.1) a.1
  have hW0 : W 0 = 1 := by
    ext a b; simp only [W, Matrix.of_apply, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
      one_mul, rwaSU2Param_zero, su2MatrixEntry_one_zero, Matrix.one_apply, u]
    by_cases hab : a = b <;> simp [hab, Fin.val_injective.eq_iff]
  have hWadd : ∀ τ h : ℝ, W (τ + h) = W h * W τ := fun τ h ↦ by
    ext a b; simp only [W, Matrix.of_apply, Matrix.mul_apply]
    have hcomp := rwaSU2Param_comp ω₁ ω₂ ħ A₁₂ A₂₁ B C h τ; dsimp only at hcomp
    have hsu := su2MatrixEntry_comp (u τ).1 (u τ).2 (u h).1 (u h).2 b.1 (S - b.1) a.1
    rw [add_comm h τ] at hcomp; rw [hcomp.1, hcomp.2, Nat.add_sub_cancel'
      (Nat.lt_succ_iff.mp b.2), ← Fin.sum_univ_eq_sum_range] at hsu
    rw [show -Complex.I * ((c₀ * (τ + h) : ℝ) : ℂ) = -Complex.I * ((c₀ * h : ℝ) : ℂ) +
      -Complex.I * ((c₀ * τ : ℝ) : ℂ) by push_cast; ring, Complex.exp_add, hsu, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hd_ent : ∀ a b, HasDerivAt (fun τ ↦ W τ a b) (A a b) 0 := fun a b ↦ by
    obtain ⟨hu1, hu2⟩ := hasDerivAt_rwaSU2Param_zero ω₁ ω₂ ħ A₁₂ A₂₁ B C
    refine ((by simpa using ((((hasDerivAt_id (0 : ℝ)).const_mul c₀).ofReal_comp).const_mul
        (-Complex.I)).cexp : HasDerivAt (fun τ ↦ Complex.exp (-Complex.I * ((c₀ * τ : ℝ) : ℂ)))
        (-Complex.I * c₀) 0).fun_mul (hasDerivAt_su2MatrixEntry_zero
      (by rw [rwaSU2Param_zero]) (by rw [rwaSU2Param_zero]) hu1 hu2 a b)).congr_deriv ?_
    have hstarη : -(starRingEnd ℂ) (-Complex.I * (rwaBeta A₁₂ A₂₁ B C / (ħ : ℂ))) =
        -Complex.I * (rwaGamma A₁₂ A₂₁ B C / (ħ : ℂ)) := by
      simp only [map_neg, map_mul, Complex.conj_I, map_div₀, Complex.conj_ofReal,
        ← Complex.star_def, ← star_rwaGamma_eq_rwaBeta hA hBC, star_star]; ring
    dsimp [A]; rw [rwaFockMatrix_entry_eq', rwaSU2Param_zero, su2MatrixEntry_one_zero, hstarη]
    simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul, mul_add]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte, show ¬(a.1 + 1 = a.1) by omega,
        show ¬(a.1 = a.1 + 1) by omega, mul_zero, add_zero, map_mul, Complex.conj_I,
        Complex.conj_ofReal]; dsimp [c₀]; push_cast
      rw [(by exact_mod_cast (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp a.2)).symm :
        (S : ℂ) = (a.1 : ℂ) + ((S - a.1 : ℕ) : ℂ))]
      field_simp [Complex.ofReal_ne_zero.mpr hħ]; ring
    · simp only [hab, show a.1 ≠ b.1 from fun h ↦ hab (Fin.ext h), ↓reduceIte, mul_zero,
        zero_add]; split_ifs <;> ring
  have hGconst : NormedSpace.exp (t • (-A)) * W t = 1 := by
    have hm (M : Matrix (Fin (S + 1)) (Fin (S + 1)) ℂ) :
        M = ∑ a, ∑ b, M a b • Matrix.single a b (1 : ℂ) := by
      simp only [Matrix.smul_single, smul_eq_mul, mul_one, ← Matrix.matrix_eq_sum_single]
    open scoped Matrix.Norms.Operator in
    refine normAlg_ode_eq_exp A W hW0 hWadd ?_ t
    rw [show W = fun τ ↦ ∑ a, ∑ b, W τ a b • Matrix.single a b (1 : ℂ) from funext fun τ ↦
      hm _, hm A]
    exact HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦ (hd_ent a b).smul_const _
  have heq : W t = NormedSpace.exp (t • A) := by
    rw [← one_mul (W t), ← show NormedSpace.exp (t • A) * NormedSpace.exp (t • (-A)) = 1 by
      rw [← Matrix.exp_add_of_commute _ _ (by rw [smul_neg]; exact (Commute.refl _).neg_right),
        smul_neg, add_neg_cancel, NormedSpace.exp_zero], mul_assoc, hGconst, mul_one]
  rw [← show t • A = (-Complex.I * (t : ℂ) / (ħ : ℂ)) • rwaFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C S
    by dsimp [A]; ext; simp [Complex.real_smul]; ring]
  exact congrArg (· n j) heq.symm

/-! ## Nonstationary RWA Wave Function, Schrödinger Equation, and Probability Laws -/

/-- Exact RWA Fock-state expansion coefficient `c_{n, s₁+s₂-n}(t)` from matrix exponentiation. -/
def rwaFockCoeff (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (s₁ s₂ n : ℕ) (t : ℝ) : ℂ :=
  if hn : n ≤ s₁ + s₂ then NormedSpace.exp
    (((-Complex.I * (t : ℂ) / (ħ : ℂ)) • rwaFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C (s₁ + s₂)))
    ⟨n, Nat.lt_succ_of_le hn⟩ ⟨s₁, Nat.lt_succ_of_le (Nat.le_add_right s₁ s₂)⟩ else 0
theorem rwaFockCoeff_def : rwaFockCoeff = fun (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ)
    (s₁ s₂ n : ℕ) (t : ℝ) ↦ if hn : n ≤ s₁ + s₂ then NormedSpace.exp (((-Complex.I * (t : ℂ) /
      (ħ : ℂ)) • rwaFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C (s₁ + s₂))) ⟨n, Nat.lt_succ_of_le hn⟩
    ⟨s₁, Nat.lt_succ_of_le (Nat.le_add_right s₁ s₂)⟩ else 0 := (rfl)
@[simp] theorem rwaFockCoeff_apply (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (s₁ s₂ n : ℕ) (t : ℝ) :
    rwaFockCoeff ω₁ ω₂ ħ A₁₂ A₂₁ B C s₁ s₂ n t = if hn : n ≤ s₁ + s₂ then NormedSpace.exp
      (((-Complex.I * (t : ℂ) / (ħ : ℂ)) • rwaFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C (s₁ + s₂)))
      ⟨n, Nat.lt_succ_of_le hn⟩ ⟨s₁, Nat.lt_succ_of_le (Nat.le_add_right s₁ s₂)⟩ else 0 := (rfl)

/-- Exact time-dependent RWA wave function `Ψ(x₁, x₂, t)` with initial state `|s₁, s₂⟩`. -/
def rwaWaveFun (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (s₁ s₂ : ℕ) (t : ℝ) (x : ℝ × ℝ) : ℂ :=
  ∑ n ∈ range (s₁ + s₂ + 1),
    rwaFockCoeff ω₁ ω₂ ħ A₁₂ A₂₁ B C s₁ s₂ n t * hermiteTensor n (s₁ + s₂ - n) x
theorem rwaWaveFun_def : rwaWaveFun = fun ω₁ ω₂ ħ A₁₂ A₂₁ B C s₁ s₂ t x ↦ ∑ n ∈ range (s₁ + s₂ +
    1), rwaFockCoeff ω₁ ω₂ ħ A₁₂ A₂₁ B C s₁ s₂ n t * hermiteTensor n (s₁ + s₂ - n) x := (rfl)
@[simp] theorem rwaWaveFun_apply (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (s₁ s₂ : ℕ) (t : ℝ)
    (x : ℝ × ℝ) : rwaWaveFun ω₁ ω₂ ħ A₁₂ A₂₁ B C s₁ s₂ t x = ∑ n ∈ range (s₁ + s₂ + 1),
    rwaFockCoeff ω₁ ω₂ ħ A₁₂ A₂₁ B C s₁ s₂ n t * hermiteTensor n (s₁ + s₂ - n) x := (rfl)

/-- Initial condition: `Ψ(x₁, x₂, 0) = |s₁, s₂⟩(x₁, x₂)`. -/
theorem rwaWaveFun_zero (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (s₁ s₂ : ℕ) (x : ℝ × ℝ) :
    rwaWaveFun ω₁ ω₂ ħ A₁₂ A₂₁ B C s₁ s₂ 0 x = hermiteTensor s₁ s₂ x := by
  rw [rwaWaveFun_apply, ← Fin.sum_univ_eq_sum_range, sum_eq_single
    ⟨s₁, Nat.lt_succ_of_le (Nat.le_add_right s₁ s₂)⟩
    (fun n _ hn ↦ by simp [rwaFockCoeff_apply, Nat.lt_succ_iff.mp n.2, hn])
    (fun h ↦ absurd (mem_univ _) h)]; simp [rwaFockCoeff_apply]

private lemma matrix_entry_hasDerivAt_exp {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (t : ℝ) (i j : m) : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • A) i j)
      ((A * NormedSpace.exp (t • A)) i j) t := by
  open scoped Matrix.Norms.Operator in
  rw [hasDerivAt_iff_tendsto]; exact squeeze_zero (fun _ ↦ by positivity) (fun τ ↦
    mul_le_mul_of_nonneg_left (Matrix.norm_apply_le_linfty_opNorm (NormedSpace.exp (τ • A) -
      NormedSpace.exp (t • A) - (τ - t) • (A * NormedSpace.exp (t • A))) i j) (by positivity))
    (hasDerivAt_iff_tendsto.mp (hasDerivAt_exp_smul_const' A t))

/-- Nonstationary Schrödinger equation `∂_t Ψ = (-i / ħ) H_RWA Ψ` for `rwaWaveFun`. -/
theorem hasDerivAt_rwaWaveFun (ω₁ ω₂ ħ : ℝ) (A₁₂ A₂₁ B C : ℂ) (s₁ s₂ : ℕ) (t : ℝ)
    (x : ℝ × ℝ) :
    HasDerivAt (fun τ ↦ rwaWaveFun ω₁ ω₂ ħ A₁₂ A₂₁ B C s₁ s₂ τ x)
      ((-Complex.I / (ħ : ℂ)) * rwaHamiltonianOp ω₁ ω₂ ħ A₁₂ A₂₁ B C
        (rwaWaveFun ω₁ ω₂ ħ A₁₂ A₂₁ B C s₁ s₂ t) x) t := by
  let S := s₁ + s₂; let M := rwaFockMatrix ω₁ ω₂ ħ A₁₂ A₂₁ B C S
  let A := (-Complex.I / (ħ : ℂ)) • M; set c := rwaFockCoeff ω₁ ω₂ ħ A₁₂ A₂₁ B C s₁ s₂
  let j₀ : Fin (S + 1) := ⟨s₁, Nat.lt_succ_of_le (Nat.le_add_right s₁ s₂)⟩
  have hcf (n : Fin (S + 1)) (τ : ℝ) : c n.1 τ = NormedSpace.exp (τ • A) n j₀ := by
    dsimp [c]; rw [rwaFockCoeff_apply, dite_eq_left_of_eq_true (eq_true (Nat.lt_succ_iff.mp n.2)),
      show τ • A = ((-Complex.I * (τ : ℂ) / (ħ : ℂ)) • M) by
        dsimp [A]; ext; simp [Complex.real_smul]; ring]
  rw [show (fun τ ↦ rwaWaveFun ω₁ ω₂ ħ A₁₂ A₂₁ B C s₁ s₂ τ x) = fun τ ↦ ∑ n : Fin (S + 1),
      c n.1 τ * hermiteTensor n.1 (S - n.1) x from funext fun τ ↦ (Fin.sum_univ_eq_sum_range
        (fun n ↦ c n τ * hermiteTensor n (S - n) x) (S + 1)).symm]
  refine (HasDerivAt.fun_sum fun n _ ↦ ((matrix_entry_hasDerivAt_exp A t n
    j₀).congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ hcf n τ)).mul_const
    _).congr_deriv ?_
  rw [show rwaWaveFun ω₁ ω₂ ħ A₁₂ A₂₁ B C s₁ s₂ t = fun q ↦ ∑ j : Fin (S + 1),
      NormedSpace.exp (t • A) j j₀ * hermiteTensor j.1 (S - j.1) q from funext fun q ↦ by
    rw [rwaWaveFun_apply, ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun j _ ↦ by rw [← hcf j t], rwaHamiltonianOp_sum_hermiteTensor, mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_; simp only [A, Matrix.mul_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, mul_sum, sum_mul]; dsimp [M]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Equivalent form `i ħ ∂_t Ψ = H_RWA Ψ` when `ħ ≠ 0`. -/
theorem schrodinger_rwaWaveFun (ω₁ ω₂ : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0) (A₁₂ A₂₁ B C : ℂ)
    (s₁ s₂ : ℕ) (t : ℝ) (x : ℝ × ℝ) :
    Complex.I * (ħ : ℂ) * deriv (fun τ ↦ rwaWaveFun ω₁ ω₂ ħ A₁₂ A₂₁ B C s₁ s₂ τ x) t =
      rwaHamiltonianOp ω₁ ω₂ ħ A₁₂ A₂₁ B C (rwaWaveFun ω₁ ω₂ ħ A₁₂ A₂₁ B C s₁ s₂ t) x := by
  rw [(hasDerivAt_rwaWaveFun ω₁ ω₂ ħ A₁₂ A₂₁ B C s₁ s₂ t x).deriv]
  field_simp [Complex.ofReal_ne_zero.mpr hħ]; linear_combination -rwaHamiltonianOp ω₁ ω₂ ħ
    A₁₂ A₂₁ B C (rwaWaveFun ω₁ ω₂ ħ A₁₂ A₂₁ B C s₁ s₂ t) x * Complex.I_sq

/-- Exact SU(2) formula for `rwaFockCoeff` when `n ≤ s₁ + s₂` and the RWA block is Hermitian. -/
theorem rwaFockCoeff_eq_su2MatrixEntry (ω₁ ω₂ : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0)
    {A₁₂ A₂₁ B C : ℂ} (hA : A₁₂.re = A₂₁.re) (hBC : B.im = C.im)
    (s₁ s₂ : ℕ) {n : ℕ} (hn : n ≤ s₁ + s₂) (t : ℝ) :
    rwaFockCoeff ω₁ ω₂ ħ A₁₂ A₂₁ B C s₁ s₂ n t =
      Complex.exp (-Complex.I * (((ω₁ + ω₂) / 2 * ((s₁ + s₂ : ℝ) + 1) * t : ℝ) : ℂ)) *
        su2MatrixEntry (rwaSU2Param ω₁ ω₂ ħ A₁₂ A₂₁ B C t).1
          (rwaSU2Param ω₁ ω₂ ħ A₁₂ A₂₁ B C t).2 s₁ s₂ n := by
  rw [rwaFockCoeff_apply, dite_eq_left_of_eq_true (eq_true hn),
    exp_rwaFockMatrix_eq_su2MatrixEntry ω₁ ω₂ hħ hA hBC (s₁ + s₂) ⟨n, Nat.lt_succ_of_le hn⟩
      ⟨s₁, Nat.lt_succ_of_le (Nat.le_add_right s₁ s₂)⟩ t]
  simp only [Nat.add_sub_cancel_left, Nat.cast_add]

private lemma rwaSU2Param_polar (ω₁ ω₂ ħ : ℝ) {A₁₂ A₂₁ B C : ℂ} (hA : A₁₂.re = A₂₁.re)
    (hBC : B.im = C.im) (hΩ : 0 < rabiFreq ħ A₁₂ A₂₁ B C) (t : ℝ) :
    let Ω := rabiFreq ħ A₁₂ A₂₁ B C; let ε := detuningParam ω₁ ω₂ Ω
    let R := reflectionCoeff Ω ε t; let θ := Ω * t / 2 * Real.sqrt (1 + ε ^ 2)
    let α₀ : ℝ := (ω₂ - ω₁) / 2; let η : ℂ := -Complex.I * (rwaBeta A₁₂ A₂₁ B C / (ħ : ℂ))
    let ωR : ℝ := Real.sqrt (α₀ ^ 2 + ‖η‖ ^ 2)
    0 < ωR ∧ ωR * t = θ ∧ 2 * ‖η‖ = Ω ∧ α₀ / ωR = ε / Real.sqrt (1 + ε ^ 2) ∧
      ‖η‖ / ωR = 1 / Real.sqrt (1 + ε ^ 2) ∧
      ‖(rwaSU2Param ω₁ ω₂ ħ A₁₂ A₂₁ B C t).1‖ = Real.sqrt (1 - R) ∧
      ‖(rwaSU2Param ω₁ ω₂ ħ A₁₂ A₂₁ B C t).2‖ = Real.sqrt R := by
  intro Ω ε R θ α₀ η ωR
  have hfreq := rwaSU2Param_freq_eq ω₁ ω₂ ħ hA hBC hΩ
  have hs1e : Real.sqrt (1 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hΩne : Ω ≠ 0 := hΩ.ne'
  have hωR_pos : 0 < ωR := by
    linarith [mul_pos hΩ (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + ε ^ 2))]
  have hωRt : ωR * t = θ := by dsimp [θ]; linarith [congrArg (· * t / 2) hfreq]
  have hη : 2 * ‖η‖ = Ω := two_norm_eta_eq_rabi hA hBC hΩ
  have hdiv (x : ℝ) : x / ωR = (2 * x) / (Ω * Real.sqrt (1 + ε ^ 2)) := by rw [← hfreq]; ring
  have hα0_div : α₀ / ωR = ε / Real.sqrt (1 + ε ^ 2) := by
    rw [hdiv, show 2 * α₀ = Ω * ε by dsimp [α₀, ε]; rw [detuningParam_apply]; field_simp [hΩne]]
    field_simp [hΩne, hs1e]
  have hη_div : ‖η‖ / ωR = 1 / Real.sqrt (1 + ε ^ 2) := by
    rw [hdiv, hη]; field_simp [hΩne, hs1e]
  have hu12 : ‖(rwaSU2Param ω₁ ω₂ ħ A₁₂ A₂₁ B C t).2‖ = Real.sqrt R := by
    rw [rwaSU2Param_apply]; dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hωR_pos.ne', norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_pos hωR_pos,
      show ‖η‖ * (|Real.sin (ωR * t)| / ωR) = |Real.sin θ| * (‖η‖ / ωR) by rw [hωRt]; ring,
      hη_div]; dsimp [R, θ]
    rw [reflectionCoeff_apply, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]; ring
  refine ⟨hωR_pos, hωRt, hη, hα0_div, hη_div, ?_, hu12⟩
  rw [← Real.sqrt_sq (norm_nonneg _)]; congr 1
  linarith [rwaSU2Param_normSq ω₁ ω₂ ħ A₁₂ A₂₁ B C t,
    show ‖(rwaSU2Param ω₁ ω₂ ħ A₁₂ A₂₁ B C t).2‖ ^ 2 = R by
      rw [hu12, Real.sq_sqrt (reflectionCoeff_mem_Icc Ω ε t).1]]
private lemma complex_eq_unit_mul_norm {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (hz : ‖z‖ = r) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ z = α * (r : ℂ) := by
  by_cases hr0 : r = 0
  · subst hr0; rw [norm_eq_zero] at hz; exact ⟨1, norm_one, by simp [hz]⟩
  · exact ⟨z / (r : ℂ), by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr, hz,
      div_self hr0], by field_simp [Complex.ofReal_ne_zero.mpr hr0]⟩
private lemma norm_exp_neg_I_mul (r : ℝ) : ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Exact probability law: `|c_{n, s₁+s₂-n}(t)|²` equals the Schmidt mode `schmidtMode s₁ s₂ n R`
when `Ω = rabiFreq > 0`. -/
theorem normSq_rwaFockCoeff_eq_schmidtMode (ω₁ ω₂ : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0)
    {A₁₂ A₂₁ B C : ℂ} (hA : A₁₂.re = A₂₁.re) (hBC : B.im = C.im)
    (s₁ s₂ : ℕ) {n : ℕ} (hn : n ≤ s₁ + s₂) (t : ℝ) (hΩ : 0 < rabiFreq ħ A₁₂ A₂₁ B C) :
    let Ω := rabiFreq ħ A₁₂ A₂₁ B C; let ε := detuningParam ω₁ ω₂ Ω
    ‖rwaFockCoeff ω₁ ω₂ ħ A₁₂ A₂₁ B C s₁ s₂ n t‖ ^ 2 =
      schmidtMode s₁ s₂ n (reflectionCoeff Ω ε t) := by
  obtain ⟨_, _, _, _, _, hu11, hu12⟩ := rwaSU2Param_polar ω₁ ω₂ ħ hA hBC hΩ t
  obtain ⟨α, hα, hu11_eq⟩ := complex_eq_unit_mul_norm (Real.sqrt_nonneg _) hu11
  obtain ⟨β, hβ, hu12_eq⟩ := complex_eq_unit_mul_norm (Real.sqrt_nonneg _) hu12
  rw [rwaFockCoeff_eq_su2MatrixEntry ω₁ ω₂ hħ hA hBC s₁ s₂ hn t, norm_mul, norm_exp_neg_I_mul,
    one_mul, hu11_eq, hu12_eq, norm_su2MatrixEntry_mul_unit hα hβ _ _ hn,
    ← schmidtMode_eq_normSq_su2MatrixEntry s₁ s₂ hn]

/-- Zero-coupling probability law: `rabiFreq = 0` yields `schmidtMode s₁ s₂ n 0`. -/
theorem normSq_rwaFockCoeff_eq_schmidtMode_zero (ω₁ ω₂ : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0)
    {A₁₂ A₂₁ B C : ℂ} (hA : A₁₂.re = A₂₁.re) (hBC : B.im = C.im) (s₁ s₂ : ℕ)
    {n : ℕ} (hn : n ≤ s₁ + s₂) (t : ℝ) (hΩ : rabiFreq ħ A₁₂ A₂₁ B C = 0) :
    ‖rwaFockCoeff ω₁ ω₂ ħ A₁₂ A₂₁ B C s₁ s₂ n t‖ ^ 2 = schmidtMode s₁ s₂ n 0 := by
  have hu2 : (rwaSU2Param ω₁ ω₂ ħ A₁₂ A₂₁ B C t).2 = 0 := by
    rw [rwaSU2Param_apply]; dsimp only
    rw [rwaBeta_eq_zero_of_rabiFreq_eq_zero hħ hA hBC hΩ, zero_div, mul_zero]; split_ifs <;> simp
  have hu1 : ‖(rwaSU2Param ω₁ ω₂ ħ A₁₂ A₂₁ B C t).1‖ = 1 := by
    have h := rwaSU2Param_normSq ω₁ ω₂ ħ A₁₂ A₂₁ B C t
    rw [hu2, norm_zero, zero_pow two_ne_zero, add_zero] at h
    rw [← Real.sqrt_sq (norm_nonneg _), h, Real.sqrt_one]
  rw [rwaFockCoeff_eq_su2MatrixEntry ω₁ ω₂ hħ hA hBC s₁ s₂ hn t, hu2, su2MatrixEntry_diag_phase,
    norm_mul, norm_exp_neg_I_mul, one_mul, schmidtMode_zero]
  by_cases hns : n = s₁
  · subst hns; simp only [↓reduceIte, norm_mul, norm_pow, norm_star, hu1]; norm_num
  · simp [hns]

/-- Exact equality between `rwaFockCoeff` and `transitionCoeff`, decomposing the `n`-independent
global phase `z₀` and the explicit single-mode coupling gauge `(-star β_rwa / ‖β_rwa‖) ^ n`. -/
theorem rwaFockCoeff_eq_phase_mul_transitionCoeff (ω₁ ω₂ : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0)
    {A₁₂ A₂₁ B C : ℂ} (hA : A₁₂.re = A₂₁.re) (hBC : B.im = C.im) (s₁ s₂ : ℕ) (t : ℝ)
    (hΩ : 0 < rabiFreq ħ A₁₂ A₂₁ B C) {φ : ℝ}
    (hR0 : 0 < reflectionCoeff (rabiFreq ħ A₁₂ A₂₁ B C) (detuningParam ω₁ ω₂ (rabiFreq ħ A₁₂
      A₂₁ B C)) t) (hR1 : reflectionCoeff (rabiFreq ħ A₁₂ A₂₁ B C) (detuningParam ω₁ ω₂
      (rabiFreq ħ A₁₂ A₂₁ B C)) t < 1) (hcos : Real.cos φ = phaseCos (detuningParam ω₁ ω₂
      (rabiFreq ħ A₁₂ A₂₁ B C)) (reflectionCoeff (rabiFreq ħ A₁₂ A₂₁ B C) (detuningParam ω₁ ω₂
      (rabiFreq ħ A₁₂ A₂₁ B C)) t)) (hsin : Real.sin φ = (if 0 ≤ Real.sin (rabiFreq ħ A₁₂ A₂₁ B C
      * t / 2 * Real.sqrt (1 + detuningParam ω₁ ω₂ (rabiFreq ħ A₁₂ A₂₁ B C) ^ 2)) then 1 else -1)
      * Real.cos (rabiFreq ħ A₁₂ A₂₁ B C * t / 2 * Real.sqrt (1 + detuningParam ω₁ ω₂ (rabiFreq ħ
      A₁₂ A₂₁ B C) ^ 2)) / Real.sqrt (1 - reflectionCoeff (rabiFreq ħ A₁₂ A₂₁ B C) (detuningParam
      ω₁ ω₂ (rabiFreq ħ A₁₂ A₂₁ B C)) t)) :
    ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧ ∀ {n : ℕ}, n ≤ s₁ + s₂ →
      rwaFockCoeff ω₁ ω₂ ħ A₁₂ A₂₁ B C s₁ s₂ n t =
        z₀ * (-star (rwaBeta A₁₂ A₂₁ B C) / (‖rwaBeta A₁₂ A₂₁ B C‖ : ℂ)) ^ n *
          transitionCoeff s₁ s₂ n (s₁ + s₂ - n) (reflectionCoeff (rabiFreq ħ A₁₂ A₂₁ B C)
            (detuningParam ω₁ ω₂ (rabiFreq ħ A₁₂ A₂₁ B C)) t) φ := by
  set Ω := rabiFreq ħ A₁₂ A₂₁ B C; set ε := detuningParam ω₁ ω₂ Ω
  set R := reflectionCoeff Ω ε t; set θ := Ω * t / 2 * Real.sqrt (1 + ε ^ 2)
  set sgn : ℝ := if 0 ≤ Real.sin θ then 1 else -1
  set η : ℂ := -Complex.I * (rwaBeta A₁₂ A₂₁ B C / (ħ : ℂ))
  set ωR : ℝ := Real.sqrt (((ω₂ - ω₁) / 2) ^ 2 + ‖η‖ ^ 2)
  obtain ⟨hωR_pos, hωRt, hη_norm, hα0_div, hη_div, _, _⟩ :=
    rwaSU2Param_polar ω₁ ω₂ ħ hA hBC hΩ t
  have hħ_pos : 0 < ħ := rabiFreq_pos_ħ hΩ
  have hη0 : η ≠ 0 := fun hz ↦ by
    rw [show -Complex.I * (rwaBeta A₁₂ A₂₁ B C / (ħ : ℂ)) = η from rfl, hz, norm_zero,
      mul_zero] at hη_norm; linarith
  have hη_norm' : ‖η‖ = ‖rwaBeta A₁₂ A₂₁ B C‖ / ħ := by
    rw [show η = -Complex.I * (rwaBeta A₁₂ A₂₁ B C / (ħ : ℂ)) from rfl, norm_mul, norm_neg,
      Complex.norm_I, one_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hħ_pos.le]
  have hrwa0 : ‖rwaBeta A₁₂ A₂₁ B C‖ ≠ 0 := fun h ↦ by
    rw [h, zero_div] at hη_norm'; exact hη0 (norm_eq_zero.mp hη_norm')
  have hα : ‖(sgn : ℂ)‖ = 1 := by dsimp [sgn]; split_ifs <;> simp
  have hsgn2 : (sgn : ℂ) ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsin_eq : Real.sin θ = sgn * |Real.sin θ| := by
    dsimp [sgn]; split_ifs with h
    · simp [abs_of_nonneg h]
    · rw [abs_of_neg (not_le.mp h)]; ring
  have hRsqrt : Real.sqrt R = |Real.sin θ| / Real.sqrt (1 + ε ^ 2) := by
    dsimp [R]; rw [reflectionCoeff_apply, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hu11_eq : (rwaSU2Param ω₁ ω₂ ħ A₁₂ A₂₁ B C t).1 = (sgn : ℂ) *
      ((Real.sqrt (1 - R) : ℂ) * (Real.sin φ - Complex.I * Real.cos φ)) := by
    rw [rwaSU2Param_apply]; dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hωR_pos.ne', hωRt, hsin, hcos, phaseCos_apply,
      hα0_div, hsin_eq, Real.sqrt_div hR0.le, hRsqrt, show detuningParam ω₁ ω₂ Ω = ε from rfl,
      show Ω * t / 2 * Real.sqrt (1 + ε ^ 2) = θ from rfl]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg]
    field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hR1)).ne',
      (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + ε ^ 2)).ne']
    ring_nf; rw [hsgn2]; ring
  let β : ℂ := -Complex.I * (sgn : ℂ) * (η / (‖η‖ : ℂ))
  have hβ : ‖β‖ = 1 := by
    dsimp [β]; rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, hα, one_mul, norm_div,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hη0)]
  have hβ_eq : β = -(sgn : ℂ) * (rwaBeta A₁₂ A₂₁ B C / (‖rwaBeta A₁₂ A₂₁ B C‖ : ℂ)) := by
    dsimp [β]; rw [show η = -Complex.I * (rwaBeta A₁₂ A₂₁ B C / (ħ : ℂ)) from rfl, hη_norm']
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hħ_pos.ne', Complex.ofReal_ne_zero.mpr hrwa0]
    ring_nf; rw [Complex.I_sq]; ring
  have hgauge : (sgn : ℂ) * star β =
      -star (rwaBeta A₁₂ A₂₁ B C) / (‖rwaBeta A₁₂ A₂₁ B C‖ : ℂ) := by
    rw [hβ_eq, star_mul, star_neg, star_div₀, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal, ← Complex.star_def]
    linear_combination (-(star (rwaBeta A₁₂ A₂₁ B C) / (‖rwaBeta A₁₂ A₂₁ B C‖ : ℂ))) * hsgn2
  have hu12_eq : (rwaSU2Param ω₁ ω₂ ħ A₁₂ A₂₁ B C t).2 = β * (Complex.I * (Real.sqrt R : ℂ)) := by
    rw [rwaSU2Param_apply]; dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hωR_pos.ne', hωRt, hsin_eq, hRsqrt]
    dsimp [β]; simp only [Complex.ofReal_mul, Complex.ofReal_div]
    rw [div_eq_mul_one_div ((|Real.sin θ| : ℝ) : ℂ),
      ← (by exact_mod_cast hη_div : (‖η‖ : ℂ) / (ωR : ℂ) = 1 / (Real.sqrt (1 + ε ^ 2) : ℂ)),
      show -Complex.I * (rwaBeta A₁₂ A₂₁ B C / (ħ : ℂ)) = η from rfl,
      show Real.sqrt (((ω₂ - ω₁) / 2) ^ 2 + ‖η‖ ^ 2) = ωR from rfl]
    field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hη0),
      Complex.ofReal_ne_zero.mpr hωR_pos.ne']
    ring_nf; rw [Complex.I_sq]; ring
  let e₁ := Complex.exp (-Complex.I * (((ω₁ + ω₂) / 2 * ((s₁ + s₂ : ℝ) + 1) * t : ℝ) : ℂ))
  let e₂ := Complex.exp ((((s₁ + s₂ : ℕ) * thetaParam R φ : ℝ) : ℂ) * Complex.I)
  let z₀ : ℂ := e₁ * (star (sgn : ℂ) ^ s₂ * β ^ s₁) * e₂
  refine ⟨z₀, by simp only [z₀, e₁, e₂, norm_mul, norm_pow, norm_star, norm_exp_neg_I_mul,
    Complex.norm_exp_ofReal_mul_I, hα, hβ, one_pow, mul_one], fun {n} hn ↦ ?_⟩
  rw [rwaFockCoeff_eq_su2MatrixEntry ω₁ ω₂ hħ hA hBC s₁ s₂ hn t, hu11_eq, hu12_eq,
    su2MatrixEntry_mul_unit hα hβ _ _ hn, transitionCoeff_eq_su2MatrixEntry s₁ s₂ hn hR0 hR1 φ]
  have heinv : e₂ * Complex.exp (-((s₁ + s₂ : ℕ) : ℂ) * Complex.I * (thetaParam R φ : ℂ)) =
      1 := by dsimp [e₂]; rw [← Complex.exp_add]; convert Complex.exp_zero; push_cast; ring
  have hpow : (sgn : ℂ) ^ n * star (sgn : ℂ) ^ s₂ * β ^ s₁ * star β ^ n =
      (star (sgn : ℂ) ^ s₂ * β ^ s₁) *
        (-star (rwaBeta A₁₂ A₂₁ B C) / (‖rwaBeta A₁₂ A₂₁ B C‖ : ℂ)) ^ n := by
    rw [← hgauge, mul_pow]; ring
  change e₁ * ((sgn : ℂ) ^ n * star (sgn : ℂ) ^ s₂ * β ^ s₁ * star β ^ n * _) =
    z₀ * _ * (Complex.exp _ * _)
  rw [hpow]; dsimp [z₀]
  calc e₁ * (star (sgn : ℂ) ^ s₂ * β ^ s₁ *
          (-star (rwaBeta A₁₂ A₂₁ B C) / (‖rwaBeta A₁₂ A₂₁ B C‖ : ℂ)) ^ n *
          su2MatrixEntry ((Real.sqrt (1 - R) : ℂ) * (Real.sin φ - Complex.I * Real.cos φ))
            (Complex.I * (Real.sqrt R : ℂ)) s₁ s₂ n)
      = e₁ * (star (sgn : ℂ) ^ s₂ * β ^ s₁) * 1 *
          (-star (rwaBeta A₁₂ A₂₁ B C) / (‖rwaBeta A₁₂ A₂₁ B C‖ : ℂ)) ^ n *
          su2MatrixEntry ((Real.sqrt (1 - R) : ℂ) * (Real.sin φ - Complex.I * Real.cos φ))
            (Complex.I * (Real.sqrt R : ℂ)) s₁ s₂ n := by ring
    _ = e₁ * (star (sgn : ℂ) ^ s₂ * β ^ s₁) *
          (e₂ * Complex.exp (-((s₁ + s₂ : ℕ) : ℂ) * Complex.I * (thetaParam R φ : ℂ))) *
          (-star (rwaBeta A₁₂ A₂₁ B C) / (‖rwaBeta A₁₂ A₂₁ B C‖ : ℂ)) ^ n *
          su2MatrixEntry ((Real.sqrt (1 - R) : ℂ) * (Real.sin φ - Complex.I * Real.cos φ))
            (Complex.I * (Real.sqrt R : ℂ)) s₁ s₂ n := by rw [heinv]
    _ = e₁ * (star (sgn : ℂ) ^ s₂ * β ^ s₁) * e₂ *
          (-star (rwaBeta A₁₂ A₂₁ B C) / (‖rwaBeta A₁₂ A₂₁ B C‖ : ℂ)) ^ n *
          (Complex.exp (-((s₁ + s₂ : ℕ) : ℂ) * Complex.I * (thetaParam R φ : ℂ)) *
            su2MatrixEntry ((Real.sqrt (1 - R) : ℂ) * (Real.sin φ - Complex.I * Real.cos φ))
              (Complex.I * (Real.sqrt R : ℂ)) s₁ s₂ n) := by ring

/-- Existence of a uniform canonical phase `φ` matching `rwaFockCoeff` moduli to
`transitionCoeff` simultaneously for all `n ≤ s₁ + s₂`. -/
theorem exists_rwaPhase_and_transitionCoeff (ω₁ ω₂ : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0)
    {A₁₂ A₂₁ B C : ℂ} (hA : A₁₂.re = A₂₁.re) (hBC : B.im = C.im) (s₁ s₂ : ℕ) (t : ℝ)
    (hΩ : 0 < rabiFreq ħ A₁₂ A₂₁ B C)
    (hR0 : 0 < reflectionCoeff (rabiFreq ħ A₁₂ A₂₁ B C) (detuningParam ω₁ ω₂ (rabiFreq ħ A₁₂
      A₂₁ B C)) t) (hR1 : reflectionCoeff (rabiFreq ħ A₁₂ A₂₁ B C) (detuningParam ω₁ ω₂ (rabiFreq
      ħ A₁₂ A₂₁ B C)) t < 1) :
    let Ω := rabiFreq ħ A₁₂ A₂₁ B C; let ε := detuningParam ω₁ ω₂ Ω
    let R := reflectionCoeff Ω ε t; let θ := Ω * t / 2 * Real.sqrt (1 + ε ^ 2)
    ∃ φ : ℝ, Real.cos φ = phaseCos ε R ∧
      Real.sin φ = (if 0 ≤ Real.sin θ then 1 else -1) * Real.cos θ / Real.sqrt (1 - R) ∧
      ∀ {n : ℕ}, n ≤ s₁ + s₂ →
        ‖rwaFockCoeff ω₁ ω₂ ħ A₁₂ A₂₁ B C s₁ s₂ n t‖ =
          ‖transitionCoeff s₁ s₂ n (s₁ + s₂ - n) R φ‖ := by
  dsimp only; set Ω := rabiFreq ħ A₁₂ A₂₁ B C; set ε := detuningParam ω₁ ω₂ Ω
  set R := reflectionCoeff Ω ε t; set θ := Ω * t / 2 * Real.sqrt (1 + ε ^ 2)
  set c := phaseCos ε R
  set s := (if 0 ≤ Real.sin θ then 1 else -1) * Real.cos θ / Real.sqrt (1 - R)
  have h1mR : 0 < 1 - R := sub_pos.mpr hR1
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have hRdef : R * (1 + ε ^ 2) = Real.sin θ ^ 2 := by
      dsimp [R]; rw [reflectionCoeff_apply, show Ω * t / 2 * Real.sqrt (1 + ε ^ 2) = θ from rfl]
      field_simp [(by positivity : (1 + ε ^ 2 : ℝ) ≠ 0)]
    dsimp [c, s]; rw [phaseCos_apply, mul_pow, Real.sq_sqrt (div_nonneg hR0.le h1mR.le),
      div_pow, mul_pow, (by split_ifs <;> norm_num :
        ((if 0 ≤ Real.sin θ then (1 : ℝ) else -1) ^ 2) = 1), one_mul, Real.sq_sqrt h1mR.le]
    field_simp [h1mR.ne']; linear_combination Real.sin_sq_add_cos_sq θ + hRdef
  let z : ℂ := ⟨c, s⟩
  have harg := Complex.norm_mul_exp_arg_mul_I z
  rw [(by rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]; simpa [z, ← sq] using hcs
      : ‖z‖ = 1), Complex.ofReal_one, one_mul, Complex.exp_mul_I, Complex.ext_iff] at harg
  have hcos : Real.cos (Complex.arg z) = c := by simpa [z, Complex.add_re,
    ← Complex.ofReal_cos, Complex.mul_re, ← Complex.ofReal_sin] using harg.1
  have hsin : Real.sin (Complex.arg z) = s := by simpa [z, Complex.add_im,
    ← Complex.ofReal_cos, Complex.mul_im, ← Complex.ofReal_sin] using harg.2
  obtain ⟨u, hu, heq⟩ := rwaFockCoeff_eq_phase_mul_transitionCoeff ω₁ ω₂ hħ hA hBC s₁ s₂ t
    hΩ hR0 hR1 hcos hsin
  have hβ0 : rwaBeta A₁₂ A₂₁ B C ≠ 0 := norm_ne_zero_iff.mp (by
    have h2 : 2 * ‖rwaBeta A₁₂ A₂₁ B C‖ = ħ * Ω := by
      dsimp [Ω]; rw [rabiFreq_apply, two_norm_rwaBeta_eq_rabi A₁₂ A₂₁ B C hA hBC]
      field_simp [(rabiFreq_pos_ħ hΩ).ne']
    linarith [mul_pos (rabiFreq_pos_ħ hΩ) hΩ])
  refine ⟨Complex.arg z, hcos, hsin, fun {n} hn ↦ ?_⟩
  rw [heq hn, norm_mul, norm_mul, hu, one_mul, norm_pow, norm_div, norm_neg, norm_star,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hβ0),
    one_pow, one_mul]

private lemma su2MatrixEntry_one_zero_cases (u₁₁ u₁₂ : ℂ) :
    su2MatrixEntry u₁₁ u₁₂ 1 0 0 = u₁₂ ∧ su2MatrixEntry u₁₁ u₁₂ 1 0 1 = u₁₁ := by
  constructor
  · rw [su2MatrixEntry_apply, su2SpinCoeff_eq_sum _ _ _ _ (by omega : 0 ≤ 1 + 0)]
    simp
  · rw [su2MatrixEntry_apply, su2SpinCoeff_eq_sum _ _ _ _ (by omega : 1 ≤ 1 + 0)]
    simp [Finset.sum_range_succ]

/-- Counterexample showing Eq. (5)'s `transitionCoeff` and `rwaFockCoeff` differ by a genuine
`n`-dependent mode gauge (`(-star β_rwa / ‖β_rwa‖) ^ n`), so no `n`-independent global phase `z`
can equate them in general—both for real `B = 1` under the canonical `φ` and for complex
`A₁₂ = I, B = 1` across every `φ` with `cos φ = 0`. -/
theorem no_global_phase_rwaFockCoeff_eq_transitionCoeff :
    (∀ {φ : ℝ},
      let Ω := rabiFreq 1 0 0 1 0; let ε := detuningParam 1 1 Ω
      let R := reflectionCoeff Ω ε (Real.pi / 2)
      let θ := Ω * (Real.pi / 2) / 2 * Real.sqrt (1 + ε ^ 2)
      Real.cos φ = phaseCos ε R →
      Real.sin φ = (if 0 ≤ Real.sin θ then 1 else -1) * Real.cos θ / Real.sqrt (1 - R) →
      ¬ ∃ z : ℂ, ∀ n ≤ 1,
        rwaFockCoeff 1 1 1 0 0 1 0 1 0 n (Real.pi / 2) =
          z * transitionCoeff 1 0 n (1 - n) R φ) ∧
    (∀ φ : ℝ, Real.cos φ = 0 →
      ¬ ∃ z : ℂ, ∀ n ≤ 1,
        rwaFockCoeff 1 1 1 Complex.I 0 1 0 1 0 n (Real.pi / (2 * Real.sqrt 2)) =
          z * transitionCoeff 1 0 n (1 - n) (1 / 2) φ) := by
  constructor
  · intro φ Ω ε R θ hcos hsin ⟨z, hz⟩
    have hΩval : Ω = 1 := by dsimp [Ω]; simp [rabiFreq_apply]
    have hΩpos : 0 < rabiFreq 1 0 0 1 0 := by
      rw [← show Ω = rabiFreq 1 0 0 1 0 from rfl, hΩval]; norm_num
    have hεval : ε = 0 := by dsimp [ε]; simp [detuningParam_apply]
    have hRval : R = 1 / 2 := by
      dsimp [R]; rw [reflectionCoeff_apply, hΩval, hεval]
      rw [show (1 : ℝ) * (Real.pi / 2) / 2 * Real.sqrt (1 + 0 ^ 2) = Real.pi / 4 by
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_one]
        ring]
      rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hR0 : 0 < reflectionCoeff (rabiFreq 1 0 0 1 0) (detuningParam 1 1 (rabiFreq 1 0 0 1 0))
        (Real.pi / 2) := by
      change 0 < R; rw [hRval]; norm_num
    have hR1 : reflectionCoeff (rabiFreq 1 0 0 1 0) (detuningParam 1 1 (rabiFreq 1 0 0 1 0))
        (Real.pi / 2) < 1 := by
      change R < 1; rw [hRval]; norm_num
    obtain ⟨z₀, hz₀, heq⟩ := rwaFockCoeff_eq_phase_mul_transitionCoeff 1 1 one_ne_zero
      (A₁₂ := 0) (A₂₁ := 0) (B := 1) (C := 0) rfl rfl 1 0 (Real.pi / 2)
      hΩpos hR0 hR1 hcos hsin
    have hbeta : (-star (rwaBeta 0 0 1 0) / (‖rwaBeta 0 0 1 0‖ : ℂ)) = -1 := by
      have hb : rwaBeta 0 0 1 0 = (1 / 2 : ℂ) := by simp [rwaBeta_apply]
      rw [hb]; norm_num
    have h0 := heq (by omega : 0 ≤ 1)
    have h1 := heq (by omega : 1 ≤ 1)
    change _ = z₀ * (-star (rwaBeta 0 0 1 0) / (‖rwaBeta 0 0 1 0‖ : ℂ)) ^ 0 *
      transitionCoeff 1 0 0 (1 - 0) R φ at h0
    change _ = z₀ * (-star (rwaBeta 0 0 1 0) / (‖rwaBeta 0 0 1 0‖ : ℂ)) ^ 1 *
      transitionCoeff 1 0 1 (1 - 1) R φ at h1
    rw [hbeta, pow_zero, mul_one, hz 0 (by omega)] at h0
    rw [hbeta, pow_one, hz 1 (by omega)] at h1
    have hne : ∀ {n : ℕ}, n ≤ 1 → transitionCoeff 1 0 n (1 - n) R φ ≠ 0 := by
      intro n hn ht
      have hsq := normSq_transitionCoeff_eq_schmidtMode 1 0 hn
        (by rw [hRval]; norm_num : 0 < R) (by rw [hRval]; norm_num : R < 1) φ
      rw [ht, norm_zero, zero_pow two_ne_zero, hRval,
        schmidtMode_s_zero 1 hn (by norm_num) (by norm_num)] at hsq
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> norm_num at hsq
    have hz_eq : z = z₀ := mul_right_cancel₀ (hne (by omega : 0 ≤ 1)) h0
    have hz_neg : z = -z₀ := mul_right_cancel₀ (hne (by omega : 1 ≤ 1))
      (by simpa [neg_mul] using h1)
    have hz0 : z₀ = 0 := by
      have : z₀ = -z₀ := hz_eq.symm.trans hz_neg
      linear_combination (1 / 2 : ℂ) * this
    rw [hz0, norm_zero] at hz₀; norm_num at hz₀
  · intro φ hcos ⟨z, hz⟩
    set t : ℝ := Real.pi / (2 * Real.sqrt 2)
    have hA : (Complex.I).re = (0 : ℂ).re := by simp
    have hBC : (1 : ℂ).im = (0 : ℂ).im := by simp
    have h0 := hz 0 (by omega)
    have h1 := hz 1 (by omega)
    rw [rwaFockCoeff_eq_su2MatrixEntry 1 1 one_ne_zero hA hBC 1 0 (by omega) t,
      transitionCoeff_eq_su2MatrixEntry 1 0 (by omega) (by norm_num) (by norm_num) φ,
      (su2MatrixEntry_one_zero_cases _ _).1, (su2MatrixEntry_one_zero_cases _ _).1] at h0
    rw [rwaFockCoeff_eq_su2MatrixEntry 1 1 one_ne_zero hA hBC 1 0 (by omega) t,
      transitionCoeff_eq_su2MatrixEntry 1 0 (by omega) (by norm_num) (by norm_num) φ,
      (su2MatrixEntry_one_zero_cases _ _).2, (su2MatrixEntry_one_zero_cases _ _).2] at h1
    have hrwaBeta : rwaBeta Complex.I 0 1 0 = (1 - Complex.I) / 2 := by
      simp [rwaBeta_apply]; ring
    have hη_norm : ‖-Complex.I * (rwaBeta Complex.I 0 1 0 / ((1 : ℝ) : ℂ))‖ =
        Real.sqrt 2 / 2 := by
      rw [hrwaBeta, Complex.ofReal_one, div_one,
        show -Complex.I * ((1 - Complex.I) / 2) = (-1 - Complex.I) / 2 by
          ring_nf; rw [Complex.I_sq]; ring,
        norm_div, Complex.norm_two]
      have hns : ‖(-1 - Complex.I : ℂ)‖ = Real.sqrt 2 := by
        rw [Complex.norm_def]; congr 1
        rw [show (-1 - Complex.I : ℂ) = (-1 : ℝ) + (-1 : ℝ) * Complex.I by push_cast; ring,
          Complex.normSq_add_mul_I]; norm_num
      rw [hns]
    have hωR : Real.sqrt (((1 - 1) / 2 : ℝ) ^ 2 +
        ‖-Complex.I * (rwaBeta Complex.I 0 1 0 / ((1 : ℝ) : ℂ))‖ ^ 2) = Real.sqrt 2 / 2 := by
      rw [sub_self, zero_div, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg _), hη_norm]
    have hωRt : Real.sqrt 2 / 2 * t = Real.pi / 4 := by
      dsimp [t]; have hs2 : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hs2]; norm_num
    have hsu1 : (rwaSU2Param 1 1 1 Complex.I 0 1 0 t).1 = (Real.sqrt 2 / 2 : ℂ) := by
      rw [rwaSU2Param_apply]; dsimp only
      rw [hωR, ite_eq_right_iff.mpr fun h ↦ absurd h (by positivity), hωRt,
        Real.cos_pi_div_four]; simp
    have hsu2 : (rwaSU2Param 1 1 1 Complex.I 0 1 0 t).2 =
        (-1 - Complex.I) / 2 := by
      rw [rwaSU2Param_apply]; dsimp only
      rw [hωR, ite_eq_right_iff.mpr fun h ↦ absurd h (by positivity), hωRt,
        Real.sin_pi_div_four, hrwaBeta, Complex.ofReal_one, div_one,
        show -Complex.I * ((1 - Complex.I) / 2) = (-1 - Complex.I) / 2 by
          ring_nf; rw [Complex.I_sq]; ring]
      have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      push_cast; field_simp [hs2]
    rw [hsu2] at h0; rw [hsu1] at h1
    simp only [Nat.cast_one, Nat.cast_zero] at h0 h1
    have hs1 : Real.sin φ ≠ 0 := fun hs ↦ by
      have := Real.sin_sq_add_cos_sq φ; rw [hs, hcos] at this; norm_num at this
    have hratio := congrArg₂ (· / ·) h0 h1
    have he_ne : Complex.exp (-Complex.I * (((1 + 1 : ℝ) / 2 * (1 + 0 + 1 : ℝ) * t : ℝ) : ℂ)) ≠
        0 := Complex.exp_ne_zero _
    have hs2_ne : (Real.sqrt 2 / 2 : ℂ) ≠ 0 := by
      rw [ne_eq, div_eq_zero_iff]; push Not
      exact ⟨Complex.ofReal_ne_zero.mpr (by positivity), by norm_num⟩
    have hz_ne : z ≠ 0 := fun hz0 ↦ by
      rw [hz0, zero_mul] at h1
      exact mul_ne_zero he_ne hs2_ne h1
    have hlhs : Complex.exp (-Complex.I * (((1 + 1 : ℝ) / 2 * (1 + 0 + 1 : ℝ) * t : ℝ) : ℂ)) *
          ((-1 - Complex.I) / 2) /
        (Complex.exp (-Complex.I * (((1 + 1 : ℝ) / 2 * (1 + 0 + 1 : ℝ) * t : ℝ) : ℂ)) *
          (Real.sqrt 2 / 2 : ℂ)) = (-1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
      field_simp [he_ne, hs2_ne]
    have hrhs : z * (Complex.exp (-((1 + 0 : ℕ) : ℂ) * Complex.I * (thetaParam (1 / 2) φ : ℂ)) *
          (Complex.I * (Real.sqrt (1 / 2) : ℂ))) /
        (z * (Complex.exp (-((1 + 0 : ℕ) : ℂ) * Complex.I * (thetaParam (1 / 2) φ : ℂ)) *
          ((Real.sqrt (1 - 1 / 2) : ℂ) * (Real.sin φ - Complex.I * Real.cos φ)))) =
        Complex.I / (Real.sin φ : ℂ) := by
      have hexp : Complex.exp (-((1 + 0 : ℕ) : ℂ) * Complex.I * (thetaParam (1 / 2) φ : ℂ)) ≠ 0 :=
        Complex.exp_ne_zero _
      have hr2 : (Real.sqrt (1 - 1 / 2 : ℝ) : ℂ) = (Real.sqrt (1 / 2) : ℂ) := by norm_num
      have hrsq : (Real.sqrt (1 / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      rw [hcos, Complex.ofReal_zero, mul_zero, sub_zero, hr2]
      field_simp [hz_ne, hexp, hrsq, Complex.ofReal_ne_zero.mpr hs1]
    rw [hlhs, hrhs] at hratio
    have hre := congrArg Complex.re hratio
    have hre_l : ((-1 - Complex.I) / (Real.sqrt 2 : ℂ)).re = -1 / Real.sqrt 2 := by
      rw [Complex.div_ofReal_re]; simp
    have hre_r : (Complex.I / (Real.sin φ : ℂ)).re = 0 := by
      rw [Complex.div_ofReal_re]; simp
    rw [hre_l, hre_r] at hre
    have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
    rw [neg_div] at hre; linarith


/-! ## Appendix Two-Angle Jacobi Overlap Composition -/

private lemma jacobiOverlap_conj_eq_su2 {s₁ s₂ k p : ℕ} (h : k + p = s₁ + s₂) {μ : ℝ}
    (hμ : μ ≠ 0) : ((jacobiOverlap s₁ s₂ k p μ : ℝ) : ℂ) =
      su2MatrixEntry (1 / Real.sqrt (1 + μ ^ 2)) (μ / Real.sqrt (1 + μ ^ 2)) s₁ s₂ k := by
  have h2 := su2MatrixEntry_conj_transpose (1 / Real.sqrt (1 + μ ^ 2) : ℂ)
    (-μ / Real.sqrt (1 + μ ^ 2) : ℂ) h; rw [← jacobiOverlap_eq_su2MatrixEntry h hμ] at h2
  simpa only [star_div₀, star_one, star_neg, Complex.star_def, Complex.conj_ofReal, neg_div,
    neg_neg] using h2

private lemma appendix_angle_unit_decomp {θ₁ θ₂ Θ : ℝ} (hc₂ : 0 < Real.cos θ₂)
    (ht₁ : Real.tan θ₁ ≠ 0) (hcΘ : 0 < Real.cos Θ)
    (hcos : Real.cos (2 * Θ) = Real.cos (2 * θ₁) * Real.cos (2 * θ₂)) :
    let u₁₁ : ℂ := -Complex.I * Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂
    let u₁₂ : ℂ := Complex.I * Real.cos θ₁ * Real.sin θ₂ + Real.sin θ₁ * Real.cos θ₂
    Real.tan Θ ≠ 0 ∧ (1 / (Real.sqrt (1 + Real.tan Θ ^ 2) : ℂ) = (Real.cos Θ : ℂ) ∧
      (Real.tan Θ : ℂ) / (Real.sqrt (1 + Real.tan Θ ^ 2) : ℂ) = (Real.sin Θ : ℂ)) ∧
    ∃ α β : ℂ, ‖α‖ = 1 ∧ ‖β‖ = 1 ∧
      u₁₁ = α * (Real.cos Θ : ℂ) ∧ u₁₂ = β * (Real.sin Θ : ℂ) := by
  intro u₁₁ u₁₂
  have hns (a b : ℝ) : ‖Complex.I * (a : ℂ) + (b : ℂ)‖ ^ 2 = b ^ 2 + a ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, add_comm, mul_comm Complex.I, Complex.normSq_add_mul_I]
  have h11 : ‖u₁₁‖ ^ 2 = (Real.sin θ₁ * Real.sin θ₂) ^ 2 + (Real.cos θ₁ * Real.cos θ₂) ^ 2 := by
    rw [show u₁₁ = Complex.I * ((-(Real.cos θ₁ * Real.cos θ₂) : ℝ) : ℂ) +
      ((Real.sin θ₁ * Real.sin θ₂ : ℝ) : ℂ) by dsimp [u₁₁]; push_cast; ring, hns, neg_sq]
  have h12 : ‖u₁₂‖ ^ 2 = (Real.sin θ₁ * Real.cos θ₂) ^ 2 + (Real.cos θ₁ * Real.sin θ₂) ^ 2 := by
    rw [show u₁₂ = Complex.I * ((Real.cos θ₁ * Real.sin θ₂ : ℝ) : ℂ) +
      ((Real.sin θ₁ * Real.cos θ₂ : ℝ) : ℂ) by dsimp [u₁₂]; push_cast; ring, hns]
  have hcΘ2 : ‖u₁₁‖ ^ 2 = Real.cos Θ ^ 2 := by
    rw [h11]; have h := hcos; rw [Real.cos_two_mul, Real.cos_two_mul, Real.cos_two_mul] at h
    linear_combination -h / 2 + (1 - Real.cos θ₁ ^ 2) * Real.sin_sq_add_cos_sq θ₂ +
      Real.sin θ₂ ^ 2 * Real.sin_sq_add_cos_sq θ₁
  have hsΘ2 : ‖u₁₂‖ ^ 2 = Real.sin Θ ^ 2 := by
    rw [h12]; linear_combination -hcΘ2 + h11 - Real.sin_sq_add_cos_sq Θ +
      (Real.sin θ₁ ^ 2 + Real.cos θ₁ ^ 2) * Real.sin_sq_add_cos_sq θ₂ + Real.sin_sq_add_cos_sq θ₁
  have hsΘ_ne : Real.sin Θ ≠ 0 := fun hs ↦ ht₁ <| by
    have h1 : (Real.sin θ₁ * Real.cos θ₂) ^ 2 + (Real.cos θ₁ * Real.sin θ₂) ^ 2 = 0 := by
      rw [← h12, hsΘ2, hs]; norm_num
    rw [Real.tan_eq_sin_div_cos, mul_eq_zero.mp (sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg (Real.cos θ₁ * Real.sin θ₂)] :
        (Real.sin θ₁ * Real.cos θ₂) ^ 2 = 0)) |>.resolve_right hc₂.ne', zero_div]
  have hsq : Real.sqrt (1 + Real.tan Θ ^ 2) = (Real.cos Θ)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcΘ.ne'), add_comm,
      Real.sin_sq_add_cos_sq, one_div, ← inv_pow, Real.sqrt_sq (inv_pos.mpr hcΘ).le]
  refine ⟨by rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero hsΘ_ne hcΘ.ne',
    ⟨by exact_mod_cast (by rw [hsq, one_div, inv_inv] :
        1 / Real.sqrt (1 + Real.tan Θ ^ 2) = Real.cos Θ),
     by exact_mod_cast (by rw [hsq, div_inv_eq_mul, Real.tan_eq_sin_div_cos,
        div_mul_cancel₀ _ hcΘ.ne'] :
        Real.tan Θ / Real.sqrt (1 + Real.tan Θ ^ 2) = Real.sin Θ)⟩,
    u₁₁ / (Real.cos Θ : ℂ), u₁₂ / (Real.sin Θ : ℂ),
    by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hcΘ.le,
      ← Real.sqrt_sq (norm_nonneg _), hcΘ2, Real.sqrt_sq hcΘ.le, div_self hcΘ.ne'],
    by rw [norm_div, Complex.norm_real, Real.norm_eq_abs, ← Real.sqrt_sq (norm_nonneg _), hsΘ2,
      Real.sqrt_sq_eq_abs, div_self (abs_ne_zero.mpr hsΘ_ne)],
    (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hcΘ.ne')).symm,
    (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hsΘ_ne)).symm⟩

/-- Two-angle Jacobi overlap modulus identity (Appendix Eqs. (4CC)–(5CCC)):
`‖appendixOverlapCoeff s₁ s₂ k p θ₁ θ₂‖ = |jacobiOverlap s₁ s₂ k p (tan Θ)|`. -/
theorem norm_appendixOverlapCoeff_eq_abs_jacobiOverlap {s₁ s₂ k p : ℕ} (h : k + p = s₁ + s₂)
    {θ₁ θ₂ Θ : ℝ} (hc₁ : 0 < Real.cos θ₁) (hc₂ : 0 < Real.cos θ₂) (ht₁ : Real.tan θ₁ ≠ 0)
    (ht₂ : Real.tan θ₂ ≠ 0) (hcΘ : 0 < Real.cos Θ)
    (hcos : Real.cos (2 * Θ) = Real.cos (2 * θ₁) * Real.cos (2 * θ₂)) :
    ‖appendixOverlapCoeff s₁ s₂ k p θ₁ θ₂‖ = |jacobiOverlap s₁ s₂ k p (Real.tan Θ)| := by
  obtain ⟨htanΘ, ⟨hc_eq, hs_eq⟩, α, β, hα, hβ, hu11, hu12⟩ :=
    appendix_angle_unit_decomp hc₂ ht₁ hcΘ hcos
  rw [appendixOverlapCoeff_eq_su2MatrixEntry h hc₁ hc₂ ht₁ ht₂, norm_mul,
    show ‖(-Complex.I) ^ s₂‖ = 1 by simp, one_mul, hu11, hu12,
    norm_su2MatrixEntry_mul_unit hα hβ _ _ (by omega : k ≤ s₁ + s₂), ← hc_eq, ← hs_eq,
    ← jacobiOverlap_conj_eq_su2 h htanΘ, Complex.norm_real, Real.norm_eq_abs]

/-- Exact phase-cancellation formula for the Appendix two-angle transition sum. -/
theorem appendixTimeSum_eq_phase_mul (s₁ s₂ : ℕ) {n : ℕ} (hn : n ≤ s₁ + s₂) {θ₁ θ₂ Θ : ℝ}
    (hc₁ : 0 < Real.cos θ₁) (hc₂ : 0 < Real.cos θ₂) (ht₁ : Real.tan θ₁ ≠ 0)
    (ht₂ : Real.tan θ₂ ≠ 0) (hcΘ : 0 < Real.cos Θ)
    (hcos : Real.cos (2 * Θ) = Real.cos (2 * θ₁) * Real.cos (2 * θ₂)) (c : ℕ → ℂ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∑ k ∈ range (s₁ + s₂ + 1),
        appendixOverlapCoeff s₁ s₂ k (s₁ + s₂ - k) θ₁ θ₂ *
          star (appendixOverlapCoeff n (s₁ + s₂ - n) k (s₁ + s₂ - k) θ₁ θ₂) * c k =
      z * ∑ k ∈ range (s₁ + s₂ + 1), ((jacobiOverlap s₁ s₂ k (s₁ + s₂ - k) (Real.tan Θ) *
          jacobiOverlap n (s₁ + s₂ - n) k (s₁ + s₂ - k) (Real.tan Θ) : ℝ) : ℂ) * c k := by
  obtain ⟨htanΘ, ⟨hc_eq, hs_eq⟩, α, β, hα, hβ, hu11, hu12⟩ :=
    appendix_angle_unit_decomp hc₂ ht₁ hcΘ hcos
  let u₁ : ℂ := (-Complex.I) ^ s₂ * star α ^ s₂ * β ^ s₁
  let u₂ : ℂ := (-Complex.I) ^ (s₁ + s₂ - n) * star α ^ (s₁ + s₂ - n) * β ^ n
  refine ⟨u₁ * star u₂, by simp only [u₁, u₂, norm_mul, norm_pow, norm_star, norm_neg,
    Complex.norm_I, hα, hβ, one_pow, mul_one], ?_⟩
  rw [mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
  have hkS := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hO (a b : ℕ) (hab : k + (s₁ + s₂ - k) = a + b) (hkab : k ≤ a + b) :
      appendixOverlapCoeff a b k (s₁ + s₂ - k) θ₁ θ₂ =
        ((-Complex.I) ^ b * star α ^ b * β ^ a) * (α * star β) ^ k *
          ((jacobiOverlap a b k (s₁ + s₂ - k) (Real.tan Θ) : ℝ) : ℂ) := by
    rw [appendixOverlapCoeff_eq_su2MatrixEntry hab hc₁ hc₂ ht₁ ht₂, hu11, hu12,
      su2MatrixEntry_mul_unit hα hβ _ _ hkab, ← hc_eq, ← hs_eq,
      ← jacobiOverlap_conj_eq_su2 hab htanΘ, mul_pow]; ring
  have hphase : (α * star β) ^ k * star ((α * star β) ^ k) = 1 := by
    rw [Complex.star_def, Complex.mul_conj']; simp [hα, hβ]
  rw [hO s₁ s₂ (by omega) hkS, hO n (s₁ + s₂ - n) (by omega) (by omega), star_mul, star_mul,
    Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, Complex.ofReal_mul]
  change (u₁ * (α * star β) ^ k * _) * (_ * (star ((α * star β) ^ k) * star u₂)) * c k = _
  linear_combination (u₁ * star u₂) * ((jacobiOverlap s₁ s₂ k (s₁ + s₂ - k) (Real.tan Θ) : ℝ) : ℂ)
    * ((jacobiOverlap n (s₁ + s₂ - n) k (s₁ + s₂ - k) (Real.tan Θ) : ℝ) : ℂ) * c k * hphase

/-- Exact modulus cancellation of the `k`-dependent phase in the Appendix time-evolution sum. -/
theorem appendixTimeSum_norm_eq (s₁ s₂ : ℕ) {n : ℕ} (hn : n ≤ s₁ + s₂) {θ₁ θ₂ Θ : ℝ}
    (hc₁ : 0 < Real.cos θ₁) (hc₂ : 0 < Real.cos θ₂) (ht₁ : Real.tan θ₁ ≠ 0)
    (ht₂ : Real.tan θ₂ ≠ 0) (hcΘ : 0 < Real.cos Θ)
    (hcos : Real.cos (2 * Θ) = Real.cos (2 * θ₁) * Real.cos (2 * θ₂)) (E : ℕ → ℝ) (t : ℝ) :
    ‖∑ k ∈ range (s₁ + s₂ + 1), appendixOverlapCoeff s₁ s₂ k (s₁ + s₂ - k) θ₁ θ₂ *
        star (appendixOverlapCoeff n (s₁ + s₂ - n) k (s₁ + s₂ - k) θ₁ θ₂) *
        Complex.exp (-Complex.I * (E k : ℂ) * (t : ℂ))‖ =
      ‖∑ k ∈ range (s₁ + s₂ + 1), ((jacobiOverlap s₁ s₂ k (s₁ + s₂ - k) (Real.tan Θ) *
          jacobiOverlap n (s₁ + s₂ - n) k (s₁ + s₂ - k) (Real.tan Θ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (E k : ℂ) * (t : ℂ))‖ := by
  obtain ⟨z, hz, hsum⟩ := appendixTimeSum_eq_phase_mul s₁ s₂ hn hc₁ hc₂ ht₁ ht₂ hcΘ hcos
    (fun k ↦ Complex.exp (-Complex.I * (E k : ℂ) * (t : ℂ)))
  rw [hsum, norm_mul, hz, one_mul]

/-- Exact modulus-squared cancellation of the `k`-dependent phase in the Appendix time-evolution
sum. -/
theorem appendixTimeSum_normSq_eq (s₁ s₂ : ℕ) {n : ℕ} (hn : n ≤ s₁ + s₂) {θ₁ θ₂ Θ : ℝ}
    (hc₁ : 0 < Real.cos θ₁) (hc₂ : 0 < Real.cos θ₂) (ht₁ : Real.tan θ₁ ≠ 0)
    (ht₂ : Real.tan θ₂ ≠ 0) (hcΘ : 0 < Real.cos Θ)
    (hcos : Real.cos (2 * Θ) = Real.cos (2 * θ₁) * Real.cos (2 * θ₂)) (E : ℕ → ℝ) (t : ℝ) :
    ‖∑ k ∈ range (s₁ + s₂ + 1), appendixOverlapCoeff s₁ s₂ k (s₁ + s₂ - k) θ₁ θ₂ *
        star (appendixOverlapCoeff n (s₁ + s₂ - n) k (s₁ + s₂ - k) θ₁ θ₂) *
        Complex.exp (-Complex.I * (E k : ℂ) * (t : ℂ))‖ ^ 2 =
      ‖∑ k ∈ range (s₁ + s₂ + 1), ((jacobiOverlap s₁ s₂ k (s₁ + s₂ - k) (Real.tan Θ) *
          jacobiOverlap n (s₁ + s₂ - n) k (s₁ + s₂ - k) (Real.tan Θ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (E k : ℂ) * (t : ℂ))‖ ^ 2 := by
  rw [appendixTimeSum_norm_eq s₁ s₂ hn hc₁ hc₂ ht₁ ht₂ hcΘ hcos E t]

end Papers.arxiv_2402_00806
