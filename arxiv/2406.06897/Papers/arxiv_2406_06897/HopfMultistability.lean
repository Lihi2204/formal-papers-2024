module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrus Giraldo, Deok-Sun Lee, "Bifurcations
   and multistability in empirical mutualistic networks", arXiv:2406.06897 (v1),
   https://arxiv.org/abs/2406.06897v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.QuarticDiscriminant
public import Papers.arxiv_2406_06897.PhaseDiagram
public import Papers.arxiv_2406_06897.StabilityBifurcations

import PaperLib.Analysis.ODE.DelayStability
import PaperLib.Analysis.ODE.QuarticRouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# MacArthur Hopf Obstruction, Hopf Stabilization, and Multistability

Formalization of the Hopf bifurcation obstruction on feasible equilibria, Hopf stabilization of
unfeasible equilibria, parametric transcritical stability exchange, and multistability mechanisms
of Giraldo and Lee (`arXiv:2406.06897v1`, Sections IV.A, IV.B, IV.C, and V) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **MacArthur Hopf obstruction and unfeasibility necessity**: real-spectrum theorem prohibiting
   non-real or purely imaginary eigenvalues at any feasible equilibrium of `lvNetField`, and
   necessity of a negative surviving abundance (`∃ j ∉ J, faceEquilibrium B J j < 0`) whenever
   the Jacobian at `faceEquilibrium B J` has an eigenvalue with nonzero imaginary part.
2. **Quartic and general $n \times n$ spectral Hopf crossing**: unstable right-half-plane roots
   from negative quartic third Hurwitz minor, non-real complex roots from negative quartic
   discriminant `Polynomial.quarticPolyDisc`, intermediate-value Hopf crossing along continuous
   quartic families, and the general $n \times n$ spectral Hopf-crossing theorem along continuous
   invertible matrix paths transitioning to Hurwitz stability.
3. **Parametric transcritical crossing and multistability**: continuous parameter crossing of
   `xJ j = 0` with stability transfer to `insert j J`, coexistence of disjoint positive-orthant
   basins of attraction (`Tendsto y₁ atTop (𝓝 x₁)` and `Tendsto y₂ atTop (𝓝 x₂)` for strictly
   positive initial states `y₁₀, y₂₀ > 0`) for distinct feasible Hurwitz-stable equilibria, and
   specialization to face equilibria.

## Main declarations

* `charpoly_lvNetJacobian_im_eq_zero_of_nonneg`, `lvNetJacobian_eigenvalue_im_eq_zero_of_nonneg`,
  `not_purelyImaginary_eigenvalue_lvNetJacobian_of_nonneg`,
  `exists_neg_coord_of_eigenvalue_im_ne_zero`.
* `exists_re_pos_of_quartic_hopf_neg`, `exists_complex_root_of_quarticPolyDisc_neg`,
  `exists_hopf_crossing_of_quartic_family`, `exists_imag_axis_root_of_hurwitz_transition`,
  `continuousOn_faceEquilibrium`, `exists_hopf_crossing_faceEquilibrium_of_hurwitz_transition`.
* `parametric_transcritical_crossing_of_neg_posDef`,
  `multistability_of_distinct_feasible_hurwitz_equilibria`,
  `multistability_faceEquilibria_of_neg_posDef`.

## Source correspondence

- Source: `arXiv:2406.06897v1` (`GL_LVNetworks.tex`), Sections IV.A, IV.B, IV.C, and V:
  - Sec. IV.B `\label{sec:Hopf}` (MacArthur obstruction, line 294):
    `charpoly_lvNetJacobian_im_eq_zero_of_nonneg`,
    `lvNetJacobian_eigenvalue_im_eq_zero_of_nonneg`,
    `not_purelyImaginary_eigenvalue_lvNetJacobian_of_nonneg`,
    `exists_neg_coord_of_eigenvalue_im_ne_zero`.
  - Sec. IV.B `\label{sec:Hopf}` (Hopf crossing and unfeasible stabilization):
    `exists_re_pos_of_quartic_hopf_neg`, `exists_complex_root_of_quarticPolyDisc_neg`,
    `exists_hopf_crossing_of_quartic_family`, `exists_imag_axis_root_of_hurwitz_transition`,
    `continuousOn_faceEquilibrium`,
    `exists_hopf_crossing_faceEquilibrium_of_hurwitz_transition`.
  - Sec. IV.A `\label{sec:Transcritical}`, Sec. IV.B, Sec. IV.C `\label{sec:degTrans}`, and
    Sec. V `\label{sec:BifurcationDiagram}`:
    `parametric_transcritical_crossing_of_neg_posDef`,
    `multistability_of_distinct_feasible_hurwitz_equilibria`,
    `multistability_faceEquilibria_of_neg_posDef`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix PaperLib Polynomial Set
open scoped Topology

namespace Papers.arxiv_2406_06897

/-! ### 1. MacArthur Hopf Obstruction and Unfeasibility Necessity -/

section MacArthurObstruction

/-- **MacArthur real-spectrum theorem for `lvNetField` (characteristic polynomial form)**: at any
feasible equilibrium `x` (`∀ i, 0 ≤ x i` and `lvNetField A c m α x = 0`), every complex root `z`
of the Jacobian characteristic polynomial is real (`z.im = 0`). -/
theorem charpoly_lvNetJacobian_im_eq_zero_of_nonneg {np na : ℕ}
    (A : Matrix (Fin np) (Fin na) ℝ) (c m α : ℝ) {x : Fin np ⊕ Fin na → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hx0 : lvNetField A c m α x = 0) {z : ℂ}
    (hz : aeval z (Dynamics.lotkaVolterraJacobian (uniformGrowth np na α)
      (bipartiteInteractionMatrix A c m) x).charpoly = 0) : z.im = 0 :=
  Dynamics.im_eq_zero_of_aeval_charpoly_lotkaVolterraJacobian_eq_zero
    (isSymm_bipartiteInteractionMatrix A c m) hx hx0 hz

/-- **MacArthur real-spectrum theorem for `lvNetField` (eigenvector form)**: at any feasible
equilibrium `x` of `lvNetField A c m α`, every complex eigenvalue `z` of the Jacobian is real
(`z.im = 0`). -/
theorem lvNetJacobian_eigenvalue_im_eq_zero_of_nonneg {np na : ℕ}
    (A : Matrix (Fin np) (Fin na) ℝ) (c m α : ℝ) {x : Fin np ⊕ Fin na → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hx0 : lvNetField A c m α x = 0) {z : ℂ}
    {v : Fin np ⊕ Fin na → ℂ} (hv : v ≠ 0)
    (hmv : ((Dynamics.lotkaVolterraJacobian (uniformGrowth np na α)
      (bipartiteInteractionMatrix A c m) x).map (algebraMap ℝ ℂ)) *ᵥ v = z • v) :
    z.im = 0 :=
  Dynamics.lotkaVolterraJacobian_eigenvalue_im_eq_zero_of_isSymm_of_nonneg
    (isSymm_bipartiteInteractionMatrix A c m) hx hx0 hv hmv

/-- **No Hopf bifurcation at feasible equilibria**: at any feasible equilibrium `x` of
`lvNetField A c m α`, no nonzero purely imaginary number `i * ω` (`ω ≠ 0`) can be a root of the
Jacobian characteristic polynomial or an eigenvalue of the Jacobian. -/
theorem not_purelyImaginary_eigenvalue_lvNetJacobian_of_nonneg {np na : ℕ}
    (A : Matrix (Fin np) (Fin na) ℝ) (c m α : ℝ) {x : Fin np ⊕ Fin na → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hx0 : lvNetField A c m α x = 0) {ω : ℝ} (hω : ω ≠ 0) :
    aeval (Complex.I * (ω : ℂ)) (Dynamics.lotkaVolterraJacobian (uniformGrowth np na α)
      (bipartiteInteractionMatrix A c m) x).charpoly ≠ 0 ∧
      ∀ v : Fin np ⊕ Fin na → ℂ, v ≠ 0 →
        ((Dynamics.lotkaVolterraJacobian (uniformGrowth np na α)
          (bipartiteInteractionMatrix A c m) x).map (algebraMap ℝ ℂ)) *ᵥ v ≠
          (Complex.I * (ω : ℂ)) • v := by
  refine ⟨fun hz ↦ hω ?_, fun v hv hmv ↦ hω ?_⟩
  · simpa using charpoly_lvNetJacobian_im_eq_zero_of_nonneg A c m α hx hx0 hz
  · simpa using lvNetJacobian_eigenvalue_im_eq_zero_of_nonneg A c m α hx hx0 hv hmv

/-- **Unfeasibility necessity for complex Jacobian spectrum**: if `B` is symmetric and
`survivingMatrix B J` is invertible, then any complex Jacobian root `z` with `z.im ≠ 0` at
`faceEquilibrium B J` forces `faceEquilibrium B J` to be unfeasible (`∃ j ∉ J,
faceEquilibrium B J j < 0`). -/
theorem exists_neg_coord_of_eigenvalue_im_ne_zero {np na : ℕ}
    {B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ} {J : Finset (Fin np ⊕ Fin na)}
    (hB : B.IsSymm) (hunit : IsUnit (survivingMatrix B J)) {z : ℂ}
    (hz : aeval z (Dynamics.lotkaVolterraJacobian (uniformGrowth np na 1) B
      (faceEquilibrium B J)).charpoly = 0) (him : z.im ≠ 0) :
    ∃ j ∉ J, faceEquilibrium B J j < 0 := by
  by_contra hnonneg
  push Not at hnonneg
  have hx : ∀ i, 0 ≤ faceEquilibrium B J i := fun i ↦ by
    by_cases hi : i ∈ J
    · rw [faceEquilibrium_apply_mem B J hi]
    · exact hnonneg i hi
  exact him (Dynamics.im_eq_zero_of_aeval_charpoly_lotkaVolterraJacobian_eq_zero hB hx
    (Dynamics.isLotkaVolterraEquilibrium_iff.mp
      (isLotkaVolterraEquilibrium_faceEquilibrium_of_isUnit hunit)) hz)

end MacArthurObstruction

/-! ### 2. Quartic and General `n × n` Spectral Hopf Crossing -/

section HopfCrossing

private lemma continuousOn_finset_sum {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {S : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_matrix {α m n : Type*} [TopologicalSpace α]
    {M : α → Matrix m n ℝ} {S : Set α}
    (hM : ∀ i j, ContinuousOn (fun x ↦ M x i j) S) :
    ContinuousOn M S :=
  continuousOn_iff_continuous_domRestrict.mpr
    (continuous_matrix fun i j ↦ continuousOn_iff_continuous_domRestrict.mp (hM i j))

private lemma quartic_aeval_eq (a₃ a₂ a₁ a₀ : ℝ) (z : ℂ) :
    aeval z (X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) =
      z ^ 4 + (a₃ : ℂ) * z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) := by
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]; rfl

/-- **Absence of purely imaginary roots off the quartic Hopf hypersurface**: if `a₀ ≠ 0` and
`a₃ * a₂ * a₁ ≠ a₁ ^ 2 + a₃ ^ 2 * a₀`, then the monic real quartic
`X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀` has no root of the form `i * ω`
(`ω : ℝ`). -/
theorem quartic_no_imag_root_of_hopf_ne {a₃ a₂ a₁ a₀ : ℝ} (ha₀ : a₀ ≠ 0)
    (hhopf : a₃ * a₂ * a₁ ≠ a₁ ^ 2 + a₃ ^ 2 * a₀) (ω : ℝ) :
    aeval (Complex.I * (ω : ℂ))
      (X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) ≠ 0 := by
  intro hz
  rw [quartic_aeval_eq] at hz
  by_cases hω : ω = 0
  · subst hω; simp [ha₀] at hz
  · have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
      calc (Complex.I : ℂ) ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = -Complex.I := by rw [hI2]; ring
    have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
      calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hI2]; ring
    have hsplit :
        (Complex.I * (ω : ℂ)) ^ 4 + (a₃ : ℂ) * (Complex.I * (ω : ℂ)) ^ 3 +
          (a₂ : ℂ) * (Complex.I * (ω : ℂ)) ^ 2 + (a₁ : ℂ) * (Complex.I * (ω : ℂ)) + (a₀ : ℂ) =
        ((ω ^ 4 - a₂ * ω ^ 2 + a₀ : ℝ) : ℂ) +
          ((((-a₃ * ω ^ 2 + a₁) * ω : ℝ) : ℂ)) * Complex.I := by
      calc (Complex.I * (ω : ℂ)) ^ 4 + (a₃ : ℂ) * (Complex.I * (ω : ℂ)) ^ 3 +
            (a₂ : ℂ) * (Complex.I * (ω : ℂ)) ^ 2 + (a₁ : ℂ) * (Complex.I * (ω : ℂ)) + (a₀ : ℂ)
          = (ω : ℂ) ^ 4 * Complex.I ^ 4 + (a₃ : ℂ) * ((ω : ℂ) ^ 3 * Complex.I ^ 3) +
              (a₂ : ℂ) * ((ω : ℂ) ^ 2 * Complex.I ^ 2) + (a₁ : ℂ) * ((ω : ℂ) * Complex.I) +
              (a₀ : ℂ) := by ring
        _ = ((ω ^ 4 - a₂ * ω ^ 2 + a₀ : ℝ) : ℂ) +
              ((((-a₃ * ω ^ 2 + a₁) * ω : ℝ) : ℂ)) * Complex.I := by
            rw [hI4, hI3, hI2]; push_cast; ring
    rw [hsplit] at hz
    have hre : ω ^ 4 - a₂ * ω ^ 2 + a₀ = 0 := by
      have h0 := congrArg Complex.re hz
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re] at h0
      exact h0
    have him : (-a₃ * ω ^ 2 + a₁) * ω = 0 := by
      have h0 := congrArg Complex.im hz
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
        Complex.I_im, mul_one, zero_add, add_zero, Complex.zero_im] at h0
      exact h0
    have hlin : a₃ * ω ^ 2 = a₁ := by
      have h1 := (mul_eq_zero.mp him).resolve_right hω
      linarith
    apply hhopf
    calc a₃ * a₂ * a₁ = a₃ * a₂ * (a₃ * ω ^ 2) := by rw [hlin]
      _ = (a₃ * ω ^ 2) ^ 2 + a₃ ^ 2 * a₀ - a₃ ^ 2 * (ω ^ 4 - a₂ * ω ^ 2 + a₀) := by ring
      _ = a₁ ^ 2 + a₃ ^ 2 * a₀ := by rw [hlin, hre]; ring

/-- **Unstable right-half-plane root from negative quartic third Hurwitz minor**: when `0 < a₀`
and `a₃ * a₂ * a₁ < a₁ ^ 2 + a₃ ^ 2 * a₀`, the monic real quartic
`X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀` admits a complex root `z` with
strictly positive real part `0 < z.re`. -/
theorem exists_re_pos_of_quartic_hopf_neg {a₃ a₂ a₁ a₀ : ℝ}
    (ha₀ : 0 < a₀) (hH : a₃ * a₂ * a₁ < a₁ ^ 2 + a₃ ^ 2 * a₀) :
    ∃ z : ℂ, 0 < z.re ∧
      aeval z (X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) = 0 := by
  by_contra hall
  push Not at hall
  have hle : ∀ z : ℂ,
      aeval z (X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) = 0 → z.re < 0 := by
    intro z hz
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with hre0 | hre_pos
    · have hzim : z = Complex.I * (z.im : ℂ) := by
        apply Complex.ext
        · simp [hre0.symm]
        · simp
      exact quartic_no_imag_root_of_hopf_ne ha₀.ne' hH.ne z.im (hzim ▸ hz)
    · exact hall z hre_pos hz
  have hrh := (Polynomial.forall_re_neg_of_aeval_quartic_iff a₃ a₂ a₁ a₀).mp hle
  linarith [hrh.2.2.2.2.2]

/-- **Complex non-real root from negative quartic discriminant**: any degree-`4` polynomial
`p : ℝ[X]` with strictly negative quartic discriminant `p.quarticPolyDisc < 0` possesses a
complex root `z : ℂ` with `z.im ≠ 0`. -/
theorem exists_complex_root_of_quarticPolyDisc_neg {p : ℝ[X]} (hp : p.natDegree = 4)
    (hdisc : p.quarticPolyDisc < 0) :
    ∃ z : ℂ, aeval z p = 0 ∧ z.im ≠ 0 := by
  have hpC : (p.map (algebraMap ℝ ℂ)).natDegree = 4 := by
    simpa [Polynomial.natDegree_map] using hp
  obtain ⟨z₁, z₂, z₃, z₄, _, hpC_eq⟩ :=
    Polynomial.exists_eq_C_mul_prod_four_roots_of_splits hpC (IsAlgClosed.splits _)
  by_contra hall
  push Not at hall
  have him_zero : ∀ z ∈ ({z₁, z₂, z₃, z₄} : Multiset ℂ), z.im = 0 := by
    intro z hz
    apply hall z
    rw [aeval_def, ← Polynomial.eval_map, hpC_eq]
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp
  have hz_eq (z : ℂ) (hz : z ∈ ({z₁, z₂, z₃, z₄} : Multiset ℂ)) :
      z = algebraMap ℝ ℂ z.re := by
    apply Complex.ext <;> simp [him_zero z hz]
  have hz₁ : z₁ = algebraMap ℝ ℂ z₁.re := hz_eq z₁ (by simp)
  have hz₂ : z₂ = algebraMap ℝ ℂ z₂.re := hz_eq z₂ (by simp)
  have hz₃ : z₃ = algebraMap ℝ ℂ z₃.re := hz_eq z₃ (by simp)
  have hz₄ : z₄ = algebraMap ℝ ℂ z₄.re := hz_eq z₄ (by simp)
  have hlead : (p.map (algebraMap ℝ ℂ)).coeff 4 = algebraMap ℝ ℂ (p.coeff 4) :=
    Polynomial.coeff_map _ 4
  have hp_real : p = C (p.coeff 4) * (X - C z₁.re) * (X - C z₂.re) *
      (X - C z₃.re) * (X - C z₄.re) := by
    apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
    rw [hpC_eq, hlead]
    conv_lhs => rw [hz₁, hz₂, hz₃, hz₄]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X]
  have hdisc_nonneg : 0 ≤ p.quarticPolyDisc := by
    rw [hp_real, Polynomial.quarticPolyDisc_C_mul_prod_X_sub_C]
    positivity
  linarith

/-- **Quartic Hopf crossing along a continuous parameter family**: if `a₃, a₂, a₁, a₀ : ℝ → ℝ`
are continuous on `Set.Icc m₁ m₂` (`m₁ < m₂`) with `0 < a₃ m`, `0 < a₁ m` on `Set.Icc m₁ m₂`,
third Hurwitz minor negative at `m₁` (`a₃ m₁ * a₂ m₁ * a₁ m₁ < a₁ m₁ ^ 2 + a₃ m₁ ^ 2 * a₀ m₁`),
and positive at `m₂` (`a₁ m₂ ^ 2 + a₃ m₂ ^ 2 * a₀ m₂ < a₃ m₂ * a₂ m₂ * a₁ m₂`), then there exist
`m_hopf ∈ Set.Ioo m₁ m₂` and `z : ℂ` with `z.re = 0`, `0 < z.im`, and
`aeval z (X ^ 4 + C (a₃ m_hopf) * X ^ 3 + C (a₂ m_hopf) * X ^ 2 + C (a₁ m_hopf) * X +
C (a₀ m_hopf)) = 0`. -/
theorem exists_hopf_crossing_of_quartic_family {a₃ a₂ a₁ a₀ : ℝ → ℝ} {m₁ m₂ : ℝ}
    (hm : m₁ < m₂)
    (hc₃ : ContinuousOn a₃ (Set.Icc m₁ m₂)) (hc₂ : ContinuousOn a₂ (Set.Icc m₁ m₂))
    (hc₁ : ContinuousOn a₁ (Set.Icc m₁ m₂)) (hc₀ : ContinuousOn a₀ (Set.Icc m₁ m₂))
    (hpos₃ : ∀ m ∈ Set.Icc m₁ m₂, 0 < a₃ m) (hpos₁ : ∀ m ∈ Set.Icc m₁ m₂, 0 < a₁ m)
    (h1 : a₃ m₁ * a₂ m₁ * a₁ m₁ < a₁ m₁ ^ 2 + a₃ m₁ ^ 2 * a₀ m₁)
    (h2 : a₁ m₂ ^ 2 + a₃ m₂ ^ 2 * a₀ m₂ < a₃ m₂ * a₂ m₂ * a₁ m₂) :
    ∃ m_hopf ∈ Set.Ioo m₁ m₂, ∃ z : ℂ, z.re = 0 ∧ 0 < z.im ∧
      aeval z (X ^ 4 + C (a₃ m_hopf) * X ^ 3 + C (a₂ m_hopf) * X ^ 2 +
        C (a₁ m_hopf) * X + C (a₀ m_hopf)) = 0 := by
  let H : ℝ → ℝ := fun m ↦ a₃ m * a₂ m * a₁ m - (a₁ m ^ 2 + a₃ m ^ 2 * a₀ m)
  have hH_cont : ContinuousOn H (Set.Icc m₁ m₂) :=
    ((hc₃.mul hc₂).mul hc₁).sub ((hc₁.pow 2).add ((hc₃.pow 2).mul hc₀))
  have hH1 : H m₁ < 0 := sub_neg.mpr h1
  have hH2 : 0 < H m₂ := sub_pos.mpr h2
  obtain ⟨m_hopf, hm_mem, hH0⟩ :=
    intermediate_value_Icc hm.le hH_cont ⟨hH1.le, hH2.le⟩
  have hm_ne₁ : m_hopf ≠ m₁ := fun heq ↦ by rw [heq] at hH0; linarith
  have hm_ne₂ : m_hopf ≠ m₂ := fun heq ↦ by rw [heq] at hH0; linarith
  have hm_ioo : m_hopf ∈ Set.Ioo m₁ m₂ :=
    ⟨lt_of_le_of_ne hm_mem.1 hm_ne₁.symm, lt_of_le_of_ne hm_mem.2 hm_ne₂⟩
  have hhopf : a₃ m_hopf * a₂ m_hopf * a₁ m_hopf =
      a₁ m_hopf ^ 2 + a₃ m_hopf ^ 2 * a₀ m_hopf := sub_eq_zero.mp hH0
  obtain ⟨z, hz_re, hz_im, hz_eq⟩ := Polynomial.exists_purelyImaginary_root_of_quartic_hopf
    (hpos₃ m_hopf hm_mem) (hpos₁ m_hopf hm_mem) hhopf
  refine ⟨m_hopf, hm_ioo, z, hz_re, hz_im, ?_⟩
  rw [quartic_aeval_eq]
  exact hz_eq

private lemma norm_le_sum_abs_of_aeval_charpoly_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {z : ℂ} (hz : aeval z A.charpoly = 0) :
    ‖z‖ ≤ ∑ i : ι, ∑ j : ι, |A i j| := by
  have heval : ((A.map (algebraMap ℝ ℂ)).charpoly).eval z = 0 := by
    rwa [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at heval
  obtain ⟨v, hv_ne, hmv⟩ := heval
  have hne_univ : (Finset.univ : Finset ι).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hempty
    exact hv_ne (funext fun i ↦ (IsEmpty.false i).elim)
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖v i‖) hne_univ
  have hvi₀_pos : 0 < ‖v i₀‖ := norm_pos_iff.mpr fun h0 ↦ hv_ne (funext fun i ↦ by
    have hle := hi₀_max i (Finset.mem_univ i)
    rw [h0, norm_zero] at hle
    exact norm_le_zero_iff.mp hle)
  have hrow : (A.map (algebraMap ℝ ℂ) *ᵥ v) i₀ = z * v i₀ := by
    have h0 := congrFun hmv i₀
    simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Pi.sub_apply, Matrix.mulVec_diagonal,
      Pi.zero_apply, sub_eq_zero] at h0
    exact h0.symm
  have hbound : ‖z‖ * ‖v i₀‖ ≤ (∑ i : ι, ∑ j : ι, |A i j|) * ‖v i₀‖ := by
    calc ‖z‖ * ‖v i₀‖ = ‖z * v i₀‖ := (norm_mul z (v i₀)).symm
      _ = ‖(A.map (algebraMap ℝ ℂ) *ᵥ v) i₀‖ := by rw [hrow]
      _ = ‖∑ j : ι, (A i₀ j : ℂ) * v j‖ := by
          simp [Matrix.mulVec, dotProduct, Complex.coe_algebraMap]
      _ ≤ ∑ j : ι, ‖(A i₀ j : ℂ) * v j‖ := norm_sum_le _ _
      _ ≤ ∑ j : ι, |A i₀ j| * ‖v i₀‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hi₀_max j (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j : ι, |A i₀ j|) * ‖v i₀‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ i : ι, ∑ j : ι, |A i j|) * ‖v i₀‖ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun i ↦ ∑ j : ι, |A i j|)
            (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
            (Finset.mem_univ i₀)) (norm_nonneg _)
  exact le_of_mul_le_mul_right hbound hvi₀_pos

private lemma aeval_zero_charpoly_ne_zero_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hdet : A.det ≠ 0) : aeval (0 : ℂ) A.charpoly ≠ 0 := by
  intro h0
  have heval : ((A.map (algebraMap ℝ ℂ)).charpoly).eval 0 = 0 := by
    rwa [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [Matrix.eval_charpoly] at heval
  have hsc : Matrix.scalar ι (0 : ℂ) - A.map (algebraMap ℝ ℂ) = -(A.map (algebraMap ℝ ℂ)) := by
    ext i j; simp [Matrix.scalar_apply]
  rw [hsc, Matrix.det_neg, ← RingHom.mapMatrix_apply, ← RingHom.map_det, mul_eq_zero] at heval
  rcases heval with hpow | hmap
  · exact pow_ne_zero _ (by norm_num) hpow
  · exact hdet (Complex.ofReal_injective (by simpa using hmap))

/-- **General `n × n` spectral Hopf-crossing theorem**: let `M : ℝ → Matrix ι ι ℝ` be a
continuous path of real `ι × ι` matrices on `Set.Icc m₁ m₂` (`m₁ < m₂`) such that `M m₁` is
not Hurwitz stable, `M m₂` is Hurwitz stable, and `(M m).det ≠ 0` for all `m ∈ Set.Icc m₁ m₂`.
Then there exist `m_hopf ∈ Set.Ico m₁ m₂` and `ω : ℝ` with `ω ≠ 0` such that `i * ω` is an
eigenvalue (root of `charpoly`) of `M m_hopf`. Moreover, if `M m₁` has no purely imaginary
eigenvalues, then `m_hopf ∈ Set.Ioo m₁ m₂`. -/
theorem exists_imag_axis_root_of_hurwitz_transition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℝ} {m₁ m₂ : ℝ} (hm : m₁ < m₂)
    (hcont : ContinuousOn M (Set.Icc m₁ m₂))
    (h1 : ¬ (M m₁).IsHurwitzStable) (h2 : (M m₂).IsHurwitzStable)
    (hdet : ∀ m ∈ Set.Icc m₁ m₂, (M m).det ≠ 0) :
    (∃ m_hopf ∈ Set.Ico m₁ m₂, ∃ ω : ℝ, ω ≠ 0 ∧
      aeval (Complex.I * (ω : ℂ)) (M m_hopf).charpoly = 0) ∧
    ((∀ ω : ℝ, aeval (Complex.I * (ω : ℂ)) (M m₁).charpoly ≠ 0) →
      ∃ m_hopf ∈ Set.Ioo m₁ m₂, ∃ ω : ℝ, ω ≠ 0 ∧
        aeval (Complex.I * (ω : ℂ)) (M m_hopf).charpoly = 0) := by
  have hmain : ∃ m_hopf ∈ Set.Ico m₁ m₂, ∃ ω : ℝ, ω ≠ 0 ∧
      aeval (Complex.I * (ω : ℂ)) (M m_hopf).charpoly = 0 := by
    by_contra hno
    push Not at hno
    let clamp : ℝ → ℝ := fun τ ↦ max m₁ (min m₂ (m₂ - τ))
    have hclamp_mem : ∀ τ : ℝ, clamp τ ∈ Set.Icc m₁ m₂ := fun τ ↦
      ⟨le_max_left _ _, max_le hm.le (min_le_left _ _)⟩
    have hclamp_cont : Continuous clamp :=
      continuous_const.max (continuous_const.min (continuous_const.sub continuous_id))
    let Mcl : ℝ → Matrix ι ι ℝ := fun τ ↦ M (clamp τ)
    have hMcl_cont : Continuous Mcl := hcont.comp_continuous hclamp_cont hclamp_mem
    have hMcl_fst : Continuous (fun p : ℝ × ℂ ↦ Mcl p.1) := hMcl_cont.comp continuous_fst
    let q : ℝ → ℂ → ℂ := fun τ z ↦ aeval z (Mcl τ).charpoly
    have hq_cont : Continuous (Function.uncurry q) := by
      have heq : Function.uncurry q = fun p : ℝ × ℂ ↦
          (Matrix.scalar ι p.2 - (Mcl p.1).map (algebraMap ℝ ℂ)).det := by
        ext ⟨τ, z⟩
        change aeval z (Mcl τ).charpoly = _
        rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly]
      rw [heq]
      refine Continuous.matrix_det ?_
      refine continuous_matrix fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
          Matrix.map_apply, Complex.coe_algebraMap]
        exact continuous_snd.sub (Complex.continuous_ofReal.comp
          ((continuous_apply i).comp ((continuous_apply i).comp hMcl_fst)))
      · simp only [Matrix.sub_apply, Matrix.scalar_apply,
          Matrix.diagonal_apply_ne (fun _ : ι ↦ _) hij,
          Matrix.map_apply, Complex.coe_algebraMap]
        exact continuous_const.sub (Complex.continuous_ofReal.comp
          ((continuous_apply j).comp ((continuous_apply i).comp hMcl_fst)))
    have hq_diff : ∀ τ : ℝ, 0 ≤ τ → DifferentiableOn ℂ (q τ) {z : ℂ | 0 < z.re} :=
      fun τ _ ↦ (Mcl τ).charpoly.differentiableOn_aeval
    let normSum : ℝ → ℝ := fun m ↦ ∑ i : ι, ∑ j : ι, |M m i j|
    have hnormSum_cont : ContinuousOn normSum (Set.Icc m₁ m₂) :=
      continuousOn_finset_sum Finset.univ fun i _ ↦
        continuousOn_finset_sum Finset.univ fun j _ ↦
          (continuous_abs.comp_continuousOn
            ((continuous_apply j).comp_continuousOn
              ((continuous_apply i).comp_continuousOn hcont)))
    obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hnormSum_cont
    have hq_bdd : ∀ τ : ℝ, 0 ≤ τ → ∀ z : ℂ, 0 ≤ z.re → q τ z = 0 → ‖z‖ ≤ R := by
      intro τ _ z _ hz
      have h1_le := norm_le_sum_abs_of_aeval_charpoly_eq_zero (Mcl τ) hz
      have h2_le : normSum (clamp τ) ≤ R :=
        (le_abs_self _).trans (hR (clamp τ) (hclamp_mem τ))
      exact h1_le.trans h2_le
    have hq_nc : ∀ τ : ℝ, 0 ≤ τ → ¬ ∀ z ∈ {z : ℂ | 0 < z.re}, q τ z = 0 := by
      intro τ hτ hall
      have hpos_val : 0 < max R 0 + 1 := by linarith [le_max_right R 0]
      have hzero := hall ((max R 0 + 1 : ℝ) : ℂ)
        (by simp only [Set.mem_ofPred_eq, Complex.ofReal_re]; exact hpos_val)
      have hle := hq_bdd τ hτ ((max R 0 + 1 : ℝ) : ℂ)
        (by simp only [Complex.ofReal_re]; exact hpos_val.le) hzero
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos_val] at hle
      linarith [le_max_left R 0]
    have hq0 : ∀ z : ℂ, q 0 z = 0 → z.re < 0 := by
      intro z hz
      have hcl0 : Mcl 0 = M m₂ := by
        dsimp only [Mcl, clamp]
        rw [sub_zero, min_self, max_eq_right hm.le]
      rw [show q 0 z = aeval z (Mcl 0).charpoly from rfl, hcl0] at hz
      exact Matrix.isHurwitzStable_iff.mp h2 z hz
    have himag : ∀ τ : ℝ, 0 ≤ τ → ∀ ω : ℝ, q τ (Complex.I * (ω : ℂ)) ≠ 0 := by
      intro τ _ ω hz
      by_cases hω : ω = 0
      · subst hω
        have hzero : Complex.I * ((0 : ℝ) : ℂ) = 0 := by simp
        rw [show q τ (Complex.I * ((0 : ℝ) : ℂ)) = aeval (Complex.I * ((0 : ℝ) : ℂ))
          (Mcl τ).charpoly from rfl, hzero] at hz
        exact aeval_zero_charpoly_ne_zero_of_det_ne_zero (hdet (clamp τ) (hclamp_mem τ)) hz
      · rcases eq_or_lt_of_le (hclamp_mem τ).2 with heq₂ | hlt₂
        · have hcl₂ : Mcl τ = M m₂ := by dsimp only [Mcl]; rw [heq₂]
          rw [show q τ (Complex.I * (ω : ℂ)) = aeval (Complex.I * (ω : ℂ)) (Mcl τ).charpoly
            from rfl, hcl₂] at hz
          have hre := Matrix.isHurwitzStable_iff.mp h2 (Complex.I * (ω : ℂ)) hz
          simp at hre
        · exact hno (clamp τ) ⟨(hclamp_mem τ).1, hlt₂⟩ ω hω hz
    have hall_neg := ODE.forall_re_neg_of_homotopy_no_imag_roots hq_cont hq_diff hq_nc
      hq_bdd hq0 himag (m₂ - m₁) (sub_nonneg.mpr hm.le)
    have hcl₁ : Mcl (m₂ - m₁) = M m₁ := by
      dsimp only [Mcl, clamp]
      rw [show m₂ - (m₂ - m₁) = m₁ by ring, min_eq_right hm.le, max_self]
    apply h1
    rw [Matrix.isHurwitzStable_iff]
    intro z hz
    apply hall_neg z
    change aeval z (Mcl (m₂ - m₁)).charpoly = 0
    rwa [hcl₁]
  refine ⟨hmain, fun hno₁ ↦ ?_⟩
  obtain ⟨m_hopf, hm_mem, ω, hω, hz⟩ := hmain
  refine ⟨m_hopf, ⟨lt_of_le_of_ne hm_mem.1 fun heq ↦ hno₁ ω (heq ▸ hz), hm_mem.2⟩, ω, hω, hz⟩

/-- **Continuity of coordinate-face equilibria along an invertible matrix family**: if
`B : ℝ → Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ` is continuous on `s` and
`IsUnit (survivingMatrix (B m) J)` for all `m ∈ s`, then `m ↦ faceEquilibrium (B m) J` is
continuous on `s`. -/
theorem continuousOn_faceEquilibrium {np na : ℕ}
    {B : ℝ → Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ}
    {J : Finset (Fin np ⊕ Fin na)} {s : Set ℝ}
    (hB_cont : ContinuousOn B s) (hunit : ∀ m ∈ s, IsUnit (survivingMatrix (B m) J)) :
    ContinuousOn (fun m ↦ faceEquilibrium (B m) J) s := by
  let S := {i : Fin np ⊕ Fin na // i ∉ J}
  let Msub : ℝ → Matrix S S ℝ := fun m ↦ survivingMatrix (B m) J
  have hsub_cont : ContinuousOn Msub s :=
    continuousOn_matrix fun i j ↦
      (continuous_apply j.1).comp_continuousOn
        ((continuous_apply i.1).comp_continuousOn hB_cont)
  have hinv_cont : ContinuousOn (fun m ↦ (Msub m)⁻¹) s := by
    intro m hm_m
    have hdet_ne : (Msub m).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp (hunit m hm_m)).ne_zero
    have hat : ContinuousAt (Inv.inv : Matrix S S ℝ → Matrix S S ℝ) (Msub m) :=
      continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet_ne)
    exact hat.comp_continuousWithinAt (hsub_cont m hm_m)
  rw [continuousOn_pi]
  intro i
  by_cases hi : i ∈ J
  · simpa only [faceEquilibrium_apply_mem _ J hi] using continuousOn_const
  · have heq : (fun m ↦ faceEquilibrium (B m) J i) =
        fun m ↦ -∑ j : S, (Msub m)⁻¹ ⟨i, hi⟩ j := by
      ext m
      simp [faceEquilibrium_apply_notMem (B m) J hi, Matrix.mulVec, dotProduct]
      rfl
    rw [heq]
    exact (continuousOn_finset_sum Finset.univ fun j _ ↦
      (continuous_apply j).comp_continuousOn
        ((continuous_apply ⟨i, hi⟩).comp_continuousOn hinv_cont)).neg

/-- **Hopf crossing and unfeasibility along a continuous face-equilibrium family**: let
`B : ℝ → Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ` be continuous on `Set.Icc m₁ m₂`
(`m₁ < m₂`) with `(B m).IsSymm`, `IsUnit (survivingMatrix (B m) J)`, negative extinct invasion
rates `1 + (B m *ᵥ faceEquilibrium (B m) J) i < 0` on `J`, and nonzero surviving abundances
`faceEquilibrium (B m) J i ≠ 0` off `J` throughout `Set.Icc m₁ m₂`. If the Jacobian at
`faceEquilibrium (B m) J` transitions from non-Hurwitz at `m₁` to Hurwitz stable at `m₂`, then
there exist `m_hopf ∈ Set.Ico m₁ m₂` and `ω ≠ 0` such that `i * ω` is an eigenvalue of the
Jacobian at `faceEquilibrium (B m_hopf) J`, and `faceEquilibrium (B m_hopf) J` is necessarily
unfeasible (`∃ j ∉ J, faceEquilibrium (B m_hopf) J j < 0`). -/
theorem exists_hopf_crossing_faceEquilibrium_of_hurwitz_transition {np na : ℕ}
    {B : ℝ → Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ}
    {J : Finset (Fin np ⊕ Fin na)} {m₁ m₂ : ℝ} (hm : m₁ < m₂)
    (hB_cont : ContinuousOn B (Set.Icc m₁ m₂))
    (hB_symm : ∀ m ∈ Set.Icc m₁ m₂, (B m).IsSymm)
    (hunit : ∀ m ∈ Set.Icc m₁ m₂, IsUnit (survivingMatrix (B m) J))
    (hinv_neg : ∀ m ∈ Set.Icc m₁ m₂, ∀ i ∈ J, 1 + (B m *ᵥ faceEquilibrium (B m) J) i < 0)
    (hsurv_ne : ∀ m ∈ Set.Icc m₁ m₂, ∀ i ∉ J, faceEquilibrium (B m) J i ≠ 0)
    (h1 : ¬ (Dynamics.lotkaVolterraJacobian (uniformGrowth np na 1) (B m₁)
      (faceEquilibrium (B m₁) J)).IsHurwitzStable)
    (h2 : (Dynamics.lotkaVolterraJacobian (uniformGrowth np na 1) (B m₂)
      (faceEquilibrium (B m₂) J)).IsHurwitzStable) :
    ∃ m_hopf ∈ Set.Ico m₁ m₂, ∃ ω : ℝ, ω ≠ 0 ∧
      aeval (Complex.I * (ω : ℂ)) (Dynamics.lotkaVolterraJacobian (uniformGrowth np na 1)
        (B m_hopf) (faceEquilibrium (B m_hopf) J)).charpoly = 0 ∧
      ∃ j ∉ J, faceEquilibrium (B m_hopf) J j < 0 := by
  have hx_cont := continuousOn_faceEquilibrium hB_cont hunit
  let M : ℝ → Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ := fun m ↦
    Dynamics.lotkaVolterraJacobian (uniformGrowth np na 1) (B m) (faceEquilibrium (B m) J)
  have hM_cont : ContinuousOn M (Set.Icc m₁ m₂) := by
    refine continuousOn_matrix fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      have heq : (fun m ↦ M m i i) = fun m ↦
          (1 + (B m *ᵥ faceEquilibrium (B m) J) i) + faceEquilibrium (B m) J i * B m i i := by
        ext m; simp [M, Dynamics.lotkaVolterraJacobian_apply]; ring
      rw [heq]
      have hmv_cont : ContinuousOn (fun m ↦ (B m *ᵥ faceEquilibrium (B m) J) i)
          (Set.Icc m₁ m₂) :=
        continuousOn_finset_sum Finset.univ fun k _ ↦
          ((continuous_apply k).comp_continuousOn
            ((continuous_apply i).comp_continuousOn hB_cont)).mul
            ((continuous_apply k).comp_continuousOn hx_cont)
      exact (continuousOn_const.add hmv_cont).add
        (((continuous_apply i).comp_continuousOn hx_cont).mul
          ((continuous_apply i).comp_continuousOn
            ((continuous_apply i).comp_continuousOn hB_cont)))
    · have heq : (fun m ↦ M m i j) = fun m ↦ faceEquilibrium (B m) J i * B m i j := by
        ext m; simp [M, Dynamics.lotkaVolterraJacobian_apply, hij]
      rw [heq]
      exact ((continuous_apply i).comp_continuousOn hx_cont).mul
        ((continuous_apply j).comp_continuousOn
          ((continuous_apply i).comp_continuousOn hB_cont))
  have hdet_ne : ∀ m ∈ Set.Icc m₁ m₂, (M m).det ≠ 0 := by
    intro m hm_m hdet0
    rcases (det_lvNetJacobian_faceEquilibrium_eq_zero_iff (hunit m hm_m)).mp hdet0 with
      ⟨i, hi, hinv0⟩ | ⟨i, hi, hx0⟩
    · linarith [hinv_neg m hm_m i hi]
    · exact hsurv_ne m hm_m i hi hx0
  obtain ⟨⟨m_hopf, hm_mem, ω, hω, hz⟩, _⟩ :=
    exists_imag_axis_root_of_hurwitz_transition hm hM_cont h1 h2 hdet_ne
  have hm_icc : m_hopf ∈ Set.Icc m₁ m₂ := ⟨hm_mem.1, hm_mem.2.le⟩
  have him : (Complex.I * (ω : ℂ)).im ≠ 0 := by simpa using hω
  exact ⟨m_hopf, hm_mem, ω, hω, hz,
    exists_neg_coord_of_eigenvalue_im_ne_zero (hB_symm m_hopf hm_icc) (hunit m_hopf hm_icc)
      hz him⟩

end HopfCrossing

/-! ### 3. Parametric Transcritical Crossing and Multistability -/

section ParametricAndMultistability

private lemma isUnit_of_neg_posDef' {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : (-M).PosDef) : IsUnit M := by
  have hdet_pos : 0 < (-M).det := hM.det_pos
  have hdet_ne : M.det ≠ 0 := fun h0 ↦ by
    rw [Matrix.det_neg, h0, mul_zero] at hdet_pos
    exact lt_irrefl 0 hdet_pos
  exact (Matrix.isUnit_iff_isUnit_det M).mpr (Ne.isUnit hdet_ne)

/-- **Parametric transcritical crossing and stability exchange**: let
`B : ℝ → Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ` be continuous on `Set.Icc m₁ m₂`
(`m₁ < m₂`) with `(-survivingMatrix (B m) J).PosDef` throughout `Set.Icc m₁ m₂`, and let
`j ∉ J`, `J' = insert j J`. If `faceEquilibrium (B m₁) J` is feasible and attracting at `m₁`
(`0 < xJ(m₁) j`) while `faceEquilibrium (B m₂) J` has `xJ(m₂) j < 0` and
`faceEquilibrium (B m₂) J'` is feasible and attracting at `m₂`, then:
1. At `m₁`, `faceEquilibrium (B m₁) J` is feasible and Hurwitz/Lyapunov/exponentially stable
   while `faceEquilibrium (B m₁) J'` is unstable;
2. At `m₂`, `faceEquilibrium (B m₂) J` is unfeasible and unstable while `faceEquilibrium (B m₂) J'`
   is feasible and Hurwitz/Lyapunov/exponentially stable;
3. There exists a collision parameter `m_* ∈ Set.Ioo m₁ m₂` where `faceEquilibrium (B m_*) J j = 0`,
   `faceEquilibrium (B m_*) J = faceEquilibrium (B m_*) J'`, `1 + (B m_* *ᵥ faceEquilibrium
   (B m_*) J') j = 0`, and both Jacobians are singular and non-Hurwitz. -/
theorem parametric_transcritical_crossing_of_neg_posDef {np na : ℕ}
    {B : ℝ → Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ}
    {J : Finset (Fin np ⊕ Fin na)} {j : Fin np ⊕ Fin na} (hj : j ∉ J)
    {m₁ m₂ : ℝ} (hm : m₁ < m₂) (hB_cont : ContinuousOn B (Set.Icc m₁ m₂))
    (hneg : ∀ m ∈ Set.Icc m₁ m₂, (-survivingMatrix (B m) J).PosDef)
    (hpre : 0 < faceEquilibrium (B m₁) J j ∧
      (∀ i ∉ J, i ≠ j → 0 < faceEquilibrium (B m₁) J i) ∧
      (∀ i ∈ J, 1 + (B m₁ *ᵥ faceEquilibrium (B m₁) J) i < 0))
    (hpost : faceEquilibrium (B m₂) J j < 0 ∧
      (∀ i ∉ insert j J, 0 < faceEquilibrium (B m₂) (insert j J) i) ∧
      (∀ i ∈ J, 1 + (B m₂ *ᵥ faceEquilibrium (B m₂) (insert j J)) i < 0)) :
    let J' := insert j J
    let r := uniformGrowth np na 1
    (Dynamics.IsLotkaVolterraEquilibrium r (B m₁) (faceEquilibrium (B m₁) J) ∧
      (Dynamics.lotkaVolterraJacobian r (B m₁) (faceEquilibrium (B m₁) J)).IsHurwitzStable ∧
      ODE.IsLyapunovStable (Dynamics.lotkaVolterraField r (B m₁)) (faceEquilibrium (B m₁) J) ∧
      ¬ (Dynamics.lotkaVolterraJacobian r (B m₁) (faceEquilibrium (B m₁) J')).IsHurwitzStable ∧
      ¬ ODE.IsLyapunovStable (Dynamics.lotkaVolterraField r (B m₁))
        (faceEquilibrium (B m₁) J')) ∧
    (¬ (Dynamics.lotkaVolterraJacobian r (B m₂) (faceEquilibrium (B m₂) J)).IsHurwitzStable ∧
      ¬ ODE.IsLyapunovStable (Dynamics.lotkaVolterraField r (B m₂)) (faceEquilibrium (B m₂) J) ∧
      Dynamics.IsLotkaVolterraEquilibrium r (B m₂) (faceEquilibrium (B m₂) J') ∧
      (Dynamics.lotkaVolterraJacobian r (B m₂) (faceEquilibrium (B m₂) J')).IsHurwitzStable ∧
      ODE.IsLyapunovStable (Dynamics.lotkaVolterraField r (B m₂))
        (faceEquilibrium (B m₂) J')) ∧
    (∃ m_star ∈ Set.Ioo m₁ m₂,
      faceEquilibrium (B m_star) J j = 0 ∧
      faceEquilibrium (B m_star) J = faceEquilibrium (B m_star) J' ∧
      1 + (B m_star *ᵥ faceEquilibrium (B m_star) J') j = 0 ∧
      (Dynamics.lotkaVolterraJacobian r (B m_star) (faceEquilibrium (B m_star) J)).det = 0 ∧
      (Dynamics.lotkaVolterraJacobian r (B m_star) (faceEquilibrium (B m_star) J')).det = 0 ∧
      ¬ (Dynamics.lotkaVolterraJacobian r (B m_star)
        (faceEquilibrium (B m_star) J)).IsHurwitzStable ∧
      ¬ (Dynamics.lotkaVolterraJacobian r (B m_star)
        (faceEquilibrium (B m_star) J')).IsHurwitzStable) := by
  intro J' r
  have hm₁ : m₁ ∈ Set.Icc m₁ m₂ := ⟨le_rfl, hm.le⟩
  have hm₂ : m₂ ∈ Set.Icc m₁ m₂ := ⟨hm.le, le_rfl⟩
  obtain ⟨_, h1_ex, _, _⟩ :=
    generic_transcritical_exchange_of_neg_posDef hj (hneg m₁ hm₁)
  obtain ⟨_, _, _, h3_ex⟩ :=
    generic_transcritical_exchange_of_neg_posDef hj (hneg m₂ hm₂)
  have hpre' : (∀ i ∉ J, 0 < faceEquilibrium (B m₁) J i) ∧
      (∀ i ∈ J, 1 + (B m₁ *ᵥ faceEquilibrium (B m₁) J) i < 0) :=
    ⟨fun i hi ↦ if hij : i = j then hij ▸ hpre.1 else hpre.2.1 i hi hij, hpre.2.2⟩
  obtain ⟨heq₁, hJac₁, hLya₁, _, _, _, _, hnHurw₁', hnLya₁'⟩ := h1_ex hpre'
  obtain ⟨_, hnHurw₂, hnLya₂, _, heq₂', hJac₂', hLya₂', _, _⟩ := h3_ex hpost
  refine ⟨⟨heq₁, hJac₁, hLya₁, hnHurw₁', hnLya₁'⟩,
    ⟨hnHurw₂, hnLya₂, heq₂', hJac₂', hLya₂'⟩, ?_⟩
  have hunit : ∀ m ∈ Set.Icc m₁ m₂, IsUnit (survivingMatrix (B m) J) :=
    fun m hm_m ↦ isUnit_of_neg_posDef' (hneg m hm_m)
  have hx_cont := continuousOn_faceEquilibrium hB_cont hunit
  have hxj_cont : ContinuousOn (fun m ↦ faceEquilibrium (B m) J j) (Set.Icc m₁ m₂) :=
    (continuous_apply j).comp_continuousOn hx_cont
  obtain ⟨m_star, hm_star, hxj0⟩ :=
    intermediate_value_Icc' hm.le hxj_cont ⟨hpost.1.le, hpre.1.le⟩
  have hne₁ : m_star ≠ m₁ := fun h ↦ by rw [h] at hxj0; linarith [hpre.1]
  have hne₂ : m_star ≠ m₂ := fun h ↦ by rw [h] at hxj0; linarith [hpost.1]
  have hm_ioo : m_star ∈ Set.Ioo m₁ m₂ :=
    ⟨lt_of_le_of_ne hm_star.1 hne₁.symm, lt_of_le_of_ne hm_star.2 hne₂⟩
  obtain ⟨_, _, h2_star, _⟩ :=
    generic_transcritical_exchange_of_neg_posDef hj (hneg m_star hm_star)
  obtain ⟨hxy, hg0, hdet1, hdet2, hnH1, hnH2⟩ := h2_star hxj0
  exact ⟨m_star, hm_ioo, hxj0, hxy, hg0, hdet1, hdet2, hnH1, hnH2⟩

private lemma exists_pos_initial_tendsto_of_hurwitz {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ} {C : Matrix ι ι ℝ} {x₀ : ι → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hx₀_nonneg : ∀ i, 0 ≤ x₀ i) (hx₀_eq : Dynamics.lotkaVolterraField r C x₀ = 0)
    (hJ : (Dynamics.lotkaVolterraJacobian r C x₀).IsHurwitzStable) :
    ∃ y₀ : ι → ℝ, (∀ i, 0 < y₀ i) ∧ ‖y₀ - x₀‖ < ρ ∧
      ∃ y : ℝ → ι → ℝ,
        ODE.IsGlobalForwardODESol (Dynamics.lotkaVolterraField r C) Set.univ y₀ y ∧
        Tendsto y atTop (𝓝 x₀) := by
  rcases isEmpty_or_nonempty ι with hemp | hne
  · refine ⟨x₀, fun i ↦ (IsEmpty.false i).elim, by simpa, fun _ ↦ x₀, ?_, tendsto_const_nhds⟩
    exact ⟨rfl, fun _ _ ↦ trivial, fun t _ ↦ by
      rw [hx₀_eq]; exact hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) x₀⟩
  · obtain ⟨δ, ⟨hδ_pos, hδ_lt_ρ⟩, _, _, _, _, hball⟩ :=
      Dynamics.exists_ball_globalForwardODESol_and_expDecay_lotkaVolterra_of_isHurwitzStable
        hρ hx₀_eq hJ
    let s : ℝ := δ / 2
    have hs : 0 < s := half_pos hδ_pos
    let y₀ : ι → ℝ := fun i ↦ x₀ i + s
    have hy₀_pos : ∀ i, 0 < y₀ i := fun i ↦ add_pos_of_nonneg_of_pos (hx₀_nonneg i) hs
    have hy₀_norm : ‖y₀ - x₀‖ = s := by
      have hdiff : y₀ - x₀ = fun _ : ι ↦ s := by ext i; simp [y₀]
      rw [hdiff, pi_norm_const s, Real.norm_of_nonneg hs.le]
    have hy₀_lt_δ : ‖y₀ - x₀‖ < δ := hy₀_norm ▸ half_lt_self hδ_pos
    obtain ⟨y, hy_sol, _, _, htend⟩ := hball y₀ hy₀_lt_δ
    exact ⟨y₀, hy₀_pos, hy₀_lt_δ.trans hδ_lt_ρ, y, hy_sol, htend⟩

/-- **Multistability from distinct feasible Hurwitz-stable equilibria**: if `x₁ ≠ x₂` are two
distinct feasible (`0 ≤ x₁ i`, `0 ≤ x₂ i`) equilibria of `lvNetField A c m 1` whose Jacobians
are both Hurwitz stable, then:
1. Both `x₁` and `x₂` are nonlinearly Lyapunov stable and locally asymptotically stable on
   disjoint open balls `Metric.ball x₁ ρ` and `Metric.ball x₂ ρ`;
2. There exist two strictly positive interior initial states `y₁₀, y₂₀` (`∀ i, 0 < y₁₀ i`,
   `∀ i, 0 < y₂₀ i`) and global forward ODE solutions `y₁, y₂` starting at `y₁₀` and `y₂₀`
   that converge to `x₁` and `x₂` respectively (`Tendsto y₁ atTop (𝓝 x₁)` and
   `Tendsto y₂ atTop (𝓝 x₂)`);
3. No single equilibrium can attract all strictly positive initial states. -/
theorem multistability_of_distinct_feasible_hurwitz_equilibria {np na : ℕ}
    (A : Matrix (Fin np) (Fin na) ℝ) (c m : ℝ) {x₁ x₂ : Fin np ⊕ Fin na → ℝ}
    (hne : x₁ ≠ x₂) (hx₁_nonneg : ∀ i, 0 ≤ x₁ i) (hx₂_nonneg : ∀ i, 0 ≤ x₂ i)
    (hx₁_eq : lvNetField A c m 1 x₁ = 0) (hx₂_eq : lvNetField A c m 1 x₂ = 0)
    (hJ₁ : (Dynamics.lotkaVolterraJacobian (uniformGrowth np na 1)
      (bipartiteInteractionMatrix A c m) x₁).IsHurwitzStable)
    (hJ₂ : (Dynamics.lotkaVolterraJacobian (uniformGrowth np na 1)
      (bipartiteInteractionMatrix A c m) x₂).IsHurwitzStable) :
    let ρ := ‖x₁ - x₂‖ / 2
    0 < ρ ∧ Disjoint (Metric.ball x₁ ρ) (Metric.ball x₂ ρ) ∧
    ODE.IsLyapunovStable (lvNetField A c m 1) x₁ ∧
    ODE.IsLyapunovStable (lvNetField A c m 1) x₂ ∧
    ODE.IsLocallyAsymptoticallyStable (lvNetField A c m 1) x₁ ∧
    ODE.IsLocallyAsymptoticallyStable (lvNetField A c m 1) x₂ ∧
    (∃ y₁₀ y₂₀ : Fin np ⊕ Fin na → ℝ, (∀ i, 0 < y₁₀ i) ∧ (∀ i, 0 < y₂₀ i) ∧
      ∃ y₁ y₂ : ℝ → Fin np ⊕ Fin na → ℝ,
        ODE.IsGlobalForwardODESol (lvNetField A c m 1) Set.univ y₁₀ y₁ ∧
        ODE.IsGlobalForwardODESol (lvNetField A c m 1) Set.univ y₂₀ y₂ ∧
        Tendsto y₁ atTop (𝓝 x₁) ∧ Tendsto y₂ atTop (𝓝 x₂)) ∧
    ¬ ∃ x_univ : Fin np ⊕ Fin na → ℝ, ∀ y₀ : Fin np ⊕ Fin na → ℝ, (∀ i, 0 < y₀ i) →
      ∃ y : ℝ → Fin np ⊕ Fin na → ℝ,
        ODE.IsGlobalForwardODESol (lvNetField A c m 1) Set.univ y₀ y ∧
        Tendsto y atTop (𝓝 x_univ) := by
  intro ρ
  have hρ : 0 < ρ := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hdisj : Disjoint (Metric.ball x₁ ρ) (Metric.ball x₂ ρ) := by
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    rw [Metric.mem_ball, dist_eq_norm] at hz₁ hz₂
    have htri : ‖x₁ - x₂‖ ≤ ‖z - x₁‖ + ‖z - x₂‖ := by
      calc ‖x₁ - x₂‖ = ‖(x₁ - z) + (z - x₂)‖ := by congr 1; abel
        _ ≤ ‖x₁ - z‖ + ‖z - x₂‖ := norm_add_le _ _
        _ = ‖z - x₁‖ + ‖z - x₂‖ := by rw [norm_sub_rev]
    dsimp only [ρ] at hz₁ hz₂
    linarith
  have hLoc₁ :=
    Dynamics.isLocallyAsymptoticallyStable_lotkaVolterraField_of_isHurwitzStable hx₁_eq hJ₁
  have hLoc₂ :=
    Dynamics.isLocallyAsymptoticallyStable_lotkaVolterraField_of_isHurwitzStable hx₂_eq hJ₂
  obtain ⟨y₁₀, hy₁₀_pos, _, y₁, hy₁_sol, hy₁_tend⟩ :=
    exists_pos_initial_tendsto_of_hurwitz hρ hx₁_nonneg hx₁_eq hJ₁
  obtain ⟨y₂₀, hy₂₀_pos, _, y₂, hy₂_sol, hy₂_tend⟩ :=
    exists_pos_initial_tendsto_of_hurwitz hρ hx₂_nonneg hx₂_eq hJ₂
  refine ⟨hρ, hdisj, hLoc₁.isLyapunovStable, hLoc₂.isLyapunovStable, hLoc₁, hLoc₂,
    ⟨y₁₀, y₂₀, hy₁₀_pos, hy₂₀_pos, y₁, y₂, hy₁_sol, hy₂_sol, hy₁_tend, hy₂_tend⟩, ?_⟩
  rintro ⟨x_univ, huniv⟩
  obtain ⟨y₁', hy₁'_sol, hy₁'_tend⟩ := huniv y₁₀ hy₁₀_pos
  obtain ⟨y₂', hy₂'_sol, hy₂'_tend⟩ := huniv y₂₀ hy₂₀_pos
  have hlip : LocallyLipschitzOn Set.univ (lvNetField A c m 1) :=
    (contDiff_lvNetField A c m 1 (n := 1)).locallyLipschitz.locallyLipschitzOn
  have h1_eq : x₁ = x_univ := tendsto_nhds_unique
    (hy₁_tend.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
                         exact (ODE.eqOn_Ici_of_locallyLipschitzOn hlip hy₁'_sol hy₁_sol ht).symm))
    hy₁'_tend
  have h2_eq : x₂ = x_univ := tendsto_nhds_unique
    (hy₂_tend.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
                         exact (ODE.eqOn_Ici_of_locallyLipschitzOn hlip hy₂'_sol hy₂_sol ht).symm))
    hy₂'_tend
  exact hne (h1_eq.trans h2_eq.symm)

/-- **Face-equilibrium multistability theorem**: if two distinct face equilibria
`faceEquilibrium B J₁ ≠ faceEquilibrium B J₂` for `B = bipartiteInteractionMatrix A c m` both
have negative-definite `-survivingMatrix B J_k`, positive surviving abundances, and negative
extinct invasion rates, then both are feasible, Hurwitz stable, nonlinearly Lyapunov stable, and
locally asymptotically stable with disjoint positive-orthant basins of attraction. -/
theorem multistability_faceEquilibria_of_neg_posDef {np na : ℕ}
    (A : Matrix (Fin np) (Fin na) ℝ) (c m : ℝ)
    {J₁ J₂ : Finset (Fin np ⊕ Fin na)}
    (hne : faceEquilibrium (bipartiteInteractionMatrix A c m) J₁ ≠
      faceEquilibrium (bipartiteInteractionMatrix A c m) J₂)
    (hneg₁ : (-survivingMatrix (bipartiteInteractionMatrix A c m) J₁).PosDef)
    (hneg₂ : (-survivingMatrix (bipartiteInteractionMatrix A c m) J₂).PosDef)
    (hx₁ : ∀ i ∉ J₁, 0 < faceEquilibrium (bipartiteInteractionMatrix A c m) J₁ i)
    (hx₂ : ∀ i ∉ J₂, 0 < faceEquilibrium (bipartiteInteractionMatrix A c m) J₂ i)
    (hg₁ : ∀ i ∈ J₁, 1 + (bipartiteInteractionMatrix A c m *ᵥ
      faceEquilibrium (bipartiteInteractionMatrix A c m) J₁) i < 0)
    (hg₂ : ∀ i ∈ J₂, 1 + (bipartiteInteractionMatrix A c m *ᵥ
      faceEquilibrium (bipartiteInteractionMatrix A c m) J₂) i < 0) :
    let B := bipartiteInteractionMatrix A c m
    let x₁ := faceEquilibrium B J₁
    let x₂ := faceEquilibrium B J₂
    let r_vec := uniformGrowth np na 1
    let ρ := ‖x₁ - x₂‖ / 2
    0 < ρ ∧ Disjoint (Metric.ball x₁ ρ) (Metric.ball x₂ ρ) ∧
    (Dynamics.lotkaVolterraJacobian r_vec B x₁).IsHurwitzStable ∧
    (Dynamics.lotkaVolterraJacobian r_vec B x₂).IsHurwitzStable ∧
    ODE.IsLyapunovStable (lvNetField A c m 1) x₁ ∧
    ODE.IsLyapunovStable (lvNetField A c m 1) x₂ ∧
    ODE.IsLocallyAsymptoticallyStable (lvNetField A c m 1) x₁ ∧
    ODE.IsLocallyAsymptoticallyStable (lvNetField A c m 1) x₂ ∧
    (∃ y₁₀ y₂₀ : Fin np ⊕ Fin na → ℝ, (∀ i, 0 < y₁₀ i) ∧ (∀ i, 0 < y₂₀ i) ∧
      ∃ y₁ y₂ : ℝ → Fin np ⊕ Fin na → ℝ,
        ODE.IsGlobalForwardODESol (lvNetField A c m 1) Set.univ y₁₀ y₁ ∧
        ODE.IsGlobalForwardODESol (lvNetField A c m 1) Set.univ y₂₀ y₂ ∧
        Tendsto y₁ atTop (𝓝 x₁) ∧ Tendsto y₂ atTop (𝓝 x₂)) := by
  intro B x₁ x₂ r_vec ρ
  obtain ⟨_, heq₁, hJac₁, _, _, _⟩ :=
    localStability_faceEquilibrium_of_neg_posDef hneg₁ hx₁ hg₁
  obtain ⟨_, heq₂, hJac₂, _, _, _⟩ :=
    localStability_faceEquilibrium_of_neg_posDef hneg₂ hx₂ hg₂
  have hx₁_nonneg : ∀ i, 0 ≤ x₁ i := fun i ↦ by
    dsimp only [x₁]
    by_cases hi : i ∈ J₁
    · rw [faceEquilibrium_apply_mem B J₁ hi]
    · exact (hx₁ i hi).le
  have hx₂_nonneg : ∀ i, 0 ≤ x₂ i := fun i ↦ by
    dsimp only [x₂]
    by_cases hi : i ∈ J₂
    · rw [faceEquilibrium_apply_mem B J₂ hi]
    · exact (hx₂ i hi).le
  obtain ⟨hρ, hdisj, hLya₁, hLya₂, hLoc₁, hLoc₂, htrajs, _⟩ :=
    multistability_of_distinct_feasible_hurwitz_equilibria A c m hne hx₁_nonneg hx₂_nonneg
      ((Dynamics.isLotkaVolterraEquilibrium_iff).mp heq₁)
      ((Dynamics.isLotkaVolterraEquilibrium_iff).mp heq₂) hJac₁ hJac₂
  exact ⟨hρ, hdisj, hJac₁, hJac₂, hLya₁, hLya₂, hLoc₁, hLoc₂, htrajs⟩

end ParametricAndMultistability

end Papers.arxiv_2406_06897
