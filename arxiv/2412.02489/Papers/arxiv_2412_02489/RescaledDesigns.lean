module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, Lutz Kämmerer,
   Kateryna Pozharska, Martin Schäfer, Tino Ullrich, "Exact discretization, tight
   frames and recovery via D-optimal designs", arXiv:2412.02489 (v1),
   https://arxiv.org/abs/2412.02489, DOI: https://doi.org/10.5802/smai-jcm.136.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2412_02489.AuxiliaryTools

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Christoffel-Type Blow-Up, Rescaled Gramians, and Discrete Orthonormality (Prop. 3.1)

This module formalizes the core Section 3.0 machinery and
Proposition 3.1 of Bartel, Kämmerer, Pozharska, Schäfer, and Ullrich
(`arXiv:2412.02489v1`):

1. **Christoffel-type functions, constant-function blow-up, and rescaled Gramians**:
   `Papers.arxiv_2412_02489.extDim`, `Papers.arxiv_2412_02489.extBasis`,
   `Papers.arxiv_2412_02489.christoffelEta`, and `Papers.arxiv_2412_02489.rescaledBasis`,
   together with continuity, pointwise positivity, uniform positive lower bounds on compact
   domains, constant point-norm sum $\sum_k |\psi_k(x)|^2 = m$, and existence of
   determinant-maximizing Gramians in the compact convex hull of rank-one evaluations
   (`Papers.arxiv_2412_02489.exists_isMaxOn_det_rescaledGramian`).
2. **Characterization of discrete and Borel-probability orthonormality (Proposition 3.1)**:
   constructive discretization `Papers.arxiv_2412_02489.exists_discrete_orthonormal_of_measure`
   for arbitrary $n \in \mathbb{N}$, the global Frobenius residual minimizer
   `Papers.arxiv_2412_02489.exists_isMinOn_frobenius_discreteGramian`, the unconditional
   four-way equivalence `Papers.arxiv_2412_02489.discr_orth_four_tfae` between `(i)`,
   `(ii a)`, `(ii b)`, and `(iii)`, the six-way equivalences
   `Papers.arxiv_2412_02489.discr_orth_tfae_of_one_mem` (when $\mathbf{1}_\Omega \in V_n$) and
   `Papers.arxiv_2412_02489.discr_orth_tfae` (characterizing determinant-$1$ and identity
   maximizers of the rescaled extended Gramian), and a counterexample on $[0, 1]$ when
   $\mathbf{1}_\Omega \notin V_n$ without centering
   (`Papers.arxiv_2412_02489.exists_counterexample_discr_orth_case_two`).

Algorithms 1 & 2 and Remarks 3.2--3.4 are formalized in the companion module
`Papers.arxiv_2412_02489.DiscreteOrthogonality`.

## Main declarations

* `Papers.arxiv_2412_02489.nonempty_of_linearIndependent_pos`,
  `Papers.arxiv_2412_02489.extDim`, `Papers.arxiv_2412_02489.extBasis`,
  `Papers.arxiv_2412_02489.christoffelEta`, `Papers.arxiv_2412_02489.rescaledBasis`,
  `Papers.arxiv_2412_02489.sum_norm_sq_rescaledBasis`,
  `Papers.arxiv_2412_02489.exists_isMaxOn_det_rescaledGramian`,
  `Papers.arxiv_2412_02489.eq_one_of_det_eq_one_mem_convexHull_rescaledGramian`,
  `Papers.arxiv_2412_02489.eq_one_of_isMaxOn_det_rescaledGramian`.
* `Papers.arxiv_2412_02489.exists_discrete_orthonormal_of_measure`,
  `Papers.arxiv_2412_02489.exists_isMinOn_frobenius_discreteGramian`,
  `Papers.arxiv_2412_02489.discr_orth_four_tfae`,
  `Papers.arxiv_2412_02489.discr_orth_tfae_of_one_mem`,
  `Papers.arxiv_2412_02489.discr_orth_tfae`,
  `Papers.arxiv_2412_02489.exists_counterexample_discr_orth_case_two`.

## Source correspondence

* Section 3.0 (`\label{Sect:discrete_orth}`, `arXiv:2412.02489v1`, lines 472--635):
  * Rescaled functions and determinant maximizer: `extDim`, `extBasis`,
    `Papers.arxiv_2412_02489.christoffelEta`, `Papers.arxiv_2412_02489.rescaledBasis`,
    `Papers.arxiv_2412_02489.sum_norm_sq_rescaledBasis`,
    `Papers.arxiv_2412_02489.exists_isMaxOn_det_rescaledGramian`.
  * Proposition 3.1:
    `Papers.arxiv_2412_02489.exists_discrete_orthonormal_of_measure`,
    `Papers.arxiv_2412_02489.discr_orth_four_tfae`,
    `Papers.arxiv_2412_02489.discr_orth_tfae_of_one_mem`,
    `Papers.arxiv_2412_02489.discr_orth_tfae`,
    `Papers.arxiv_2412_02489.eq_one_of_isMaxOn_det_rescaledGramian`,
    `Papers.arxiv_2412_02489.exists_counterexample_discr_orth_case_two`.

## Formalization Notes

* **Note on Case 2 ($\mathbf{1}_\Omega \notin V_n$) of Step 2 in Proposition 3.1
  (`\label{discr_orth}`, `arXiv:2412.02489v1`, lines 488--498 and 576--603)**:
  When $\mathbf{1}_\Omega \notin V_n$, Section 3 defines $m = n + 1$ with raw appended function
  $\varphi_{n+1} := \mathbf{1}_\Omega$, and Step 2 of the proof of Proposition 3.1 (line 599)
  applies Corollary 2.3 to $\psi_k = \varphi_k / \sqrt{\eta_{n+1}}$
  ($k = 1, \dots, n + 1$) under the measure $\mathrm{d}\nu = \eta_{n+1}\,\mathrm{d}\mu$. However,
  for $1 \le k \le n$ one has $\langle \psi_k, \psi_{n+1} \rangle_\nu = \int_\Omega \varphi_k\,
  \mathrm{d}\mu$, so $(\psi_1, \dots, \psi_{n+1})$ is orthonormal in $L_2(\nu)$ if and only if
  $\int_\Omega \varphi_k\,\mathrm{d}\mu = 0$ for all $1 \le k \le n$; conversely, condition (iv b)
  ($A_\alpha = I_{n+1}$) forces the $(k, n + 1)$-entry
  $\sum_i (\alpha_i / \eta_{n+1}(x_i)) \varphi_k(x_i) = 0$ for all $1 \le k \le n$. On
  $\Omega = [0, 1]$ with Lebesgue measure and $n = 1$, $\varphi_1(x) = \sqrt{3}\,x$ is continuous,
  linearly independent, and $L_2$-orthonormal with $\mathbf{1}_\Omega \notin V_1$, so conditions
  (i), (ii a), (ii b), and (iii) all hold while neither (iv a) nor (iv b) holds for raw
  $\varphi_2 = \mathbf{1}_\Omega$
  (`Papers.arxiv_2412_02489.exists_counterexample_discr_orth_case_two`). Assertions (i), (ii a),
  (ii b), and (iii) remain unconditionally equivalent
  (`Papers.arxiv_2412_02489.discr_orth_four_tfae`), proved constructively via Gram--Schmidt
  orthogonalization of $\mathbf{1}_\Omega$ in $L_2(\mu)$ (or restriction to its compact
  $\mu$-conull level set when $\mathbf{1}_\Omega$ lies in the $L_2(\mu)$-image of $V_n$); the
  verbatim six-way equivalence holds when $\mathbf{1}_\Omega \in V_n$
  (`Papers.arxiv_2412_02489.discr_orth_tfae_of_one_mem`) and more generally characterizes
  orthonormality of the extended system `Papers.arxiv_2412_02489.extBasis φ`
  (`Papers.arxiv_2412_02489.discr_orth_tfae`).
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2412_02489

/-! ### Shared quadratic-form and rescaling helpers -/

section SharedHelpers

lemma sum_weights_eq_one_of_discreteGramian_eq_one {Ω ι σ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype σ] {ψ : ι → Ω → ℂ} {c : ι → ℂ} {w : σ → ℝ} {z : σ → Ω}
    (hc_norm : ∑ k : ι, ‖c k‖ ^ 2 = 1)
    (hc_span : ∀ i : σ, ∑ k : ι, c k * ψ k (z i) = 1)
    (hgram : discreteGramian ψ w z = 1) : ∑ i : σ, w i = 1 := by
  have h1_c : (1 : ℂ) = ∑ i : σ, (w i : ℂ) := by
    calc
      (1 : ℂ) = ∑ k : ι, ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
        have hr := congrArg (fun r : ℝ ↦ (r : ℂ)) hc_norm
        simpa only [Complex.ofReal_one, Complex.ofReal_sum, Complex.ofReal_pow] using hr.symm
      _ = ∑ k : ι, ∑ l : ι, (c k * star (c l)) * discreteGramian ψ w z k l := by
        rw [hgram]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [Matrix.one_apply, Complex.mul_conj']
      _ = ∑ i : σ, (w i : ℂ) *
          ((∑ k : ι, c k * ψ k (z i)) * star (∑ l : ι, c l * ψ l (z i))) := by
        simp_rw [discreteGramian_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [star_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [star_mul']
        ring
      _ = ∑ i : σ, (w i : ℂ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hc_span i, star_one, mul_one, mul_one]
  have hre := congrArg Complex.re h1_c
  simpa only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] using hre.symm

lemma discreteGramian_div_eta_eq {Ω ι σ : Type*} [Fintype σ] (ψ : ι → Ω → ℂ)
    (η : Ω → ℝ) (hη : ∀ x, 0 < η x) (α : σ → ℝ) (z : σ → Ω) :
    discreteGramian ψ (fun i ↦ α i / η (z i)) z =
      discreteGramian (fun k x ↦ ψ k x / (Real.sqrt (η x) : ℂ)) α z := by
  ext k l
  rw [discreteGramian_apply, discreteGramian_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos := hη (z i)
  have hstar : star (ψ l (z i) / (Real.sqrt (η (z i)) : ℂ)) =
      star (ψ l (z i)) / (Real.sqrt (η (z i)) : ℂ) := by
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
  have hηC : (η (z i) : ℂ) = (Real.sqrt (η (z i)) : ℂ) * (Real.sqrt (η (z i)) : ℂ) := by
    exact_mod_cast (Real.mul_self_sqrt hpos.le).symm
  rw [hstar, div_mul_div_comm, ← hηC, Complex.ofReal_div]
  ring

end SharedHelpers

/-! ### Christoffel-type function, constant blow-up, and rescaled Gramians -/

section ChristoffelBasic

variable {Ω : Type*} [TopologicalSpace Ω] {n : ℕ}

/-- A linearly independent family `φ : Fin n → C(Ω, ℂ)` of positive length forces `Nonempty Ω`. -/
theorem nonempty_of_linearIndependent_pos (hn : 0 < n) {φ : Fin n → C(Ω, ℂ)}
    (hφ : LinearIndependent ℂ φ) : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hzero : φ ⟨0, hn⟩ = 0 := by ext x; exact (h.false x).elim
  exact hφ.ne_zero ⟨0, hn⟩ hzero

/-- Extended system dimension `m ∈ {n, n + 1}`: equals `n` if `1 ∈ span ℂ (range φ)` and `n + 1`
otherwise. -/
noncomputable def extDim (φ : Fin n → C(Ω, ℂ)) : ℕ := by
  classical
  exact if (1 : C(Ω, ℂ)) ∈ Submodule.span ℂ (Set.range φ) then n else n + 1

/-- Definitional unfolding of `Papers.arxiv_2412_02489.extDim`. -/
theorem extDim_def (φ : Fin n → C(Ω, ℂ)) :
    extDim φ =
      @ite _ ((1 : C(Ω, ℂ)) ∈ Submodule.span ℂ (Set.range φ)) (Classical.propDecidable _)
        n (n + 1) :=
  rfl

/-- When `1 ∈ span ℂ (range φ)`, `extDim φ = n`. -/
theorem extDim_eq_of_mem {φ : Fin n → C(Ω, ℂ)}
    (h : (1 : C(Ω, ℂ)) ∈ Submodule.span ℂ (Set.range φ)) : extDim φ = n := by
  classical
  rw [extDim_def]
  exact ite_eq_left_iff.mpr fun hneg ↦ (hneg h).elim

/-- When `1 ∉ span ℂ (range φ)`, `extDim φ = n + 1`. -/
theorem extDim_eq_of_notMem {φ : Fin n → C(Ω, ℂ)}
    (h : (1 : C(Ω, ℂ)) ∉ Submodule.span ℂ (Set.range φ)) : extDim φ = n + 1 := by
  classical
  rw [extDim_def]
  exact ite_eq_right_iff.mpr fun hpos ↦ (h hpos).elim

/-- Lower bound `n ≤ extDim φ`. -/
theorem le_extDim (φ : Fin n → C(Ω, ℂ)) : n ≤ extDim φ := by
  rw [extDim_def]; split_ifs <;> omega

/-- Upper bound `extDim φ ≤ n + 1`. -/
theorem extDim_le_succ (φ : Fin n → C(Ω, ℂ)) : extDim φ ≤ n + 1 := by
  rw [extDim_def]; split_ifs <;> omega

/-- Strict positivity `0 < extDim φ` whenever `0 < n`. -/
theorem extDim_pos {φ : Fin n → C(Ω, ℂ)} (hn : 0 < n) : 0 < extDim φ :=
  hn.trans_le (le_extDim φ)

/-- Extended basis `Fin (extDim φ) → C(Ω, ℂ)` matching `φ` on `{0, ..., n - 1}` and appending the
constant function `1` at index `n` when `1 ∉ span ℂ (range φ)`. -/
noncomputable def extBasis (φ : Fin n → C(Ω, ℂ)) (k : Fin (extDim φ)) : C(Ω, ℂ) :=
  if hk : k.1 < n then φ ⟨k.1, hk⟩ else 1

/-- Definitional unfolding of `Papers.arxiv_2412_02489.extBasis`. -/
theorem extBasis_def (φ : Fin n → C(Ω, ℂ)) (k : Fin (extDim φ)) :
    extBasis φ k = if hk : k.1 < n then φ ⟨k.1, hk⟩ else 1 :=
  rfl

@[simp, grind =]
theorem extBasis_castLE (φ : Fin n → C(Ω, ℂ)) (j : Fin n) :
    extBasis φ (Fin.castLE (le_extDim φ) j) = φ j := by
  simp [extBasis_def, j.2]

/-- In Case 2 (`1 ∉ span ℂ (range φ)`), the final element of `extBasis φ` is `1`. -/
theorem extBasis_of_notMem_last {φ : Fin n → C(Ω, ℂ)}
    (h : (1 : C(Ω, ℂ)) ∉ Submodule.span ℂ (Set.range φ)) :
    extBasis φ ⟨n, by rw [extDim_eq_of_notMem h]; exact Nat.lt_succ_self n⟩ = 1 := by
  simp [extBasis_def]

/-- The constant function `1 : C(Ω, ℂ)` always lies in `span ℂ (range (extBasis φ))`. -/
theorem one_mem_span_range_extBasis (φ : Fin n → C(Ω, ℂ)) :
    (1 : C(Ω, ℂ)) ∈ Submodule.span ℂ (Set.range (extBasis φ)) := by
  by_cases h : (1 : C(Ω, ℂ)) ∈ Submodule.span ℂ (Set.range φ)
  · refine Submodule.span_mono ?_ h
    rintro _ ⟨j, rfl⟩
    exact ⟨Fin.castLE (le_extDim φ) j, extBasis_castLE φ j⟩
  · exact Submodule.subset_span ⟨⟨n, by rw [extDim_eq_of_notMem h]; omega⟩,
      extBasis_of_notMem_last h⟩

/-- Linear independence of `φ` implies linear independence of `extBasis φ`. -/
theorem linearIndependent_extBasis {φ : Fin n → C(Ω, ℂ)} (hφ : LinearIndependent ℂ φ) :
    LinearIndependent ℂ (extBasis φ) := by
  rw [Fintype.linearIndependent_iff] at hφ ⊢
  intro c hc
  by_cases h1 : (1 : C(Ω, ℂ)) ∈ Submodule.span ℂ (Set.range φ)
  · have hdim : extDim φ = n := extDim_eq_of_mem h1
    have hsum : ∑ j : Fin n, c (Fin.castLE (le_extDim φ) j) • φ j = 0 := by
      rw [← hc]
      refine Finset.sum_bij (fun (j : Fin n) _ ↦ Fin.castLE (le_extDim φ) j)
        (fun _ _ ↦ Finset.mem_univ _) (fun a _ b _ hab ↦ by simpa [Fin.ext_iff] using hab)
        (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_univ _, by ext; rfl⟩)
        (fun j _ ↦ by rw [extBasis_castLE])
    intro k
    have hk := hφ (fun j ↦ c (Fin.castLE (le_extDim φ) j)) hsum ⟨k.1, by omega⟩
    have hkeq : Fin.castLE (le_extDim φ) ⟨k.1, by omega⟩ = k := by ext; rfl
    simpa [hkeq] using hk
  · have hdim : extDim φ = n + 1 := extDim_eq_of_notMem h1
    let kLast : Fin (extDim φ) := ⟨n, by omega⟩
    have hsplit : ∑ k : Fin (extDim φ), c k • extBasis φ k =
        (∑ j : Fin n, c (Fin.castLE (le_extDim φ) j) • φ j) + c kLast • (1 : C(Ω, ℂ)) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ kLast)]
      congr 1
      · refine (Finset.sum_bij (fun (j : Fin n) _ ↦ Fin.castLE (le_extDim φ) j)
          (fun j _ ↦ Finset.mem_erase.mpr ⟨by simp [kLast, Fin.ext_iff, j.2.ne],
            Finset.mem_univ _⟩)
          (fun a _ b _ hab ↦ by simpa [Fin.ext_iff] using hab)
          (fun k hk ↦ ?_) (fun j _ ↦ by rw [extBasis_castLE])).symm
        have hne : k.1 ≠ n := by
          have := (Finset.mem_erase.mp hk).1
          simpa [kLast, Fin.ext_iff] using this
        exact ⟨⟨k.1, by omega⟩, Finset.mem_univ _, by ext; rfl⟩
      · rw [extBasis_of_notMem_last h1]
    rw [hsplit] at hc
    have hcLast : c kLast = 0 := by
      by_contra hne
      apply h1
      have h1_eq : (1 : C(Ω, ℂ)) =
          ∑ j : Fin n, (-(c kLast)⁻¹ * c (Fin.castLE (le_extDim φ) j)) • φ j := by
        have hsmul := congrArg ((c kLast)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hc)
        simpa [smul_neg, Finset.smul_sum, smul_smul, hne, neg_smul, ← Finset.sum_neg_distrib]
          using hsmul
      rw [h1_eq]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [hcLast, zero_smul, add_zero] at hc
    have hj0 := hφ (fun j ↦ c (Fin.castLE (le_extDim φ) j)) hc
    intro k
    by_cases hkn : k.1 < n
    · have hkeq : Fin.castLE (le_extDim φ) ⟨k.1, hkn⟩ = k := by ext; rfl
      simpa [hkeq] using hj0 ⟨k.1, hkn⟩
    · have hkeq : k = kLast := by ext; simp [kLast]; omega
      rw [hkeq, hcLast]

/-- The Christoffel-type function `η_m(x) = (∑ k : Fin (extDim φ), ‖extBasis φ k x‖ ^ 2) / m`. -/
noncomputable def christoffelEta (φ : Fin n → C(Ω, ℂ)) (x : Ω) : ℝ :=
  (∑ k : Fin (extDim φ), ‖extBasis φ k x‖ ^ 2) / (extDim φ : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2412_02489.christoffelEta`. -/
theorem christoffelEta_def (φ : Fin n → C(Ω, ℂ)) (x : Ω) :
    christoffelEta φ x = (∑ k : Fin (extDim φ), ‖extBasis φ k x‖ ^ 2) / (extDim φ : ℝ) :=
  rfl

/-- Explicit formula for `christoffelEta` in Case 1 (`1 ∈ span ℂ (range φ)`). -/
theorem christoffelEta_of_one_mem {φ : Fin n → C(Ω, ℂ)}
    (h : (1 : C(Ω, ℂ)) ∈ Submodule.span ℂ (Set.range φ)) (x : Ω) :
    christoffelEta φ x = (∑ j : Fin n, ‖φ j x‖ ^ 2) / (n : ℝ) := by
  have hdim : extDim φ = n := extDim_eq_of_mem h
  rw [christoffelEta_def]
  congr 1
  · refine Finset.sum_bij (fun (k : Fin (extDim φ)) _ ↦ (⟨k.1, by omega⟩ : Fin n))
      (fun _ _ ↦ Finset.mem_univ _) (fun a _ b _ hab ↦ by simpa [Fin.ext_iff] using hab)
      (fun j _ ↦ ⟨Fin.castLE (le_extDim φ) j, Finset.mem_univ _, by ext; rfl⟩)
      (fun k _ ↦ ?_)
    have hk : k.1 < n := by omega
    simp [extBasis_def, hk]
  · rw [hdim]

/-- Explicit formula for `christoffelEta` in Case 2 (`1 ∉ span ℂ (range φ)`). -/
theorem christoffelEta_of_one_notMem {φ : Fin n → C(Ω, ℂ)}
    (h : (1 : C(Ω, ℂ)) ∉ Submodule.span ℂ (Set.range φ)) (x : Ω) :
    christoffelEta φ x = (1 + ∑ j : Fin n, ‖φ j x‖ ^ 2) / ((n + 1 : ℕ) : ℝ) := by
  have hdim : extDim φ = n + 1 := extDim_eq_of_notMem h
  let kLast : Fin (extDim φ) := ⟨n, by omega⟩
  rw [christoffelEta_def]
  congr 1
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kLast)]
    congr 1
    · simp [kLast, extBasis_of_notMem_last h]
    · refine (Finset.sum_bij (fun (j : Fin n) _ ↦ Fin.castLE (le_extDim φ) j)
        (fun j _ ↦ Finset.mem_erase.mpr ⟨by simp [kLast, Fin.ext_iff, j.2.ne],
          Finset.mem_univ _⟩)
        (fun a _ b _ hab ↦ by simpa [Fin.ext_iff] using hab)
        (fun k hk ↦ ?_) (fun j _ ↦ by rw [extBasis_castLE])).symm
      have hne : k.1 ≠ n := by
        have := (Finset.mem_erase.mp hk).1
        simpa [kLast, Fin.ext_iff] using this
      exact ⟨⟨k.1, by omega⟩, Finset.mem_univ _, by ext; rfl⟩
  · rw [hdim]

/-- Continuity of `Papers.arxiv_2412_02489.christoffelEta φ` on `Ω`. -/
theorem continuous_christoffelEta (φ : Fin n → C(Ω, ℂ)) : Continuous (christoffelEta φ) := by
  rw [show christoffelEta φ = fun x ↦
    (∑ k : Fin (extDim φ), ‖extBasis φ k x‖ ^ 2) / (extDim φ : ℝ) from
    funext (christoffelEta_def φ)]
  exact (continuous_finsetSum Finset.univ fun k _ ↦
    (extBasis φ k).continuous.norm.pow 2).div_const _

/-- Strict pointwise positivity `0 < christoffelEta φ x` at every point `x : Ω`. -/
theorem christoffelEta_pos (φ : Fin n → C(Ω, ℂ)) (x : Ω) : 0 < christoffelEta φ x := by
  have hex : ∃ k : Fin (extDim φ), extBasis φ k x ≠ 0 := by
    by_contra hall
    push Not at hall
    let ev : C(Ω, ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun f ↦ f x
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hle : Submodule.span ℂ (Set.range (extBasis φ)) ≤ LinearMap.ker ev := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hall k
    exact one_ne_zero (hle (one_mem_span_range_extBasis φ))
  rcases hex with ⟨k₀, hk₀⟩
  rw [christoffelEta_def]
  exact div_pos (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨k₀, Finset.mem_univ k₀, by positivity⟩)
    (Nat.cast_pos.mpr (Fin.pos k₀))

/-- Rescaled continuous basis `ψ_k(x) = extBasis φ k x / √(christoffelEta φ x)`. -/
noncomputable def rescaledBasis (φ : Fin n → C(Ω, ℂ)) (k : Fin (extDim φ)) : C(Ω, ℂ) :=
  ⟨fun x ↦ extBasis φ k x / (Real.sqrt (christoffelEta φ x) : ℂ),
    (extBasis φ k).continuous.div
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_christoffelEta φ)))
      fun x ↦ Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (christoffelEta_pos φ x)).ne'⟩

/-- Definitional unfolding of `Papers.arxiv_2412_02489.rescaledBasis`. -/
theorem rescaledBasis_def (φ : Fin n → C(Ω, ℂ)) (k : Fin (extDim φ)) :
    rescaledBasis φ k =
      ⟨fun x ↦ extBasis φ k x / (Real.sqrt (christoffelEta φ x) : ℂ),
        (extBasis φ k).continuous.div
          (Complex.continuous_ofReal.comp
            (Real.continuous_sqrt.comp (continuous_christoffelEta φ)))
          fun x ↦ Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (christoffelEta_pos φ x)).ne'⟩ :=
  rfl

@[simp, grind =]
theorem rescaledBasis_apply (φ : Fin n → C(Ω, ℂ)) (k : Fin (extDim φ)) (x : Ω) :
    rescaledBasis φ k x = extBasis φ k x / (Real.sqrt (christoffelEta φ x) : ℂ) :=
  rfl

/-- Constant point-norm sum `∑ k, ‖rescaledBasis φ k x‖ ^ 2 = extDim φ` at every `x : Ω`. -/
theorem sum_norm_sq_rescaledBasis (φ : Fin n → C(Ω, ℂ)) (x : Ω) :
    ∑ k : Fin (extDim φ), ‖rescaledBasis φ k x‖ ^ 2 = (extDim φ : ℝ) := by
  have hη_pos : 0 < christoffelEta φ x := christoffelEta_pos φ x
  have hdim_pos : (0 : ℝ) < extDim φ := by
    by_contra hle
    push Not at hle
    have h0 : extDim φ = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg _)
    simp [christoffelEta_def, h0] at hη_pos
  have hsum_pos : 0 < ∑ k : Fin (extDim φ), ‖extBasis φ k x‖ ^ 2 :=
    (div_pos_iff_of_pos_right hdim_pos).mp hη_pos
  have hterm : ∀ k : Fin (extDim φ),
      ‖rescaledBasis φ k x‖ ^ 2 = ‖extBasis φ k x‖ ^ 2 / christoffelEta φ x := fun k ↦ by
    rw [rescaledBasis_apply, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_pow, Real.sq_sqrt hη_pos.le]
  simp_rw [hterm, ← Finset.sum_div, christoffelEta_def]
  field_simp [hsum_pos.ne', hdim_pos.ne']

omit [TopologicalSpace Ω] in
/-- Every matrix in `convexHull ℝ (gramianRange ψ)` is positive semidefinite. -/
theorem posSemidef_of_mem_convexHull_gramianRange {ι : Type*} [Finite ι] {ψ : ι → Ω → ℂ}
    {A : Matrix ι ι ℂ} (hA : A ∈ convexHull ℝ (gramianRange ψ)) : A.PosSemidef := by
  obtain ⟨z, γ, hγ, -, rfl⟩ := exists_convex_caratheodory_mem_convexHull_gramianRange ψ hA
  exact posSemidef_discreteGramian ψ hγ z

/-- Every matrix in `convexHull ℝ (gramianRange (rescaledBasis φ))` has trace `extDim φ`. -/
theorem trace_of_mem_convexHull_rescaledGramian (φ : Fin n → C(Ω, ℂ))
    {A : Matrix (Fin (extDim φ)) (Fin (extDim φ)) ℂ}
    (hA : A ∈ convexHull ℝ (gramianRange fun k y ↦ rescaledBasis φ k y)) :
    A.trace = (extDim φ : ℂ) := by
  obtain ⟨z, γ, -, hγ_sum, rfl⟩ := exists_convex_caratheodory_mem_convexHull_gramianRange
    (fun k y ↦ rescaledBasis φ k y) hA
  rw [trace_discreteGramian]
  have hconst : ∀ i, ∑ k : Fin (extDim φ), (‖rescaledBasis φ k (z i)‖ ^ 2 : ℂ) =
      (extDim φ : ℂ) := fun i ↦ by
    have hr := congrArg (fun r : ℝ ↦ (r : ℂ)) (sum_norm_sq_rescaledBasis φ (z i))
    simpa only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast] using hr
  simp_rw [hconst, ← Finset.sum_mul]
  have hsumC : (∑ i, (γ i : ℂ)) = 1 := by
    have hr := congrArg (fun r : ℝ ↦ (r : ℂ)) hγ_sum
    simpa only [Complex.ofReal_sum, Complex.ofReal_one] using hr
  rw [hsumC, one_mul]

/-- Every matrix `A` in `convexHull ℝ (gramianRange (rescaledBasis φ))` has real nonnegative
determinant bounded above by `1`. -/
theorem det_re_le_one_of_mem_convexHull_rescaledGramian (φ : Fin n → C(Ω, ℂ))
    {A : Matrix (Fin (extDim φ)) (Fin (extDim φ)) ℂ}
    (hA : A ∈ convexHull ℝ (gramianRange fun k y ↦ rescaledBasis φ k y)) :
    0 ≤ A.det.re ∧ A.det.re ≤ 1 ∧ A.det = (A.det.re : ℂ) := by
  have hpsd := posSemidef_of_mem_convexHull_gramianRange hA
  have hdet_eq : A.det = ((∏ k : Fin (extDim φ), hpsd.1.eigenvalues k : ℝ) : ℂ) := by
    rw [hpsd.1.det_eq_prod_eigenvalues]; push_cast; rfl
  have hdet_re : A.det.re = ∏ k : Fin (extDim φ), hpsd.1.eigenvalues k := by
    rw [hdet_eq, Complex.ofReal_re]
  have hnonneg : 0 ≤ A.det.re := by
    rw [hdet_re]; exact Finset.prod_nonneg fun k _ ↦ hpsd.eigenvalues_nonneg k
  have hreal : A.det = (A.det.re : ℂ) := by rw [hdet_re, ← hdet_eq]
  rcases Nat.eq_zero_or_pos (extDim φ) with hzero | hpos
  · have h1 : A.det.re = 1 := by rw [hdet_re]; simp [hzero]
    exact ⟨hnonneg, h1.le, hreal⟩
  · have htr := trace_of_mem_convexHull_rescaledGramian φ hA
    have hm_pos : (0 : ℝ) < extDim φ := Nat.cast_pos.mpr hpos
    have hrpow : A.det.re ^ ((1 : ℝ) / extDim φ) ≤ 1 := by
      have hle := posSemidef_rpow_det_re_le_trace_re_div_card hpsd
        (by simpa [Fintype.card_fin] using hpos)
      have htr_re : A.trace.re = (extDim φ : ℝ) := by
        simpa only [Complex.natCast_re] using congrArg Complex.re htr
      simpa [Fintype.card_fin, htr_re, div_self hm_pos.ne'] using hle
    have hle1 : A.det.re ≤ 1 := by
      calc
        A.det.re = (A.det.re ^ ((1 : ℝ) / extDim φ)) ^ (extDim φ : ℝ) := by
          rw [← Real.rpow_mul hnonneg, one_div_mul_cancel hm_pos.ne', Real.rpow_one]
        _ ≤ 1 ^ (extDim φ : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hnonneg _) hrpow hm_pos.le
        _ = 1 := Real.one_rpow _
    exact ⟨hnonneg, hle1, hreal⟩

/-- A matrix `A ∈ convexHull ℝ (gramianRange (rescaledBasis φ))` has `A.det = 1` if and only if
`A = 1`. -/
theorem eq_one_of_det_eq_one_mem_convexHull_rescaledGramian (φ : Fin n → C(Ω, ℂ))
    {A : Matrix (Fin (extDim φ)) (Fin (extDim φ)) ℂ}
    (hA : A ∈ convexHull ℝ (gramianRange fun k y ↦ rescaledBasis φ k y)) (hdet : A.det = 1) :
    A = 1 := by
  have hpsd := posSemidef_of_mem_convexHull_gramianRange hA
  have htr := trace_of_mem_convexHull_rescaledGramian φ hA
  exact posSemidef_eq_one_of_det_eq_one_of_trace_eq_card hpsd hdet
    (by simpa [Fintype.card_fin] using htr)

/-- If one determinant maximizer on `convexHull ℝ (gramianRange (rescaledBasis φ))` has
determinant `1`, then every determinant maximizer has determinant `1` and equals `1`. -/
theorem eq_one_of_isMaxOn_det_rescaledGramian {φ : Fin n → C(Ω, ℂ)}
    {A B : Matrix (Fin (extDim φ)) (Fin (extDim φ)) ℂ}
    (hA : A ∈ convexHull ℝ (gramianRange fun k x ↦ rescaledBasis φ k x))
    (hdetA : A.det = 1)
    (hB : B ∈ convexHull ℝ (gramianRange fun k x ↦ rescaledBasis φ k x))
    (hB_max : IsMaxOn (fun M : Matrix (Fin (extDim φ)) (Fin (extDim φ)) ℂ ↦ M.det.re)
      (convexHull ℝ (gramianRange fun k x ↦ rescaledBasis φ k x)) B) :
    B.det = 1 ∧ B = 1 := by
  have hge : 1 ≤ B.det.re := by
    have hAB := hB_max hA
    change A.det.re ≤ B.det.re at hAB
    rwa [hdetA, Complex.one_re] at hAB
  obtain ⟨-, hle, hreal⟩ := det_re_le_one_of_mem_convexHull_rescaledGramian φ hB
  have hdetB : B.det = 1 := by rw [hreal, le_antisymm hle hge, Complex.ofReal_one]
  exact ⟨hdetB, eq_one_of_det_eq_one_mem_convexHull_rescaledGramian φ hB hdetB⟩

end ChristoffelBasic

section ChristoffelCompact

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] {n : ℕ}

/-- On a compact space `Ω` with `0 < n` and linearly independent `φ`, `christoffelEta φ` is
uniformly bounded away from zero. -/
theorem exists_pos_le_christoffelEta (hn : 0 < n) {φ : Fin n → C(Ω, ℂ)}
    (hφ : LinearIndependent ℂ φ) : ∃ c > 0, ∀ x : Ω, c ≤ christoffelEta φ x := by
  have hne : Nonempty Ω := nonempty_of_linearIndependent_pos hn hφ
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_christoffelEta φ).continuousOn
  exact ⟨christoffelEta φ x₀, christoffelEta_pos φ x₀, fun x ↦ hx₀ (Set.mem_univ x)⟩

/-- **Existence of a D-optimal rescaled Gramian maximizer**: on a compact space `Ω`, for `0 < n`
and linearly independent `φ : Fin n → C(Ω, ℂ)`, there exists a matrix
`A ∈ convexHull ℝ (gramianRange (rescaledBasis φ))` maximizing `M ↦ M.det.re`, attaining
`sSup ((fun M ↦ M.det.re) '' convexHull ℝ (gramianRange (rescaledBasis φ)))`, with
`0 ≤ A.det.re ≤ 1` and `A.det = (A.det.re : ℂ)`. -/
theorem exists_isMaxOn_det_rescaledGramian (hn : 0 < n) {φ : Fin n → C(Ω, ℂ)}
    (hφ : LinearIndependent ℂ φ) :
    let S := convexHull ℝ (gramianRange fun k x ↦ rescaledBasis φ k x)
    ∃ A ∈ S, IsMaxOn (fun M : Matrix (Fin (extDim φ)) (Fin (extDim φ)) ℂ ↦ M.det.re) S A ∧
      A.det.re = sSup ((fun M : Matrix (Fin (extDim φ)) (Fin (extDim φ)) ℂ ↦ M.det.re) '' S) ∧
      0 ≤ A.det.re ∧ A.det.re ≤ 1 ∧ A.det = (A.det.re : ℂ) := by
  intro S
  obtain ⟨x₀⟩ := nonempty_of_linearIndependent_pos hn hφ
  have hS_compact : IsCompact S :=
    isCompact_convexHull_gramianRange fun k ↦ (rescaledBasis φ k).continuous
  have hS_ne : S.Nonempty :=
    ⟨rankOneHermitian (fun k ↦ rescaledBasis φ k x₀),
      subset_convexHull ℝ _ ((mem_gramianRange_iff _ _).mpr ⟨x₀, rfl⟩)⟩
  have hcont : Continuous (fun M : Matrix (Fin (extDim φ)) (Fin (extDim φ)) ℂ ↦ M.det.re) :=
    Complex.continuous_re.comp continuous_id.matrix_det
  obtain ⟨A, hA_mem, hA_max⟩ := hS_compact.exists_isMaxOn hS_ne hcont.continuousOn
  have hsup : A.det.re =
      sSup ((fun M : Matrix (Fin (extDim φ)) (Fin (extDim φ)) ℂ ↦ M.det.re) '' S) :=
    ((hA_max.isLUB hA_mem).csSup_eq ⟨_, Set.mem_image_of_mem _ hA_mem⟩).symm
  obtain ⟨h0, h1, hreal⟩ := det_re_le_one_of_mem_convexHull_rescaledGramian φ hA_mem
  exact ⟨A, hA_mem, hA_max, hsup, h0, h1, hreal⟩

end ChristoffelCompact

/-! ### Proposition 3.1: Equivalences for discrete orthogonality and Borel probability measures -/

section Proposition31

section MeasurableHelpers

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

lemma continuous_memLp_two_of_compactSpace [CompactSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (f : C(Ω, ℂ)) : MemLp f 2 μ := by
  by_cases hne : Nonempty Ω
  · obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      f.continuous.norm.continuousOn
    exact MemLp.of_bound f.continuous.aestronglyMeasurable ‖f x₀‖
      (Filter.Eventually.of_forall fun x ↦ hx₀ (Set.mem_univ x))
  · exact MemLp.of_bound f.continuous.aestronglyMeasurable 0
      (Filter.Eventually.of_forall fun x ↦ (hne ⟨x⟩).elim)

lemma integrable_mul_star_of_continuous_compact [CompactSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (f g : C(Ω, ℂ)) : Integrable (fun y ↦ f y * star (g y)) μ := by
  have hf := continuous_memLp_two_of_compactSpace (μ := μ) f
  have hg := continuous_memLp_two_of_compactSpace (μ := μ) g
  refine (L2.integrable_inner (𝕜 := ℂ) (hg.toLp g) (hf.toLp f)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with y hfy hgy
  simp [hfy, hgy]

omit [TopologicalSpace Ω] [OpensMeasurableSpace Ω] in
private lemma isProbabilityMeasure_finsetSum_dirac {σ : Type*} [Fintype σ]
    {x : σ → Ω} {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    IsProbabilityMeasure (∑ i : σ, ENNReal.ofReal (w i) • Measure.dirac (x i)) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw i, hw_sum, ENNReal.ofReal_one]

private lemma integral_finsetSum_dirac_continuous {σ : Type*} [Fintype σ]
    {x : σ → Ω} {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i) (g : C(Ω, ℂ)) :
    ∫ y, g y ∂(∑ i : σ, ENNReal.ofReal (w i) • Measure.dirac (x i)) =
      ∑ i : σ, (w i : ℂ) * g (x i) := by
  have hg_sm : StronglyMeasurable g := g.continuous.stronglyMeasurable
  have hint : ∀ i ∈ (Finset.univ : Finset σ),
      Integrable g (ENNReal.ofReal (w i) • Measure.dirac (x i)) := fun i _ ↦
    (integrable_dirac' hg_sm (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, integral_dirac' g (x i) hg_sm, ENNReal.toReal_ofReal (hw i),
    Complex.real_smul]

end MeasurableHelpers

section UnconditionalOrthonormal

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω]

private lemma exists_det_one_of_measure_orthonormal_constNorm {m : ℕ} (hm : 0 < m)
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ψ : Fin m → C(Ω, ℂ))
    (horth : ∀ k l, ∫ y, ψ k y * star (ψ l y) ∂μ = if k = l then 1 else 0)
    (hsum : ∀ x : Ω, ∑ k : Fin m, ‖ψ k x‖ ^ 2 = (m : ℝ)) :
    (1 : Matrix (Fin m) (Fin m) ℂ) ∈ convexHull ℝ (gramianRange fun k y ↦ ψ k y) := by
  have hLp : ∀ k : Fin m, MemLp (ψ k) 2 μ := fun k ↦ continuous_memLp_two_of_compactSpace (ψ k)
  let S : Set (Matrix (Fin m) (Fin m) ℂ) := convexHull ℝ (gramianRange fun k y ↦ ψ k y)
  have hS_compact : IsCompact S := isCompact_convexHull_gramianRange fun k ↦ (ψ k).continuous
  obtain ⟨x₀⟩ := MeasureTheory.Measure.nonempty_of_neZero μ
  have hS_ne : S.Nonempty :=
    ⟨rankOneHermitian fun k ↦ ψ k x₀,
      subset_convexHull ℝ _ ((mem_gramianRange_iff _ _).mpr ⟨x₀, rfl⟩)⟩
  have hcont : Continuous (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M.det.re) :=
    Complex.continuous_re.comp continuous_id.matrix_det
  obtain ⟨A, hA_mem, hA_max⟩ := hS_compact.exists_isMaxOn hS_ne hcont.continuousOn
  have hge_eps : ∀ ε > 0, 1 - ε ≤ A.det.re := fun ε hε ↦ by
    obtain ⟨M, hM, -, y, hy⟩ := exists_empiricalGramian_det_ge_one_sub μ hLp horth hε
    let w : Fin M → ℝ := fun _ ↦ (1 : ℝ) / M
    have hw_nonneg : ∀ i, 0 ≤ w i := fun _ ↦ by positivity
    have hw_sum : ∑ _ : Fin M, (1 : ℝ) / M = 1 := by simp [(Nat.cast_pos.mpr hM).ne']
    have hM_mem : discreteGramian (fun k z ↦ ψ k z) w y ∈ S := by
      rw [discreteGramian_def]
      refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw_nonneg i) hw_sum fun i _ ↦ ?_
      exact subset_convexHull ℝ _ ((mem_gramianRange_iff _ _).mpr ⟨y i, rfl⟩)
    have hgram_eq : (1 / (M : ℂ)) • discreteGramian (fun k z ↦ ψ k z) (fun _ ↦ 1) y =
        discreteGramian (fun k z ↦ ψ k z) w y := by
      rw [discreteGramian_def, discreteGramian_def, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.ofReal_one, one_smul, Complex.coe_smul]
      change (1 / (M : ℂ)) • rankOneHermitian _ = (((1 : ℝ) / M : ℝ) : ℂ) • rankOneHermitian _
      push_cast; rfl
    have hmax := hA_max hM_mem
    change (discreteGramian (fun k z ↦ ψ k z) w y).det.re ≤ A.det.re at hmax
    rw [← hgram_eq] at hmax
    exact hy.trans hmax
  have hge1 : 1 ≤ A.det.re := by
    by_contra hlt
    push Not at hlt
    linarith [hge_eps ((1 - A.det.re) / 2) (by linarith)]
  obtain ⟨z, γ, hγ, hγ_sum, rfl⟩ := exists_convex_caratheodory_mem_convexHull_gramianRange
    (fun k y ↦ ψ k y) hA_mem
  have hpsd := posSemidef_discreteGramian (fun k y ↦ ψ k y) hγ z
  have hdet_eq : (discreteGramian (fun k y ↦ ψ k y) γ z).det =
      ((∏ k : Fin m, hpsd.1.eigenvalues k : ℝ) : ℂ) := by
    rw [hpsd.1.det_eq_prod_eigenvalues]; push_cast; rfl
  have hdet_re : (discreteGramian (fun k y ↦ ψ k y) γ z).det.re =
      ∏ k : Fin m, hpsd.1.eigenvalues k := by rw [hdet_eq, Complex.ofReal_re]
  have hnonneg : 0 ≤ (discreteGramian (fun k y ↦ ψ k y) γ z).det.re := by
    rw [hdet_re]; exact Finset.prod_nonneg fun k _ ↦ hpsd.eigenvalues_nonneg k
  have htr : (discreteGramian (fun k y ↦ ψ k y) γ z).trace = (m : ℂ) := by
    rw [trace_discreteGramian]
    have hconst : ∀ i, ∑ k : Fin m, (‖ψ k (z i)‖ ^ 2 : ℂ) = (m : ℂ) := fun i ↦ by
      simpa only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast] using
        congrArg (fun r : ℝ ↦ (r : ℂ)) (hsum (z i))
    simp_rw [hconst, ← Finset.sum_mul]
    have hsumC : (∑ i, (γ i : ℂ)) = 1 := by
      simpa only [Complex.ofReal_sum, Complex.ofReal_one] using
        congrArg (fun r : ℝ ↦ (r : ℂ)) hγ_sum
    rw [hsumC, one_mul]
  have htr_re : (discreteGramian (fun k y ↦ ψ k y) γ z).trace.re = m := by
    simpa only [Complex.natCast_re] using congrArg Complex.re htr
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hrpow : (discreteGramian (fun k y ↦ ψ k y) γ z).det.re ^ ((1 : ℝ) / m) ≤ 1 := by
    simpa [Fintype.card_fin, htr_re, div_self hm_pos.ne'] using
      posSemidef_rpow_det_re_le_trace_re_div_card hpsd (by simpa [Fintype.card_fin] using hm)
  have hle1 : (discreteGramian (fun k y ↦ ψ k y) γ z).det.re ≤ 1 := by
    calc
      (discreteGramian (fun k y ↦ ψ k y) γ z).det.re
          = ((discreteGramian (fun k y ↦ ψ k y) γ z).det.re ^ ((1 : ℝ) / m)) ^ (m : ℝ) := by
        rw [← Real.rpow_mul hnonneg, one_div_mul_cancel hm_pos.ne', Real.rpow_one]
      _ ≤ 1 ^ (m : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hnonneg _) hrpow hm_pos.le
      _ = 1 := Real.one_rpow _
  have hdet1 : (discreteGramian (fun k y ↦ ψ k y) γ z).det = 1 := by
    rw [hdet_eq, ← hdet_re, le_antisymm hle1 hge1, Complex.ofReal_one]
  have hId := posSemidef_eq_one_of_det_eq_one_of_trace_eq_card hpsd hdet1
    (by simpa [Fintype.card_fin] using htr)
  rwa [← hId]

private lemma measure_withDensity_orthonormal_rescale {m : ℕ} (hm : 0 < m)
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ψ₀ : Fin m → C(Ω, ℂ))
    (horth : ∀ k l, ∫ y, ψ₀ k y * star (ψ₀ l y) ∂μ = if k = l then 1 else 0)
    (η : Ω → ℝ) (hη_pos : ∀ x : Ω, 0 < η x) (hη_cont : Continuous η)
    (hη_eq : ∀ x : Ω, η x = (∑ k : Fin m, ‖ψ₀ k x‖ ^ 2) / (m : ℝ)) :
    (1 : Matrix (Fin m) (Fin m) ℂ) ∈
      convexHull ℝ (gramianRange fun k y ↦ ψ₀ k y / (Real.sqrt (η y) : ℂ)) := by
  let ψ : Fin m → C(Ω, ℂ) := fun k ↦
    ⟨fun y ↦ ψ₀ k y / (Real.sqrt (η y) : ℂ),
      (ψ₀ k).continuous.div (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hη_cont))
        fun y ↦ Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hη_pos y)).ne'⟩
  let ηC : C(Ω, ℂ) := ⟨fun y ↦ (η y : ℂ), Complex.continuous_ofReal.comp hη_cont⟩
  have hη_int_C : Integrable (fun y : Ω ↦ (η y : ℂ)) μ :=
    (continuous_memLp_two_of_compactSpace (μ := μ) ηC).integrable (by norm_num)
  have hη_int : Integrable η μ := by simpa using (Complex.reCLM.integrable_comp hη_int_C)
  have hη_integral : ∫ y, η y ∂μ = 1 := by
    have hfun : (fun y : Ω ↦ (η y : ℂ)) =
        fun y ↦ (m : ℂ)⁻¹ * ∑ k : Fin m, ψ₀ k y * star (ψ₀ k y) := by
      funext y
      simp only [hη_eq y, div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_natCast, Complex.ofReal_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have hsum_int : ∀ k ∈ (Finset.univ : Finset (Fin m)),
        Integrable (fun y : Ω ↦ ψ₀ k y * star (ψ₀ k y)) μ := fun k _ ↦
      integrable_mul_star_of_continuous_compact (ψ₀ k) (ψ₀ k)
    have hC : ∫ y, (η y : ℂ) ∂μ = (m : ℂ)⁻¹ * ∑ k : Fin m, (1 : ℂ) := by
      rw [hfun, integral_const_mul]
      congr 1
      rw [integral_finsetSum _ hsum_int]
      exact Finset.sum_congr rfl fun k _ ↦ by simpa using horth k k
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hC1 : ∫ y, (η y : ℂ) ∂μ = 1 := by
      rw [hC, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hm_ne]
    have hre := congrArg Complex.re hC1
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hη_int_C] at hre
    simpa using hre
  let dens : Ω → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (η y)
  have hdens_meas : Measurable dens := ENNReal.measurable_ofReal.comp hη_cont.measurable
  let ν : Measure Ω := μ.withDensity dens
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hη_int
        (Filter.Eventually.of_forall fun y ↦ (hη_pos y).le),
      hη_integral, ENNReal.ofReal_one]⟩
  have hψ_orth : ∀ k l : Fin m, ∫ y, ψ k y * star (ψ l y) ∂ν = if k = l then 1 else 0 := by
    intro k l
    rw [integral_withDensity_eq_integral_toReal_smul hdens_meas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : (fun y : Ω ↦ (dens y).toReal • (ψ k y * star (ψ l y))) =
        fun y ↦ ψ₀ k y * star (ψ₀ l y) := by
      funext y
      have hpos := hη_pos y
      rw [ENNReal.toReal_ofReal hpos.le, Complex.real_smul]
      dsimp only [ψ, ContinuousMap.coe_mk]
      have hstar : star (ψ₀ l y / (Real.sqrt (η y) : ℂ)) =
          star (ψ₀ l y) / (Real.sqrt (η y) : ℂ) := by
        rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
      have hηC : (η y : ℂ) = (Real.sqrt (η y) : ℂ) * (Real.sqrt (η y) : ℂ) := by
        exact_mod_cast (Real.mul_self_sqrt hpos.le).symm
      rw [hstar, div_mul_div_comm, ← hηC]
      field_simp [Complex.ofReal_ne_zero.mpr hpos.ne']
    rw [hcongr]
    exact horth k l
  have hψ_sum : ∀ y : Ω, ∑ k : Fin m, ‖ψ k y‖ ^ 2 = (m : ℝ) := fun y ↦ by
    have hpos := hη_pos y
    have hterm : ∀ k : Fin m, ‖ψ k y‖ ^ 2 = ‖ψ₀ k y‖ ^ 2 / η y := fun k ↦ by
      dsimp only [ψ, ContinuousMap.coe_mk]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
        Real.sq_sqrt hpos.le]
    simp_rw [hterm, ← Finset.sum_div, hη_eq y]
    have hsum_pos : 0 < ∑ k : Fin m, ‖ψ₀ k y‖ ^ 2 := by
      have := hpos
      rw [hη_eq y] at this
      exact (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hm)).mp this
    field_simp [hsum_pos.ne', (Nat.cast_pos.mpr hm).ne']
  exact exists_det_one_of_measure_orthonormal_constNorm (μ := ν) hm ψ hψ_orth hψ_sum

private lemma one_mem_convexHull_gramianRange_of_sum_smul_eq_one {n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (φ : Fin n → C(Ω, ℂ))
    (horth : ∀ k l, ∫ y, φ k y * star (φ l y) ∂μ = if k = l then 1 else 0)
    (c : Fin n → ℂ) (hc_eq : ∀ᵐ y ∂μ, (∑ k : Fin n, c k * φ k y) = 1) :
    (1 : Matrix (Fin n) (Fin n) ℂ) ∈ convexHull ℝ (gramianRange fun k y ↦ φ k y) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨x₀⟩ := MeasureTheory.Measure.nonempty_of_neZero μ
    have h1 : (1 : Matrix (Fin 0) (Fin 0) ℂ) = rankOneHermitian (fun k ↦ φ k x₀) := by
      ext k; exact Fin.elim0 k
    rw [h1]; exact subset_convexHull ℝ _ ((mem_gramianRange_iff _ _).mpr ⟨x₀, rfl⟩)
  · let K : Set Ω := {y : Ω | ∑ k : Fin n, c k * φ k y = 1}
    have hK_closed : IsClosed K :=
      isClosed_eq (continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul (φ k).continuous)
        continuous_const
    have hK_meas : MeasurableSet K := hK_closed.measurableSet
    have hK_full : μ K = 1 := by
      have hcompl : μ Kᶜ = 0 := by simpa [K, Set.compl_def, ae_iff] using hc_eq
      have hadd := measure_add_measure_compl hK_meas (μ := μ)
      rwa [hcompl, add_zero, measure_univ] at hadd
    have hc_norm_sq : ∑ k : Fin n, ‖c k‖ ^ 2 = 1 := by
      have h1 : (1 : ℂ) = ∫ y, (∑ k : Fin n, c k * φ k y) * star (∑ l : Fin n, c l * φ l y) ∂μ := by
        have hae : (fun y : Ω ↦ (1 : ℂ)) =ᵐ[μ]
            fun y ↦ (∑ k : Fin n, c k * φ k y) * star (∑ l : Fin n, c l * φ l y) := by
          filter_upwards [hc_eq] with y hy; simp [hy]
        rw [← integral_congr_ae hae, integral_const, probReal_univ, one_smul]
      have hexp :
          (∫ y, (∑ k : Fin n, c k * φ k y) * star (∑ l : Fin n, c l * φ l y) ∂μ) =
            ∑ k : Fin n, ∑ l : Fin n, (c k * star (c l)) * ∫ y, φ k y * star (φ l y) ∂μ := by
        have hfun : (fun y : Ω ↦ (∑ k : Fin n, c k * φ k y) * star (∑ l : Fin n, c l * φ l y)) =
            fun y ↦ ∑ k : Fin n, ∑ l : Fin n, (c k * star (c l)) * (φ k y * star (φ l y)) := by
          funext y
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [star_mul']; ring
        rw [hfun, integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
          (integrable_mul_star_of_continuous_compact (φ k) (φ l)).const_mul _]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_finsetSum _ fun l _ ↦
          (integrable_mul_star_of_continuous_compact (φ k) (φ l)).const_mul _]
        exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
      rw [hexp] at h1
      simp_rw [horth] at h1
      have hsumC : (1 : ℂ) = ∑ k : Fin n, ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
        rw [h1]; exact Finset.sum_congr rfl fun k _ ↦ by simp [Complex.mul_conj']
      simpa only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] using
        (congrArg Complex.re hsumC).symm
    let ηK : K → ℝ := fun y ↦ (∑ k : Fin n, ‖φ k y.1‖ ^ 2) / (n : ℝ)
    have hηK_pos : ∀ y : K, 0 < ηK y := fun y ↦ by
      have hex : ∃ k : Fin n, φ k y.1 ≠ 0 := by
        by_contra hall
        push Not at hall
        have hy : ∑ k : Fin n, c k * φ k y.1 = 1 := y.2
        simp [hall] at hy
      rcases hex with ⟨k₀, hk₀⟩
      exact div_pos (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨k₀, Finset.mem_univ k₀, by positivity⟩) (Nat.cast_pos.mpr hn)
    have hηK_cont : Continuous ηK :=
      (continuous_finsetSum Finset.univ fun k _ ↦
        ((φ k).continuous.comp continuous_subtype_val).norm.pow 2).div_const _
    have hK_comp : CompactSpace K := isCompact_iff_compactSpace.mp hK_closed.isCompact
    have hemb : MeasurableEmbedding (Subtype.val : K → Ω) :=
      MeasurableEmbedding.subtype_coe hK_meas
    let ν₀ : Measure K := Measure.comap Subtype.val μ
    have hν₀_prob : IsProbabilityMeasure ν₀ :=
      ⟨by rw [hemb.comap_apply, Subtype.coe_image_univ, hK_full]⟩
    let φK : Fin n → C(K, ℂ) := fun k ↦
      ⟨fun y ↦ φ k y.1, (φ k).continuous.comp continuous_subtype_val⟩
    have hφK_orth : ∀ k l : Fin n, ∫ y : K, φK k y * star (φK l y) ∂ν₀ = if k = l then 1 else 0 :=
      fun k l ↦ by
        change ∫ y : K, φ k y.1 * star (φ l y.1) ∂(Measure.comap Subtype.val μ) =
          if k = l then 1 else 0
        rw [integral_subtype_comap hK_meas fun y : Ω ↦ φ k y * star (φ l y)]
        have hres : Measure.restrict μ K = μ :=
          Measure.restrict_eq_self_of_ae_mem (hc_eq.mono fun _ hy ↦ hy)
        change ∫ y in K, φ k y * star (φ l y) ∂μ = if k = l then 1 else 0
        rw [hres]; exact horth k l
    have h1_mem_K := measure_withDensity_orthonormal_rescale (μ := ν₀) hn φK hφK_orth ηK hηK_pos
      hηK_cont (fun _ ↦ rfl)
    obtain ⟨z, γ, hγ, -, h1_eq⟩ := exists_convex_caratheodory_mem_convexHull_gramianRange
      (fun k y ↦ φK k y / (Real.sqrt (ηK y) : ℂ)) h1_mem_K
    let w := fun i ↦ γ i / ηK (z i)
    have hgram_φ : discreteGramian (fun k y ↦ φ k y) w (fun i ↦ (z i).1) = 1 := by
      change discreteGramian (fun k y ↦ φK k y) (fun i ↦ γ i / ηK (z i)) z = 1
      rw [discreteGramian_div_eta_eq (fun k y ↦ φK k y) ηK hηK_pos γ z]
      exact h1_eq.symm
    have hw_sum : ∑ i, w i = 1 := sum_weights_eq_one_of_discreteGramian_eq_one hc_norm_sq
      (fun i ↦ (z i).2) hgram_φ
    rw [← hgram_φ, discreteGramian_def]
    exact (convex_convexHull ℝ _).sum_mem
      (fun i _ ↦ div_nonneg (hγ i) (hηK_pos (z i)).le) hw_sum
      fun i _ ↦ subset_convexHull ℝ _ ((mem_gramianRange_iff _ _).mpr ⟨(z i).1, rfl⟩)

lemma exists_convexHull_one_of_measure_orthonormal_aux {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : Fin n → C(Ω, ℂ))
    (horth : ∀ k l, ∫ y, φ k y * star (φ l y) ∂μ = if k = l then 1 else 0) :
    (1 : Matrix (Fin n) (Fin n) ℂ) ∈ convexHull ℝ (gramianRange fun k y ↦ φ k y) := by
  have hmem : ∀ k : Fin n, MemLp (φ k) 2 μ := fun k ↦ continuous_memLp_two_of_compactSpace (φ k)
  let oneLp : Lp ℂ 2 μ := MemLp.toLp (fun _ : Ω ↦ (1 : ℂ)) (memLp_const (1 : ℂ))
  let φLp : Fin n → Lp ℂ 2 μ := fun k ↦ (hmem k).toLp (φ k)
  let c : Fin n → ℂ := fun k ↦ @inner ℂ (Lp ℂ 2 μ) _ (φLp k) oneLp
  let r : C(Ω, ℂ) := 1 - ∑ k : Fin n, c k • φ k
  let rLp : Lp ℂ 2 μ := oneLp - ∑ k : Fin n, c k • φLp k
  have hr_ae : (r : Ω → ℂ) =ᵐ[μ] rLp := by
    have hsum_ae : (fun y : Ω ↦ ∑ k : Fin n, c k * φ k y) =ᵐ[μ]
        (∑ k : Fin n, c k • φLp k : Lp ℂ 2 μ) := by
      have hterm : ∀ k : Fin n, (fun y : Ω ↦ c k * φ k y) =ᵐ[μ] (c k • φLp k : Lp ℂ 2 μ) :=
        fun k ↦ by
          filter_upwards [(hmem k).coeFn_toLp, Lp.coeFn_smul (c k) (φLp k)] with y hy hsm
          rw [hsm, Pi.smul_apply, smul_eq_mul, hy]
      filter_upwards [Filter.eventually_all.mpr hterm,
        Lp.coeFn_finsetSum Finset.univ (fun k : Fin n ↦ c k • φLp k)] with y hy_all hy_sum
      rw [hy_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ hy_all k
    filter_upwards [(memLp_const (1 : ℂ)).coeFn_toLp, hsum_ae,
      Lp.coeFn_sub oneLp (∑ k : Fin n, c k • φLp k)] with y h1 hs hsub
    rw [hsub]
    simp only [r, ContinuousMap.sub_apply, ContinuousMap.one_apply, ContinuousMap.coe_sum,
      Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, Pi.sub_apply]
    rw [h1, ← hs]
  have hφLp_orth : Orthonormal ℂ φLp := by
    rw [orthonormal_iff_ite]
    intro k l
    rw [L2.inner_def]
    have hae : (fun y : Ω ↦ @inner ℂ ℂ _ (φLp k y) (φLp l y)) =ᵐ[μ]
        fun y ↦ φ l y * star (φ k y) := by
      filter_upwards [(hmem k).coeFn_toLp, (hmem l).coeFn_toLp] with y hk hl
      rw [hk, hl]; simp
    rw [integral_congr_ae hae, horth l k]
    by_cases hkl : k = l <;> simp [hkl, eq_comm]
  have hr_inner : ∀ k : Fin n, @inner ℂ (Lp ℂ 2 μ) _ (φLp k) rLp = 0 := fun k ↦ by
    rw [inner_sub_right, inner_sum]
    have hsum : ∑ l : Fin n, @inner ℂ (Lp ℂ 2 μ) _ (φLp k) (c l • φLp l) = c k := by
      have hterm : ∀ l : Fin n, @inner ℂ (Lp ℂ 2 μ) _ (φLp k) (c l • φLp l) =
          if k = l then c k else 0 := fun l ↦ by
        rw [inner_smul_right, orthonormal_iff_ite.mp hφLp_orth k l]
        by_cases hkl : k = l <;> simp [hkl]
      simp_rw [hterm]; simp
    change c k - ∑ i : Fin n, @inner ℂ (Lp ℂ 2 μ) _ (φLp k) (c i • φLp i) = 0
    rw [hsum, sub_self]
  by_cases hr0 : ‖rLp‖ = 0
  · have hr_zero : rLp = 0 := norm_eq_zero.mp hr0
    have hc_ae : ∀ᵐ y ∂μ, (∑ k : Fin n, c k * φ k y) = 1 := by
      filter_upwards [hr_ae, Lp.coeFn_zero ℂ 2 μ] with y hy hzero
      rw [hr_zero] at hy
      exact (sub_eq_zero.mp (by simpa [r] using hy.trans hzero)).symm
    exact one_mem_convexHull_gramianRange_of_sum_smul_eq_one φ horth c hc_ae
  · have hr_pos : 0 < ‖rLp‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
    let rNorm : C(Ω, ℂ) := (‖rLp‖⁻¹ : ℂ) • r
    let φExt : Fin (n + 1) → C(Ω, ℂ) := Fin.snoc φ rNorm
    have hφExt_orth : ∀ k l : Fin (n + 1),
        ∫ y, φExt k y * star (φExt l y) ∂μ = if k = l then 1 else 0 := by
      intro k l
      have hto_L2 : ∀ (f g : C(Ω, ℂ)) (fLp gLp : Lp ℂ 2 μ),
          (f : Ω → ℂ) =ᵐ[μ] fLp → (g : Ω → ℂ) =ᵐ[μ] gLp →
          ∫ y, f y * star (g y) ∂μ = @inner ℂ (Lp ℂ 2 μ) _ gLp fLp := fun f g fLp gLp hf hg ↦ by
        rw [L2.inner_def]
        exact integral_congr_ae (by filter_upwards [hf, hg] with y hyf hyg; simp [hyf, hyg])
      let rNormLp : Lp ℂ 2 μ := (‖rLp‖⁻¹ : ℂ) • rLp
      have hrNorm_ae : (rNorm : Ω → ℂ) =ᵐ[μ] rNormLp := by
        filter_upwards [hr_ae, Lp.coeFn_smul (‖rLp‖⁻¹ : ℂ) rLp] with y hy hsm
        rw [hsm, Pi.smul_apply, smul_eq_mul]; simp [rNorm, hy]
      refine Fin.lastCases ?_ (fun k' ↦ ?_) k <;> refine Fin.lastCases ?_ (fun l' ↦ ?_) l
      · simp only [φExt, Fin.snoc_last, ↓reduceIte]
        rw [hto_L2 rNorm rNorm rNormLp rNormLp hrNorm_ae hrNorm_ae, inner_smul_left,
          inner_smul_right, inner_self_eq_norm_sq_to_K]
        have hr_norm_C : (‖rLp‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        simp [Complex.conj_ofReal]; field_simp [hr_norm_C]
      · simp only [φExt, Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_ne_last l').symm,
          ↓reduceIte]
        rw [hto_L2 rNorm (φ l') rNormLp (φLp l') hrNorm_ae (hmem l').coeFn_toLp.symm]
        change @inner ℂ (Lp ℂ 2 μ) _ (φLp l') ((‖rLp‖⁻¹ : ℂ) • rLp) = 0
        rw [inner_smul_right, hr_inner l', mul_zero]
      · simp only [φExt, Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_ne_last k', ↓reduceIte]
        rw [hto_L2 (φ k') rNorm (φLp k') rNormLp (hmem k').coeFn_toLp.symm hrNorm_ae]
        change @inner ℂ (Lp ℂ 2 μ) _ ((‖rLp‖⁻¹ : ℂ) • rLp) (φLp k') = 0
        rw [inner_smul_left, ← inner_conj_symm rLp (φLp k'), hr_inner k']; simp
      · simp only [φExt, Fin.snoc_castSucc, Fin.castSucc_inj]
        exact horth k' l'
    let cExt : Fin (n + 1) → ℂ := Fin.snoc c (‖rLp‖ : ℂ)
    have h1_span_ext : ∀ᵐ y ∂μ, (∑ k : Fin (n + 1), cExt k * φExt k y) = 1 :=
      Filter.Eventually.of_forall fun y ↦ by
        rw [Fin.sum_univ_castSucc]
        simp only [cExt, Fin.snoc_castSucc, Fin.snoc_last, φExt]
        have hmul : (‖rLp‖ : ℂ) * rNorm y = r y := by
          simp only [rNorm, ContinuousMap.smul_apply, smul_eq_mul]
          have hr_ne : (‖rLp‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
          rw [← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul]
        rw [hmul]; simp [r]
    have hExt_mem := one_mem_convexHull_gramianRange_of_sum_smul_eq_one φExt hφExt_orth cExt
      h1_span_ext
    obtain ⟨z, γ, hγ, hγ_sum, hExt_eq⟩ := exists_convex_caratheodory_mem_convexHull_gramianRange
      (fun k y ↦ φExt k y) hExt_mem
    have hsub_eq : discreteGramian (fun k y ↦ φ k y) γ z = 1 := by
      ext k l
      rw [discreteGramian_apply]
      have hentry := congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ ↦
        A (Fin.castSucc k) (Fin.castSucc l)) hExt_eq.symm
      rw [discreteGramian_apply] at hentry
      simpa only [φExt, Fin.snoc_castSucc, Matrix.one_apply, Fin.castSucc_inj] using hentry
    rw [← hsub_eq, discreteGramian_def]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hγ i) hγ_sum
      fun i _ ↦ subset_convexHull ℝ _ ((mem_gramianRange_iff _ _).mpr ⟨z i, rfl⟩)

end UnconditionalOrthonormal

section MainEquivalences

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω]

/-- **Constructive existence of discrete orthonormalizing nodes and probability weights**:
given a Borel probability measure `μ` on a compact space `Ω` and a continuous system
`φ : Fin n → C(Ω, ℂ)` orthonormal in `L_2(μ)`, there exist `N + 1` points
`x : Fin (N + 1) → Ω` and nonnegative weights `w : Fin (N + 1) → ℝ` summing to `1` such that
`discreteGramian (fun k y ↦ φ k y) w x = 1`, where
`N = Module.finrank ℂ (Submodule.span ℂ (Set.range fun p ↦ fun y ↦ φ p.1 y * star (φ p.2 y)))`.
Works uniformly for all `n : ℕ` (including `n = 0`). -/
theorem exists_discrete_orthonormal_of_measure {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (φ : Fin n → C(Ω, ℂ)) (horth : ∀ k l, ∫ y, φ k y * star (φ l y) ∂μ = if k = l then 1 else 0) :
    let N := Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun p : Fin n × Fin n ↦ fun y : Ω ↦ φ p.1 y * star (φ p.2 y)))
    ∃ (x : Fin (N + 1) → Ω) (w : Fin (N + 1) → ℝ),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ discreteGramian (fun k y ↦ φ k y) w x = 1 := by
  intro N
  obtain ⟨x, w, hw, hw_sum, h1_eq⟩ := exists_convex_caratheodory_mem_convexHull_gramianRange
    (fun k y ↦ φ k y) (exists_convexHull_one_of_measure_orthonormal_aux μ φ horth)
  exact ⟨x, w, hw, hw_sum, h1_eq.symm⟩

omit [MeasurableSpace Ω] [OpensMeasurableSpace Ω] in
/-- **Existence of a global Frobenius residual minimizer** over `M`-point probability designs
(`0 < M`) for any continuous family `φ : Fin n → C(Ω, ℂ)` on a nonempty compact space `Ω`. -/
theorem exists_isMinOn_frobenius_discreteGramian [Nonempty Ω] {n M : ℕ} (hM : 0 < M)
    (φ : Fin n → C(Ω, ℂ)) :
    let S : Set ((Fin M → Ω) × (Fin M → ℝ)) := {p | (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i = 1}
    ∃ x₀ w₀, (x₀, w₀) ∈ S ∧
      IsMinOn (fun p : (Fin M → Ω) × (Fin M → ℝ) ↦
        ‖discreteGramian (fun k y ↦ φ k y) p.2 p.1 - 1‖) S (x₀, w₀) := by
  classical
  intro S
  let simpSet : Set (Fin M → ℝ) := Set.range (fun t : Convexity.StdSimplex ℝ (Fin M) ↦ t.weights)
  have hS_eq : S = Set.univ ×ˢ simpSet := by
    ext ⟨x, w⟩
    simp only [S, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, simpSet,
      Convexity.StdSimplex.range_toFun_comp_weights, Set.mem_inter_iff, Set.mem_iInter]
  have hS_compact : IsCompact S := hS_eq ▸ isCompact_univ.prod
    (isCompact_range
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights (R := ℝ) (Fin M)).continuous)
  let xInit : Fin M → Ω := fun _ ↦ Classical.arbitrary Ω
  let wInit : Fin M → ℝ := fun i ↦ if i = ⟨0, hM⟩ then 1 else 0
  have hS_ne : S.Nonempty :=
    ⟨(xInit, wInit), fun i ↦ by dsimp [wInit]; split_ifs <;> norm_num, by simp [wInit]⟩
  have hcont_gram : Continuous (fun p : (Fin M → Ω) × (Fin M → ℝ) ↦
      discreteGramian (fun k y ↦ φ k y) p.2 p.1) := by
    refine continuous_matrix fun k l ↦ ?_
    have hfun : (fun p : (Fin M → Ω) × (Fin M → ℝ) ↦
        discreteGramian (fun k y ↦ φ k y) p.2 p.1 k l) =
        fun p ↦ ∑ i : Fin M, (p.2 i : ℂ) * (φ k (p.1 i) * star (φ l (p.1 i))) := by
      funext p; simp [discreteGramian_apply]
    rw [hfun]
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    have hp2 : Continuous (fun p : (Fin M → Ω) × (Fin M → ℝ) ↦ (p.2 i : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_snd)
    have hp1k : Continuous (fun p : (Fin M → Ω) × (Fin M → ℝ) ↦ φ k (p.1 i)) :=
      (φ k).continuous.comp ((continuous_apply i).comp continuous_fst)
    have hp1l : Continuous (fun p : (Fin M → Ω) × (Fin M → ℝ) ↦ star (φ l (p.1 i))) :=
      ((φ l).continuous.comp ((continuous_apply i).comp continuous_fst)).star
    exact hp2.mul (hp1k.mul hp1l)
  obtain ⟨⟨x₀, w₀⟩, hmem, hmin⟩ :=
    hS_compact.exists_isMinOn hS_ne (hcont_gram.sub continuous_const).norm.continuousOn
  exact ⟨x₀, w₀, hmem, hmin⟩

lemma exists_gamma_norm_sq_eq_one_of_extBasis_orthonormal {n : ℕ} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (φ : Fin n → C(Ω, ℂ))
    (horth : ∀ k l : Fin (extDim φ),
      ∫ y, extBasis φ k y * star (extBasis φ l y) ∂μ = if k = l then 1 else 0) :
    ∃ γ : Fin (extDim φ) → ℂ,
      (1 : C(Ω, ℂ)) = ∑ k, γ k • extBasis φ k ∧ ∑ k, ‖γ k‖ ^ 2 = 1 := by
  have h1 := one_mem_span_range_extBasis φ
  rw [Submodule.mem_span_range_iff_exists_fun] at h1
  rcases h1 with ⟨γ, hγ⟩
  refine ⟨γ, hγ.symm, ?_⟩
  have h1_int : (1 : ℂ) = ∫ y, (∑ k : Fin (extDim φ), γ k • extBasis φ k) y *
      star ((∑ l : Fin (extDim φ), γ l • extBasis φ l) y) ∂μ := by
    have h1_val : (fun y : Ω ↦ (∑ k : Fin (extDim φ), γ k • extBasis φ k) y *
        star ((∑ l : Fin (extDim φ), γ l • extBasis φ l) y)) = fun _ ↦ (1 : ℂ) := by
      funext y
      have hy := congrFun (congrArg DFunLike.coe hγ) y
      simp only [ContinuousMap.one_apply] at hy
      rw [hy, star_one, mul_one]
    rw [h1_val, integral_const, probReal_univ, one_smul]
  have hexp : (∫ y, (∑ k : Fin (extDim φ), γ k • extBasis φ k) y *
      star ((∑ l : Fin (extDim φ), γ l • extBasis φ l) y) ∂μ) =
      ∑ k : Fin (extDim φ), ∑ l : Fin (extDim φ),
        (γ k * star (γ l)) * ∫ y, extBasis φ k y * star (extBasis φ l y) ∂μ := by
    have hfun : (fun y : Ω ↦ (∑ k : Fin (extDim φ), γ k • extBasis φ k) y *
        star ((∑ l : Fin (extDim φ), γ l • extBasis φ l) y)) =
        fun y ↦ ∑ k : Fin (extDim φ), ∑ l : Fin (extDim φ),
          (γ k * star (γ l)) * (extBasis φ k y * star (extBasis φ l y)) := by
      funext y
      simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
        smul_eq_mul, star_sum, Finset.sum_mul, Finset.mul_sum, star_mul']
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hfun, integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
      (integrable_mul_star_of_continuous_compact (extBasis φ k) (extBasis φ l)).const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦
      (integrable_mul_star_of_continuous_compact (extBasis φ k) (extBasis φ l)).const_mul _]
    exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
  rw [hexp] at h1_int
  simp_rw [horth] at h1_int
  have hsumC : (1 : ℂ) = ∑ k : Fin (extDim φ), ((‖γ k‖ ^ 2 : ℝ) : ℂ) := by
    rw [h1_int]; exact Finset.sum_congr rfl fun k _ ↦ by simp [Complex.mul_conj']
  simpa only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] using
    (congrArg Complex.re hsumC).symm

lemma rescaledGramian_max_det_one_of_extBasis_orthonormal {n : ℕ} (hn : 0 < n)
    (φ : Fin n → C(Ω, ℂ)) (hφ : LinearIndependent ℂ φ) (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (horth : ∀ k l : Fin (extDim φ),
      ∫ y, extBasis φ k y * star (extBasis φ l y) ∂μ = if k = l then 1 else 0) :
    let Mres := convexHull ℝ (gramianRange fun k y ↦ rescaledBasis φ k y)
    ∃ A ∈ Mres,
      IsMaxOn (fun M : Matrix (Fin (extDim φ)) (Fin (extDim φ)) ℂ ↦ M.det.re) Mres A ∧
      A.det = 1 := by
  intro Mres
  have h1_res : (1 : Matrix (Fin (extDim φ)) (Fin (extDim φ)) ℂ) ∈ Mres :=
    measure_withDensity_orthonormal_rescale (μ := μ) (extDim_pos hn) (extBasis φ) horth
      (christoffelEta φ) (christoffelEta_pos φ) (continuous_christoffelEta φ) (fun _ ↦ rfl)
  obtain ⟨A, hA_mem, hA_max, -, -, -, -⟩ := exists_isMaxOn_det_rescaledGramian hn hφ
  obtain ⟨hdetA, -⟩ := eq_one_of_isMaxOn_det_rescaledGramian h1_res det_one hA_mem hA_max
  exact ⟨A, hA_mem, hA_max, hdetA⟩

omit [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] in
private lemma one_mem_convexHull_extBasis_of_rescaledGramian_one {n : ℕ} (φ : Fin n → C(Ω, ℂ))
    {γ : Fin (extDim φ) → ℂ} (hγ_span : (1 : C(Ω, ℂ)) = ∑ k, γ k • extBasis φ k)
    (hγ_norm : ∑ k, ‖γ k‖ ^ 2 = 1)
    {A : Matrix (Fin (extDim φ)) (Fin (extDim φ)) ℂ}
    (hA_mem : A ∈ convexHull ℝ (gramianRange fun k y ↦ rescaledBasis φ k y))
    (hA_one : A = 1) :
    (1 : Matrix (Fin (extDim φ)) (Fin (extDim φ)) ℂ) ∈
      convexHull ℝ (gramianRange fun k y ↦ extBasis φ k y) := by
  have h1_res : (1 : Matrix (Fin (extDim φ)) (Fin (extDim φ)) ℂ) ∈
      convexHull ℝ (gramianRange fun k y ↦ rescaledBasis φ k y) := by rwa [← hA_one]
  obtain ⟨z, α, hα, -, h1_eq⟩ := exists_convex_caratheodory_mem_convexHull_gramianRange
    (fun k y ↦ rescaledBasis φ k y) h1_res
  let w := fun i ↦ α i / christoffelEta φ (z i)
  have hgram_ext : discreteGramian (fun k y ↦ extBasis φ k y) w z = 1 := by
    rw [discreteGramian_div_eta_eq (fun k y ↦ extBasis φ k y) (christoffelEta φ)
      (christoffelEta_pos φ) α z]
    exact h1_eq.symm
  have hw_sum : ∑ i, w i = 1 := sum_weights_eq_one_of_discreteGramian_eq_one hγ_norm
    (fun i ↦ by
      have hx := congrFun (congrArg DFunLike.coe hγ_span) (z i)
      simpa only [ContinuousMap.one_apply, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.smul_apply, smul_eq_mul] using hx.symm) hgram_ext
  rw [← hgram_ext, discreteGramian_def]
  exact (convex_convexHull ℝ _).sum_mem
    (fun i _ ↦ div_nonneg (hα i) (christoffelEta_pos φ (z i)).le) hw_sum
    fun i _ ↦ subset_convexHull ℝ _ ((mem_gramianRange_iff _ _).mpr ⟨z i, rfl⟩)

/-- **Proposition 3.1 (Unconditional 4-way equivalence `(i) ↔ (ii a) ↔ (ii b) ↔ (iii)`)**:
for any compact measurable space `[OpensMeasurableSpace Ω]`, `n : ℕ`, and continuous family
`φ : Fin n → C(Ω, ℂ)` with `N = dim_ℂ span_ℂ {φ_k * conj φ_l}`, the four conditions are
unconditionally equivalent (even without linear independence or when `1 ∉ span φ`). -/
theorem discr_orth_four_tfae {n : ℕ} (φ : Fin n → C(Ω, ℂ)) :
    let N := Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun p : Fin n × Fin n ↦ fun y : Ω ↦ φ p.1 y * star (φ p.2 y)))
    let S : Set ((Fin (N + 1) → Ω) × (Fin (N + 1) → ℝ)) := {p | (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i = 1}
    List.TFAE
      [ (1 : Matrix (Fin n) (Fin n) ℂ) ∈ convexHull ℝ (gramianRange fun k y ↦ φ k y)
      , ∃ (x : Fin (N + 1) → Ω) (w : Fin (N + 1) → ℝ),
          (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ discreteGramian (fun k y ↦ φ k y) w x = 1
      , ∃ x₀ w₀, (x₀, w₀) ∈ S ∧
          IsMinOn (fun p : (Fin (N + 1) → Ω) × (Fin (N + 1) → ℝ) ↦
            ‖discreteGramian (fun k y ↦ φ k y) p.2 p.1 - 1‖) S (x₀, w₀) ∧
          ‖discreteGramian (fun k y ↦ φ k y) w₀ x₀ - 1‖ = 0
      , ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧
          ∀ k l : Fin n, ∫ y, φ k y * star (φ l y) ∂μ = if k = l then 1 else 0 ] := by
  intro N S
  tfae_have 1 → 2 := fun h1 ↦ by
    obtain ⟨x, w, hw, hw_sum, h1_eq⟩ := exists_convex_caratheodory_mem_convexHull_gramianRange
      (fun k y ↦ φ k y) h1
    exact ⟨x, w, hw, hw_sum, h1_eq.symm⟩
  tfae_have 2 → 3 := fun ⟨x₀, w₀, hw₀, hw₀_sum, hgram⟩ ↦ by
    refine ⟨x₀, w₀, ⟨hw₀, hw₀_sum⟩, ?_, by rw [hgram, sub_self, norm_zero]⟩
    intro ⟨x, w⟩ _
    change ‖discreteGramian (fun k y ↦ φ k y) w₀ x₀ - 1‖ ≤
      ‖discreteGramian (fun k y ↦ φ k y) w x - 1‖
    rw [hgram, sub_self, norm_zero]
    exact norm_nonneg _
  tfae_have 3 → 2 := fun ⟨x₀, w₀, ⟨hw₀, hw₀_sum⟩, _, hnorm⟩ ↦
    ⟨x₀, w₀, hw₀, hw₀_sum, sub_eq_zero.mp (norm_eq_zero.mp hnorm)⟩
  tfae_have 2 → 4 := fun ⟨x, w, hw, hw_sum, hgram⟩ ↦ by
    let μ : Measure Ω := ∑ i : Fin (N + 1), ENNReal.ofReal (w i) • Measure.dirac (x i)
    refine ⟨μ, isProbabilityMeasure_finsetSum_dirac hw hw_sum, fun k l ↦ ?_⟩
    let g : C(Ω, ℂ) := ⟨fun y ↦ φ k y * star (φ l y), (φ k).continuous.mul (φ l).continuous.star⟩
    have hint := integral_finsetSum_dirac_continuous (x := x) hw g
    have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M k l) hgram
    rw [discreteGramian_apply, Matrix.one_apply] at hentry
    exact hint.trans hentry
  tfae_have 4 → 1 := fun ⟨μ, hμ, horth⟩ ↦
    exists_convexHull_one_of_measure_orthonormal_aux μ φ horth
  tfae_finish

private lemma discr_orth_tfae_of_one_mem_aux {n : ℕ} (hn : 0 < n) (φ : Fin n → C(Ω, ℂ))
    (hφ : LinearIndependent ℂ φ) (h1 : (1 : C(Ω, ℂ)) ∈ Submodule.span ℂ (Set.range φ)) :
    let Mres := convexHull ℝ (gramianRange fun k y ↦ rescaledBasis φ k y)
    (∃ μ : Measure Ω, IsProbabilityMeasure μ ∧
        ∀ k l : Fin n, ∫ y, φ k y * star (φ l y) ∂μ = if k = l then 1 else 0) ↔
      ((∃ γ : Fin (extDim φ) → ℂ, (1 : C(Ω, ℂ)) = ∑ k, γ k • extBasis φ k ∧
          ∑ k, ‖γ k‖ ^ 2 = 1) ∧
        ∃ A ∈ Mres,
          IsMaxOn (fun M : Matrix (Fin (extDim φ)) (Fin (extDim φ)) ℂ ↦ M.det.re) Mres A ∧
          A.det = 1) ∧
      ((∃ γ : Fin (extDim φ) → ℂ, (1 : C(Ω, ℂ)) = ∑ k, γ k • extBasis φ k ∧
          ∑ k, ‖γ k‖ ^ 2 = 1) ∧
        ∃ A ∈ Mres,
          IsMaxOn (fun M : Matrix (Fin (extDim φ)) (Fin (extDim φ)) ℂ ↦ M.det.re) Mres A ∧
          A = 1) := by
  intro Mres
  have hdim : extDim φ = n := extDim_eq_of_mem h1
  have h4 := discr_orth_four_tfae φ
  constructor
  · rintro ⟨μ, hμ, horth⟩
    have hext_orth : ∀ k l : Fin (extDim φ),
        ∫ y, extBasis φ k y * star (extBasis φ l y) ∂μ = if k = l then 1 else 0 := fun k l ↦ by
      have hk_lt : k.1 < n := by omega
      have hl_lt : l.1 < n := by omega
      have hk_eq : extBasis φ k = φ ⟨k.1, hk_lt⟩ := by simp [extBasis_def, hk_lt]
      have hl_eq : extBasis φ l = φ ⟨l.1, hl_lt⟩ := by simp [extBasis_def, hl_lt]
      rw [hk_eq, hl_eq, horth ⟨k.1, hk_lt⟩ ⟨l.1, hl_lt⟩]
      simp [Fin.ext_iff]
    have h5a := exists_gamma_norm_sq_eq_one_of_extBasis_orthonormal μ φ hext_orth
    obtain ⟨A, hA_mem, hA_max, hdet⟩ :=
      rescaledGramian_max_det_one_of_extBasis_orthonormal hn φ hφ μ hext_orth
    exact ⟨⟨h5a, A, hA_mem, hA_max, hdet⟩,
      ⟨h5a, A, hA_mem, hA_max, eq_one_of_det_eq_one_mem_convexHull_rescaledGramian φ hA_mem hdet⟩⟩
  · rintro ⟨-, ⟨γ, hγ_span, hγ_norm⟩, A, hA_mem, hrest⟩
    have hext_mem := one_mem_convexHull_extBasis_of_rescaledGramian_one φ hγ_span hγ_norm hA_mem
      hrest.2
    obtain ⟨z, w, hw, hw_sum, hext_eq⟩ := exists_convex_caratheodory_mem_convexHull_gramianRange
      (fun k y ↦ extBasis φ k y) hext_mem
    have hsub : discreteGramian (fun k y ↦ φ k y) w z = 1 := by
      ext k l
      rw [discreteGramian_apply]
      have hentry := congrArg (fun M : Matrix (Fin (extDim φ)) (Fin (extDim φ)) ℂ ↦
        M (Fin.castLE (le_extDim φ) k) (Fin.castLE (le_extDim φ) l)) hext_eq.symm
      rw [discreteGramian_apply] at hentry
      simp only [extBasis_castLE, Matrix.one_apply] at hentry ⊢
      refine hentry.trans ?_
      by_cases hkl : k = l
      · subst hkl; simp
      · have hne : Fin.castLE (le_extDim φ) k ≠ Fin.castLE (le_extDim φ) l := by
          simpa [Fin.ext_iff] using hkl
        simp [hkl, hne]
    refine (h4.out 1 4).mp ?_
    rw [← hsub, discreteGramian_def]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw i) hw_sum
      (fun i _ ↦ subset_convexHull ℝ _ ((mem_gramianRange_iff _ _).mpr ⟨z i, rfl⟩))

/-- **Proposition 3.1, Case 1 (`1 ∈ span ℂ (range φ)`)**: full verbatim
6-way equivalence of `(i)`, `(ii a)`, `(ii b)`, `(iii)`, `(iv a)`, and `(iv b)`. -/
theorem discr_orth_tfae_of_one_mem {n : ℕ} (hn : 0 < n) (φ : Fin n → C(Ω, ℂ))
    (hφ : LinearIndependent ℂ φ) (h1 : (1 : C(Ω, ℂ)) ∈ Submodule.span ℂ (Set.range φ)) :
    let N := Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun p : Fin n × Fin n ↦ fun y : Ω ↦ φ p.1 y * star (φ p.2 y)))
    let S : Set ((Fin (N + 1) → Ω) × (Fin (N + 1) → ℝ)) := {p | (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i = 1}
    let Mres := convexHull ℝ (gramianRange fun k y ↦ rescaledBasis φ k y)
    List.TFAE
      [ (1 : Matrix (Fin n) (Fin n) ℂ) ∈ convexHull ℝ (gramianRange fun k y ↦ φ k y)
      , ∃ (x : Fin (N + 1) → Ω) (w : Fin (N + 1) → ℝ),
          (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ discreteGramian (fun k y ↦ φ k y) w x = 1
      , ∃ x₀ w₀, (x₀, w₀) ∈ S ∧
          IsMinOn (fun p : (Fin (N + 1) → Ω) × (Fin (N + 1) → ℝ) ↦
            ‖discreteGramian (fun k y ↦ φ k y) p.2 p.1 - 1‖) S (x₀, w₀) ∧
          ‖discreteGramian (fun k y ↦ φ k y) w₀ x₀ - 1‖ = 0
      , ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧
          ∀ k l : Fin n, ∫ y, φ k y * star (φ l y) ∂μ = if k = l then 1 else 0
      , (∃ γ : Fin (extDim φ) → ℂ, (1 : C(Ω, ℂ)) = ∑ k, γ k • extBasis φ k ∧
            ∑ k, ‖γ k‖ ^ 2 = 1) ∧
          ∃ A ∈ Mres,
            IsMaxOn (fun M : Matrix (Fin (extDim φ)) (Fin (extDim φ)) ℂ ↦ M.det.re) Mres A ∧
            A.det = 1
      , (∃ γ : Fin (extDim φ) → ℂ, (1 : C(Ω, ℂ)) = ∑ k, γ k • extBasis φ k ∧
            ∑ k, ‖γ k‖ ^ 2 = 1) ∧
          ∃ A ∈ Mres,
            IsMaxOn (fun M : Matrix (Fin (extDim φ)) (Fin (extDim φ)) ℂ ↦ M.det.re) Mres A ∧
            A = 1 ] := by
  have h4 := discr_orth_four_tfae φ
  have h56 := discr_orth_tfae_of_one_mem_aux hn φ hφ h1
  tfae_have 1 ↔ 2 := h4.out 1 2
  tfae_have 2 ↔ 3 := h4.out 2 3
  tfae_have 3 ↔ 4 := h4.out 3 4
  tfae_have 4 → 5 := fun h ↦ (h56.mp h).1
  tfae_have 5 → 6 := fun ⟨hγ, A, hA_mem, hA_max, hdet⟩ ↦
    ⟨hγ, A, hA_mem, hA_max, eq_one_of_det_eq_one_mem_convexHull_rescaledGramian φ hA_mem hdet⟩
  tfae_have 6 → 4 := fun h6 ↦ by
    refine h56.mpr ⟨?_, h6⟩
    rcases h6 with ⟨hγ, A, hA_mem, hA_max, hA1⟩
    exact ⟨hγ, A, hA_mem, hA_max, by rw [hA1, det_one]⟩
  tfae_finish

/-- **Proposition 3.1, sharp general equivalence for `(iv a)` and `(iv b)`**:
for any compact space `Ω` (`[OpensMeasurableSpace Ω]`), `0 < n`, and linearly independent
`φ : Fin n → C(Ω, ℂ)`:
- assertions `(i)`, `(ii a)`, `(ii b)`, `(iii)` are unconditionally equivalent by
  `Papers.arxiv_2412_02489.discr_orth_four_tfae`, and
- assertions `(iv a)` and `(iv b)` (concerning the rescaled extended system `extBasis φ`) are
  mutually equivalent and equivalent to the existence of a Borel probability measure `μ` making
  `extBasis φ` orthonormal in `L_2(μ)` (equivalently: `φ` orthonormal and mean-zero when
  `1 ∉ span φ`, and unconditionally equivalent to `(i)`--`(iii)` when `1 ∈ span φ` by
  `Papers.arxiv_2412_02489.discr_orth_tfae_of_one_mem`). -/
theorem discr_orth_tfae {n : ℕ} (hn : 0 < n) (φ : Fin n → C(Ω, ℂ))
    (hφ : LinearIndependent ℂ φ) :
    let Mres := convexHull ℝ (gramianRange fun k y ↦ rescaledBasis φ k y)
    List.TFAE
      [ ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧
          ∀ k l : Fin (extDim φ), ∫ y, extBasis φ k y * star (extBasis φ l y) ∂μ =
            if k = l then 1 else 0
      , (∃ γ : Fin (extDim φ) → ℂ, (1 : C(Ω, ℂ)) = ∑ k, γ k • extBasis φ k ∧
            ∑ k, ‖γ k‖ ^ 2 = 1) ∧
          ∃ A ∈ Mres,
            IsMaxOn (fun M : Matrix (Fin (extDim φ)) (Fin (extDim φ)) ℂ ↦ M.det.re) Mres A ∧
            A.det = 1
      , (∃ γ : Fin (extDim φ) → ℂ, (1 : C(Ω, ℂ)) = ∑ k, γ k • extBasis φ k ∧
            ∑ k, ‖γ k‖ ^ 2 = 1) ∧
          ∃ A ∈ Mres,
            IsMaxOn (fun M : Matrix (Fin (extDim φ)) (Fin (extDim φ)) ℂ ↦ M.det.re) Mres A ∧
            A = 1 ] := by
  have h4ext := discr_orth_four_tfae (extBasis φ)
  tfae_have 1 → 2 := fun ⟨μ, hμ, horth⟩ ↦
    ⟨exists_gamma_norm_sq_eq_one_of_extBasis_orthonormal μ φ horth,
      rescaledGramian_max_det_one_of_extBasis_orthonormal hn φ hφ μ horth⟩
  tfae_have 2 → 3 := fun ⟨hγ, A, hA_mem, hA_max, hdet⟩ ↦
    ⟨hγ, A, hA_mem, hA_max, eq_one_of_det_eq_one_mem_convexHull_rescaledGramian φ hA_mem hdet⟩
  tfae_have 3 → 1 := fun ⟨⟨γ, hγ_span, hγ_norm⟩, A, hA_mem, hrest⟩ ↦
    (h4ext.out 1 4).mp
      (one_mem_convexHull_extBasis_of_rescaledGramian_one φ hγ_span hγ_norm hA_mem hrest.2)
  tfae_finish

/-- **Counterexample to Case 2 (`1 ∉ span φ`) of Proposition 3.1 (`(iii) → (iv a)`)**:
on the connected compact interval `Ω = Set.Icc (0 : ℝ) 1` with subtype Lebesgue probability
measure `μ = Measure.comap Subtype.val volume`, `n = 1`, and `φ 0 x = √3 * (x : ℝ)`:
- `φ` is linearly independent and continuous with `1 ∉ span ℂ (range φ)`,
- conditions `(i)`, `(ii a)`, `(ii b)`, and `(iii)` all hold, yet
- neither `(iv a)` nor `(iv b)` holds for the raw extended system `extBasis φ` (`φ_2 = 1`), and
  every `A ∈ convexHull ℝ (gramianRange (rescaledBasis φ))` has `A.det ≠ 1` and `A ≠ 1`. -/
theorem exists_counterexample_discr_orth_case_two :
    let Ω := Set.Icc (0 : ℝ) 1
    let μ : Measure Ω := Measure.comap Subtype.val (volume : Measure ℝ)
    let φ : Fin 1 → C(Ω, ℂ) :=
      fun _ ↦ ⟨fun x ↦ ((Real.sqrt 3 * (x : ℝ) : ℝ) : ℂ),
        Complex.continuous_ofReal.comp (continuous_const.mul continuous_subtype_val)⟩
    IsProbabilityMeasure μ ∧
      LinearIndependent ℂ φ ∧
      (1 : C(Ω, ℂ)) ∉ Submodule.span ℂ (Set.range φ) ∧
      (∀ k l, ∫ y, φ k y * star (φ l y) ∂μ = if k = l then 1 else 0) ∧
      (1 : Matrix (Fin 1) (Fin 1) ℂ) ∈ convexHull ℝ (gramianRange fun k y ↦ φ k y) ∧
      (∀ A ∈ convexHull ℝ (gramianRange fun k y ↦ rescaledBasis φ k y), A.det ≠ 1 ∧ A ≠ 1) := by
  intro Ω μ φ
  have hemb : MeasurableEmbedding (Subtype.val : Ω → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hprob : IsProbabilityMeasure μ :=
    ⟨by rw [hemb.comap_apply, Subtype.coe_image_univ, Real.volume_Icc]; norm_num⟩
  have hlin : LinearIndependent ℂ φ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    have h1 := congrFun (congrArg DFunLike.coe hc) ⟨1, zero_le_one, le_rfl⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      ContinuousMap.smul_apply, ContinuousMap.coe_zero, Pi.zero_apply, smul_eq_mul,
      φ, ContinuousMap.coe_mk, mul_one] at h1
    exact (mul_eq_zero.mp h1).resolve_right (Complex.ofReal_ne_zero.mpr (by positivity))
  have hnotMem : (1 : C(Ω, ℂ)) ∉ Submodule.span ℂ (Set.range φ) := by
    intro hmem
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    rcases hmem with ⟨c, hc⟩
    have h0 := congrFun (congrArg DFunLike.coe hc) ⟨0, le_rfl, zero_le_one⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, φ, ContinuousMap.coe_mk,
      mul_zero, Complex.ofReal_zero] at h0
    exact zero_ne_one h0
  have horth : ∀ k l : Fin 1, ∫ y, φ k y * star (φ l y) ∂μ = if k = l then 1 else 0 := by
    intro k l
    fin_cases k; fin_cases l
    simp only [↓reduceIte]
    have hreal : (fun y : Ω ↦ φ 0 y * star (φ 0 y)) =
        fun y : Ω ↦ ((3 * (y : ℝ) ^ 2 : ℝ) : ℂ) := by
      funext y
      simp only [φ, ContinuousMap.coe_mk, Complex.star_def, Complex.conj_ofReal]
      norm_cast; rw [mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num), sq]; rfl
    have hint_eq : ∫ y : Ω, φ 0 y * star (φ 0 y) ∂μ =
        ∫ x in Set.Icc (0 : ℝ) 1, ((3 * x ^ 2 : ℝ) : ℂ) := by
      have hsub : ∫ y : Ω, ((3 * (y : ℝ) ^ 2 : ℝ) : ℂ) ∂(Measure.comap Subtype.val volume) =
          ∫ x in Set.Icc (0 : ℝ) 1, ((3 * x ^ 2 : ℝ) : ℂ) :=
        integral_subtype_comap measurableSet_Icc (fun x : ℝ ↦ ((3 * x ^ 2 : ℝ) : ℂ))
      simpa only [hreal] using hsub
    rw [hint_eq, MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hC : ∫ x in (0 : ℝ)..1, ((3 * x ^ 2 : ℝ) : ℂ) =
        ((∫ x in (0 : ℝ)..1, 3 * x ^ 2 : ℝ) : ℂ) := intervalIntegral.integral_ofReal
    rw [hC, intervalIntegral.integral_const_mul, integral_pow]; norm_num
  refine ⟨hprob, hlin, hnotMem, horth,
    exists_convexHull_one_of_measure_orthonormal_aux μ φ horth, fun A hA ↦ ?_⟩
  have hnot_one : A ≠ 1 := by
    intro hA1; subst hA1
    obtain ⟨z, α, hα, -, h1_eq⟩ := exists_convex_caratheodory_mem_convexHull_gramianRange
      (fun k y ↦ rescaledBasis φ k y) hA
    let w := fun i ↦ α i / christoffelEta φ (z i)
    have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ div_nonneg (hα i) (christoffelEta_pos φ (z i)).le
    have hgram_ext : discreteGramian (fun k y ↦ extBasis φ k y) w z = 1 := by
      rw [discreteGramian_div_eta_eq (fun k y ↦ extBasis φ k y) (christoffelEta φ)
        (christoffelEta_pos φ) α z]
      exact h1_eq.symm
    have hdim2 : extDim φ = 2 := extDim_eq_of_notMem hnotMem
    let i0 : Fin (extDim φ) := ⟨0, by omega⟩
    let i1 : Fin (extDim φ) := ⟨1, by omega⟩
    have hi0_eq : extBasis φ i0 = φ 0 := by simp [extBasis_def, i0]
    have hi1_eq : extBasis φ i1 = 1 := by simp [extBasis_def, i1]
    have h01 : discreteGramian (fun k y ↦ extBasis φ k y) w z i0 i1 = 0 := by
      rw [hgram_ext, Matrix.one_apply_ne (by simp [i0, i1, Fin.ext_iff])]
    have h00 : discreteGramian (fun k y ↦ extBasis φ k y) w z i0 i0 = 1 := by
      rw [hgram_ext, Matrix.one_apply_eq]
    rw [discreteGramian_apply] at h01 h00
    simp_rw [hi0_eq, hi1_eq, ContinuousMap.one_apply, star_one, mul_one] at h01
    simp_rw [hi0_eq] at h00
    have hsum_wx : ∑ i, w i * (z i : ℝ) = 0 := by
      have hre := congrArg Complex.re h01
      simp only [φ, ContinuousMap.coe_mk, Complex.re_sum, Complex.zero_re] at hre
      have hre' : Real.sqrt 3 * ∑ i, w i * (z i : ℝ) = 0 := by
        rw [Finset.mul_sum]
        refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hre
        have hre_i : ((w i : ℂ) * ((Real.sqrt 3 * (z i : ℝ) : ℝ) : ℂ)).re =
            w i * (Real.sqrt 3 * (z i : ℝ)) := by norm_cast
        rw [hre_i]; ring
      exact (mul_eq_zero.mp hre').resolve_left (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hterm_zero : ∀ i, w i * (z i : ℝ) = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hw_nonneg j) (z j).2.1).mp
        hsum_wx i (Finset.mem_univ i)
    have hsum_wx2 : ∑ i, w i * (z i : ℝ) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [sq, ← mul_assoc, hterm_zero i, zero_mul]
    have hre00 := congrArg Complex.re h00
    simp only [φ, ContinuousMap.coe_mk, Complex.star_def, Complex.conj_ofReal, Complex.re_sum,
      Complex.one_re] at hre00
    have hre00' : 3 * ∑ i, w i * (z i : ℝ) ^ 2 = 1 := by
      rw [Finset.mul_sum]
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hre00
      have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      have hcast : ((w i : ℂ) * (((Real.sqrt 3 * (z i : ℝ) : ℝ) : ℂ) *
          ((Real.sqrt 3 * (z i : ℝ) : ℝ) : ℂ))).re =
          w i * ((Real.sqrt 3 * (z i : ℝ)) * (Real.sqrt 3 * (z i : ℝ))) := by norm_cast
      rw [hcast]
      have h1 : 3 * (w i * (z i : ℝ) ^ 2) =
          w i * ((Real.sqrt 3 * Real.sqrt 3) * (z i : ℝ) ^ 2) := by
        rw [hsq]; ring
      rw [h1]
      congr 1; ring
    rw [hsum_wx2, mul_zero] at hre00'
    exact zero_ne_one hre00'
  exact ⟨fun hdet ↦ hnot_one (eq_one_of_det_eq_one_mem_convexHull_rescaledGramian φ hA hdet),
    hnot_one⟩

end MainEquivalences

end Proposition31

end Papers.arxiv_2412_02489
