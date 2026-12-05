module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Shiguang Feng, Lvzhou Li,
   "Revisiting fixed-point quantum search: proof of the quasi-Chebyshev lemma",
   arXiv:2403.02057, https://arxiv.org/abs/2403.02057, DOI:
   https://doi.org/10.1007/s11704-025-50626-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2403_02057.Defs
import Papers.arxiv_2403_02057.QuasiChebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-Point Quantum Search (Lemma 2 and Theorem 1)

This module proves Section 2, Section 3.2, and Section 3.3 of Guanzhong Li, Shiguang Feng, and
Lvzhou Li, *Revisiting fixed-point quantum search: proof of the quasi-Chebyshev lemma*
(`arXiv:2403.02057`):

## Main results

* `Papers.arxiv_2403_02057.norm_phaseShiftState`,
  `Papers.arxiv_2403_02057.norm_phaseShiftMarked`,
  `Papers.arxiv_2403_02057.norm_generalizedGrover`,
  `Papers.arxiv_2403_02057.norm_groverProcedure`: norm preservation (unitarity) of the
  generalized Grover operators and iterated procedure.
* `Papers.arxiv_2403_02057.failure_amplitude_eq_norm_quasiChebyshev`: Lemma 2 (`lem:phase_amp`),
  relating the final failing amplitude $\|\Pi_M^\perp |\psi_l\rangle\|$ to $|a_L(x)|$ for
  arbitrary angle sequences $(\alpha_k, \beta_k)_{k=1}^l$.
* `Papers.arxiv_2403_02057.fixed_point_success_amplitude`: Eq. `eq:P_lambda`, giving the
  explicit formula for $\|\Pi_M |\psi_l\rangle\|$ in terms of $\lambda = \|\Pi_M |\psi_0\rangle\|$.
* `Papers.arxiv_2403_02057.fixed_point_quantum_search`: Theorem 1 (`thm:main`, Yoder–Low–Chuang
  2014), showing $\|\Pi_M |\psi_l\rangle\| \ge \sqrt{1 - \delta^2}$ whenever
  $\|\Pi_M |\psi_0\rangle\| \ge w$ and $l \ge \ln(2/\delta)/(2w)$.
* `Papers.arxiv_2403_02057.fixed_point_quantum_search_euclidean`: specialization of Theorem 1
  to `EuclideanSpace ℂ ι` with a marked basis subset `S : Finset ι`.
* `Papers.arxiv_2403_02057.fixed_point_quantum_search_nonvacuous`: concrete intended-domain
  non-vacuity witness on a 2-qubit space `EuclideanSpace ℂ (Fin 4)` with 1 marked basis state.
-/

public section

namespace Papers.arxiv_2403_02057

open Polynomial
open scoped InnerProductSpace

/-! ### Unitarity / Norm Preservation of Generalized Grover Operators -/

section Unitarity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem norm_exp_I_mul_real (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem norm_sq_add_of_inner_zero {u v : H} (huv : ⟪u, v⟫_ℂ = 0) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ), huv, map_zero]
  ring

/-- The initial-state phase shift $S_0(\beta)$ preserves norms when $\|\psi_0\| = 1$. -/
theorem norm_phaseShiftState {ψ₀ : H} (hψ₀ : ‖ψ₀‖ = 1) (β : ℝ) (v : H) :
    ‖phaseShiftState ψ₀ β v‖ = ‖v‖ := by
  set c : ℂ := ⟪ψ₀, v⟫_ℂ
  set u : H := v - c • ψ₀
  have hψψ : ⟪ψ₀, ψ₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ₀]; simp
  have hψu : ⟪ψ₀, u⟫_ℂ = 0 := by
    simp only [u, c, inner_sub_right, inner_smul_right, hψψ, mul_one, sub_self]
  have huψ : ⟪u, ψ₀⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hψu, map_zero]
  have hv_decomp : v = u + c • ψ₀ := by simp [u]
  have hS_decomp : phaseShiftState ψ₀ β v = u + (Complex.exp (Complex.I * (β : ℂ)) * c) • ψ₀ := by
    rw [phaseShiftState_apply]
    simp only [u, c]
    module
  have hv_sq : ‖v‖ ^ 2 = ‖u‖ ^ 2 + ‖c‖ ^ 2 := by
    conv_lhs => rw [hv_decomp]
    rw [norm_sq_add_of_inner_zero (by rw [inner_smul_right, huψ, mul_zero]),
      norm_smul, hψ₀, mul_one]
  have hS_sq : ‖phaseShiftState ψ₀ β v‖ ^ 2 = ‖u‖ ^ 2 + ‖c‖ ^ 2 := by
    rw [hS_decomp, norm_sq_add_of_inner_zero (by rw [inner_smul_right, huψ, mul_zero]),
      norm_smul, hψ₀, mul_one, norm_mul, norm_exp_I_mul_real, one_mul]
  have hsq : ‖phaseShiftState ψ₀ β v‖ ^ 2 = ‖v‖ ^ 2 := by rw [hS_sq, hv_sq]
  nlinarith [norm_nonneg (phaseShiftState ψ₀ β v), norm_nonneg v]

/-- The marked-subspace phase oracle $S_M(\alpha)$ preserves norms. -/
theorem norm_phaseShiftMarked (M : Submodule ℂ H) [M.HasOrthogonalProjection] (α : ℝ) (v : H) :
    ‖phaseShiftMarked M α v‖ = ‖v‖ := by
  set u : H := Mᗮ.starProjection v
  set w : H := M.starProjection v
  have hv_decomp : v = u + w := by
    rw [add_comm]
    exact (Submodule.starProjection_add_starProjection_orthogonal v).symm
  have huw : ⟪u, w⟫_ℂ = 0 := by
    have huM : u ∈ Mᗮ := Submodule.starProjection_apply_mem Mᗮ v
    have hwM : w ∈ M := Submodule.starProjection_apply_mem M v
    exact (Submodule.mem_orthogonal M u).mp huM w hwM |> fun h ↦ by
      rw [← inner_conj_symm, h, map_zero]
  have hS_decomp : phaseShiftMarked M α v = u + Complex.exp (Complex.I * (α : ℂ)) • w := by
    rw [phaseShiftMarked_apply]
    change v - (1 - Complex.exp (Complex.I * (α : ℂ))) • w =
      u + Complex.exp (Complex.I * (α : ℂ)) • w
    conv_lhs => rw [hv_decomp]
    module
  have hv_sq : ‖v‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
    conv_lhs => rw [hv_decomp]
    exact norm_sq_add_of_inner_zero huw
  have hS_sq : ‖phaseShiftMarked M α v‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [hS_decomp, norm_sq_add_of_inner_zero (by rw [inner_smul_right, huw, mul_zero]),
      norm_smul, norm_exp_I_mul_real, one_mul]
  have hsq : ‖phaseShiftMarked M α v‖ ^ 2 = ‖v‖ ^ 2 := by rw [hS_sq, hv_sq]
  nlinarith [norm_nonneg (phaseShiftMarked M α v), norm_nonneg v]

/-- The generalized Grover iteration $G(\alpha, \beta)$ preserves norms when $\|\psi_0\| = 1$. -/
theorem norm_generalizedGrover (M : Submodule ℂ H) [M.HasOrthogonalProjection]
    {ψ₀ : H} (hψ₀ : ‖ψ₀‖ = 1) (α β : ℝ) (v : H) :
    ‖generalizedGrover M ψ₀ α β v‖ = ‖v‖ := by
  rw [generalizedGrover_apply, norm_phaseShiftState hψ₀, norm_phaseShiftMarked]

/-- The iterated procedure $|\psi_l\rangle = G(\alpha_l, \beta_l) \cdots G(\alpha_1, \beta_1)
|\psi_0\rangle$ preserves the unit norm of $|\psi_0\rangle$. -/
theorem norm_groverProcedure (M : Submodule ℂ H) [M.HasOrthogonalProjection]
    {ψ₀ : H} (hψ₀ : ‖ψ₀‖ = 1) {l : ℕ} (α β : Fin l → ℝ) :
    ‖groverProcedure M ψ₀ α β‖ = 1 := by
  rw [groverProcedure_eq_foldl]
  suffices h : ∀ (ks : List (Fin l)) (v : H),
      ‖ks.foldl (fun ψ k ↦ generalizedGrover M ψ₀ (α k) (β k) ψ) v‖ = ‖v‖ by
    rw [h, hψ₀]
  intro ks
  induction ks with
  | nil => intro v; rfl
  | cons k rest ih =>
    intro v
    simp only [List.foldl_cons]
    rw [ih, norm_generalizedGrover M hψ₀]

end Unitarity

/-! ### Lemma 2 (`lem:phase_amp`): Relating Failure Amplitude to Quasi-Chebyshev Polynomials -/

/-- Coupled recurrence $(a_n, b_n)$ from Eqs. `eq:recurr_1`–`eq:recurr_2` in the proof of Lemma 2
of `arXiv:2403.02057`. -/
private noncomputable def coupledAB (x : ℂ) (φ' : ℕ → ℝ) : ℕ → ℂ × ℂ
  | 0 => (1, 0)
  | n + 1 =>
    let p := coupledAB x φ' n
    let e := Complex.exp (-Complex.I * (φ' n : ℂ))
    (x * p.1 + e * (1 - x ^ 2) * p.2, p.1 - x * e * p.2)

private theorem coupledAB_decouple (x : ℂ) (φ' : ℕ → ℝ) (n : ℕ) :
    x * (coupledAB x φ' (n + 1)).1 + (1 - x ^ 2) * (coupledAB x φ' (n + 1)).2 =
      (coupledAB x φ' n).1 := by
  simp only [coupledAB]
  ring

private theorem coupledAB_fst_eq_quasiChebyshevPoly (x : ℂ) (φ : ℕ → ℝ) (n : ℕ) :
    (coupledAB x (fun k ↦ if k = 0 then 0 else φ k - Real.pi) n).1 =
      (quasiChebyshevPoly φ n).eval x := by
  set φ' : ℕ → ℝ := fun k ↦ if k = 0 then 0 else φ k - Real.pi
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [coupledAB]
    | 1 => simp [coupledAB]
    | m + 2 =>
      have hdec := coupledAB_decouple x φ' m
      have hb : (1 - x ^ 2) * (coupledAB x φ' (m + 1)).2 =
          (coupledAB x φ' m).1 - x * (coupledAB x φ' (m + 1)).1 := by
        linear_combination hdec
      have hexp : Complex.exp (-Complex.I * (φ' (m + 1) : ℂ)) =
          -Complex.exp (-Complex.I * (φ (m + 1) : ℂ)) := by
        have hφ' : φ' (m + 1) = φ (m + 1) - Real.pi := by simp [φ']
        rw [hφ', Complex.ofReal_sub]
        have harg : -Complex.I * ((φ (m + 1) : ℂ) - (Real.pi : ℂ)) =
            -Complex.I * (φ (m + 1) : ℂ) + (Real.pi : ℂ) * Complex.I := by ring
        rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
        ring
      have hstep : (coupledAB x φ' (m + 2)).1 =
          x * (coupledAB x φ' (m + 1)).1 +
            Complex.exp (-Complex.I * (φ' (m + 1) : ℂ)) *
              ((1 - x ^ 2) * (coupledAB x φ' (m + 1)).2) := by
        simp only [coupledAB]
        ring
      rw [hstep, hb, hexp, ih (m + 1) (by omega), ih m (by omega),
        quasiChebyshevPoly_succ_succ, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_C]
      ring

private theorem quasiChebyshevPoly_eval_one (φ : ℕ → ℝ) (n : ℕ) :
    (quasiChebyshevPoly φ n).eval 1 = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      simp only [quasiChebyshevPoly_succ_succ, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      ring

private theorem quasiChebyshevPoly_eval_zero_odd (φ : ℕ → ℝ) (l : ℕ) :
    (quasiChebyshevPoly φ (2 * l + 1)).eval 0 = 0 := by
  have hneg := quasiChebyshevPoly_eval_neg φ (2 * l + 1) 0
  rw [neg_zero] at hneg
  have hodd : Odd (2 * l + 1) := ⟨l, rfl⟩
  rw [hodd.neg_one_pow] at hneg
  linear_combination hneg / 2

/-- Action of the 2D matrix $A(\phi) = R(x) M_t(\phi)$ (Eq. `eq:A_phi_matrix`) on coordinate
pairs $(u, v) \in \mathbb{C}^2$ in the invariant subspace $\mathcal{H}_0 = \mathrm{span}\{r, t\}$.
-/
private noncomputable def stepA (x y : ℂ) (φ : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (x * p.1 + Complex.exp (-Complex.I * (φ : ℂ)) * y * p.2,
    y * p.1 - x * Complex.exp (-Complex.I * (φ : ℂ)) * p.2)

private theorem stepA_coupledAB (x y : ℂ) (hxy : x ^ 2 + y ^ 2 = 1) (φ' : ℕ → ℝ) (n : ℕ) :
    stepA x y (φ' n) ((coupledAB x φ' n).1, y * (coupledAB x φ' n).2) =
      ((coupledAB x φ' (n + 1)).1, y * (coupledAB x φ' (n + 1)).2) := by
  have hy2 : y ^ 2 = 1 - x ^ 2 := by linear_combination hxy
  ext
  · simp only [stepA, coupledAB]
    linear_combination Complex.exp (-Complex.I * (φ' n : ℂ)) * (coupledAB x φ' n).2 * hy2
  · simp only [stepA, coupledAB]
    ring

/-- Lemma 2 (`lem:phase_amp`) of `arXiv:2403.02057`:
for any complex inner product space $H$, projectable marked subspace $M \subseteq H$, unit initial
state $|\psi_0\rangle$ with failing amplitude $x = \|\Pi_M^\perp |\psi_0\rangle\|$, and arbitrary
angles $(\alpha_k, \beta_k)_{k=1}^l$, the final state
$|\psi_l\rangle = G(\alpha_l, \beta_l) \cdots G(\alpha_1, \beta_1) |\psi_0\rangle$ satisfies
$$\|\Pi_M^\perp |\psi_l\rangle\| = |a_{2l+1}(x)|,$$
where $a_{2l+1}$ is the recursive quasi-Chebyshev polynomial with angles
$\phi_{2k-1} = \pi - \alpha_k$ and $\phi_{2k} = \beta_k + \pi$. -/
theorem failure_amplitude_eq_norm_quasiChebyshev {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (M : Submodule ℂ H) [M.HasOrthogonalProjection]
    {ψ₀ : H} (hψ₀ : ‖ψ₀‖ = 1) {l : ℕ} (α β : Fin l → ℝ) :
    ‖Mᗮ.starProjection (groverProcedure M ψ₀ α β)‖ =
      ‖(quasiChebyshevPoly (phaseAngle α β) (2 * l + 1)).eval
        ((‖Mᗮ.starProjection ψ₀‖ : ℝ) : ℂ)‖ := by
  set u₀ : H := Mᗮ.starProjection ψ₀
  set v₀ : H := M.starProjection ψ₀
  set x : ℝ := ‖u₀‖
  set y : ℝ := ‖v₀‖
  have hxy_sq : x ^ 2 + y ^ 2 = 1 := by
    have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection ψ₀ M
    rw [hψ₀, one_pow] at hpyth
    change ‖Mᗮ.starProjection ψ₀‖ ^ 2 + ‖M.starProjection ψ₀‖ ^ 2 = 1
    linarith
  have hψ_decomp : ψ₀ = u₀ + v₀ := by
    rw [add_comm]
    exact (Submodule.starProjection_add_starProjection_orthogonal ψ₀).symm
  have hψψ : ⟪ψ₀, ψ₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ₀]; simp
  -- Case 1: x = 0 (ψ₀ ∈ M).
  by_cases hx0 : x = 0
  · have hu0 : u₀ = 0 := norm_eq_zero.mp hx0
    have hψM : ψ₀ ∈ M := by
      rw [hψ_decomp, hu0, zero_add]
      exact Submodule.starProjection_apply_mem M ψ₀
    have hG_inv : ∀ (a b : ℝ) (c : ℂ),
        generalizedGrover M ψ₀ a b (c • ψ₀) =
          (Complex.exp (Complex.I * (b : ℂ)) * Complex.exp (Complex.I * (a : ℂ)) * c) • ψ₀ := by
      intro a b c
      rw [generalizedGrover_apply, phaseShiftMarked_apply, map_smul,
        Submodule.starProjection_eq_self_iff.mpr hψM]
      have h1 : c • ψ₀ - (1 - Complex.exp (Complex.I * (a : ℂ))) • (c • ψ₀) =
          (Complex.exp (Complex.I * (a : ℂ)) * c) • ψ₀ := by module
      rw [h1, phaseShiftState_apply, inner_smul_right, hψψ, mul_one]
      module
    have hfold : ∀ (ks : List (Fin l)) (c : ℂ),
        ∃ c' : ℂ, ks.foldl (fun ψ k ↦ generalizedGrover M ψ₀ (α k) (β k) ψ) (c • ψ₀) = c' • ψ₀ := by
      intro ks
      induction ks with
      | nil => intro c; exact ⟨c, rfl⟩
      | cons k rest ih =>
        intro c
        simp only [List.foldl_cons, hG_inv]
        exact ih _
    rcases hfold (List.finRange l) 1 with ⟨c', hc'⟩
    rw [one_smul] at hc'
    rw [groverProcedure_eq_foldl, hc', map_smul,
      Submodule.starProjection_orthogonal_apply_eq_zero hψM, smul_zero, norm_zero]
    rw [hx0, Complex.ofReal_zero, quasiChebyshevPoly_eval_zero_odd, norm_zero]
  -- Case 2: y = 0 (ψ₀ ∈ Mᗮ, so x = 1).
  · by_cases hy0 : y = 0
    · have hv0 : v₀ = 0 := norm_eq_zero.mp hy0
      have hx1 : x = 1 := by
        have h1 : x ^ 2 = 1 := by nlinarith
        nlinarith [norm_nonneg u₀]
      have hψO : ψ₀ ∈ Mᗮ := by
        rw [hψ_decomp, hv0, add_zero]
        exact Submodule.starProjection_apply_mem Mᗮ ψ₀
      have hG_inv : ∀ (a b : ℝ) (c : ℂ),
          generalizedGrover M ψ₀ a b (c • ψ₀) =
            (Complex.exp (Complex.I * (b : ℂ)) * c) • ψ₀ := by
        intro a b c
        rw [generalizedGrover_apply, phaseShiftMarked_apply, map_smul,
          (Submodule.starProjection_apply_eq_zero_iff (K := M)).mpr hψO, smul_zero, smul_zero,
          sub_zero, phaseShiftState_apply, inner_smul_right, hψψ, mul_one]
        module
      have hfold : ∀ (ks : List (Fin l)) (c : ℂ),
          ∃ c' : ℂ, ‖c'‖ = ‖c‖ ∧
            ks.foldl (fun ψ k ↦ generalizedGrover M ψ₀ (α k) (β k) ψ) (c • ψ₀) = c' • ψ₀ := by
        intro ks
        induction ks with
        | nil => intro c; exact ⟨c, rfl, rfl⟩
        | cons k rest ih =>
          intro c
          simp only [List.foldl_cons, hG_inv]
          rcases ih (Complex.exp (Complex.I * (β k : ℂ)) * c) with ⟨c', hc'n, hc'eq⟩
          refine ⟨c', ?_, hc'eq⟩
          rw [hc'n, norm_mul, norm_exp_I_mul_real, one_mul]
      rcases hfold (List.finRange l) 1 with ⟨c', hc'n, hc'eq⟩
      rw [one_smul] at hc'eq
      rw [groverProcedure_eq_foldl, hc'eq, map_smul, Submodule.starProjection_eq_self_iff.mpr hψO,
        norm_smul, hc'n, norm_one, one_mul, hψ₀]
      rw [hx1, Complex.ofReal_one, quasiChebyshevPoly_eval_one, norm_one]
    -- Case 3: 0 < x and 0 < y; work in the orthonormal basis {|r⟩, |t⟩} of H₀.
    · have hxpos : 0 < x := lt_of_le_of_ne (norm_nonneg u₀) (Ne.symm hx0)
      have hypos : 0 < y := lt_of_le_of_ne (norm_nonneg v₀) (Ne.symm hy0)
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
      have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0
      obtain ⟨r, hr_def⟩ : ∃ r : H, r = (x : ℂ)⁻¹ • u₀ := ⟨_, rfl⟩
      obtain ⟨t, ht_def⟩ : ∃ t : H, t = (y : ℂ)⁻¹ • v₀ := ⟨_, rfl⟩
      have hrO : r ∈ Mᗮ := hr_def ▸
        Submodule.smul_mem Mᗮ _ (Submodule.starProjection_apply_mem Mᗮ ψ₀)
      have htM : t ∈ M := ht_def ▸
        Submodule.smul_mem M _ (Submodule.starProjection_apply_mem M ψ₀)
      have hr_norm : ‖r‖ = 1 := by
        rw [hr_def, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hxpos.le,
          inv_mul_cancel₀ hx0]
      have ht_norm : ‖t‖ = 1 := by
        rw [ht_def, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hypos.le,
          inv_mul_cancel₀ hy0]
      have hrr : ⟪r, r⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hr_norm]; simp
      have htt : ⟪t, t⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, ht_norm]; simp
      have hrt : ⟪r, t⟫_ℂ = 0 := by
        have := (Submodule.mem_orthogonal M r).mp hrO t htM
        rw [← inner_conj_symm, this, map_zero]
      have htr : ⟪t, r⟫_ℂ = 0 := (Submodule.mem_orthogonal M r).mp hrO t htM
      have hψ_rt : ψ₀ = (x : ℂ) • r + (y : ℂ) • t := by
        rw [hr_def, ht_def, smul_smul, smul_smul, mul_inv_cancel₀ hxC, mul_inv_cancel₀ hyC,
          one_smul, one_smul]
        exact hψ_decomp
      have hxyC : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 = 1 := by exact_mod_cast hxy_sq
      -- Compute G(a, b) on any vector u • r + v • t ∈ span{r, t}.
      have hG_rt : ∀ (a b : ℝ) (u v : ℂ),
          generalizedGrover M ψ₀ a b (u • r + v • t) =
            (Complex.exp (Complex.I * (b : ℂ)) *
              (stepA (x : ℂ) (y : ℂ) b (stepA (x : ℂ) (y : ℂ) (-a) (u, v))).1) • r +
            (Complex.exp (Complex.I * (b : ℂ)) *
              (stepA (x : ℂ) (y : ℂ) b (stepA (x : ℂ) (y : ℂ) (-a) (u, v))).2) • t := by
        intro a b u v
        have hMr : M.starProjection r = 0 :=
          (Submodule.starProjection_apply_eq_zero_iff (K := M)).mpr hrO
        have hMt : M.starProjection t = t := Submodule.starProjection_eq_self_iff.mpr htM
        have hSM : phaseShiftMarked M a (u • r + v • t) =
            u • r + (Complex.exp (Complex.I * (a : ℂ)) * v) • t := by
          rw [phaseShiftMarked_apply, map_add, map_smul, map_smul, hMr, hMt, smul_zero, zero_add]
          module
        have hinner : ⟪ψ₀, u • r + (Complex.exp (Complex.I * (a : ℂ)) * v) • t⟫_ℂ =
            (x : ℂ) * u + (y : ℂ) * (Complex.exp (Complex.I * (a : ℂ)) * v) := by
          rw [hψ_rt, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
            inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
            inner_smul_right, inner_smul_left, inner_smul_right, hrr, hrt, htr, htt]
          simp
        rw [generalizedGrover_apply, hSM, phaseShiftState_apply, hinner]
        conv_lhs => rw [hψ_rt]
        have hLHS_exp :
            u • r + (Complex.exp (Complex.I * (a : ℂ)) * v) • t -
              (1 - Complex.exp (Complex.I * (b : ℂ))) •
                (((x : ℂ) * u + (y : ℂ) * (Complex.exp (Complex.I * (a : ℂ)) * v)) •
                  ((x : ℂ) • r + (y : ℂ) • t)) =
            (u - (1 - Complex.exp (Complex.I * (b : ℂ))) *
                ((x : ℂ) * u + (y : ℂ) * (Complex.exp (Complex.I * (a : ℂ)) * v)) * (x : ℂ)) • r +
            (Complex.exp (Complex.I * (a : ℂ)) * v - (1 - Complex.exp (Complex.I * (b : ℂ))) *
                ((x : ℂ) * u + (y : ℂ) * (Complex.exp (Complex.I * (a : ℂ)) * v)) *
                (y : ℂ)) • t := by
          module
        rw [hLHS_exp]
        have hba_mul :
            Complex.exp (Complex.I * (b : ℂ)) * Complex.exp (-Complex.I * (b : ℂ)) = 1 := by
          rw [← Complex.exp_add]
          have : Complex.I * (b : ℂ) + -Complex.I * (b : ℂ) = 0 := by ring
          rw [this, Complex.exp_zero]
        have ha_neg : Complex.exp (-Complex.I * ((-a : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (a : ℂ)) := by
          congr 1; push_cast; ring
        have hc1 :
            u - (1 - Complex.exp (Complex.I * (b : ℂ))) *
                ((x : ℂ) * u + (y : ℂ) * (Complex.exp (Complex.I * (a : ℂ)) * v)) * (x : ℂ) =
            Complex.exp (Complex.I * (b : ℂ)) *
              (stepA (x : ℂ) (y : ℂ) b (stepA (x : ℂ) (y : ℂ) (-a) (u, v))).1 := by
          simp only [stepA, ha_neg]
          linear_combination
            -u * hxyC -
            (y : ℂ) * ((y : ℂ) * u - (x : ℂ) * Complex.exp (Complex.I * (a : ℂ)) * v) * hba_mul
        have hc2 :
            Complex.exp (Complex.I * (a : ℂ)) * v - (1 - Complex.exp (Complex.I * (b : ℂ))) *
                ((x : ℂ) * u + (y : ℂ) * (Complex.exp (Complex.I * (a : ℂ)) * v)) * (y : ℂ) =
            Complex.exp (Complex.I * (b : ℂ)) *
              (stepA (x : ℂ) (y : ℂ) b (stepA (x : ℂ) (y : ℂ) (-a) (u, v))).2 := by
          simp only [stepA, ha_neg]
          linear_combination
            -(Complex.exp (Complex.I * (a : ℂ)) * v) * hxyC +
            (x : ℂ) * ((y : ℂ) * u - (x : ℂ) * Complex.exp (Complex.I * (a : ℂ)) * v) * hba_mul
        rw [hc1, hc2]
      -- Track the state after the first k iterations (0 ≤ k ≤ l).
      set φ' : ℕ → ℝ := fun n ↦ if n = 0 then 0 else phaseAngle α β n - Real.pi
      have hφ'_odd : ∀ j : Fin l, φ' (2 * j.1 + 1) = -α j := by
        intro j
        simp only [φ', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, phaseAngle_odd]
        ring
      have hφ'_even : ∀ j : Fin l, φ' (2 * j.1 + 2) = β j := by
        intro j
        simp only [φ', Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
          phaseAngle_even]
        ring
      have hprefix : ∀ k : ℕ, (hk : k ≤ l) →
          ∃ θ : ℝ,
            ((List.finRange l).take k).foldl
                (fun ψ j ↦ generalizedGrover M ψ₀ (α j) (β j) ψ) ψ₀ =
              Complex.exp (Complex.I * (θ : ℂ)) •
                ((coupledAB (x : ℂ) φ' (2 * k + 1)).1 • r +
                  ((y : ℂ) * (coupledAB (x : ℂ) φ' (2 * k + 1)).2) • t) := by
        intro k
        induction k with
        | zero =>
          intro _
          refine ⟨0, ?_⟩
          simp only [List.take_zero, List.foldl_nil, zero_add, Complex.ofReal_zero,
            mul_zero, Complex.exp_zero, one_smul]
          have hc1 : (coupledAB (x : ℂ) φ' 1).1 = (x : ℂ) := by simp [coupledAB]
          have hc2 : (coupledAB (x : ℂ) φ' 1).2 = 1 := by simp [coupledAB]
          rw [hc1, hc2, mul_one]
          exact hψ_rt
        | succ k ih =>
          intro hk
          rcases ih (by omega) with ⟨θ, hθ⟩
          let j : Fin l := ⟨k, by omega⟩
          have htake : (List.finRange l).take (k + 1) = (List.finRange l).take k ++ [j] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
            simp [j]
          rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, hθ]
          refine ⟨θ + β j, ?_⟩
          rw [map_smul, hG_rt (α j) (β j)]
          have hstep1 := stepA_coupledAB (x : ℂ) (y : ℂ) hxyC φ' (2 * k + 1)
          have hstep2 := stepA_coupledAB (x : ℂ) (y : ℂ) hxyC φ' (2 * k + 2)
          rw [hφ'_odd j] at hstep1
          rw [hφ'_even j] at hstep2
          change Complex.exp (Complex.I * (θ : ℂ)) •
              ((Complex.exp (Complex.I * (β j : ℂ)) *
                  (stepA (x : ℂ) (y : ℂ) (β j)
                    (stepA (x : ℂ) (y : ℂ) (-α j)
                      ((coupledAB (x : ℂ) φ' (2 * k + 1)).1,
                        (y : ℂ) * (coupledAB (x : ℂ) φ' (2 * k + 1)).2))).1) • r +
                (Complex.exp (Complex.I * (β j : ℂ)) *
                  (stepA (x : ℂ) (y : ℂ) (β j)
                    (stepA (x : ℂ) (y : ℂ) (-α j)
                      ((coupledAB (x : ℂ) φ' (2 * k + 1)).1,
                        (y : ℂ) * (coupledAB (x : ℂ) φ' (2 * k + 1)).2))).2) • t) = _
          rw [hstep1, hstep2]
          have hidx : 2 * (k + 1) + 1 = 2 * k + 2 + 1 := by omega
          rw [hidx, Complex.ofReal_add, mul_add, Complex.exp_add]
          module
      rcases hprefix l le_rfl with ⟨θ, hθ⟩
      have htake_all : (List.finRange l).take l = List.finRange l := by
        rw [List.take_of_length_le (by simp)]
      rw [htake_all] at hθ
      rw [groverProcedure_eq_foldl, hθ, map_smul, map_add, map_smul, map_smul,
        Submodule.starProjection_eq_self_iff.mpr hrO,
        Submodule.starProjection_orthogonal_apply_eq_zero htM, smul_zero, add_zero,
        norm_smul, norm_smul, norm_exp_I_mul_real, hr_norm, one_mul, mul_one]
      rw [coupledAB_fst_eq_quasiChebyshevPoly]

/-! ### Section 3.3: Angle Schedule, Explicit Success Amplitude, and Theorem 1 -/

/-- Matching the angle schedule of Theorem 1 with the quasi-Chebyshev angles
(Eq. `eq:para_setting_2` of `arXiv:2403.02057`): for $w \in (0, 1)$, $\gamma = \sqrt{1 - w^2}$,
and $1 \le n \le 2l$,
`phaseAngle (fixedPointAlpha l w) (fixedPointBeta l w) n = quasiChebyshevAngle l γ n`. -/
theorem phaseAngle_fixedPoint_eq (l : ℕ) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2 * l) :
    phaseAngle (fixedPointAlpha l w) (fixedPointBeta l w) n =
      quasiChebyshevAngle l (Real.sqrt (1 - w ^ 2)) n := by
  have hγ_sq : Real.sqrt (1 - w ^ 2) ^ 2 = 1 - w ^ 2 := Real.sq_sqrt (by nlinarith)
  have hw_sqrt : Real.sqrt (1 - Real.sqrt (1 - w ^ 2) ^ 2) = w := by
    rw [hγ_sq]
    have : 1 - (1 - w ^ 2) = w ^ 2 := by ring
    rw [this, Real.sqrt_sq hw0.le]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- Even index n = 2 * k (k ≥ 1, k ≤ l), so n = 2 * (k - 1) + 2.
    have hk1 : 1 ≤ k := by omega
    have hkl : k - 1 < l := by omega
    have hn_eq : n = 2 * (k - 1) + 2 := by omega
    let kf : Fin l := ⟨k - 1, hkl⟩
    rw [hn_eq, phaseAngle_even (k := kf), fixedPointBeta_eq, neg_two_mul_arccot_add_pi,
      quasiChebyshevAngle_eq, scaledTan_eq, hw_sqrt]
  · -- Odd index n = 2 * k + 1 (k < l).
    have hkl : k < l := by omega
    let kf : Fin l := ⟨k, hkl⟩
    rw [hk, phaseAngle_odd (k := kf), fixedPointAlpha_eq, pi_sub_two_mul_arccot,
      quasiChebyshevAngle_eq, scaledTan_eq, hw_sqrt]

/-- Explicit formula for the success amplitude $P(\lambda) = \|\Pi_M |\psi_l\rangle\|$ in terms of
the initial marked amplitude $\lambda = \|\Pi_M |\psi_0\rangle\|$ (`arXiv:2403.02057`,
Eq. `eq:P_lambda`):
$$\|\Pi_M |\psi_l\rangle\| =
  \sqrt{1 - \frac{T_L(\sqrt{1 - \lambda^2} / \sqrt{1 - w^2})^2}{T_L(1 / \sqrt{1 - w^2})^2}}.$$ -/
theorem fixed_point_success_amplitude {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (M : Submodule ℂ H) [M.HasOrthogonalProjection]
    {ψ₀ : H} (hψ₀ : ‖ψ₀‖ = 1) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (l : ℕ) :
    ‖M.starProjection (groverProcedure M ψ₀ (fixedPointAlpha l w) (fixedPointBeta l w))‖ =
      Real.sqrt (1 -
        ((Polynomial.Chebyshev.T ℝ (2 * l + 1 : ℤ)).eval
          (Real.sqrt (1 - ‖M.starProjection ψ₀‖ ^ 2) / Real.sqrt (1 - w ^ 2))) ^ 2 /
        ((Polynomial.Chebyshev.T ℝ (2 * l + 1 : ℤ)).eval (1 / Real.sqrt (1 - w ^ 2))) ^ 2) := by
  set γ : ℝ := Real.sqrt (1 - w ^ 2)
  have hγ0 : 0 < γ := Real.sqrt_pos.mpr (by nlinarith)
  have hγ1 : γ ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by nlinarith)
  set ψl : H := groverProcedure M ψ₀ (fixedPointAlpha l w) (fixedPointBeta l w)
  have hψl_norm : ‖ψl‖ = 1 := norm_groverProcedure M hψ₀ _ _
  have hpyth0 := Submodule.norm_sq_eq_add_norm_sq_starProjection ψ₀ M
  rw [hψ₀, one_pow] at hpyth0
  have hx_eq : ‖Mᗮ.starProjection ψ₀‖ = Real.sqrt (1 - ‖M.starProjection ψ₀‖ ^ 2) := by
    have hsq : ‖Mᗮ.starProjection ψ₀‖ ^ 2 = 1 - ‖M.starProjection ψ₀‖ ^ 2 := by linarith
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hfail : ‖Mᗮ.starProjection ψl‖ =
      |(Polynomial.Chebyshev.T ℝ (2 * l + 1 : ℤ)).eval (‖Mᗮ.starProjection ψ₀‖ / γ) /
        (Polynomial.Chebyshev.T ℝ (2 * l + 1 : ℤ)).eval (1 / γ)| := by
    rw [failure_amplitude_eq_norm_quasiChebyshev M hψ₀]
    rw [quasiChebyshevPoly_congr (ψ := quasiChebyshevAngle l γ)
      (fun k hk1 hk2 ↦ phaseAngle_fixedPoint_eq l hw0 hw1 hk1 (by omega))]
    rw [quasiChebyshevPoly_eval_real l hγ0 hγ1, Complex.norm_real, Real.norm_eq_abs]
  have hpythl := Submodule.norm_sq_eq_add_norm_sq_starProjection ψl M
  rw [hψl_norm, one_pow] at hpythl
  have hsucc_sq : ‖M.starProjection ψl‖ ^ 2 = 1 - ‖Mᗮ.starProjection ψl‖ ^ 2 := by linarith
  rw [← Real.sqrt_sq (norm_nonneg (M.starProjection ψl)), hsucc_sq, hfail, sq_abs, div_pow, hx_eq]

/-- Elementary calculus inequality $\ln\left(\frac{1 + w}{1 - w}\right) \ge 2w$ for $w \in [0, 1)$
(`arXiv:2403.02057`, Section 3.3). -/
theorem two_mul_le_log_one_add_div_one_sub {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    2 * w ≤ Real.log ((1 + w) / (1 - w)) := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt f ((1 + t)⁻¹ - (-1) / (1 - t) - 2) t := by
    intro t ht
    have h1p : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    have h1m : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t :=
      ((hasDerivAt_id t).const_add 1).log h1p
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((-1) / (1 - t)) t := by
      have hsub : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      exact hsub.log h1m
    have hd3 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hsub12 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x) - Real.log (1 - x))
        (1 / (1 + t) - (-1) / (1 - t)) t := hd1.sub hd2
    have hsub123 : HasDerivAt f (1 / (1 + t) - (-1) / (1 - t) - 2) t := hsub12.sub hd3
    simpa only [one_div] using hsub123
  have hcont : ContinuousOn f (Set.Ico 0 1) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Ico (0 : ℝ) 1)) := by
    intro t ht
    rw [interior_Ico] at ht
    exact (hderiv t (Set.Ioo_subset_Ico_self ht)).differentiableAt.differentiableWithinAt
  have hderiv_nn : ∀ t ∈ interior (Set.Ico (0 : ℝ) 1), 0 ≤ deriv f t := by
    intro t ht
    rw [interior_Ico] at ht
    rw [(hderiv t (Set.Ioo_subset_Ico_self ht)).deriv]
    have h1p : (0 : ℝ) < 1 + t := by linarith [ht.1]
    have h1m : (0 : ℝ) < 1 - t := by linarith [ht.2]
    have heq : (1 + t)⁻¹ - (-1) / (1 - t) - 2 = 2 * t ^ 2 / ((1 + t) * (1 - t)) := by
      field_simp [h1p.ne', h1m.ne']
      ring
    rw [heq]
    positivity
  have hmono : MonotoneOn f (Set.Ico 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hcont hdiff hderiv_nn
  have hf0 : f 0 = 0 := by simp [f]
  have hfw : 0 ≤ f w := by
    rw [← hf0]
    exact hmono (by simp) ⟨hw0, hw1⟩ hw0
  have hlog_div : Real.log ((1 + w) / (1 - w)) = Real.log (1 + w) - Real.log (1 - w) :=
    Real.log_div (by linarith) (by linarith)
  rw [hlog_div]
  dsimp only [f] at hfw
  linarith

/-- Hyperbolic bound $1 / T_{2l+1}(1 / \sqrt{1 - w^2}) \le \delta$ under
$l \ge \ln(2/\delta) / (2w)$ (`arXiv:2403.02057`, Eqs. `eq:L_RHS`–(24)). -/
theorem inv_chebyshevT_le_delta {w δ : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {l : ℕ} (hl : Real.log (2 / δ) / (2 * w) ≤ l) :
    1 / (Polynomial.Chebyshev.T ℝ (2 * l + 1 : ℤ)).eval (1 / Real.sqrt (1 - w ^ 2)) ≤ δ := by
  set γ : ℝ := Real.sqrt (1 - w ^ 2)
  have h1w2_pos : 0 < 1 - w ^ 2 := by nlinarith
  have hγ0 : 0 < γ := Real.sqrt_pos.mpr h1w2_pos
  have hγ_sq : γ ^ 2 = 1 - w ^ 2 := Real.sq_sqrt h1w2_pos.le
  have hγ_lt1 : γ < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt h1w2_pos.le (by nlinarith)
  have h1γ_ge1 : 1 ≤ 1 / γ := (one_le_div hγ0).mpr hγ_lt1.le
  have h1δ_ge1 : 1 ≤ 1 / δ := (one_le_div hδ0).mpr hδ1.le
  -- Bound arcosh(1/δ) ≤ log(2/δ).
  have harcosh_δ : Real.arcosh (1 / δ) ≤ Real.log (2 / δ) := by
    rw [← Real.log_exp (Real.arcosh (1 / δ)), Real.exp_arcosh h1δ_ge1]
    have hsq_le : Real.sqrt ((1 / δ) ^ 2 - 1) ≤ 1 / δ := by
      have hsub : (1 / δ) ^ 2 - 1 ≤ (1 / δ) ^ 2 := by linarith
      calc Real.sqrt ((1 / δ) ^ 2 - 1) ≤ Real.sqrt ((1 / δ) ^ 2) := Real.sqrt_le_sqrt hsub
        _ = 1 / δ := Real.sqrt_sq (by positivity)
    have hpos : 0 < 1 / δ + Real.sqrt ((1 / δ) ^ 2 - 1) := by positivity
    have hle2 : 1 / δ + Real.sqrt ((1 / δ) ^ 2 - 1) ≤ 2 / δ := by
      calc 1 / δ + Real.sqrt ((1 / δ) ^ 2 - 1) ≤ 1 / δ + 1 / δ := by linarith
        _ = 2 / δ := by ring
    exact Real.log_le_log hpos hle2
  -- Bound w ≤ arcosh(1/γ).
  have harcosh_γ : w ≤ Real.arcosh (1 / γ) := by
    rw [← Real.log_exp (Real.arcosh (1 / γ)), Real.exp_arcosh h1γ_ge1]
    have hsqrt_eq : Real.sqrt ((1 / γ) ^ 2 - 1) = w / γ := by
      have hsub : (1 / γ) ^ 2 - 1 = (w / γ) ^ 2 := by
        field_simp [hγ0.ne']
        linarith [hγ_sq]
      rw [hsub, Real.sqrt_sq (by positivity)]
    rw [hsqrt_eq]
    have hsum_eq : 1 / γ + w / γ = Real.sqrt ((1 + w) / (1 - w)) := by
      have h1m : 0 < 1 - w := by linarith
      have h1p : 0 < 1 + w := by linarith
      have hsq : ((1 / γ + w / γ) : ℝ) ^ 2 = (1 + w) / (1 - w) := by
        have h1 : 1 / γ + w / γ = (1 + w) / γ := by ring
        rw [h1, div_pow, hγ_sq]
        have hfac : 1 - w ^ 2 = (1 + w) * (1 - w) := by ring
        rw [hfac]
        field_simp [h1p.ne', h1m.ne']
      rw [← hsq, Real.sqrt_sq (by positivity)]
    rw [hsum_eq, Real.log_sqrt (by positivity)]
    linarith [two_mul_le_log_one_add_div_one_sub hw0.le hw1]
  -- Combine into (2*l + 1) * arcosh(1/γ) ≥ arcosh(1/δ).
  have hL_ge : Real.log (2 / δ) / w ≤ (2 * (l : ℝ) + 1) := by
    have h2l : Real.log (2 / δ) / w ≤ 2 * (l : ℝ) := by
      rw [div_le_iff₀ hw0]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * w)] at hl
      linarith
    linarith
  have hmul_ge : Real.arcosh (1 / δ) ≤ (2 * (l : ℝ) + 1) * Real.arcosh (1 / γ) := by
    have hL_pos : 0 ≤ (2 * (l : ℝ) + 1) := by positivity
    calc Real.arcosh (1 / δ) ≤ Real.log (2 / δ) := harcosh_δ
      _ = (Real.log (2 / δ) / w) * w := by field_simp [hw0.ne']
      _ ≤ (2 * (l : ℝ) + 1) * w := mul_le_mul_of_nonneg_right hL_ge hw0.le
      _ ≤ (2 * (l : ℝ) + 1) * Real.arcosh (1 / γ) :=
          mul_le_mul_of_nonneg_left harcosh_γ hL_pos
  -- Apply cosh monotonicity and T_L(cosh u) = cosh(L * u).
  have hT_eq : (Polynomial.Chebyshev.T ℝ (2 * l + 1 : ℤ)).eval (1 / γ) =
      Real.cosh ((2 * (l : ℝ) + 1) * Real.arcosh (1 / γ)) := by
    conv_lhs => rw [← Real.cosh_arcosh h1γ_ge1]
    rw [Polynomial.Chebyshev.T_real_cosh]
    push_cast
    rfl
  have hT_ge : 1 / δ ≤ (Polynomial.Chebyshev.T ℝ (2 * l + 1 : ℤ)).eval (1 / γ) := by
    rw [hT_eq, ← Real.cosh_arcosh h1δ_ge1]
    have hnn1 : 0 ≤ Real.arcosh (1 / δ) := Real.arcosh_nonneg h1δ_ge1
    have hnn2 : 0 ≤ (2 * (l : ℝ) + 1) * Real.arcosh (1 / γ) :=
      mul_nonneg (by positivity) (Real.arcosh_nonneg h1γ_ge1)
    exact (Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]; exact hmul_ge))
  have hT_pos : 0 < (Polynomial.Chebyshev.T ℝ (2 * l + 1 : ℤ)).eval (1 / γ) :=
    lt_of_lt_of_le (by positivity) hT_ge
  rw [div_le_iff₀ hT_pos]
  rw [div_le_iff₀ hδ0] at hT_ge
  linarith

/-- Theorem 1 (`thm:main`, Yoder–Low–Chuang 2014) of `arXiv:2403.02057`:
for any $w \in (0, 1)$, $\delta \in (0, 1)$, and iteration count $l \ge \ln(2/\delta) / (2w)$,
applying the fixed-point quantum search procedure
$|\psi_l\rangle = G(\alpha_l, \beta_l) \cdots G(\alpha_1, \beta_1) |\psi_0\rangle$ with
$\alpha_k = 2\,\mathrm{arccot}(w \tan(\frac{2k-1}{2l+1}\pi))$ and
$\beta_k = -2\,\mathrm{arccot}(w \tan(\frac{2k}{2l+1}\pi))$ guarantees
$\|\Pi_M |\psi_l\rangle\| \ge \sqrt{1 - \delta^2}$ whenever $\|\Pi_M |\psi_0\rangle\| \ge w$. -/
theorem fixed_point_quantum_search {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (M : Submodule ℂ H) [M.HasOrthogonalProjection]
    {ψ₀ : H} (hψ₀ : ‖ψ₀‖ = 1) {w δ : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {l : ℕ} (hl : Real.log (2 / δ) / (2 * w) ≤ l)
    (hinit : w ≤ ‖M.starProjection ψ₀‖) :
    Real.sqrt (1 - δ ^ 2) ≤
      ‖M.starProjection (groverProcedure M ψ₀ (fixedPointAlpha l w) (fixedPointBeta l w))‖ := by
  set γ : ℝ := Real.sqrt (1 - w ^ 2)
  have hγ0 : 0 < γ := Real.sqrt_pos.mpr (by nlinarith)
  have hγ1 : γ ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by nlinarith)
  set ψl : H := groverProcedure M ψ₀ (fixedPointAlpha l w) (fixedPointBeta l w)
  have hpyth0 := Submodule.norm_sq_eq_add_norm_sq_starProjection ψ₀ M
  rw [hψ₀, one_pow] at hpyth0
  have hx_le_γ : ‖Mᗮ.starProjection ψ₀‖ ≤ γ := by
    have hsq : ‖Mᗮ.starProjection ψ₀‖ ^ 2 ≤ 1 - w ^ 2 := by
      have : w ^ 2 ≤ ‖M.starProjection ψ₀‖ ^ 2 := by nlinarith [norm_nonneg (M.starProjection ψ₀)]
      linarith
    calc ‖Mᗮ.starProjection ψ₀‖ = Real.sqrt (‖Mᗮ.starProjection ψ₀‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (1 - w ^ 2) := Real.sqrt_le_sqrt hsq
  have habs_ratio : |‖Mᗮ.starProjection ψ₀‖ / γ| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hγ0.le), div_le_one hγ0]
    exact hx_le_γ
  have hT_bound :
      |(Polynomial.Chebyshev.T ℝ (2 * l + 1 : ℤ)).eval (‖Mᗮ.starProjection ψ₀‖ / γ)| ≤ 1 :=
    Polynomial.Chebyshev.abs_eval_T_real_le_one (2 * l + 1 : ℤ) habs_ratio
  have hT1_ge1 : 1 ≤ (Polynomial.Chebyshev.T ℝ (2 * l + 1 : ℤ)).eval (1 / γ) :=
    Polynomial.Chebyshev.one_le_eval_T_real (2 * l + 1 : ℤ) ((one_le_div hγ0).mpr hγ1)
  have hT1_pos : 0 < (Polynomial.Chebyshev.T ℝ (2 * l + 1 : ℤ)).eval (1 / γ) := by linarith
  have hinv_le : 1 / (Polynomial.Chebyshev.T ℝ (2 * l + 1 : ℤ)).eval (1 / γ) ≤ δ :=
    inv_chebyshevT_le_delta hw0 hw1 hδ0 hδ1 hl
  have hfail_le : ‖Mᗮ.starProjection ψl‖ ≤ δ := by
    rw [failure_amplitude_eq_norm_quasiChebyshev M hψ₀]
    rw [quasiChebyshevPoly_congr (ψ := quasiChebyshevAngle l γ)
      (fun k hk1 hk2 ↦ phaseAngle_fixedPoint_eq l hw0 hw1 hk1 (by omega))]
    rw [quasiChebyshevPoly_eval_real l hγ0 hγ1, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_of_pos hT1_pos]
    calc |(Polynomial.Chebyshev.T ℝ (2 * l + 1 : ℤ)).eval (‖Mᗮ.starProjection ψ₀‖ / γ)| /
          (Polynomial.Chebyshev.T ℝ (2 * l + 1 : ℤ)).eval (1 / γ)
        ≤ 1 / (Polynomial.Chebyshev.T ℝ (2 * l + 1 : ℤ)).eval (1 / γ) :=
          div_le_div_of_nonneg_right hT_bound hT1_pos.le
      _ ≤ δ := hinv_le
  have hpythl := Submodule.norm_sq_eq_add_norm_sq_starProjection ψl M
  rw [norm_groverProcedure M hψ₀, one_pow] at hpythl
  have hsucc_sq : 1 - δ ^ 2 ≤ ‖M.starProjection ψl‖ ^ 2 := by
    have : ‖Mᗮ.starProjection ψl‖ ^ 2 ≤ δ ^ 2 := by
      nlinarith [norm_nonneg (Mᗮ.starProjection ψl)]
    linarith
  calc Real.sqrt (1 - δ ^ 2) ≤ Real.sqrt (‖M.starProjection ψl‖ ^ 2) := Real.sqrt_le_sqrt hsucc_sq
    _ = ‖M.starProjection ψl‖ := Real.sqrt_sq (norm_nonneg _)

/-- Concrete specialization of Theorem 1 to a finite-dimensional computational basis Hilbert space
`EuclideanSpace ℂ ι` with marked basis subset `S : Finset ι`. -/
theorem fixed_point_quantum_search_euclidean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) {ψ₀ : EuclideanSpace ℂ ι} (hψ₀ : ‖ψ₀‖ = 1)
    {w δ : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {l : ℕ} (hl : Real.log (2 / δ) / (2 * w) ≤ l)
    (hinit : w ≤ ‖(markedSubspace S).starProjection ψ₀‖) :
    Real.sqrt (1 - δ ^ 2) ≤
      ‖(markedSubspace S).starProjection
        (groverProcedure (markedSubspace S) ψ₀ (fixedPointAlpha l w) (fixedPointBeta l w))‖ :=
  fixed_point_quantum_search (markedSubspace S) hψ₀ hw0 hw1 hδ0 hδ1 hl hinit

/-- Intended-domain joint non-vacuity witness for Theorem 1 (`fixed_point_quantum_search`):
on the 2-qubit space `EuclideanSpace ℂ (Fin 4)` with 1 marked state `S = {0}` and uniform initial
superposition $|\psi_0\rangle = \frac{1}{2} \sum_{i=0}^3 |i\rangle$, the parameters
$w = 1/2$, $\delta = 1/2$, $l = 2$ jointly satisfy every hypothesis of Theorem 1 and yield
$\|\Pi_M |\psi_2\rangle\| \ge \sqrt{3}/2$. -/
theorem fixed_point_quantum_search_nonvacuous :
    ∃ (ψ₀ : EuclideanSpace ℂ (Fin 4)),
      ‖ψ₀‖ = 1 ∧
      (1 / 2 : ℝ) ≤ ‖(markedSubspace ({0} : Finset (Fin 4))).starProjection ψ₀‖ ∧
      Real.log (2 / (1 / 2 : ℝ)) / (2 * (1 / 2 : ℝ)) ≤ (2 : ℕ) ∧
      Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) ≤
        ‖(markedSubspace ({0} : Finset (Fin 4))).starProjection
          (groverProcedure (markedSubspace ({0} : Finset (Fin 4))) ψ₀
            (fixedPointAlpha 2 (1 / 2)) (fixedPointBeta 2 (1 / 2)))‖ := by
  let ψ₀ : EuclideanSpace ℂ (Fin 4) :=
    (1 / 2 : ℂ) • ∑ i : Fin 4, EuclideanSpace.single i (1 : ℂ)
  have hψ₀_apply : ∀ i : Fin 4, ψ₀ i = (1 / 2 : ℂ) := by
    intro i
    simp [ψ₀, Finset.sum_apply]
  have hψ₀_norm : ‖ψ₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 4, ‖ψ₀ i‖ ^ 2 = 1 := by
      simp only [hψ₀_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [hsum, Real.sqrt_one]
  have hproj_norm : ‖(markedSubspace ({0} : Finset (Fin 4))).starProjection ψ₀‖ = 1 / 2 := by
    rw [starProjection_markedSubspace, Finset.sum_singleton, EuclideanSpace.inner_single_left]
    simp only [map_one, one_mul, hψ₀_apply, norm_smul, PiLp.norm_single, norm_one, mul_one]
    norm_num
  have hlog_le : Real.log (2 / (1 / 2 : ℝ)) / (2 * (1 / 2 : ℝ)) ≤ (2 : ℕ) := by
    have hsimp : (2 / (1 / 2 : ℝ)) = 4 := by norm_num
    have hden : (2 * (1 / 2 : ℝ)) = 1 := by norm_num
    rw [hsimp, hden, div_one]
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4le : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    have := Real.log_le_log (by norm_num) h4le
    rwa [Real.log_exp] at this
  refine ⟨ψ₀, hψ₀_norm, hproj_norm.ge, hlog_le, ?_⟩
  exact fixed_point_quantum_search_euclidean ({0} : Finset (Fin 4)) hψ₀_norm
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlog_le hproj_norm.ge

end Papers.arxiv_2403_02057
