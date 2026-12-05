module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Blaschke, T. Romańczukiewicz, K.
   Sławińska, A. Wereszczyński, "Oscillons from $Q$-balls through renormalization",
   arXiv:2410.24109 (v1), https://arxiv.org/abs/2410.24109v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_24109.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Perturbative RGPE Expansion, Order 1–3 Solutions, and Secular Equation

Formalization of the small-amplitude perturbative hierarchy for (1+1)-dimensional scalar field
theories from F. Blaschke, T. Romańczukiewicz, K. Sławińska, and A. Wereszczyński,
*Oscillons from $Q$-balls through renormalization* (`arXiv:2410.24109v1`), under standard Lean
axioms.

## Main declarations

* `deriv_sub_cubicQuadPotentialDeriv_isBigO`: $\mathcal{O}(x^4)$ Taylor remainder matching any
  $C^5$ potential derivative $V'$ at $\phi = 0$ to `cubicQuadPotentialDeriv`.
* `perturbativeAnsatz`, `kleinGordonOp_perturbativeAnsatz`, `perturbative_cubicQuad_residual`,
  `perturbative_cubicQuad_residual_isBigO`, `perturbative_general_potential_residual_isBigO`:
  three-term small-amplitude ansatz and $\mathcal{O}(\varepsilon^4)$ residual bounds for both
  truncated cubic-quartic potentials and general $C^5$ potentials around $\phi = 0$.
* `phiOne`, `phiTwo`, `phiThree`, `IsSecularTerm`, `isSecularTerm_iff`,
  `secularTerm_linear_witness`, `secularTerm_quad_witness`, `kleinGordonOp_phiOne`,
  `kleinGordonOp_phiTwo`, `kleinGordonOp_phiThree`: order 1–3 solutions and secular PDE
  characterization with explicit linear and quadratic witnesses.
* `bareSolution`, `bareSolution_eq`, `bareSolution_cubicQuad_residual_isBigO`: bare third-order
  perturbative expansion and its $\mathcal{O}(\varepsilon^4)$ PDE residual bound.

## Source correspondence

* `RG_oscillon_short_v8.tex` Section III (`\label{sec:III}`,
  lines 223–285): Eqs. (1)–(8), perturbative expansion, secular equation, and bare solution.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_24109

open Complex Filter Function Set Topology
open scoped ContDiff

/-! ### Helper Lemmas -/

private lemma exists_isOpen_contDiffOn_of_contDiffAt {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} {x : X} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) :
    ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ ContDiffOn ℝ n f U := by
  have h := (contDiffWithinAt_iff_contDiffOn_nhds (s := Set.univ)
    (by simp : (n : WithTop ℕ∞) ≠ ∞)).mp hf.contDiffWithinAt
  rcases h with ⟨u, hu_mem, hu_cd⟩
  rw [insert_eq_of_mem (mem_univ x), nhdsWithin_univ, mem_nhds_iff] at hu_mem
  rcases hu_mem with ⟨U, hU_sub, hU_open, hxU⟩
  exact ⟨U, hxU, hU_open, hu_cd.mono hU_sub⟩

private lemma normSq_eq_mul_conj (z : ℂ) :
    ((Complex.normSq z : ℝ) : ℂ) = z * starRingEnd ℂ z := by
  rw [Complex.mul_conj]

private lemma contDiff_charPhase (Q m : ℝ) :
    ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦
      Complex.exp (Complex.I * (m : ℂ) * ((charCoord Q q).1 : ℂ))) :=
  (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp (contDiff_charCoord Q)))).cexp

private lemma contDiff_twoRe {n : WithTop ℕ∞} {ψ : ℝ × ℝ → ℂ} (hψ : ContDiff ℝ n ψ) :
    ContDiff ℝ n (twoRe ψ) := by
  have hfun : twoRe ψ = fun q ↦ 2 * (ψ q).re := funext (twoRe_def ψ)
  rw [hfun]
  exact contDiff_const.mul (Complex.reCLM.contDiff.comp hψ)

private lemma isBigO_const_one {E : Type*} [NormedAddCommGroup E] {α : Type*} {l : Filter α}
    (c : E) : (fun _ : α ↦ c) =O[l] fun _ : α ↦ (1 : ℝ) :=
  Asymptotics.isBigO_const_const c one_ne_zero l

private lemma isBigO_pow_of_isBigO {E : Type*} [NormedField E] {u : ℝ → E} {k : ℕ}
    (hu : u =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε) :
    (fun ε ↦ u ε ^ k) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ k := by
  simpa using hu.pow k

/-- Fourth-order Taylor remainder comparing `deriv V` against `cubicQuadPotentialDeriv a₃ a₄`
around `0` for any `C^5` potential `V` satisfying `V'(0) = 0`, `V''(0) = 1`, `V'''(0) = -2 * a₃`,
and `V''''(0) = -6 * a₄`. -/
theorem deriv_sub_cubicQuadPotentialDeriv_isBigO {a₃ a₄ : ℝ} {V : ℝ → ℝ}
    (hV : ContDiffAt ℝ 5 V 0) (hV1 : deriv V 0 = 0) (hV2 : iteratedDeriv 2 V 0 = 1)
    (hV3 : iteratedDeriv 3 V 0 = -2 * a₃) (hV4 : iteratedDeriv 4 V 0 = -6 * a₄) :
    (fun x ↦ deriv V x - cubicQuadPotentialDeriv a₃ a₄ x) =O[𝓝 (0 : ℝ)] fun x ↦ x ^ 4 := by
  have hdV : ContDiffAt ℝ 4 (deriv V) 0 := hV.derivWithin (by norm_num)
  obtain ⟨u, hu_mem, hu_open, hu_cd⟩ := exists_isOpen_contDiffOn_of_contDiffAt hdV
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hu_open 0 hu_mem
  let s : Set ℝ := Ioo (-δ) δ
  have hs_open : IsOpen s := isOpen_Ioo
  have hs_mem : (0 : ℝ) ∈ s := ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩
  have hcd_s : ContDiffOn ℝ 4 (deriv V) s := hu_cd.mono fun x hx ↦
    hδ_sub (by simpa [Metric.mem_ball, dist_zero_right] using abs_lt.mpr (mem_Ioo.mp hx))
  have h_little := taylor_isLittleO (convex_Ioo (-δ) δ) hs_mem hcd_s
  rw [nhdsWithin_eq_nhds.mpr (hs_open.mem_nhds hs_mem)] at h_little
  have h_big1 : (fun x ↦ deriv V x - taylorWithinEval (deriv V) 4 s 0 x) =O[𝓝 (0 : ℝ)]
      fun x ↦ x ^ 4 := by simpa using h_little.isBigO
  have h_iter : ∀ k : ℕ, iteratedDerivWithin k (deriv V) s 0 = iteratedDeriv (k + 1) V 0 :=
    fun k ↦ by rw [iteratedDerivWithin_of_isOpen hs_open hs_mem, ← iteratedDeriv_succ']
  have h_poly : ∀ x : ℝ, taylorWithinEval (deriv V) 3 s 0 x =
      cubicQuadPotentialDeriv a₃ a₄ x := by
    intro x
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, sub_zero,
      h_iter, Nat.reduceAdd, Nat.factorial, Nat.cast_mul, Nat.cast_one, smul_eq_mul,
      iteratedDeriv_one]
    rw [hV1, hV2, hV3, hV4, cubicQuadPotentialDeriv_def]; ring
  have h_big2 : (fun x ↦
      (((4 : ℝ) * (Nat.factorial 3 : ℝ))⁻¹ * iteratedDerivWithin 4 (deriv V) s 0) * x ^ 4) =O[𝓝 0]
      fun x ↦ x ^ 4 :=
    ((isBigO_const_one _).mul (Asymptotics.isBigO_refl _ _)).congr_right fun _ ↦ by simp
  refine (h_big1.add h_big2).congr_left fun x ↦ ?_
  rw [taylorWithinEval_succ, h_poly x]
  simp only [Nat.cast_ofNat, smul_eq_mul]; ring

/-! ### 1. Perturbative Ansatz and PDE Hierarchy -/

section PerturbativeHierarchy

/-- Three-term small-amplitude perturbative ansatz
`φ(p) = ε * φ₁(p) + ε ^ 2 * φ₂(p) + ε ^ 3 * φ₃(p)`. -/
def perturbativeAnsatz (φ₁ φ₂ φ₃ : ℝ × ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  ε * φ₁ p + ε ^ 2 * φ₂ p + ε ^ 3 * φ₃ p

/-- Definitional unfolding of `perturbativeAnsatz`. -/
theorem perturbativeAnsatz_def (φ₁ φ₂ φ₃ : ℝ × ℝ → ℝ) (ε : ℝ) :
    perturbativeAnsatz φ₁ φ₂ φ₃ ε = fun p ↦ ε * φ₁ p + ε ^ 2 * φ₂ p + ε ^ 3 * φ₃ p := by rfl

/-- Pointwise evaluation formula for `perturbativeAnsatz`. -/
@[simp]
theorem perturbativeAnsatz_apply (φ₁ φ₂ φ₃ : ℝ × ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) :
    perturbativeAnsatz φ₁ φ₂ φ₃ ε p = ε * φ₁ p + ε ^ 2 * φ₂ p + ε ^ 3 * φ₃ p := by rfl

/-- Pointwise `C^n` regularity of `perturbativeAnsatz`. -/
theorem contDiffAt_perturbativeAnsatz {n : WithTop ℕ∞} {φ₁ φ₂ φ₃ : ℝ × ℝ → ℝ} {ε : ℝ}
    {p : ℝ × ℝ} (h₁ : ContDiffAt ℝ n φ₁ p) (h₂ : ContDiffAt ℝ n φ₂ p)
    (h₃ : ContDiffAt ℝ n φ₃ p) :
    ContDiffAt ℝ n (perturbativeAnsatz φ₁ φ₂ φ₃ ε) p := by
  rw [perturbativeAnsatz_def]
  exact ((contDiffAt_const.mul h₁).add (contDiffAt_const.mul h₂)).add (contDiffAt_const.mul h₃)

/-- `C^n` regularity of `perturbativeAnsatz` on a set `Ω`. -/
theorem contDiffOn_perturbativeAnsatz {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {φ₁ φ₂ φ₃ : ℝ × ℝ → ℝ} {ε : ℝ} (h₁ : ContDiffOn ℝ n φ₁ Ω) (h₂ : ContDiffOn ℝ n φ₂ Ω)
    (h₃ : ContDiffOn ℝ n φ₃ Ω) :
    ContDiffOn ℝ n (perturbativeAnsatz φ₁ φ₂ φ₃ ε) Ω := by
  rw [perturbativeAnsatz_def]
  exact ((contDiffOn_const.mul h₁).add (contDiffOn_const.mul h₂)).add (contDiffOn_const.mul h₃)

/-- Linearity of `kleinGordonOp` applied to `perturbativeAnsatz`. -/
theorem kleinGordonOp_perturbativeAnsatz {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {φ₁ φ₂ φ₃ : ℝ × ℝ → ℝ} (hφ₁ : ContDiffOn ℝ 2 φ₁ Ω) (hφ₂ : ContDiffOn ℝ 2 φ₂ Ω)
    (hφ₃ : ContDiffOn ℝ 2 φ₃ Ω) (ε : ℝ) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    kleinGordonOp (perturbativeAnsatz φ₁ φ₂ φ₃ ε) p =
      ε * kleinGordonOp φ₁ p + ε ^ 2 * kleinGordonOp φ₂ p + ε ^ 3 * kleinGordonOp φ₃ p := by
  rw [perturbativeAnsatz_def]
  have h12 : ContDiffOn ℝ 2 (fun q ↦ ε * φ₁ q + ε ^ 2 * φ₂ q) Ω :=
    (contDiffOn_const.mul hφ₁).add (contDiffOn_const.mul hφ₂)
  rw [kleinGordonOp_add hΩ h12 (contDiffOn_const.mul hφ₃) hp,
    kleinGordonOp_add hΩ (contDiffOn_const.mul hφ₁) (contDiffOn_const.mul hφ₂) hp]
  have hs1 : (fun q ↦ ε * φ₁ q) = fun q ↦ ε • φ₁ q := funext fun q ↦ (smul_eq_mul _ _).symm
  have hs2 : (fun q ↦ ε ^ 2 * φ₂ q) = fun q ↦ (ε ^ 2) • φ₂ q :=
    funext fun q ↦ (smul_eq_mul _ _).symm
  have hs3 : (fun q ↦ ε ^ 3 * φ₃ q) = fun q ↦ (ε ^ 3) • φ₃ q :=
    funext fun q ↦ (smul_eq_mul _ _).symm
  rw [hs1, hs2, hs3, kleinGordonOp_const_smul, kleinGordonOp_const_smul, kleinGordonOp_const_smul]
  simp only [smul_eq_mul]

/-- Exact polynomial residual identity for the perturbative hierarchy on the truncated
cubic-quartic potential: terms of order `ε`, `ε ^ 2`, and `ε ^ 3` cancel identically. -/
theorem perturbative_cubicQuad_residual {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {p : ℝ × ℝ}
    (hp : p ∈ Ω) {φ₁ φ₂ φ₃ : ℝ × ℝ → ℝ} (hφ₁ : ContDiffOn ℝ 2 φ₁ Ω)
    (hφ₂ : ContDiffOn ℝ 2 φ₂ Ω) (hφ₃ : ContDiffOn ℝ 2 φ₃ Ω) {a₃ a₄ : ℝ}
    (h1 : kleinGordonOp φ₁ p = 0)
    (h2 : kleinGordonOp φ₂ p = a₃ * φ₁ p ^ 2)
    (h3 : kleinGordonOp φ₃ p = 2 * a₃ * φ₁ p * φ₂ p + a₄ * φ₁ p ^ 3) (ε : ℝ) :
    waveOp (perturbativeAnsatz φ₁ φ₂ φ₃ ε) p +
        cubicQuadPotentialDeriv a₃ a₄ (perturbativeAnsatz φ₁ φ₂ φ₃ ε p) =
      ε ^ 4 *
        (-a₃ * (φ₂ p ^ 2 + 2 * φ₁ p * φ₃ p + 2 * ε * φ₂ p * φ₃ p + ε ^ 2 * φ₃ p ^ 2) -
          a₄ * (3 * φ₁ p ^ 2 * φ₂ p +
            ε * (3 * φ₁ p * φ₂ p ^ 2 + 3 * φ₁ p ^ 2 * φ₃ p) +
            ε ^ 2 * (φ₂ p ^ 3 + 6 * φ₁ p * φ₂ p * φ₃ p) +
            ε ^ 3 * (3 * φ₂ p ^ 2 * φ₃ p + 3 * φ₁ p * φ₃ p ^ 2) +
            ε ^ 4 * (3 * φ₂ p * φ₃ p ^ 2) + ε ^ 5 * φ₃ p ^ 3)) := by
  have hkg : waveOp (perturbativeAnsatz φ₁ φ₂ φ₃ ε) p +
      cubicQuadPotentialDeriv a₃ a₄ (perturbativeAnsatz φ₁ φ₂ φ₃ ε p) =
      kleinGordonOp (perturbativeAnsatz φ₁ φ₂ φ₃ ε) p -
        a₃ * perturbativeAnsatz φ₁ φ₂ φ₃ ε p ^ 2 -
        a₄ * perturbativeAnsatz φ₁ φ₂ φ₃ ε p ^ 3 := by
    rw [kleinGordonOp_def, cubicQuadPotentialDeriv_def]; ring
  rw [hkg, kleinGordonOp_perturbativeAnsatz hΩ hφ₁ hφ₂ hφ₃ ε hp, h1, h2, h3,
    perturbativeAnsatz_apply]
  ring

/-- Asymptotic `O(ε ^ 4)` PDE residual bound for the perturbative hierarchy on the truncated
cubic-quartic potential as `ε → 0`. -/
theorem perturbative_cubicQuad_residual_isBigO {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {p : ℝ × ℝ}
    (hp : p ∈ Ω) {φ₁ φ₂ φ₃ : ℝ × ℝ → ℝ} (hφ₁ : ContDiffOn ℝ 2 φ₁ Ω)
    (hφ₂ : ContDiffOn ℝ 2 φ₂ Ω) (hφ₃ : ContDiffOn ℝ 2 φ₃ Ω) {a₃ a₄ : ℝ}
    (h1 : kleinGordonOp φ₁ p = 0)
    (h2 : kleinGordonOp φ₂ p = a₃ * φ₁ p ^ 2)
    (h3 : kleinGordonOp φ₃ p = 2 * a₃ * φ₁ p * φ₂ p + a₄ * φ₁ p ^ 3) :
    (fun ε ↦ waveOp (perturbativeAnsatz φ₁ φ₂ φ₃ ε) p +
      cubicQuadPotentialDeriv a₃ a₄ (perturbativeAnsatz φ₁ φ₂ φ₃ ε p)) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 4 := by
  have hcongr : (fun ε ↦ waveOp (perturbativeAnsatz φ₁ φ₂ φ₃ ε) p +
      cubicQuadPotentialDeriv a₃ a₄ (perturbativeAnsatz φ₁ φ₂ φ₃ ε p)) =
      fun ε ↦ ε ^ 4 *
        (-a₃ * (φ₂ p ^ 2 + 2 * φ₁ p * φ₃ p + 2 * ε * φ₂ p * φ₃ p + ε ^ 2 * φ₃ p ^ 2) -
          a₄ * (3 * φ₁ p ^ 2 * φ₂ p +
            ε * (3 * φ₁ p * φ₂ p ^ 2 + 3 * φ₁ p ^ 2 * φ₃ p) +
            ε ^ 2 * (φ₂ p ^ 3 + 6 * φ₁ p * φ₂ p * φ₃ p) +
            ε ^ 3 * (3 * φ₂ p ^ 2 * φ₃ p + 3 * φ₁ p * φ₃ p ^ 2) +
            ε ^ 4 * (3 * φ₂ p * φ₃ p ^ 2) + ε ^ 5 * φ₃ p ^ 3)) :=
    funext fun ε ↦ perturbative_cubicQuad_residual hΩ hp hφ₁ hφ₂ hφ₃ h1 h2 h3 ε
  rw [hcongr]
  have hcont : Continuous (fun ε : ℝ ↦
      -a₃ * (φ₂ p ^ 2 + 2 * φ₁ p * φ₃ p + 2 * ε * φ₂ p * φ₃ p + ε ^ 2 * φ₃ p ^ 2) -
        a₄ * (3 * φ₁ p ^ 2 * φ₂ p +
          ε * (3 * φ₁ p * φ₂ p ^ 2 + 3 * φ₁ p ^ 2 * φ₃ p) +
          ε ^ 2 * (φ₂ p ^ 3 + 6 * φ₁ p * φ₂ p * φ₃ p) +
          ε ^ 3 * (3 * φ₂ p ^ 2 * φ₃ p + 3 * φ₁ p * φ₃ p ^ 2) +
          ε ^ 4 * (3 * φ₂ p * φ₃ p ^ 2) + ε ^ 5 * φ₃ p ^ 3)) := by fun_prop
  simpa using (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 4) (𝓝 (0 : ℝ))).mul
    hcont.continuousAt.isBigO

/-- Asymptotic `O(ε ^ 4)` PDE residual bound for the perturbative hierarchy on any `C^5` scalar
potential `V` matching the Taylor expansion `V'(0) = 0`, `V''(0) = 1`, `V'''(0) = -2 * a₃`, and
`V''''(0) = -6 * a₄` at the vacuum `φ = 0`. -/
theorem perturbative_general_potential_residual_isBigO {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) {φ₁ φ₂ φ₃ : ℝ × ℝ → ℝ} (hφ₁ : ContDiffOn ℝ 2 φ₁ Ω)
    (hφ₂ : ContDiffOn ℝ 2 φ₂ Ω) (hφ₃ : ContDiffOn ℝ 2 φ₃ Ω) {a₃ a₄ : ℝ}
    (h1 : kleinGordonOp φ₁ p = 0)
    (h2 : kleinGordonOp φ₂ p = a₃ * φ₁ p ^ 2)
    (h3 : kleinGordonOp φ₃ p = 2 * a₃ * φ₁ p * φ₂ p + a₄ * φ₁ p ^ 3)
    {V : ℝ → ℝ} (hV : ContDiffAt ℝ 5 V 0) (hV1 : deriv V 0 = 0)
    (hV2 : iteratedDeriv 2 V 0 = 1) (hV3 : iteratedDeriv 3 V 0 = -2 * a₃)
    (hV4 : iteratedDeriv 4 V 0 = -6 * a₄) :
    (fun ε ↦ waveOp (perturbativeAnsatz φ₁ φ₂ φ₃ ε) p +
      deriv V (perturbativeAnsatz φ₁ φ₂ φ₃ ε p)) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4 := by
  have hmain := perturbative_cubicQuad_residual_isBigO hΩ hp hφ₁ hφ₂ hφ₃ h1 h2 h3
  have htay := deriv_sub_cubicQuadPotentialDeriv_isBigO hV hV1 hV2 hV3 hV4
  let u : ℝ → ℝ := fun ε ↦ perturbativeAnsatz φ₁ φ₂ φ₃ ε p
  have hu_cont : Continuous u := by simp only [u, perturbativeAnsatz_apply]; fun_prop
  have hu_zero : Tendsto u (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have h0 : u 0 = 0 := by simp [u]
    simpa [h0] using (hu_cont.continuousAt (x := 0)).tendsto
  have hu_bigO : u =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
    have hfact : u = fun ε : ℝ ↦ ε * (φ₁ p + ε * φ₂ p + ε ^ 2 * φ₃ p) := funext fun ε ↦ by
      simp [u]; ring
    have hc : Continuous (fun ε : ℝ ↦ φ₁ p + ε * φ₂ p + ε ^ 2 * φ₃ p) := by fun_prop
    simpa [hfact] using (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε) (𝓝 (0 : ℝ))).mul
      hc.continuousAt.isBigO
  have hcomp : (fun ε ↦ deriv V (u ε) - cubicQuadPotentialDeriv a₃ a₄ (u ε)) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 4 :=
    (htay.comp_tendsto hu_zero).trans (isBigO_pow_of_isBigO hu_bigO)
  refine (hmain.add hcomp).congr_left fun ε ↦ ?_
  simp only [u]; ring

end PerturbativeHierarchy

/-! ### 2. Order 1–3 Solutions, Secular Equation, and Bare Expansion -/

section OrderSolutions

/-- First-order monochromatic plane-wave solution `φ₁ = A₀ * exp (I * θ) + c.c.` -/
def phiOne (Q : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) : ℝ :=
  twoRe (fun q ↦ A₀ * Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))) p

/-- Definitional unfolding of `phiOne`. -/
theorem phiOne_def (Q : ℝ) (A₀ : ℂ) :
    phiOne Q A₀ =
      twoRe (fun q ↦ A₀ * Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))) := by rfl

/-- Pointwise evaluation formula for `phiOne`. -/
@[simp]
theorem phiOne_apply (Q : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) :
    phiOne Q A₀ p =
      twoRe (fun q ↦ A₀ * Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))) p := by rfl

/-- Second-order perturbative correction
`φ₂ = -(a₃ / 3) * A₀ ^ 2 * exp (2 * I * θ) + a₃ * A₀ * star A₀ + c.c.` -/
def phiTwo (Q a₃ : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) : ℝ :=
  twoRe (fun q ↦
    -(a₃ : ℂ) / 3 * A₀ ^ 2 * Complex.exp (2 * Complex.I * ((charCoord Q q).1 : ℂ)) +
      (a₃ : ℂ) * (A₀ * starRingEnd ℂ A₀)) p

/-- Definitional unfolding of `phiTwo`. -/
theorem phiTwo_def (Q a₃ : ℝ) (A₀ : ℂ) :
    phiTwo Q a₃ A₀ = twoRe (fun q ↦
      -(a₃ : ℂ) / 3 * A₀ ^ 2 * Complex.exp (2 * Complex.I * ((charCoord Q q).1 : ℂ)) +
        (a₃ : ℂ) * (A₀ * starRingEnd ℂ A₀)) := by rfl

/-- Pointwise evaluation formula for `phiTwo`. -/
@[simp]
theorem phiTwo_apply (Q a₃ : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) :
    phiTwo Q a₃ A₀ p = twoRe (fun q ↦
      -(a₃ : ℂ) / 3 * A₀ ^ 2 * Complex.exp (2 * Complex.I * ((charCoord Q q).1 : ℂ)) +
        (a₃ : ℂ) * (A₀ * starRingEnd ℂ A₀)) p := by rfl

/-- Third-order perturbative correction
`φ₃ = α * A₀ ^ 3 * exp (3 * I * θ) + β * A₀ ^ 2 * star A₀ * S(θ, θ̄) * exp (I * θ) + c.c.` -/
def phiThree (Q a₃ a₄ : ℝ) (S : ℝ × ℝ → ℂ) (A₀ : ℂ) (p : ℝ × ℝ) : ℝ :=
  twoRe (fun q ↦
    (alphaCoeff a₃ a₄ : ℂ) * A₀ ^ 3 *
        Complex.exp (3 * Complex.I * ((charCoord Q q).1 : ℂ)) +
      (betaCoeff a₃ a₄ : ℂ) * A₀ ^ 2 * starRingEnd ℂ A₀ * S (charCoord Q q) *
        Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))) p

/-- Definitional unfolding of `phiThree`. -/
theorem phiThree_def (Q a₃ a₄ : ℝ) (S : ℝ × ℝ → ℂ) (A₀ : ℂ) :
    phiThree Q a₃ a₄ S A₀ = twoRe (fun q ↦
      (alphaCoeff a₃ a₄ : ℂ) * A₀ ^ 3 *
          Complex.exp (3 * Complex.I * ((charCoord Q q).1 : ℂ)) +
        (betaCoeff a₃ a₄ : ℂ) * A₀ ^ 2 * starRingEnd ℂ A₀ * S (charCoord Q q) *
          Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))) := by rfl

/-- Pointwise evaluation formula for `phiThree`. -/
@[simp]
theorem phiThree_apply (Q a₃ a₄ : ℝ) (S : ℝ × ℝ → ℂ) (A₀ : ℂ) (p : ℝ × ℝ) :
    phiThree Q a₃ a₄ S A₀ p = twoRe (fun q ↦
      (alphaCoeff a₃ a₄ : ℂ) * A₀ ^ 3 *
          Complex.exp (3 * Complex.I * ((charCoord Q q).1 : ℂ)) +
        (betaCoeff a₃ a₄ : ℂ) * A₀ ^ 2 * starRingEnd ℂ A₀ * S (charCoord Q q) *
          Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))) p := by rfl

/-- `phiOne Q A₀` is smooth on `ℝ × ℝ`. -/
theorem contDiff_phiOne (Q : ℝ) (A₀ : ℂ) : ContDiff ℝ ⊤ (phiOne Q A₀) := by
  rw [phiOne_def]
  exact contDiff_twoRe (contDiff_const.mul (by simpa using contDiff_charPhase Q 1))

/-- `phiTwo Q a₃ A₀` is smooth on `ℝ × ℝ`. -/
theorem contDiff_phiTwo (Q a₃ : ℝ) (A₀ : ℂ) : ContDiff ℝ ⊤ (phiTwo Q a₃ A₀) := by
  rw [phiTwo_def]
  have h2 : ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦
      -(a₃ : ℂ) / 3 * A₀ ^ 2 * Complex.exp (2 * Complex.I * ((charCoord Q q).1 : ℂ))) :=
    contDiff_const.mul
      (by simpa [mul_assoc, mul_left_comm, mul_comm] using contDiff_charPhase Q 2)
  exact contDiff_twoRe (h2.add contDiff_const)

/-- `phiThree Q a₃ a₄ S A₀` inherits `C^n` regularity from `S`. -/
theorem contDiff_phiThree {n : WithTop ℕ∞} (Q a₃ a₄ : ℝ) {S : ℝ × ℝ → ℂ}
    (hS : ContDiff ℝ n S) (A₀ : ℂ) : ContDiff ℝ n (phiThree Q a₃ a₄ S A₀) := by
  rw [phiThree_def]
  have h3 : ContDiff ℝ n (fun q : ℝ × ℝ ↦
      (alphaCoeff a₃ a₄ : ℂ) * A₀ ^ 3 *
        Complex.exp (3 * Complex.I * ((charCoord Q q).1 : ℂ))) :=
    contDiff_const.mul
      (by simpa [mul_assoc, mul_left_comm, mul_comm] using
        (contDiff_charPhase Q 3).of_le le_top)
  have hScomp : ContDiff ℝ n (fun q : ℝ × ℝ ↦ S (charCoord Q q)) :=
    hS.comp ((contDiff_charCoord Q).of_le le_top)
  have hsec : ContDiff ℝ n (fun q : ℝ × ℝ ↦
      (betaCoeff a₃ a₄ : ℂ) * A₀ ^ 2 * starRingEnd ℂ A₀ * S (charCoord Q q) *
        Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))) :=
    (contDiff_const.mul hScomp).mul (by simpa using (contDiff_charPhase Q 1).of_le le_top)
  exact contDiff_twoRe (h3.add hsec)

/-- The first-order field `phiOne Q A₀` solves `(∂^2 + 1) φ₁ = 0` everywhere. -/
theorem kleinGordonOp_phiOne (Q : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) :
    kleinGordonOp (phiOne Q A₀) p = 0 := by
  let ψ : ℝ × ℝ → ℂ := fun q ↦ A₀ * Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))
  have hψ : ContDiffOn ℝ 2 ψ univ :=
    (contDiff_const.mul (by simpa using (contDiff_charPhase Q 1).of_le le_top)).contDiffOn
  rw [phiOne_def]
  change kleinGordonOp (twoRe ψ) p = 0
  rw [kleinGordonOp_twoRe isOpen_univ hψ (mem_univ p)]
  have hkg : kleinGordonOp ψ p = 0 := by simpa [ψ] using kleinGordonOp_cexp_planePhase Q 1 A₀ p
  rw [hkg]; simp

/-- The second-order field `phiTwo Q a₃ A₀` solves `(∂^2 + 1) φ₂ = a₃ * φ₁ ^ 2` everywhere. -/
theorem kleinGordonOp_phiTwo (Q a₃ : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) :
    kleinGordonOp (phiTwo Q a₃ A₀) p = a₃ * phiOne Q A₀ p ^ 2 := by
  let E : ℂ := Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ))
  let ψ₁ : ℝ × ℝ → ℂ :=
    fun q ↦ -(a₃ : ℂ) / 3 * A₀ ^ 2 * Complex.exp (2 * Complex.I * ((charCoord Q q).1 : ℂ))
  let ψ₂ : ℝ × ℝ → ℂ := fun _ ↦ (a₃ : ℂ) * (A₀ * starRingEnd ℂ A₀)
  have hψ₁ : ContDiffOn ℝ 2 ψ₁ univ :=
    (contDiff_const.mul
      (by simpa [mul_assoc, mul_left_comm, mul_comm] using
        (contDiff_charPhase Q 2).of_le le_top)).contDiffOn
  have hkg1 : kleinGordonOp ψ₁ p =
      (a₃ : ℂ) * A₀ ^ 2 * Complex.exp (2 * Complex.I * ((charCoord Q p).1 : ℂ)) := by
    have h := kleinGordonOp_cexp_planePhase Q 2 (-(a₃ : ℂ) / 3 * A₀ ^ 2) p
    have heq : (fun q ↦ (-(a₃ : ℂ) / 3 * A₀ ^ 2) *
        Complex.exp (Complex.I * ((2 : ℝ) : ℂ) * ((charCoord Q q).1 : ℂ))) = ψ₁ := by
      ext q; simp only [ψ₁]; congr 2; push_cast; ring
    have hexp : Complex.exp (Complex.I * ((2 : ℝ) : ℂ) * ((charCoord Q p).1 : ℂ)) =
        Complex.exp (2 * Complex.I * ((charCoord Q p).1 : ℂ)) := by
      congr 1; push_cast; ring
    rw [heq] at h; rw [h, hexp]; norm_num; ring
  have hlhs : kleinGordonOp (phiTwo Q a₃ A₀) p =
      2 * ((a₃ : ℂ) * A₀ ^ 2 * Complex.exp (2 * Complex.I * ((charCoord Q p).1 : ℂ)) +
        (a₃ : ℂ) * (A₀ * starRingEnd ℂ A₀)).re := by
    rw [phiTwo_def]
    change kleinGordonOp (twoRe fun q ↦ ψ₁ q + ψ₂ q) p = _
    rw [kleinGordonOp_twoRe isOpen_univ (hψ₁.add contDiffOn_const) (mem_univ p),
      kleinGordonOp_add isOpen_univ hψ₁ contDiffOn_const (mem_univ p), hkg1,
      kleinGordonOp_const]
  have hEE : E * starRingEnd ℂ E = 1 := by
    have hc : starRingEnd ℂ E = Complex.exp (-Complex.I * ((charCoord Q p).1 : ℂ)) := by
      simp [E, ← Complex.exp_conj]
    rw [hc, ← Complex.exp_add]; simp
  have hE : Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ)) = E := rfl
  have hE2 : Complex.exp (2 * Complex.I * ((charCoord Q p).1 : ℂ)) = E ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hc : ((kleinGordonOp (phiTwo Q a₃ A₀) p : ℝ) : ℂ) =
      ((a₃ * phiOne Q A₀ p ^ 2 : ℝ) : ℂ) := by
    rw [hlhs, ← Complex.add_conj]
    push_cast
    simp only [phiOne_apply, twoRe_eq_add_conj, map_mul, map_add, map_pow,
      Complex.conj_ofReal, Complex.conj_conj, hE, hE2]
    linear_combination -2 * (a₃ : ℂ) * A₀ * starRingEnd ℂ A₀ * hEE
  exact Complex.ofReal_injective hc

/-- Predicate characterizing a secular term `S(θ, θ̄)` solving
`(∂^2 + 1)(S(θ, θ̄) * exp (I * θ)) = exp (I * θ)` identically on spacetime. -/
def IsSecularTerm (Q : ℝ) (S : ℝ × ℝ → ℂ) : Prop :=
  ∀ p : ℝ × ℝ,
    kleinGordonOp
        (fun q ↦ S (charCoord Q q) * Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))) p =
      Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ))

/-- Definitional unfolding of `IsSecularTerm`. -/
theorem isSecularTerm_def (Q : ℝ) (S : ℝ × ℝ → ℂ) :
    IsSecularTerm Q S ↔
      ∀ p : ℝ × ℝ,
        kleinGordonOp
            (fun q ↦ S (charCoord Q q) * Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))) p =
          Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ)) := by rfl

/-- Characterization of `C^2` secular terms in characteristic coordinates:
`IsSecularTerm Q S` holds iff `2 * I * ∂_θ S + ∂_θ^2 S - ∂_{θ̄}^2 S = 1` everywhere. -/
theorem isSecularTerm_iff (Q : ℝ) {S : ℝ × ℝ → ℂ} (hS : ContDiff ℝ 2 S) :
    IsSecularTerm Q S ↔
      ∀ θp : ℝ × ℝ, 2 * Complex.I * partialFst S θp + waveOp S θp = 1 := by
  rw [isSecularTerm_def]
  constructor
  · intro h θp
    have hp := h (charCoord Q θp)
    rw [kleinGordonOp_comp_charCoord_mul_cexp Q (hS.contDiffAt), charCoord_involutive] at hp
    have hmul : Complex.exp (Complex.I * (θp.1 : ℂ)) *
        (2 * Complex.I * partialFst S θp + waveOp S θp) =
        Complex.exp (Complex.I * (θp.1 : ℂ)) * 1 := by simpa using hp
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hmul
  · intro h p
    rw [kleinGordonOp_comp_charCoord_mul_cexp Q (hS.contDiffAt), h (charCoord Q p), mul_one]

/-- Explicit linear secular witness `S₁(θ, θ̄) = -(I / 2) * θ`. -/
theorem secularTerm_linear_witness (Q : ℝ) :
    IsSecularTerm Q fun p : ℝ × ℝ ↦ -(Complex.I / 2) * (p.1 : ℂ) := by
  let S₁ : ℝ × ℝ → ℂ := fun p ↦ -(Complex.I / 2) * (p.1 : ℂ)
  have hS₁ : ContDiff ℝ 2 S₁ :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).of_le le_top
  rw [isSecularTerm_iff Q hS₁]
  intro θp
  have hf : partialFst S₁ = fun _ : ℝ × ℝ ↦ -(Complex.I / 2) := by
    ext q
    have hc : HasDerivAt (fun x : ℝ ↦ -(Complex.I / 2) * (x : ℂ)) (-(Complex.I / 2) * 1) q.1 :=
      ((hasDerivAt_id q.1).ofReal_comp).const_mul (-(Complex.I / 2))
    simpa [partialFst_def, S₁] using hc.deriv
  have hs : partialSnd S₁ = fun _ : ℝ × ℝ ↦ (0 : ℂ) :=
    funext fun q ↦ partialSnd_comp_fst (fun x : ℝ ↦ -(Complex.I / 2) * (x : ℂ)) q
  have hw : waveOp S₁ θp = 0 := by
    rw [waveOp_def, hf, hs, partialFst_const, partialSnd_const, sub_zero]
  rw [hf, hw]
  calc 2 * Complex.I * -(Complex.I / 2) + 0 = -(Complex.I ^ 2) := by ring
    _ = 1 := by rw [Complex.I_sq]; ring

/-- Explicit quadratic secular witness `S₂(θ, θ̄) = -θ̄ ^ 2 / 2`. -/
theorem secularTerm_quad_witness (Q : ℝ) :
    IsSecularTerm Q fun p : ℝ × ℝ ↦ -((p.2 : ℂ) ^ 2 / 2) := by
  let S₂ : ℝ × ℝ → ℂ := fun p ↦ -((p.2 : ℂ) ^ 2 / 2)
  have hS₂ : ContDiff ℝ 2 S₂ :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).pow 2 |>.div_const 2).neg.of_le le_top
  rw [isSecularTerm_iff Q hS₂]
  intro θp
  have hf : partialFst S₂ = fun _ : ℝ × ℝ ↦ (0 : ℂ) :=
    funext fun q ↦ partialFst_comp_snd (fun y : ℝ ↦ -((y : ℂ) ^ 2 / 2)) q
  have hs : partialSnd S₂ = fun q : ℝ × ℝ ↦ -(q.2 : ℂ) := by
    ext q
    have hc : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 q.2 := (hasDerivAt_id q.2).ofReal_comp
    have hd : HasDerivAt (fun y : ℝ ↦ -((y : ℂ) ^ 2 / 2)) (-(q.2 : ℂ)) q.2 := by
      convert ((hc.fun_pow 2).div_const 2).neg using 1; ring
    exact hd.deriv
  have hss : partialSnd (partialSnd S₂) θp = -1 := by
    rw [hs]
    simpa [partialSnd_def] using ((hasDerivAt_id θp.2).ofReal_comp).neg.deriv
  rw [hf, waveOp_def, hf, partialFst_const, hss]
  ring

/-- The third-order field `phiThree Q a₃ a₄ S A₀` solves
`(∂^2 + 1) φ₃ = 2 * a₃ * φ₁ * φ₂ + a₄ * φ₁ ^ 3` whenever `S` is a `C^2` secular term. -/
theorem kleinGordonOp_phiThree (Q a₃ a₄ : ℝ) {S : ℝ × ℝ → ℂ} (hS : ContDiff ℝ 2 S)
    (hsec : IsSecularTerm Q S) (A₀ : ℂ) (p : ℝ × ℝ) :
    kleinGordonOp (phiThree Q a₃ a₄ S A₀) p =
      2 * a₃ * phiOne Q A₀ p * phiTwo Q a₃ A₀ p + a₄ * phiOne Q A₀ p ^ 3 := by
  let E : ℂ := Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ))
  let ψ₁ : ℝ × ℝ → ℂ := fun q ↦
    (alphaCoeff a₃ a₄ : ℂ) * A₀ ^ 3 * Complex.exp (3 * Complex.I * ((charCoord Q q).1 : ℂ))
  let Sphase : ℝ × ℝ → ℂ :=
    fun q ↦ S (charCoord Q q) * Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))
  let c : ℂ := (betaCoeff a₃ a₄ : ℂ) * A₀ ^ 2 * starRingEnd ℂ A₀
  let ψ₂ : ℝ × ℝ → ℂ := fun q ↦ c * Sphase q
  have hψ₁ : ContDiffOn ℝ 2 ψ₁ univ :=
    (contDiff_const.mul
      (by simpa [mul_assoc, mul_left_comm, mul_comm] using
        (contDiff_charPhase Q 3).of_le le_top)).contDiffOn
  have hSphase_cd : ContDiffOn ℝ 2 Sphase univ :=
    ((hS.comp ((contDiff_charCoord Q).of_le le_top)).mul
      (by simpa using (contDiff_charPhase Q 1).of_le le_top)).contDiffOn
  have hψ₂ : ContDiffOn ℝ 2 ψ₂ univ := contDiffOn_const.mul hSphase_cd
  have hkg1 : kleinGordonOp ψ₁ p =
      (-(2 * (a₃ : ℂ) ^ 2 / 3 - (a₄ : ℂ))) * A₀ ^ 3 *
        Complex.exp (3 * Complex.I * ((charCoord Q p).1 : ℂ)) := by
    have h := kleinGordonOp_cexp_planePhase Q 3 ((alphaCoeff a₃ a₄ : ℂ) * A₀ ^ 3) p
    have heq : (fun q ↦ ((alphaCoeff a₃ a₄ : ℂ) * A₀ ^ 3) *
        Complex.exp (Complex.I * ((3 : ℝ) : ℂ) * ((charCoord Q q).1 : ℂ))) = ψ₁ := by
      ext q; simp only [ψ₁]; congr 2; push_cast; ring
    have hexp : Complex.exp (Complex.I * ((3 : ℝ) : ℂ) * ((charCoord Q p).1 : ℂ)) =
        Complex.exp (3 * Complex.I * ((charCoord Q p).1 : ℂ)) := by
      congr 1; push_cast; ring
    rw [heq] at h; rw [h, hexp, alphaCoeff_def]; push_cast; ring
  have hkg2 : kleinGordonOp ψ₂ p = c * E := by
    rw [kleinGordonOp_const_mul isOpen_univ c hSphase_cd (mem_univ p)]
    rw [isSecularTerm_def] at hsec; rw [hsec p]
  have hlhs : kleinGordonOp (phiThree Q a₃ a₄ S A₀) p =
      2 * ((-(2 * (a₃ : ℂ) ^ 2 / 3 - (a₄ : ℂ))) * A₀ ^ 3 *
          Complex.exp (3 * Complex.I * ((charCoord Q p).1 : ℂ)) + c * E).re := by
    rw [phiThree_def]
    have hfun : (fun q ↦ (alphaCoeff a₃ a₄ : ℂ) * A₀ ^ 3 *
          Complex.exp (3 * Complex.I * ((charCoord Q q).1 : ℂ)) +
          (betaCoeff a₃ a₄ : ℂ) * A₀ ^ 2 * starRingEnd ℂ A₀ * S (charCoord Q q) *
            Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))) =
        fun q ↦ ψ₁ q + ψ₂ q := funext fun q ↦ by simp only [ψ₁, ψ₂, c, Sphase]; ring
    rw [hfun, kleinGordonOp_twoRe isOpen_univ (hψ₁.add hψ₂) (mem_univ p),
      kleinGordonOp_add isOpen_univ hψ₁ hψ₂ (mem_univ p), hkg1, hkg2]
  have hEE : E * starRingEnd ℂ E = 1 := by
    have hEc : starRingEnd ℂ E = Complex.exp (-Complex.I * ((charCoord Q p).1 : ℂ)) := by
      simp [E, ← Complex.exp_conj]
    rw [hEc, ← Complex.exp_add]; simp
  have hE : Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ)) = E := rfl
  have hE2 : Complex.exp (2 * Complex.I * ((charCoord Q p).1 : ℂ)) = E ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hE3 : Complex.exp (3 * Complex.I * ((charCoord Q p).1 : ℂ)) = E ^ 3 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hc : ((kleinGordonOp (phiThree Q a₃ a₄ S A₀) p : ℝ) : ℂ) =
      ((2 * a₃ * phiOne Q A₀ p * phiTwo Q a₃ A₀ p + a₄ * phiOne Q A₀ p ^ 3 : ℝ) : ℂ) := by
    rw [hlhs, ← Complex.add_conj]
    push_cast
    simp only [phiOne_apply, phiTwo_apply, twoRe_eq_add_conj, betaCoeff_def, c, map_add, map_mul,
      map_sub, map_div₀, map_neg, map_pow, map_ofNat, Complex.conj_ofReal, Complex.conj_conj, hE,
      hE2, hE3]
    push_cast
    set b₀ := starRingEnd ℂ A₀
    set E₀ := starRingEnd ℂ E
    linear_combination
      (2 * (a₃ : ℂ) ^ 2 / 3 - 3 * (a₄ : ℂ)) * A₀ * b₀ * (A₀ * E + b₀ * E₀) * hEE
  exact Complex.ofReal_injective hc

/-- Third-order bare perturbative solution `φ_B` with bare amplitude `A₀`. -/
def bareSolution (Q a₃ a₄ : ℝ) (S : ℝ × ℝ → ℂ) (A₀ : ℂ) (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  perturbativeAnsatz (phiOne Q A₀) (phiTwo Q a₃ A₀) (phiThree Q a₃ a₄ S A₀) ε p

/-- Definitional unfolding of `bareSolution`. -/
theorem bareSolution_def (Q a₃ a₄ : ℝ) (S : ℝ × ℝ → ℂ) (A₀ : ℂ) (ε : ℝ) :
    bareSolution Q a₃ a₄ S A₀ ε =
      perturbativeAnsatz (phiOne Q A₀) (phiTwo Q a₃ A₀) (phiThree Q a₃ a₄ S A₀) ε := by rfl

/-- Pointwise evaluation formula for `bareSolution`. -/
@[simp]
theorem bareSolution_apply (Q a₃ a₄ : ℝ) (S : ℝ × ℝ → ℂ) (A₀ : ℂ) (ε : ℝ) (p : ℝ × ℝ) :
    bareSolution Q a₃ a₄ S A₀ ε p =
      perturbativeAnsatz (phiOne Q A₀) (phiTwo Q a₃ A₀) (phiThree Q a₃ a₄ S A₀) ε p := by rfl

/-- Explicit complex pairing expansion of `bareSolution`. -/
theorem bareSolution_eq (Q a₃ a₄ : ℝ) (S : ℝ × ℝ → ℂ) (A₀ : ℂ) (ε : ℝ) (p : ℝ × ℝ) :
    bareSolution Q a₃ a₄ S A₀ ε p =
      twoRe (fun q ↦
        (ε : ℂ) * A₀ * Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ)) -
          (ε : ℂ) ^ 2 * (a₃ : ℂ) / 3 * A₀ ^ 2 *
            Complex.exp (2 * Complex.I * ((charCoord Q q).1 : ℂ)) +
          (ε : ℂ) ^ 2 * (a₃ : ℂ) * ((Complex.normSq A₀ : ℝ) : ℂ) +
          (ε : ℂ) ^ 3 * (alphaCoeff a₃ a₄ : ℂ) * A₀ ^ 3 *
            Complex.exp (3 * Complex.I * ((charCoord Q q).1 : ℂ)) +
          (ε : ℂ) ^ 3 * (betaCoeff a₃ a₄ : ℂ) * A₀ * ((Complex.normSq A₀ : ℝ) : ℂ) *
            S (charCoord Q q) * Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))) p := by
  apply Complex.ofReal_injective
  simp only [bareSolution_apply, perturbativeAnsatz_apply, phiOne_apply, phiTwo_apply,
    phiThree_apply, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, twoRe_eq_add_conj,
    map_add, map_mul, map_sub, map_div₀, map_neg, map_pow, Complex.conj_ofReal,
    RingHomCompTriple.comp_apply, RingHom.id_apply, normSq_eq_mul_conj]
  ring

/-- `O(ε ^ 4)` PDE residual bound for `bareSolution` when `S` is a `C^2` secular term. -/
theorem bareSolution_cubicQuad_residual_isBigO (Q a₃ a₄ : ℝ) {S : ℝ × ℝ → ℂ}
    (hS : ContDiff ℝ 2 S) (hsec : IsSecularTerm Q S) (A₀ : ℂ) (p : ℝ × ℝ) :
    (fun ε ↦ waveOp (bareSolution Q a₃ a₄ S A₀ ε) p +
      cubicQuadPotentialDeriv a₃ a₄ (bareSolution Q a₃ a₄ S A₀ ε p)) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 4 := by
  have h1 : ContDiffOn ℝ 2 (phiOne Q A₀) univ := (contDiff_phiOne Q A₀).of_le le_top |>.contDiffOn
  have h2 : ContDiffOn ℝ 2 (phiTwo Q a₃ A₀) univ :=
    (contDiff_phiTwo Q a₃ A₀).of_le le_top |>.contDiffOn
  have h3 : ContDiffOn ℝ 2 (phiThree Q a₃ a₄ S A₀) univ :=
    (contDiff_phiThree Q a₃ a₄ hS A₀).contDiffOn
  simpa [bareSolution_def] using
    perturbative_cubicQuad_residual_isBigO isOpen_univ (mem_univ p) h1 h2 h3
      (kleinGordonOp_phiOne Q A₀ p) (kleinGordonOp_phiTwo Q a₃ A₀ p)
      (kleinGordonOp_phiThree Q a₃ a₄ hS hsec A₀ p)

end OrderSolutions

end Papers.arxiv_2410_24109
