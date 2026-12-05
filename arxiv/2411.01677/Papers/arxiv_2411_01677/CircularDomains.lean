module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, Rajib
   Mandal, "Operator valued analogues of multidimensional refined Bohr's inequalities",
   arXiv:2411.01677, https://arxiv.org/abs/2411.01677. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Reinhardt

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Polydisk Bohr Radius and Complete Reinhardt and Circular Domains

This module formalizes the geometric definitions and polydisk Bohr radius framework of Section 3
of Allu, Biswas, and Mandal, *Operator valued analogues of multidimensional refined Bohr's
inequalities* (`arXiv:2411.01677v1`):

1. The open unit polydisk $\mathbb{D}^n$, multi-index monomials $z^\alpha$, contractive
   Banach-space-valued power series on $\mathbb{D}^n$, and the multidimensional Bohr radius
   $\mathcal{K}_n(E)$ (`unitPolydisk`, `multiMonomial`, `IsPolydiskContractiveSeries`,
   `polydiskBohrRadius`), together with basic properties (`polydiskBohrRadius_nonneg`,
   `polydiskBohrRadius_le_one`).
2. Equivalence of `Complex.IsReinhardt`, `Complex.IsCompleteReinhardt`, and `Complex.IsCircular`
   with the $[0, 2\pi]$ phase and coordinate-contraction formulations, together with
   `IsCompleteCircularDomain` for open balanced domains containing $0$ and the diagonal half-strip
   witness `diagonalHalfStrip` separating complete circular domains from complete Reinhardt domains.

## Main declarations

* `Papers.arxiv_2411_01677.unitPolydisk`,
  `Papers.arxiv_2411_01677.multiMonomial`,
  `Papers.arxiv_2411_01677.IsPolydiskContractiveSeries`,
  `Papers.arxiv_2411_01677.polydiskBohrRadius`,
  `Papers.arxiv_2411_01677.polydiskBohrRadius_nonneg`,
  `Papers.arxiv_2411_01677.polydiskBohrRadius_le_one`.
* `Papers.arxiv_2411_01677.isReinhardt_iff_exp_Icc`,
  `Papers.arxiv_2411_01677.isCompleteReinhardt_iff_coord_mul`,
  `Papers.arxiv_2411_01677.isCircular_iff_exp_Icc`,
  `Papers.arxiv_2411_01677.IsCompleteCircularDomain`,
  `Papers.arxiv_2411_01677.isCompleteCircularDomain_iff_coord_mul`,
  `Papers.arxiv_2411_01677.isCompleteCircularDomain_unitPolydisk`,
  `Papers.arxiv_2411_01677.diagonalHalfStrip`,
  `Papers.arxiv_2411_01677.diagonalHalfStrip_coord_mul_counterexample`,
  `Papers.arxiv_2411_01677.not_isCompleteReinhardt_diagonalHalfStrip`.

## Source correspondence

In `Allu-Biswas-Mandal.tex`:

* Section 3, eqs. `(3.1)`–`(3.2)` (lines 135–142): `unitPolydisk`, `multiMonomial`,
  `IsPolydiskContractiveSeries`, `polydiskBohrRadius`, `polydiskBohrRadius_nonneg`,
  `polydiskBohrRadius_le_one`.
* Section 3, Definitions 3.1–3.2 (lines 143–149): `isReinhardt_iff_exp_Icc`,
  `isCompleteReinhardt_iff_coord_mul`, `isCircular_iff_exp_Icc`, `IsCompleteCircularDomain`,
  `isCompleteCircularDomain_iff_coord_mul`, `isCompleteCircularDomain_unitPolydisk`,
  `diagonalHalfStrip`, `isCompleteCircularDomain_diagonalHalfStrip`, `convex_diagonalHalfStrip`,
  `diagonalHalfStrip_ne_univ`, `diagonalHalfStrip_coord_mul_counterexample`,
  `not_isCompleteReinhardt_diagonalHalfStrip`.

## Formalization notes

* In Section 3 (eq. `(3.2)`, line 141), the supremum norm condition on the $n$-variable power
  series is written $\Vert f \Vert_{\mathcal{H}^\infty(\mathbb{D}, \mathcal{B}(\mathcal{H}))} \le 1$
  with $\mathbb{D}$ in place of the polydisk $\mathbb{D}^n$; `IsPolydiskContractiveSeries` and
  `polydiskBohrRadius` evaluate $f$ over `unitPolydisk n`.
* In Section 3, Definition 3.2 (line 149), the definition of a complete circular domain quantifies
  over scalar $|u| \le 1$ but writes $u.z = (u_1 z_1, u_2 z_2, \ldots, u_n z_n)$ instead of
  $(u z_1, u z_2, \ldots, u z_n)$. `IsCompleteCircularDomain` and
  `isCompleteCircularDomain_iff_coord_mul` formalize the standard balanced condition
  $u \cdot z = (u z_1, \ldots, u z_n)$, and `diagonalHalfStrip`
  ($\{z \in \mathbb{C}^2 : |z_0 + z_1| < 1\}$) shows that a proper convex complete circular domain
  need not satisfy independent coordinate contractions $(u_0 z_0, u_1 z_1) \in \Omega$.
-/

public section

open Metric Set
open scoped BigOperators Pointwise

namespace Papers.arxiv_2411_01677

/-! ### 1. Open Unit Polydisk and Multidimensional Polydisk Bohr Radius -/

section Polydisk

/-- The open unit polydisk $\mathbb{D}^n = \{z : \mathrm{Fin}\, n \to \mathbb{C} \mid
\forall j,\, \|z_j\| < 1\}$ in $\mathbb{C}^n$. -/
def unitPolydisk (n : ℕ) : Set (Fin n → ℂ) := {z | ∀ j, ‖z j‖ < 1}

/-- Definitional unfolding of `unitPolydisk`. -/
theorem unitPolydisk_def (n : ℕ) : unitPolydisk n = {z | ∀ j, ‖z j‖ < 1} := by
  rw [unitPolydisk]

/-- Membership characterization of `unitPolydisk`. -/
@[simp, grind =]
theorem mem_unitPolydisk_iff {n : ℕ} {z : Fin n → ℂ} :
    z ∈ unitPolydisk n ↔ ∀ j, ‖z j‖ < 1 := by
  rw [unitPolydisk]
  rfl

/-- Identification of `unitPolydisk n` with the product of open unit disks. -/
theorem unitPolydisk_eq_pi_ball (n : ℕ) :
    unitPolydisk n = univ.pi (fun _ : Fin n ↦ ball (0 : ℂ) 1) := by
  ext z
  simp

/-- The origin belongs to `unitPolydisk n`. -/
theorem zero_mem_unitPolydisk (n : ℕ) : (0 : Fin n → ℂ) ∈ unitPolydisk n := by
  simp

/-- The open unit polydisk $\mathbb{D}^n$ is open in $\mathbb{C}^n$. -/
theorem isOpen_unitPolydisk (n : ℕ) : IsOpen (unitPolydisk n) := by
  rw [unitPolydisk_eq_pi_ball]
  exact isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball

/-- The open unit polydisk $\mathbb{D}^n$ is $\mathbb{R}$-convex. -/
theorem convex_unitPolydisk (n : ℕ) : Convex ℝ (unitPolydisk n) := by
  rw [unitPolydisk_eq_pi_ball]
  exact convex_pi fun _ _ ↦ convex_ball (0 : ℂ) 1

/-- The open unit polydisk $\mathbb{D}^n$ is a complete Reinhardt set. -/
theorem isCompleteReinhardt_unitPolydisk (n : ℕ) :
    Complex.IsCompleteReinhardt (unitPolydisk n) := by
  rw [Complex.isCompleteReinhardt_iff]
  exact fun _ _ hz hw j ↦ (hw j).trans_lt (mem_unitPolydisk_iff.mp hz j)

/-- The open unit polydisk $\mathbb{D}^n$ is $\mathbb{C}$-balanced. -/
theorem balanced_unitPolydisk (n : ℕ) : Balanced ℂ (unitPolydisk n) :=
  (isCompleteReinhardt_unitPolydisk n).balanced

/-- For $n \ge 1$, the open unit polydisk $\mathbb{D}^n$ is a proper subset of $\mathbb{C}^n$. -/
theorem unitPolydisk_ne_univ {n : ℕ} (hn : 1 ≤ n) : unitPolydisk n ≠ univ := by
  intro huniv
  have hlt := mem_unitPolydisk_iff.mp (huniv ▸ mem_univ (1 : Fin n → ℂ)) ⟨0, hn⟩
  simp at hlt

/-- The multi-index monomial $z^\alpha = \prod_{j=0}^{n-1} z_j^{\alpha_j}$ for
$\alpha : \mathrm{Fin}\, n \to \mathbb{N}$ and $z : \mathrm{Fin}\, n \to \mathbb{C}$. -/
def multiMonomial {n : ℕ} (α : Fin n → ℕ) (z : Fin n → ℂ) : ℂ :=
  ∏ j, z j ^ α j

/-- Definitional unfolding of `multiMonomial`. -/
theorem multiMonomial_def {n : ℕ} (α : Fin n → ℕ) (z : Fin n → ℂ) :
    multiMonomial α z = ∏ j, z j ^ α j := by
  rw [multiMonomial]

/-- Evaluating `multiMonomial` at the zero multi-index yields `1`. -/
@[simp]
theorem multiMonomial_zero {n : ℕ} (z : Fin n → ℂ) : multiMonomial 0 z = 1 := by
  simp [multiMonomial_def]

/-- Norm of `multiMonomial` as a product of coordinate norm powers. -/
@[simp]
theorem norm_multiMonomial {n : ℕ} (α : Fin n → ℕ) (z : Fin n → ℂ) :
    ‖multiMonomial α z‖ = ∏ j, ‖z j‖ ^ α j := by
  simp [multiMonomial_def, norm_prod]

/-- Scalar homogeneity of `multiMonomial`: $(c \cdot z)^\alpha = c^{|\alpha|} z^\alpha$. -/
@[simp]
theorem multiMonomial_smul {n : ℕ} (α : Fin n → ℕ) (c : ℂ) (z : Fin n → ℂ) :
    multiMonomial α (c • z) = c ^ (∑ j, α j) * multiMonomial α z := by
  simp only [multiMonomial_def, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

private lemma multiMonomial_apply_zero_of_ne_zero {n : ℕ} {α : Fin n → ℕ} (hα : α ≠ 0) :
    multiMonomial α (0 : Fin n → ℂ) = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hα
  rw [multiMonomial_def]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj])

private lemma multiMonomial_single_one {n : ℕ} (j₀ : Fin n) (z : Fin n → ℂ) :
    multiMonomial (Pi.single j₀ 1) z = z j₀ := by
  classical
  rw [multiMonomial_def, Finset.prod_eq_single j₀]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hj₀
    exact absurd (Finset.mem_univ j₀) hj₀

/-- An $n$-variable Banach-space-valued power series $\sum_\alpha z^\alpha A_\alpha$ is contractive
on the open unit polydisk $\mathbb{D}^n$ if it is summable at every $z \in \mathbb{D}^n$ with
$\|\sum_\alpha z^\alpha A_\alpha\| \le 1$. -/
def IsPolydiskContractiveSeries (n : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : (Fin n → ℕ) → E) : Prop :=
  (∀ z ∈ unitPolydisk n, Summable (fun α ↦ multiMonomial α z • A α)) ∧
    ∀ z ∈ unitPolydisk n, ‖∑' α, multiMonomial α z • A α‖ ≤ 1

/-- Definitional unfolding of `IsPolydiskContractiveSeries`. -/
theorem isPolydiskContractiveSeries_def (n : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (A : (Fin n → ℕ) → E) :
    IsPolydiskContractiveSeries n A =
      ((∀ z ∈ unitPolydisk n, Summable (fun α ↦ multiMonomial α z • A α)) ∧
        ∀ z ∈ unitPolydisk n, ‖∑' α, multiMonomial α z • A α‖ ≤ 1) := by
  rw [IsPolydiskContractiveSeries]

/-- Equivalence characterization of `IsPolydiskContractiveSeries`. -/
@[simp, grind =]
theorem isPolydiskContractiveSeries_iff {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {A : (Fin n → ℕ) → E} :
    IsPolydiskContractiveSeries n A ↔
      (∀ z ∈ unitPolydisk n, Summable (fun α ↦ multiMonomial α z • A α)) ∧
        ∀ z ∈ unitPolydisk n, ‖∑' α, multiMonomial α z • A α‖ ≤ 1 := by
  rw [IsPolydiskContractiveSeries]

/-- The $n$-dimensional operator/Banach-space Bohr radius $\mathcal{K}_n(E)$ on the open unit
polydisk $\mathbb{D}^n$: the supremum of $r \ge 0$ such that every contractive power series
$\sum_\alpha z^\alpha A_\alpha$ on $\mathbb{D}^n$ satisfies
$\sum_\alpha \|A_\alpha\|\,|z^\alpha| \le 1$ throughout $r \cdot \mathbb{D}^n$. When
`E = H →L[ℂ] H`, this equals $\mathcal{K}_n(\mathcal{H})$. -/
noncomputable def polydiskBohrRadius (n : ℕ) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ ∀ A : (Fin n → ℕ) → E, IsPolydiskContractiveSeries n A →
    ∀ z ∈ r • unitPolydisk n,
      Summable (fun α ↦ ‖A α‖ * ‖multiMonomial α z‖) ∧
        (∑' α, ‖A α‖ * ‖multiMonomial α z‖) ≤ 1}

/-- Definitional unfolding of `polydiskBohrRadius`. -/
theorem polydiskBohrRadius_def (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    polydiskBohrRadius n E =
      sSup {r : ℝ | 0 ≤ r ∧ ∀ A : (Fin n → ℕ) → E, IsPolydiskContractiveSeries n A →
        ∀ z ∈ r • unitPolydisk n,
          Summable (fun α ↦ ‖A α‖ * ‖multiMonomial α z‖) ∧
            (∑' α, ‖A α‖ * ‖multiMonomial α z‖) ≤ 1} := by
  rw [polydiskBohrRadius]

private lemma zero_mem_polydiskBohrSet (n : ℕ) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] :
    (0 : ℝ) ∈ {r : ℝ | 0 ≤ r ∧ ∀ A : (Fin n → ℕ) → E, IsPolydiskContractiveSeries n A →
      ∀ z ∈ r • unitPolydisk n,
        Summable (fun α ↦ ‖A α‖ * ‖multiMonomial α z‖) ∧
          (∑' α, ‖A α‖ * ‖multiMonomial α z‖) ≤ 1} := by
  refine ⟨le_rfl, fun A hA z hz ↦ ?_⟩
  rcases mem_smul_set.mp hz with ⟨w, _, rfl⟩
  rw [zero_smul]
  have hA0 : ‖A 0‖ ≤ 1 := by
    have hbd := hA.2 0 (zero_mem_unitPolydisk n)
    rwa [tsum_eq_single 0 (fun α hα ↦ by simp [multiMonomial_apply_zero_of_ne_zero hα]),
      multiMonomial_zero, one_smul] at hbd
  refine ⟨summable_of_ne_finset_zero (s := {0}) fun α hα ↦ ?_, ?_⟩
  · simp [multiMonomial_apply_zero_of_ne_zero (Finset.notMem_singleton.mp hα)]
  · rw [tsum_eq_single 0 fun α hα ↦ by simp [multiMonomial_apply_zero_of_ne_zero hα]]
    simpa using hA0

/-- The polydisk Bohr radius $\mathcal{K}_n(E)$ is nonnegative. -/
theorem polydiskBohrRadius_nonneg (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    0 ≤ polydiskBohrRadius n E := by
  rw [polydiskBohrRadius_def]
  exact Real.sSup_nonneg fun _ hr ↦ hr.1

/-- For a nontrivial complex normed space $E$ and $n \ge 1$, the polydisk Bohr radius satisfies
$\mathcal{K}_n(E) \le 1$. -/
theorem polydiskBohrRadius_le_one {n : ℕ} (hn : 1 ≤ n) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Nontrivial E] : polydiskBohrRadius n E ≤ 1 := by
  rw [polydiskBohrRadius_def]
  refine csSup_le ⟨0, zero_mem_polydiskBohrSet n E⟩ fun r hr ↦ ?_
  by_contra! hr1
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let e : E := (‖v‖ : ℂ)⁻¹ • v
  have he_norm : ‖e‖ = 1 := by
    simp only [e, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  let j₀ : Fin n := ⟨0, hn⟩
  let α₁ : Fin n → ℕ := Pi.single j₀ 1
  let A : (Fin n → ℕ) → E := fun α ↦ if α = α₁ then e else 0
  have hA : IsPolydiskContractiveSeries n A := by
    refine ⟨fun z _ ↦ summable_of_ne_finset_zero (s := {α₁}) fun α hα ↦ ?_, fun z hz ↦ ?_⟩
    · simp [A, Finset.notMem_singleton.mp hα]
    · rw [tsum_eq_single α₁ fun α hα ↦ by simp [A, hα]]
      simp only [A, α₁, ↓reduceIte, multiMonomial_single_one, norm_smul, he_norm, mul_one]
      exact (mem_unitPolydisk_iff.mp hz j₀).le
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hr_inv_lt : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
  let s : ℝ := (1 + r⁻¹) / 2
  have hs_nonneg : 0 ≤ s := by
    have : 0 ≤ r⁻¹ := inv_nonneg.mpr hr_pos.le
    dsimp [s]
    linarith
  have hs_lt : s < 1 := by
    dsimp [s]
    linarith
  let w : Fin n → ℂ := fun _ ↦ (s : ℂ)
  have hw : w ∈ unitPolydisk n := fun _ ↦ by
    simp [w, Complex.norm_real, Real.norm_of_nonneg hs_nonneg, hs_lt]
  have hsum_le := (hr.2 A hA (r • w) ⟨w, hw, rfl⟩).2
  rw [tsum_eq_single α₁ fun α hα ↦ by simp [A, hα]] at hsum_le
  have hval : ‖A α₁‖ * ‖multiMonomial α₁ (r • w)‖ = r * s := by
    simp [A, α₁, he_norm, multiMonomial_single_one, w, Complex.real_smul,
      Real.norm_of_nonneg hr_pos.le, Real.norm_of_nonneg hs_nonneg]
  have hrs : r * s = (r + 1) / 2 := by
    dsimp [s]
    field_simp [hr_pos.ne']
  linarith

end Polydisk

/-! ### 2. Reinhardt, Complete Reinhardt, Circular, and Complete Circular Domains -/

section ReinhardtAndCircular

private lemma exists_mem_Icc_two_pi_exp_eq {c : ℂ} (hc : ‖c‖ = 1) :
    ∃ θ ∈ Icc (0 : ℝ) (2 * Real.pi), Complex.exp (θ * Complex.I) = c := by
  have hexp : Complex.exp (c.arg * Complex.I) = c := by
    have h := Complex.norm_mul_exp_arg_mul_I c
    rwa [hc, Complex.ofReal_one, one_mul] at h
  by_cases h0 : 0 ≤ c.arg
  · exact ⟨c.arg, ⟨h0, by linarith [Complex.arg_le_pi c, Real.pi_pos]⟩, hexp⟩
  · push Not at h0
    refine ⟨c.arg + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg c, Real.pi_pos],
      by linarith⟩, ?_⟩
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, hexp, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one]

/-- Equivalence between `Complex.IsReinhardt` and invariance under coordinatewise rotations
$(z_1 e^{i \theta_1}, \ldots, z_n e^{i \theta_n})$ with $\theta_k \in [0, 2\pi]$. -/
theorem isReinhardt_iff_exp_Icc {n : ℕ} {R : Set (Fin n → ℂ)} :
    Complex.IsReinhardt R ↔
      ∀ z ∈ R, ∀ θ : Fin n → ℝ, (∀ k, θ k ∈ Icc (0 : ℝ) (2 * Real.pi)) →
        (fun k ↦ z k * Complex.exp (θ k * Complex.I)) ∈ R := by
  rw [Complex.isReinhardt_iff_polytorus_mul]
  constructor
  · intro hR z hz θ _
    have hu : (fun k : Fin n ↦ Complex.exp (θ k * Complex.I)) ∈ Complex.polytorus (Fin n) :=
      Complex.mem_polytorus_iff.mpr fun k ↦ Complex.norm_exp_ofReal_mul_I (θ k)
    have heq : (fun k ↦ z k * Complex.exp (θ k * Complex.I)) =
        (fun k ↦ Complex.exp (θ k * Complex.I)) * z := funext fun _ ↦ mul_comm _ _
    exact heq ▸ hR _ hu z hz
  · intro h u hu z hz
    have hθ (k : Fin n) := exists_mem_Icc_two_pi_exp_eq (Complex.mem_polytorus_iff.mp hu k)
    let θ : Fin n → ℝ := fun k ↦ Classical.choose (hθ k)
    have heq : u * z = fun k ↦ z k * Complex.exp (θ k * Complex.I) := funext fun k ↦ by
      rw [Pi.mul_apply, (Classical.choose_spec (hθ k)).2, mul_comm]
    exact heq ▸ h z hz θ fun k ↦ (Classical.choose_spec (hθ k)).1

/-- Equivalence between `Complex.IsCompleteReinhardt` and invariance under coordinatewise
contractions $(u_1 z_1, \ldots, u_n z_n)$ with $\|u_k\| \le 1$. -/
theorem isCompleteReinhardt_iff_coord_mul {n : ℕ} {R : Set (Fin n → ℂ)} :
    Complex.IsCompleteReinhardt R ↔
      ∀ z ∈ R, ∀ u : Fin n → ℂ, (∀ k, ‖u k‖ ≤ 1) → (fun k ↦ u k * z k) ∈ R := by
  rw [Complex.isCompleteReinhardt_iff]
  constructor
  · intro hR z hz u hu
    refine hR hz fun k ↦ ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu k)
  · intro h z w hz hw
    classical
    let u : Fin n → ℂ := fun k ↦ if z k = 0 then 0 else w k / z k
    have hu (k : Fin n) : ‖u k‖ ≤ 1 := by
      dsimp [u]
      split_ifs with hzk
      · simp
      · rw [norm_div]
        exact div_le_one_of_le₀ (hw k) (norm_nonneg _)
    have huz : (fun k ↦ u k * z k) = w := funext fun k ↦ by
      dsimp [u]
      split_ifs with hzk
      · have hwk : w k = 0 :=
          norm_eq_zero.mp (le_antisymm (by simpa [hzk] using hw k) (norm_nonneg _))
        rw [hwk, zero_mul]
      · exact div_mul_cancel₀ (w k) hzk
    exact huz ▸ h z hz u hu

/-- Equivalence between `Complex.IsCircular` on $\mathbb{C}^n$ and invariance under uniform
rotations $(z_1 e^{i \theta}, \ldots, z_n e^{i \theta})$ with $\theta \in [0, 2\pi]$. -/
theorem isCircular_iff_exp_Icc {n : ℕ} {Ω : Set (Fin n → ℂ)} :
    Complex.IsCircular Ω ↔
      ∀ z ∈ Ω, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
        (fun k ↦ z k * Complex.exp (θ * Complex.I)) ∈ Ω := by
  rw [Complex.isCircular_iff]
  constructor
  · intro hΩ z hz θ _
    have heq : (fun k ↦ z k * Complex.exp (θ * Complex.I)) =
        Complex.exp (θ * Complex.I) • z := funext fun _ ↦ by simp [mul_comm]
    exact heq ▸ hΩ hz (Complex.norm_exp_ofReal_mul_I θ)
  · intro h z hz c hc
    obtain ⟨θ, hθ, rfl⟩ := exists_mem_Icc_two_pi_exp_eq hc
    have heq : Complex.exp (θ * Complex.I) • z =
        fun k ↦ z k * Complex.exp (θ * Complex.I) := funext fun _ ↦ by simp [mul_comm]
    exact heq ▸ h z hz θ hθ

end ReinhardtAndCircular

section CompleteCircularDefs

variable {V : Type*} [TopologicalSpace V] [AddCommMonoid V] [Module ℂ V]

/-- A subset $\Omega$ of a complex topological module $V$ is a *complete circular domain* (centered
at $0$) if $\Omega$ is open, contains $0$, and is $\mathbb{C}$-balanced. -/
def IsCompleteCircularDomain (Ω : Set V) : Prop :=
  IsOpen Ω ∧ (0 : V) ∈ Ω ∧ Balanced ℂ Ω

/-- Definitional unfolding of `IsCompleteCircularDomain`. -/
theorem isCompleteCircularDomain_def (Ω : Set V) :
    IsCompleteCircularDomain Ω = (IsOpen Ω ∧ (0 : V) ∈ Ω ∧ Balanced ℂ Ω) := by
  rw [IsCompleteCircularDomain]

/-- Equivalence characterization of `IsCompleteCircularDomain`. -/
@[simp, grind =]
theorem isCompleteCircularDomain_iff {Ω : Set V} :
    IsCompleteCircularDomain Ω ↔ IsOpen Ω ∧ (0 : V) ∈ Ω ∧ Balanced ℂ Ω := by
  rw [IsCompleteCircularDomain]

/-- Every complete circular domain is open. -/
theorem IsCompleteCircularDomain.isOpen {Ω : Set V} (hΩ : IsCompleteCircularDomain Ω) :
    IsOpen Ω :=
  hΩ.1

/-- Every complete circular domain contains the origin. -/
theorem IsCompleteCircularDomain.zero_mem {Ω : Set V} (hΩ : IsCompleteCircularDomain Ω) :
    (0 : V) ∈ Ω :=
  hΩ.2.1

/-- Every complete circular domain is $\mathbb{C}$-balanced. -/
theorem IsCompleteCircularDomain.balanced {Ω : Set V} (hΩ : IsCompleteCircularDomain Ω) :
    Balanced ℂ Ω :=
  hΩ.2.2

/-- Every complete circular domain is circular (`Complex.IsCircular`). -/
theorem IsCompleteCircularDomain.isCircular {Ω : Set V} (hΩ : IsCompleteCircularDomain Ω) :
    Complex.IsCircular Ω :=
  Complex.Balanced.isCircular hΩ.balanced

end CompleteCircularDefs

section CompleteCircularStarConvex

/-- Every complete circular domain in a complex normed space is star-convex at $0$ over
$\mathbb{R}$. -/
theorem IsCompleteCircularDomain.starConvex_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {Ω : Set V} (hΩ : IsCompleteCircularDomain Ω) :
    StarConvex ℝ (0 : V) Ω := by
  intro z hz a b _ hb hab
  have hb1 : b ≤ 1 := by linarith
  have hnorm : ‖(b : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hb]
    exact hb1
  simpa [Complex.coe_smul] using hΩ.balanced.smul_mem hnorm hz

/-- Every complete circular domain in a complex normed space is connected. -/
theorem IsCompleteCircularDomain.isConnected {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {Ω : Set V} (hΩ : IsCompleteCircularDomain Ω) :
    IsConnected Ω :=
  (hΩ.starConvex_zero.isPathConnected hΩ.zero_mem).isConnected

/-- Equivalence on $\mathbb{C}^n$ between `IsCompleteCircularDomain` and openness, $0 \in \Omega$,
and closure under uniform scalar contractions $(u z_1, \ldots, u z_n)$ for $\|u\| \le 1$. -/
theorem isCompleteCircularDomain_iff_coord_mul {n : ℕ} {Ω : Set (Fin n → ℂ)} :
    IsCompleteCircularDomain Ω ↔
      IsOpen Ω ∧ (0 : Fin n → ℂ) ∈ Ω ∧ ∀ z ∈ Ω, ∀ u : ℂ, ‖u‖ ≤ 1 → (fun k ↦ u * z k) ∈ Ω := by
  rw [isCompleteCircularDomain_iff, balanced_iff_smul_mem]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h z hz u hu ↦ h hu hz, fun h u hu z hz ↦ h z hz u hu⟩

/-- The open unit polydisk $\mathbb{D}^n$ is a complete circular domain. -/
theorem isCompleteCircularDomain_unitPolydisk (n : ℕ) :
    IsCompleteCircularDomain (unitPolydisk n) :=
  ⟨isOpen_unitPolydisk n, zero_mem_unitPolydisk n, balanced_unitPolydisk n⟩

end CompleteCircularStarConvex

section DiagonalHalfStrip

/-- The diagonal half-strip $\{z \in \mathbb{C}^2 \mid \|z_0 + z_1\| < 1\}$, a proper convex
complete circular domain that is not a complete Reinhardt domain. -/
def diagonalHalfStrip : Set (Fin 2 → ℂ) := {z | ‖z 0 + z 1‖ < 1}

/-- Definitional unfolding of `diagonalHalfStrip`. -/
theorem diagonalHalfStrip_def : diagonalHalfStrip = {z : Fin 2 → ℂ | ‖z 0 + z 1‖ < 1} := by
  rw [diagonalHalfStrip]

/-- Membership characterization of `diagonalHalfStrip`. -/
@[simp, grind =]
theorem mem_diagonalHalfStrip_iff {z : Fin 2 → ℂ} :
    z ∈ diagonalHalfStrip ↔ ‖z 0 + z 1‖ < 1 := by
  rw [diagonalHalfStrip]
  rfl

/-- `diagonalHalfStrip` is a complete circular domain in $\mathbb{C}^2$. -/
theorem isCompleteCircularDomain_diagonalHalfStrip :
    IsCompleteCircularDomain diagonalHalfStrip := by
  refine ⟨isOpen_lt (by fun_prop) continuous_const, by simp, ?_⟩
  rw [balanced_iff_smul_mem]
  intro c hc z hz
  rw [mem_diagonalHalfStrip_iff] at hz ⊢
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt hz

/-- `diagonalHalfStrip` is $\mathbb{R}$-convex. -/
theorem convex_diagonalHalfStrip : Convex ℝ diagonalHalfStrip := by
  intro x hx y hy a b ha hb hab
  rw [mem_diagonalHalfStrip_iff] at hx hy ⊢
  have hsum : (a • x + b • y) 0 + (a • x + b • y) 1 = a • (x 0 + x 1) + b • (y 0 + y 1) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_add]
    abel
  rw [hsum, ← mem_ball_zero_iff]
  exact convex_ball (0 : ℂ) 1 (mem_ball_zero_iff.mpr hx) (mem_ball_zero_iff.mpr hy) ha hb hab

/-- `diagonalHalfStrip` is a proper subset of $\mathbb{C}^2$. -/
theorem diagonalHalfStrip_ne_univ : diagonalHalfStrip ≠ univ := by
  intro huniv
  have hmem : ![(1 : ℂ), 0] ∈ diagonalHalfStrip := huniv ▸ mem_univ _
  simp at hmem

/-- Explicit witness separating complete circular domains from complete Reinhardt domains:
$z = (2, -3/2) \in \mathrm{diagonalHalfStrip}$ and $u = (1, 0)$ satisfy $\|u_k\| \le 1$, yet
$(u_0 z_0, u_1 z_1) = (2, 0) \notin \mathrm{diagonalHalfStrip}$. -/
theorem diagonalHalfStrip_coord_mul_counterexample :
    ![(2 : ℂ), -(3 / 2 : ℂ)] ∈ diagonalHalfStrip ∧
      (∀ k : Fin 2, ‖![(1 : ℂ), 0] k‖ ≤ 1) ∧
      (fun k : Fin 2 ↦ ![(1 : ℂ), 0] k * ![(2 : ℂ), -(3 / 2 : ℂ)] k) ∉ diagonalHalfStrip := by
  refine ⟨by rw [mem_diagonalHalfStrip_iff]; norm_num, fun k ↦ ?_,
    by rw [mem_diagonalHalfStrip_iff]; norm_num⟩
  fin_cases k <;> simp

/-- `diagonalHalfStrip` is not a complete Reinhardt set. -/
theorem not_isCompleteReinhardt_diagonalHalfStrip :
    ¬ Complex.IsCompleteReinhardt diagonalHalfStrip := by
  rw [isCompleteReinhardt_iff_coord_mul]
  intro h
  obtain ⟨hz, hu, hnot⟩ := diagonalHalfStrip_coord_mul_counterexample
  exact hnot (h _ hz _ hu)

end DiagonalHalfStrip

end Papers.arxiv_2411_01677
