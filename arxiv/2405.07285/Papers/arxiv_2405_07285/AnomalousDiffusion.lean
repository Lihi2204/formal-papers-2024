module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganbileg Bat-Ochir, Khongorzul Dorjgotov,
   Uuganbayar Zunderiya, "Solutions of time fractional anomalous diffusion equations with
   coefficients depending on both time and space variables", arXiv:2405.07285 (arXiv:2405.07285v1),
   https://arxiv.org/abs/2405.07285v1, DOI: https://doi.org/10.1007/s13540-026-00565-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07285.EulerCauchyWright
public import Papers.arxiv_2405_07285.SimilarityReduction
public import Papers.arxiv_2405_07285.ExponentialReduction

/-!
# Main Anomalous Diffusion PDE Theorems and Joint Witnesses for `arXiv:2405.07285v1`

Formalizes Theorem 1 (all three regimes: Fox $H$-function solutions for $0 < \alpha < 2, d \ne 2$;
generalized Wright solutions for $\alpha > 2, d \ne 2$; and critical-exponent $d = 2$ generalized
Wright solutions for $\alpha > 0$), together with $C^\infty$ regularity in both variables,
real-valuedness via conjugate characteristic-root pairing across all discriminant signs,
real-part PDE extraction, and joint non-vacuity witnesses for Theorem 1 Parts 1–3 and the
$\alpha = 1$ exponential Corollary of Bat-Ochir, Dorjgotov, and Zunderiya (`arXiv:2405.07285v1`),
all under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Part 1 ($0 < \alpha < 2$, $d \ne 2$)**:
  `Papers.arxiv_2405_07285.contDiffOn_t_anomalousFoxHSol`,
  `Papers.arxiv_2405_07285.contDiffOn_x_anomalousFoxHSol`,
  `Papers.arxiv_2405_07285.anomalousFoxHSol_solves_pde`,
  `Papers.arxiv_2405_07285.anomalousFoxHSol_solves_pde_of_lt_one`,
  `Papers.arxiv_2405_07285.im_anomalousFoxHSol_eq_zero`,
  `Papers.arxiv_2405_07285.re_anomalousFoxHSol_solves_real_pde`,
  `Papers.arxiv_2405_07285.re_anomalousFoxHSol_solves_real_pde_of_lt_one`.
* **Part 2 ($\alpha > 2$, $d \ne 2$)**:
  `Papers.arxiv_2405_07285.contDiffOn_t_anomalousWrightMode`,
  `Papers.arxiv_2405_07285.contDiffOn_x_anomalousWrightMode`,
  `Papers.arxiv_2405_07285.contDiffOn_t_anomalousWrightSol`,
  `Papers.arxiv_2405_07285.contDiffOn_x_anomalousWrightSol`,
  `Papers.arxiv_2405_07285.anomalousWrightMode_solves_pde`,
  `Papers.arxiv_2405_07285.anomalousWright_Icc_ceil_solves_pde`,
  `Papers.arxiv_2405_07285.anomalousWrightSol_solves_pde`,
  `Papers.arxiv_2405_07285.im_anomalousWrightMode_eq_zero`,
  `Papers.arxiv_2405_07285.im_anomalousWrightSol_eq_zero`,
  `Papers.arxiv_2405_07285.re_anomalousWright_Icc_ceil_solves_real_pde`,
  `Papers.arxiv_2405_07285.re_anomalousWrightSol_solves_real_pde`,
  `Papers.arxiv_2405_07285.realAnomalousWrightSol_solves_real_pde`.
* **Part 3 ($d = 2$, $\alpha > 0$)**:
  `Papers.arxiv_2405_07285.contDiffOn_t_anomalousDegenerateMode`,
  `Papers.arxiv_2405_07285.contDiffOn_x_anomalousDegenerateMode`,
  `Papers.arxiv_2405_07285.contDiffOn_t_anomalousDegenerateSol`,
  `Papers.arxiv_2405_07285.contDiffOn_x_anomalousDegenerateSol`,
  `Papers.arxiv_2405_07285.anomalousDegenerateMode_solves_pde`,
  `Papers.arxiv_2405_07285.anomalousDegenerate_Icc_ceil_solves_pde`,
  `Papers.arxiv_2405_07285.anomalousDegenerateSol_solves_pde`,
  `Papers.arxiv_2405_07285.anomalousDegenerateSol_solves_pde_of_lt_one`,
  `Papers.arxiv_2405_07285.im_anomalousDegenerateMode_eq_zero`,
  `Papers.arxiv_2405_07285.im_anomalousDegenerateSol_eq_zero`,
  `Papers.arxiv_2405_07285.realAnomalousDegenerate_Icc_ceil_solves_real_pde`,
  `Papers.arxiv_2405_07285.realAnomalousDegenerateSol_solves_real_pde`,
  `Papers.arxiv_2405_07285.realAnomalousDegenerateSol_solves_real_pde_of_lt_one`.
* **Joint Non-Vacuity Witnesses**: `Papers.arxiv_2405_07285.theorem1_part1_nonvacuous_witness`,
  `Papers.arxiv_2405_07285.theorem1_part2_nonvacuous_witness`,
  `Papers.arxiv_2405_07285.theorem1_part3_nonvacuous_witness`,
  `Papers.arxiv_2405_07285.corollary_exp_nonvacuous_witness`.

## Source correspondence

* `main.tex` (`arXiv:2405.07285v1`):
  * `\label{appl}` (`main.tex:44-48`): variable-coefficient time-fractional anomalous diffusion
    PDE.
  * `\label{main}`, `\label{nem1}` (`main.tex:133-158`): Theorem 1 Parts 1, 2, and 3.
  * `\label{uuu1}` and Corollary (`main.tex:160-182`): $\alpha = 1$ exponential reduction witness.

## Formalization Notes

See `README.md#formalization-notes` for full details on:
1. **$d = 2$ item of `\label{main}` (`main.tex:150-153`)**: missing $(\alpha + m)^m$ scaling in
   the ${}_{m+1}\Psi_1$ argument and printed lower parameter $(\alpha - 1, \alpha + m)$ corrected
   to $(1 + \alpha - k, \alpha + m)$ as derived in `main.tex:416-417`.
2. **$k = \alpha + 1$ when $\alpha \in \mathbb{N}$ (`main.tex:144, 151, 290`)**: for integer
   $\alpha$, the top mode $k = [\alpha] + 1 = \alpha + 1$ has singular time factor $t^{-1}$
   outside $L^1_{\mathrm{loc}}([0, \infty))$; arbitrary $\alpha$ theorems sum up to
   $\lceil \alpha \rceil_+$, while `⌊α⌋₊ + 1` sums assume $\alpha \notin \mathbb{N}$.
3. **Upper Gamma pole avoidance (`main.tex:142-148`)**: Part 2 requires avoiding upper Gamma poles
   (`hs_pole`); negative discriminants $(1 - B/A)^2 - 4C/A < 0$ yield complex conjugate roots
   $s_{1,2}$ handled uniformly via `charSqrtDiscriminant`.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Real Topology

namespace Papers.arxiv_2405_07285

/-! ### Private Smoothness and PDE Congruence Helpers -/

section Helpers

private lemma contDiffOn_ofReal_rpow (r : ℝ) :
    ContDiffOn ℝ ∞ (fun y : ℝ ↦ ((y ^ r : ℝ) : ℂ)) (Set.Ioi 0) :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn fun _ hy ↦
    (contDiffAt_id.rpow_const_of_ne (mem_Ioi.mp hy).ne').contDiffWithinAt

private lemma contDiffOn_t_similarityVar (α : ℝ) (m : ℕ) (d x : ℝ) :
    ContDiffOn ℝ ∞ (fun s ↦ similarityVar α m d x s) (Set.Ioi 0) :=
  (contDiffOn_const.mul contDiffOn_id).congr fun s _ ↦ similarityVar_apply α m d x s

private lemma contDiffOn_x_similarityVar (α : ℝ) (m : ℕ) (d t : ℝ) :
    ContDiffOn ℝ ∞ (fun y ↦ similarityVar α m d y t) (Set.Ioi 0) := by
  have hrpow : ContDiffOn ℝ ∞ (fun y : ℝ ↦ y ^ ((d - 2) / (α + (m : ℝ)))) (Set.Ioi 0) :=
    fun _ hy ↦ (contDiffAt_id.rpow_const_of_ne (mem_Ioi.mp hy).ne').contDiffWithinAt
  exact (hrpow.mul contDiffOn_const).congr fun y _ ↦ similarityVar_apply α m d y t

private lemma contDiffOn_t_ansatz {φ : ℝ → ℂ} (hφ : ContDiffOn ℝ ∞ φ (Set.Ioi 0))
    (α : ℝ) (m : ℕ) (d a : ℝ) {x : ℝ} (hx : 0 < x) :
    ContDiffOn ℝ ∞ (fun s ↦ ((x ^ a : ℝ) : ℂ) * φ (similarityVar α m d x s)) (Set.Ioi 0) :=
  contDiffOn_const.mul
    (hφ.comp (contDiffOn_t_similarityVar α m d x) fun _ hs ↦
      similarityVar_pos α m d hx (mem_Ioi.mp hs))

private lemma contDiffOn_x_ansatz {φ : ℝ → ℂ} (hφ : ContDiffOn ℝ ∞ φ (Set.Ioi 0))
    (α : ℝ) (m : ℕ) (d a : ℝ) {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ ∞ (fun y ↦ ((y ^ a : ℝ) : ℂ) * φ (similarityVar α m d y t)) (Set.Ioi 0) :=
  (contDiffOn_ofReal_rpow a).mul
    (hφ.comp (contDiffOn_x_similarityVar α m d t) fun _ hy ↦
      similarityVar_pos α m d (mem_Ioi.mp hy) ht)

private lemma pde_derivs_congr_on_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (ν : ℝ) {u v : ℝ → ℝ → E} {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (huv : ∀ y s, 0 < y → 0 < s → u y s = v y s) :
    riemannLiouvilleDerivOrder N ν 0 (fun s ↦ u x s) t =
        riemannLiouvilleDerivOrder N ν 0 (fun s ↦ v x s) t ∧
      deriv (fun y ↦ u y t) x = deriv (fun y ↦ v y t) x ∧
      iteratedDeriv 2 (fun y ↦ u y t) x = iteratedDeriv 2 (fun y ↦ v y t) x := by
  have hev_x : (fun y ↦ u y t) =ᶠ[𝓝 x] fun y ↦ v y t :=
    Eventually.mono (Ioi_mem_nhds hx) fun y hy ↦ huv y t (mem_Ioi.mp hy) ht
  exact ⟨riemannLiouvilleDerivOrder_congr (ν := ν) (n := N) (a := (0 : ℝ)) (b := t + 1)
      ⟨ht, lt_add_one t⟩ fun s hs ↦ huv x s hx hs.1,
    hev_x.deriv_eq, hev_x.iteratedDeriv_eq 2⟩

private lemma complex_pde_congr_on_pos {N : ℕ} {α : ℝ} {m : ℕ} {d A B C : ℝ}
    (u v : ℝ → ℝ → ℂ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hv : riemannLiouvilleDerivOrder N α 0 (fun s ↦ v x s) t =
      ((t ^ m : ℝ) : ℂ) * anomalousSpatialOp d A B C v x t)
    (huv : ∀ y s, 0 < y → 0 < s → u y s = v y s) :
    riemannLiouvilleDerivOrder N α 0 (fun s ↦ u x s) t =
      ((t ^ m : ℝ) : ℂ) * anomalousSpatialOp d A B C u x t := by
  obtain ⟨h1, h2, h3⟩ := pde_derivs_congr_on_pos N α hx ht huv
  have hop : anomalousSpatialOp d A B C u x t = anomalousSpatialOp d A B C v x t := by
    rw [anomalousSpatialOp_apply, anomalousSpatialOp_apply, h2, h3, huv x t hx ht]
  rw [h1, hv, hop]

private lemma real_pde_congr_on_pos {N : ℕ} {α : ℝ} {m : ℕ} {d A B C : ℝ}
    (u v : ℝ → ℝ → ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hv : riemannLiouvilleDerivOrder N α 0 (fun s ↦ v x s) t =
      t ^ m * realAnomalousSpatialOp d A B C v x t)
    (huv : ∀ y s, 0 < y → 0 < s → u y s = v y s) :
    riemannLiouvilleDerivOrder N α 0 (fun s ↦ u x s) t =
      t ^ m * realAnomalousSpatialOp d A B C u x t := by
  obtain ⟨h1, h2, h3⟩ := pde_derivs_congr_on_pos N α hx ht huv
  have hop : realAnomalousSpatialOp d A B C u x t = realAnomalousSpatialOp d A B C v x t := by
    rw [realAnomalousSpatialOp_apply, realAnomalousSpatialOp_apply, h2, h3, huv x t hx ht]
  rw [h1, hv, hop]

private lemma complex_ansatz_pde_of_reduced_ode {N : ℕ} {α : ℝ} {m : ℕ} {d A B C a : ℝ}
    (u : ℝ → ℝ → ℂ) (φ : ℝ → ℂ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hαm : α + (m : ℝ) ≠ 0) (hφ : ContDiffOn ℝ ∞ φ (Set.Ioi 0))
    (hode : ∀ z > 0, riemannLiouvilleDerivOrder N α 0 φ z =
      ((z ^ m : ℝ) : ℂ) * eulerCauchyOp 2 (reducedCoeffs α m d A B C a) φ z)
    (huv : ∀ y s, 0 < y → 0 < s → u y s = ((y ^ a : ℝ) : ℂ) * φ (similarityVar α m d y s)) :
    riemannLiouvilleDerivOrder N α 0 (fun s ↦ u x s) t =
      ((t ^ m : ℝ) : ℂ) * anomalousSpatialOp d A B C u x t :=
  complex_pde_congr_on_pos u
    (fun y s ↦ ((y ^ a : ℝ) : ℂ) * φ (similarityVar α m d y s)) hx ht
    (ansatz_solves_anomalous_pde_of_reduced_ode N α m d A B C a hαm
      (hφ.of_le (by norm_cast)) hode hx ht)
    huv

private lemma real_ansatz_pde_of_reduced_ode {N : ℕ} {α : ℝ} {m : ℕ} {d A B C a : ℝ}
    (u : ℝ → ℝ → ℝ) (φC : ℝ → ℂ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hαm : α + (m : ℝ) ≠ 0) (hφ : ContDiffOn ℝ ∞ φC (Set.Ioi 0))
    (hode : ∀ z > 0, riemannLiouvilleDerivOrder N α 0 (fun s ↦ (φC s).re) z =
      z ^ m * realEulerCauchyOp 2 (reducedCoeffs α m d A B C a) (fun s ↦ (φC s).re) z)
    (huv : ∀ y s, 0 < y → 0 < s → u y s = y ^ a * (φC (similarityVar α m d y s)).re) :
    riemannLiouvilleDerivOrder N α 0 (fun s ↦ u x s) t =
      t ^ m * realAnomalousSpatialOp d A B C u x t :=
  real_pde_congr_on_pos u
    (fun y s ↦ y ^ a * (φC (similarityVar α m d y s)).re) hx ht
    (real_ansatz_solves_real_anomalous_pde_of_reduced_ode N α m d A B C a hαm
      ((Complex.reCLM.contDiff.comp_contDiffOn hφ).of_le (by norm_cast)) hode hx ht)
    huv

private lemma reducedCoeffs_two_pos {α : ℝ} (hα : 0 < α) (m : ℕ) {d A : ℝ}
    (hA : 0 < A) (hd : d ≠ 2) (B C a : ℝ) :
    0 < reducedCoeffs α m d A B C a 2 := by
  rw [reducedCoeffs_two]
  have hαm : 0 < α + (m : ℝ) := by positivity
  exact div_pos (mul_pos hA (sq_pos_of_ne_zero (sub_ne_zero.mpr hd))) (pow_pos hαm 2)

private lemma eulerCauchyCharPoly_zero_fact (K : ℝ) :
    (Polynomial.eulerCauchyCharPoly 0 (fun _ : Fin 1 ↦ K)).map Complex.ofRealHom =
      Polynomial.C (K : ℂ) * ∏ i : Fin 0, (Polynomial.X - Polynomial.C (Fin.elim0 i)) := by
  rw [Polynomial.eulerCauchyCharPoly_zero, Polynomial.map_C, Fin.prod_univ_zero, mul_one]
  rfl

private lemma not_nat_of_pos_of_lt_one {α : ℝ} (hα : 0 < α) (hα_lt : α < 1) :
    ¬ ∃ N : ℕ, α = N := fun ⟨N, hN⟩ ↦ by
  rcases N with _ | N
  · simp only [Nat.cast_zero] at hN; linarith
  · have hge : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    linarith

end Helpers

/-! ### 1. Theorem 1 Part 1: Fox $H$-Function Solutions ($0 < \alpha < 2$, $d \ne 2$) -/

section Part1FoxH

/-- Temporal $C^\infty$ regularity of `anomalousFoxHSol` on $(0, \infty)$ for $0 < \alpha < 2$,
$A > 0$, $d \ne 2$, and $x > 0$. -/
theorem contDiffOn_t_anomalousFoxHSol {α : ℝ} (hα : 0 < α) (hα_lt : α < 2)
    (m : ℕ) {d A : ℝ} (hA : 0 < A) (hd : d ≠ 2) (B C a : ℝ) (c₁ : ℂ)
    {x : ℝ} (hx : 0 < x) :
    ContDiffOn ℝ ∞ (fun s ↦ anomalousFoxHSol α m d A B C a c₁ x s) (Set.Ioi 0) := by
  have hαm : 0 < α + (m : ℝ) := by positivity
  have ha_top := reducedCoeffs_two_pos hα m hA hd B C a
  have hcd := contDiffOn_t_ansatz
    (contDiffOn_eulerCauchyFoxHSol (m := m) (n := 2) hα (by exact_mod_cast hα_lt) ha_top
      (charRootPair α m d A B C a) c₁)
    α m d a hx
  exact hcd.congr fun s hs ↦
    anomalousFoxHSol_eq_ansatz_eulerCauchyFoxHSol α m d A B C a hαm.ne' c₁ hx (mem_Ioi.mp hs)

/-- Spatial $C^\infty$ regularity of `anomalousFoxHSol` on $(0, \infty)$ for $0 < \alpha < 2$,
$A > 0$, $d \ne 2$, and $t > 0$. -/
theorem contDiffOn_x_anomalousFoxHSol {α : ℝ} (hα : 0 < α) (hα_lt : α < 2)
    (m : ℕ) {d A : ℝ} (hA : 0 < A) (hd : d ≠ 2) (B C a : ℝ) (c₁ : ℂ)
    {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ ∞ (fun y ↦ anomalousFoxHSol α m d A B C a c₁ y t) (Set.Ioi 0) := by
  have hαm : 0 < α + (m : ℝ) := by positivity
  have ha_top := reducedCoeffs_two_pos hα m hA hd B C a
  have hcd := contDiffOn_x_ansatz
    (contDiffOn_eulerCauchyFoxHSol (m := m) (n := 2) hα (by exact_mod_cast hα_lt) ha_top
      (charRootPair α m d A B C a) c₁)
    α m d a ht
  exact hcd.congr fun y hy ↦
    anomalousFoxHSol_eq_ansatz_eulerCauchyFoxHSol α m d A B C a hαm.ne' c₁ (mem_Ioi.mp hy) ht

/-- **Theorem 1 Part 1**: for $0 < \alpha < 2$, $A > 0$, and
$d \ne 2$, `anomalousFoxHSol` solves the anomalous diffusion PDE `(1)` on $(0, \infty)^2$. -/
theorem anomalousFoxHSol_solves_pde {α : ℝ} (hα : 0 < α) (hα_lt : α < 2)
    (m : ℕ) {d A : ℝ} (hA : 0 < A) (hd : d ≠ 2) (B C a : ℝ) (c₁ : ℂ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0
        (fun s ↦ anomalousFoxHSol α m d A B C a c₁ x s) t =
      ((t ^ m : ℝ) : ℂ) *
        anomalousSpatialOp d A B C (anomalousFoxHSol α m d A B C a c₁) x t := by
  have hαm : 0 < α + (m : ℝ) := by positivity
  have ha_top := reducedCoeffs_two_pos hα m hA hd B C a
  have hfact := eulerCauchyCharPoly_reducedCoeffs_eq (α := α) (m := m) (d := d) (A := A)
    B C a hA hd hαm
  refine complex_ansatz_pde_of_reduced_ode
    (anomalousFoxHSol α m d A B C a c₁)
    (eulerCauchyFoxHSol α m 2 (reducedCoeffs α m d A B C a 2) (charRootPair α m d A B C a) c₁)
    hx ht hαm.ne'
    (contDiffOn_eulerCauchyFoxHSol (m := m) (n := 2) hα (by exact_mod_cast hα_lt) ha_top
      (charRootPair α m d A B C a) c₁)
    (fun z hz ↦ eulerCauchyFoxHSol_solves_ode hα (by exact_mod_cast hα_lt) _ ha_top _ hfact
      c₁ hz)
    (fun y s hy hs ↦
      anomalousFoxHSol_eq_ansatz_eulerCauchyFoxHSol α m d A B C a hαm.ne' c₁ hy hs)

/-- Specialization of `anomalousFoxHSol_solves_pde` to $0 < \alpha < 1$ using
`MeasureTheory.riemannLiouvilleDeriv`. -/
theorem anomalousFoxHSol_solves_pde_of_lt_one {α : ℝ} (hα : 0 < α) (hα_lt : α < 1)
    (m : ℕ) {d A : ℝ} (hA : 0 < A) (hd : d ≠ 2) (B C a : ℝ) (c₁ : ℂ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleDeriv α 0
        (fun s ↦ anomalousFoxHSol α m d A B C a c₁ x s) t =
      ((t ^ m : ℝ) : ℂ) *
        anomalousSpatialOp d A B C (anomalousFoxHSol α m d A B C a c₁) x t := by
  have hpde := anomalousFoxHSol_solves_pde hα (lt_trans hα_lt one_lt_two) m hA hd B C a c₁ hx ht
  rwa [Nat.floor_eq_zero.mpr hα_lt, zero_add,
    MeasureTheory.riemannLiouvilleDerivOrder_one] at hpde

/-- Real-valuedness of `anomalousFoxHSol` on $(0, \infty)^2$ for real $c_1$ across all
discriminant signs. -/
theorem im_anomalousFoxHSol_eq_zero {α : ℝ} (hα : 0 < α)
    (m : ℕ) {d A : ℝ} (hA : 0 < A) (hd : d ≠ 2) (B C a : ℝ) (c₁ : ℝ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    (anomalousFoxHSol α m d A B C a (c₁ : ℂ) x t).im = 0 := by
  have hαm : 0 < α + (m : ℝ) := by positivity
  have ha_top := reducedCoeffs_two_pos hα m hA hd B C a
  rw [anomalousFoxHSol_eq_ansatz_eulerCauchyFoxHSol α m d A B C a hαm.ne' (c₁ : ℂ) hx ht,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    im_eulerCauchyFoxHSol_eq_zero_of_conj_perm hα ha_top
      (exists_perm_conj_charRootPair α m d A B C a) c₁ (similarityVar_pos α m d hx ht),
    mul_zero, zero_mul, add_zero]

/-- Real-part PDE theorem for `anomalousFoxHSol` on $(0, \infty)^2$ for $0 < \alpha < 2$, $A > 0$,
$d \ne 2$, and $c_1 \in \mathbb{R}$, valid across all discriminant signs. -/
theorem re_anomalousFoxHSol_solves_real_pde {α : ℝ} (hα : 0 < α) (hα_lt : α < 2)
    (m : ℕ) {d A : ℝ} (hA : 0 < A) (hd : d ≠ 2) (B C a : ℝ) (c₁ : ℝ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0
        (fun s ↦ (anomalousFoxHSol α m d A B C a (c₁ : ℂ) x s).re) t =
      t ^ m * realAnomalousSpatialOp d A B C
        (fun y s ↦ (anomalousFoxHSol α m d A B C a (c₁ : ℂ) y s).re) x t := by
  have hαm : 0 < α + (m : ℝ) := by positivity
  have ha_top := reducedCoeffs_two_pos hα m hA hd B C a
  have hfact := eulerCauchyCharPoly_reducedCoeffs_eq (α := α) (m := m) (d := d) (A := A)
    B C a hA hd hαm
  refine real_ansatz_pde_of_reduced_ode
    (fun y s ↦ (anomalousFoxHSol α m d A B C a (c₁ : ℂ) y s).re)
    (eulerCauchyFoxHSol α m 2 (reducedCoeffs α m d A B C a 2) (charRootPair α m d A B C a)
      (c₁ : ℂ))
    hx ht hαm.ne'
    (contDiffOn_eulerCauchyFoxHSol (m := m) (n := 2) hα (by exact_mod_cast hα_lt) ha_top
      (charRootPair α m d A B C a) (c₁ : ℂ))
    (fun z hz ↦ re_eulerCauchyFoxHSol_solves_ode hα (by exact_mod_cast hα_lt) _ ha_top hfact
      (exists_perm_conj_charRootPair α m d A B C a) c₁ hz)
    fun y s hy hs ↦ ?_
  have h := congrArg Complex.re
    (anomalousFoxHSol_eq_ansatz_eulerCauchyFoxHSol α m d A B C a hαm.ne' (c₁ : ℂ) hy hs)
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h

/-- Specialization of `re_anomalousFoxHSol_solves_real_pde` to $0 < \alpha < 1$ using
`MeasureTheory.riemannLiouvilleDeriv`. -/
theorem re_anomalousFoxHSol_solves_real_pde_of_lt_one {α : ℝ} (hα : 0 < α) (hα_lt : α < 1)
    (m : ℕ) {d A : ℝ} (hA : 0 < A) (hd : d ≠ 2) (B C a : ℝ) (c₁ : ℝ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleDeriv α 0
        (fun s ↦ (anomalousFoxHSol α m d A B C a (c₁ : ℂ) x s).re) t =
      t ^ m * realAnomalousSpatialOp d A B C
        (fun y s ↦ (anomalousFoxHSol α m d A B C a (c₁ : ℂ) y s).re) x t := by
  have hpde := re_anomalousFoxHSol_solves_real_pde hα (lt_trans hα_lt one_lt_two)
    m hA hd B C a c₁ hx ht
  rwa [Nat.floor_eq_zero.mpr hα_lt, zero_add,
    MeasureTheory.riemannLiouvilleDerivOrder_one] at hpde

end Part1FoxH

/-! ### 2. Theorem 1 Part 2: Generalized Wright Solutions ($\alpha > 2$, $d \ne 2$) -/

section Part2Wright

/-- Temporal $C^\infty$ regularity of `anomalousWrightMode` on $(0, \infty)$ for $\alpha > 2$ and
$x > 0$. -/
theorem contDiffOn_t_anomalousWrightMode {α : ℝ} (hα : 2 < α)
    (m : ℕ) (d A B C a : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    ContDiffOn ℝ ∞ (fun s ↦ anomalousWrightMode α m d A B C a k x s) (Set.Ioi 0) := by
  have hαm : 0 < α + (m : ℝ) := by positivity
  have hcd := contDiffOn_t_ansatz
    (contDiffOn_eulerCauchyWrightMode (m := m) (n := 2) (by exact_mod_cast hα)
      (reducedCoeffs α m d A B C a 2) (charRootPair α m d A B C a) k)
    α m d a hx
  exact hcd.congr fun s hs ↦
    anomalousWrightMode_eq_ansatz_eulerCauchyWrightMode α m d A B C a hαm.ne' k hx (mem_Ioi.mp hs)

/-- Spatial $C^\infty$ regularity of `anomalousWrightMode` on $(0, \infty)$ for $\alpha > 2$ and
$t > 0$. -/
theorem contDiffOn_x_anomalousWrightMode {α : ℝ} (hα : 2 < α)
    (m : ℕ) (d A B C a : ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ ∞ (fun y ↦ anomalousWrightMode α m d A B C a k y t) (Set.Ioi 0) := by
  have hαm : 0 < α + (m : ℝ) := by positivity
  have hcd := contDiffOn_x_ansatz
    (contDiffOn_eulerCauchyWrightMode (m := m) (n := 2) (by exact_mod_cast hα)
      (reducedCoeffs α m d A B C a 2) (charRootPair α m d A B C a) k)
    α m d a ht
  exact hcd.congr fun y hy ↦
    anomalousWrightMode_eq_ansatz_eulerCauchyWrightMode α m d A B C a hαm.ne' k (mem_Ioi.mp hy) ht

/-- Temporal $C^\infty$ regularity of `anomalousWrightSol` on $(0, \infty)$ for $\alpha > 2$ and
$x > 0$. -/
theorem contDiffOn_t_anomalousWrightSol {α : ℝ} (hα : 2 < α)
    (m : ℕ) (d A B C a : ℝ) (c : ℕ → ℂ) {x : ℝ} (hx : 0 < x) :
    ContDiffOn ℝ ∞ (fun s ↦ anomalousWrightSol α m d A B C a c x s) (Set.Ioi 0) := by
  have hαm : 0 < α + (m : ℝ) := by positivity
  have hcd := contDiffOn_t_ansatz
    (contDiffOn_eulerCauchyWrightSol (m := m) (n := 2) (by exact_mod_cast hα)
      (reducedCoeffs α m d A B C a 2) (charRootPair α m d A B C a) c)
    α m d a hx
  exact hcd.congr fun s hs ↦
    anomalousWrightSol_eq_ansatz_eulerCauchyWrightSol α m d A B C a hαm.ne' c hx (mem_Ioi.mp hs)

/-- Spatial $C^\infty$ regularity of `anomalousWrightSol` on $(0, \infty)$ for $\alpha > 2$ and
$t > 0$. -/
theorem contDiffOn_x_anomalousWrightSol {α : ℝ} (hα : 2 < α)
    (m : ℕ) (d A B C a : ℝ) (c : ℕ → ℂ) {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ ∞ (fun y ↦ anomalousWrightSol α m d A B C a c y t) (Set.Ioi 0) := by
  have hαm : 0 < α + (m : ℝ) := by positivity
  have hcd := contDiffOn_x_ansatz
    (contDiffOn_eulerCauchyWrightSol (m := m) (n := 2) (by exact_mod_cast hα)
      (reducedCoeffs α m d A B C a 2) (charRootPair α m d A B C a) c)
    α m d a ht
  exact hcd.congr fun y hy ↦
    anomalousWrightSol_eq_ansatz_eulerCauchyWrightSol α m d A B C a hαm.ne' c (mem_Ioi.mp hy) ht

/-- Single-mode generalized Wright solution of the anomalous diffusion PDE `(1)` on
$(0, \infty)^2$ for $\alpha > 2$, $A > 0$, $d \ne 2$, and $1 \le k < 1 + \alpha$ avoiding upper
Gamma poles. -/
theorem anomalousWrightMode_solves_pde {α : ℝ} (hα : 2 < α)
    (m : ℕ) {d A : ℝ} (hA : 0 < A) (hd : d ≠ 2) (B C a : ℝ)
    {k : ℕ} (hk_ge : 1 ≤ k) (hk_lt : (k : ℝ) < 1 + α)
    (hs_pole : ∀ (i : Fin 2) (r : ℕ),
      (((α - (k : ℝ) : ℝ) : ℂ) - charRootPair α m d A B C a i) /
        ((α + (m : ℝ) : ℝ) : ℂ) + (r : ℂ) ≠ 0)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0
        (fun s ↦ anomalousWrightMode α m d A B C a k x s) t =
      ((t ^ m : ℝ) : ℂ) *
        anomalousSpatialOp d A B C (anomalousWrightMode α m d A B C a k) x t := by
  have hαm : 0 < α + (m : ℝ) := by positivity
  have hfact := eulerCauchyCharPoly_reducedCoeffs_eq (α := α) (m := m) (d := d) (A := A)
    B C a hA hd hαm
  exact complex_ansatz_pde_of_reduced_ode
    (anomalousWrightMode α m d A B C a k)
    (eulerCauchyWrightMode α m 2 (reducedCoeffs α m d A B C a 2) (charRootPair α m d A B C a) k)
    hx ht hαm.ne'
    (contDiffOn_eulerCauchyWrightMode (m := m) (n := 2) (by exact_mod_cast hα)
      (reducedCoeffs α m d A B C a 2) (charRootPair α m d A B C a) k)
    (fun z hz ↦ eulerCauchyWrightMode_solves_ode (by exact_mod_cast hα) _ _ _ hfact
      hk_ge hk_lt hs_pole hz)
    (fun y s hy hs ↦
      anomalousWrightMode_eq_ansatz_eulerCauchyWrightMode α m d A B C a hαm.ne' k hy hs)

/-- Superposition of generalized Wright modes over `Finset.Icc 1 ⌈α⌉₊` solves the anomalous
diffusion PDE `(1)` on $(0, \infty)^2$ for all $\alpha > 2$ (including integer $\alpha$),
$A > 0$, and $d \ne 2$. -/
theorem anomalousWright_Icc_ceil_solves_pde {α : ℝ} (hα : 2 < α)
    (m : ℕ) {d A : ℝ} (hA : 0 < A) (hd : d ≠ 2) (B C a : ℝ)
    (hs_pole : ∀ k ∈ Finset.Icc 1 ⌈α⌉₊, ∀ (i : Fin 2) (r : ℕ),
      (((α - (k : ℝ) : ℝ) : ℂ) - charRootPair α m d A B C a i) /
        ((α + (m : ℝ) : ℝ) : ℂ) + (r : ℂ) ≠ 0)
    (c : ℕ → ℂ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0
        (fun s ↦ ∑ k ∈ Finset.Icc 1 ⌈α⌉₊, c k * anomalousWrightMode α m d A B C a k x s) t =
      ((t ^ m : ℝ) : ℂ) * anomalousSpatialOp d A B C
        (fun y s ↦ ∑ k ∈ Finset.Icc 1 ⌈α⌉₊,
          c k * anomalousWrightMode α m d A B C a k y s) x t := by
  have hαm : 0 < α + (m : ℝ) := by positivity
  have hfact := eulerCauchyCharPoly_reducedCoeffs_eq (α := α) (m := m) (d := d) (A := A)
    B C a hA hd hαm
  refine complex_ansatz_pde_of_reduced_ode
    (fun y s ↦ ∑ k ∈ Finset.Icc 1 ⌈α⌉₊, c k * anomalousWrightMode α m d A B C a k y s)
    (fun z ↦ ∑ k ∈ Finset.Icc 1 ⌈α⌉₊, c k * eulerCauchyWrightMode α m 2
      (reducedCoeffs α m d A B C a 2) (charRootPair α m d A B C a) k z)
    hx ht hαm.ne'
    (ContDiffOn.sum fun k _ ↦ contDiffOn_const.mul
      (contDiffOn_eulerCauchyWrightMode (m := m) (n := 2) (by exact_mod_cast hα)
        (reducedCoeffs α m d A B C a 2) (charRootPair α m d A B C a) k))
    (fun z hz ↦ eulerCauchyWright_Icc_ceil_solves_ode (by exact_mod_cast hα) _ _ _ hfact
      hs_pole c hz)
    fun y s hy hs ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [anomalousWrightMode_eq_ansatz_eulerCauchyWrightMode α m d A B C a hαm.ne' k hy hs]
  ring

/-- **Theorem 1 Part 2**: for non-integer $\alpha > 2$, $A > 0$, and $d \ne 2$,
`anomalousWrightSol` solves the anomalous diffusion PDE `(1)` on $(0, \infty)^2$. -/
theorem anomalousWrightSol_solves_pde {α : ℝ} (hα : 2 < α) (hα_not_nat : ¬ ∃ N : ℕ, α = N)
    (m : ℕ) {d A : ℝ} (hA : 0 < A) (hd : d ≠ 2) (B C a : ℝ)
    (hs_pole : ∀ k ∈ Finset.Icc 1 (⌊α⌋₊ + 1), ∀ (i : Fin 2) (r : ℕ),
      (((α - (k : ℝ) : ℝ) : ℂ) - charRootPair α m d A B C a i) /
        ((α + (m : ℝ) : ℝ) : ℂ) + (r : ℂ) ≠ 0)
    (c : ℕ → ℂ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0
        (fun s ↦ anomalousWrightSol α m d A B C a c x s) t =
      ((t ^ m : ℝ) : ℂ) *
        anomalousSpatialOp d A B C (anomalousWrightSol α m d A B C a c) x t := by
  have hαm : 0 < α + (m : ℝ) := by positivity
  have hfact := eulerCauchyCharPoly_reducedCoeffs_eq (α := α) (m := m) (d := d) (A := A)
    B C a hA hd hαm
  exact complex_ansatz_pde_of_reduced_ode
    (anomalousWrightSol α m d A B C a c)
    (eulerCauchyWrightSol α m 2 (reducedCoeffs α m d A B C a 2) (charRootPair α m d A B C a) c)
    hx ht hαm.ne'
    (contDiffOn_eulerCauchyWrightSol (m := m) (n := 2) (by exact_mod_cast hα)
      (reducedCoeffs α m d A B C a 2) (charRootPair α m d A B C a) c)
    (fun z hz ↦ eulerCauchyWrightSol_solves_ode (by exact_mod_cast hα) hα_not_nat _ _ _ hfact
      hs_pole c hz)
    (fun y s hy hs ↦
      anomalousWrightSol_eq_ansatz_eulerCauchyWrightSol α m d A B C a hαm.ne' c hy hs)

/-- Real-valuedness of `anomalousWrightMode` across all discriminant signs. -/
theorem im_anomalousWrightMode_eq_zero (α : ℝ) (m : ℕ) (d A B C a : ℝ) (k : ℕ) (x t : ℝ) :
    (anomalousWrightMode α m d A B C a k x t).im = 0 := by
  obtain ⟨σ, hσ⟩ := exists_perm_conj_charRootPair α m d A B C a
  let A_up := eulerCauchyWrightUpperPairs α m 2 (charRootPair α m d A B C a) k
  let B_lo : Fin 1 → ℂ × ℝ := ![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))]
  let σ_pre : Equiv.Perm (Fin (2 + m)) :=
    finSumFinEquiv.symm.trans ((σ.sumCongr (Equiv.refl (Fin m))).trans finSumFinEquiv)
  let σ' : Equiv.Perm (Fin ((2 + m) + 1)) :=
    { toFun := Fin.lastCases (Fin.last (2 + m)) fun i ↦ (σ_pre i).castSucc
      invFun := Fin.lastCases (Fin.last (2 + m)) fun i ↦ (σ_pre.symm i).castSucc
      left_inv := fun i ↦ by refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      right_inv := fun i ↦ by refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp }
  have hA_conj : ∀ i : Fin ((2 + m) + 1), A_up (σ' i) = (conj (A_up i).1, (A_up i).2) := by
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hσ_last : σ' (Fin.last (2 + m)) = Fin.last (2 + m) := by simp [σ']
      rw [hσ_last]
      simp [A_up, eulerCauchyWrightUpperPairs_apply, eulerCauchyWrightUpperA_def]
    · have hσ_succ : σ' j.castSucc = (σ_pre j).castSucc := by simp [σ']
      rw [hσ_succ]
      refine Fin.addCases (fun i₀ ↦ ?_) (fun i₁ ↦ ?_) j
      · have hpre : σ_pre (Fin.castAdd m i₀) = Fin.castAdd m (σ i₀) := by
          simp [σ_pre, finSumFinEquiv_apply_left]
        rw [hpre]
        simp only [A_up, eulerCauchyWrightUpperPairs_apply, eulerCauchyWrightUpperA_def,
          Fin.snoc_castSucc, Fin.append_left, hσ i₀]
        ext <;> simp [map_div₀, map_sub]
      · have hpre : σ_pre (Fin.natAdd 2 i₁) = Fin.natAdd 2 i₁ := by
          simp [σ_pre, finSumFinEquiv_apply_right]
        rw [hpre]
        simp only [A_up, eulerCauchyWrightUpperPairs_apply, eulerCauchyWrightUpperA_def,
          Fin.snoc_castSucc, Fin.append_right]
        ext <;> simp
  have hB_conj : ∀ j : Fin 1, conj (B_lo j).1 = (B_lo j).1 := fun j ↦ by
    fin_cases j; simp [B_lo]
  let w : ℝ := A * (d - 2) ^ 2 * (α + (m : ℝ)) ^ m * x ^ (d - 2) * t ^ (α + (m : ℝ))
  have hconj_fw : conj (Complex.foxWright A_up B_lo (w : ℂ)) =
      Complex.foxWright A_up B_lo (w : ℂ) := by
    rw [Complex.foxWright_def, Complex.conj_tsum]
    have hterm : ∀ r : ℕ, conj (Complex.foxWrightCoeff A_up B_lo r * (w : ℂ) ^ r) =
        Complex.foxWrightCoeff (A_up ∘ σ') B_lo r * (w : ℂ) ^ r := fun r ↦ by
      rw [map_mul, map_pow, Complex.conj_ofReal, Complex.foxWrightCoeff_def,
        Complex.foxWrightCoeff_def, map_div₀, map_mul, map_prod, map_prod, map_natCast]
      simp only [← Complex.Gamma_conj, map_add, map_mul, map_natCast, Complex.conj_ofReal]
      refine congr_arg (· * (w : ℂ) ^ r)
        (congr_arg₂ (· / ·) ?_ (congr_arg (· * (r.factorial : ℂ)) ?_))
      · exact Finset.prod_congr rfl fun i _ ↦ by rw [Function.comp_apply, hA_conj i]
      · exact Finset.prod_congr rfl fun j _ ↦ by rw [hB_conj j]
    refine (tsum_congr hterm).trans ?_
    rw [← Complex.foxWright_def, ← Complex.foxWright_def,
      Complex.foxWright_comp_equiv_left σ' A_up B_lo (w : ℂ)]
  have hfw_im : (Complex.foxWright A_up B_lo (w : ℂ)).im = 0 := Complex.conj_eq_iff_im.mp hconj_fw
  rw [anomalousWrightMode_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  change _ * (Complex.foxWright A_up B_lo (w : ℂ)).im + 0 * _ = 0
  rw [hfw_im, mul_zero, zero_mul, add_zero]

/-- Real-valuedness of `anomalousWrightSol` for real coefficients $c : \mathbb{N} \to \mathbb{R}$
across all discriminant signs. -/
theorem im_anomalousWrightSol_eq_zero (α : ℝ) (m : ℕ) (d A B C a : ℝ)
    (c : ℕ → ℝ) (x t : ℝ) :
    (anomalousWrightSol α m d A B C a (fun k ↦ (c k : ℂ)) x t).im = 0 := by
  rw [anomalousWrightSol_eq_sum_modes, Complex.im_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    im_anomalousWrightMode_eq_zero α m d A B C a k x t, mul_zero, zero_mul, add_zero]

/-- Real-part PDE theorem for the `Finset.Icc 1 ⌈α⌉₊` generalized Wright superposition on
$(0, \infty)^2$ for all $\alpha > 2$, $A > 0$, $d \ne 2$, and real coefficients, across all
discriminant signs. -/
theorem re_anomalousWright_Icc_ceil_solves_real_pde {α : ℝ} (hα : 2 < α)
    (m : ℕ) {d A : ℝ} (hA : 0 < A) (hd : d ≠ 2) (B C a : ℝ)
    (hs_pole : ∀ k ∈ Finset.Icc 1 ⌈α⌉₊, ∀ (i : Fin 2) (r : ℕ),
      (((α - (k : ℝ) : ℝ) : ℂ) - charRootPair α m d A B C a i) /
        ((α + (m : ℝ) : ℝ) : ℂ) + (r : ℂ) ≠ 0)
    (c : ℕ → ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0
        (fun s ↦ (∑ k ∈ Finset.Icc 1 ⌈α⌉₊,
          (c k : ℂ) * anomalousWrightMode α m d A B C a k x s).re) t =
      t ^ m * realAnomalousSpatialOp d A B C
        (fun y s ↦ (∑ k ∈ Finset.Icc 1 ⌈α⌉₊,
          (c k : ℂ) * anomalousWrightMode α m d A B C a k y s).re) x t := by
  have hαm : 0 < α + (m : ℝ) := by positivity
  have hfact := eulerCauchyCharPoly_reducedCoeffs_eq (α := α) (m := m) (d := d) (A := A)
    B C a hA hd hαm
  refine real_ansatz_pde_of_reduced_ode
    (fun y s ↦ (∑ k ∈ Finset.Icc 1 ⌈α⌉₊,
      (c k : ℂ) * anomalousWrightMode α m d A B C a k y s).re)
    (fun z ↦ ∑ k ∈ Finset.Icc 1 ⌈α⌉₊, (c k : ℂ) * eulerCauchyWrightMode α m 2
      (reducedCoeffs α m d A B C a 2) (charRootPair α m d A B C a) k z)
    hx ht hαm.ne'
    (ContDiffOn.sum fun k _ ↦ contDiffOn_const.mul
      (contDiffOn_eulerCauchyWrightMode (m := m) (n := 2) (by exact_mod_cast hα)
        (reducedCoeffs α m d A B C a 2) (charRootPair α m d A B C a) k))
    (fun z hz ↦ re_eulerCauchyWright_Icc_ceil_solves_real_ode (by exact_mod_cast hα) _ _ hfact
      (exists_perm_conj_charRootPair α m d A B C a) hs_pole c hz)
    fun y s hy hs ↦ ?_
  have hsum : (∑ k ∈ Finset.Icc 1 ⌈α⌉₊,
      (c k : ℂ) * anomalousWrightMode α m d A B C a k y s) =
      ((y ^ a : ℝ) : ℂ) * ∑ k ∈ Finset.Icc 1 ⌈α⌉₊, (c k : ℂ) *
        eulerCauchyWrightMode α m 2 (reducedCoeffs α m d A B C a 2)
          (charRootPair α m d A B C a) k (similarityVar α m d y s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [anomalousWrightMode_eq_ansatz_eulerCauchyWrightMode α m d A B C a hαm.ne' k hy hs]
    ring
  have hre := congrArg Complex.re hsum
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hre

/-- Real-part PDE theorem for `anomalousWrightSol` on $(0, \infty)^2$ for non-integer
$\alpha > 2$, $A > 0$, $d \ne 2$, and real coefficients $c : \mathbb{N} \to \mathbb{R}$, valid
across all discriminant signs. -/
theorem re_anomalousWrightSol_solves_real_pde {α : ℝ} (hα : 2 < α)
    (hα_not_nat : ¬ ∃ N : ℕ, α = N) (m : ℕ) {d A : ℝ} (hA : 0 < A) (hd : d ≠ 2) (B C a : ℝ)
    (hs_pole : ∀ k ∈ Finset.Icc 1 (⌊α⌋₊ + 1), ∀ (i : Fin 2) (r : ℕ),
      (((α - (k : ℝ) : ℝ) : ℂ) - charRootPair α m d A B C a i) /
        ((α + (m : ℝ) : ℝ) : ℂ) + (r : ℂ) ≠ 0)
    (c : ℕ → ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0
        (fun s ↦ (anomalousWrightSol α m d A B C a (fun k ↦ (c k : ℂ)) x s).re) t =
      t ^ m * realAnomalousSpatialOp d A B C
        (fun y s ↦ (anomalousWrightSol α m d A B C a (fun k ↦ (c k : ℂ)) y s).re) x t := by
  have hαm : 0 < α + (m : ℝ) := by positivity
  have hfact := eulerCauchyCharPoly_reducedCoeffs_eq (α := α) (m := m) (d := d) (A := A)
    B C a hA hd hαm
  refine real_ansatz_pde_of_reduced_ode
    (fun y s ↦ (anomalousWrightSol α m d A B C a (fun k ↦ (c k : ℂ)) y s).re)
    (eulerCauchyWrightSol α m 2 (reducedCoeffs α m d A B C a 2) (charRootPair α m d A B C a)
      (fun k ↦ (c k : ℂ)))
    hx ht hαm.ne'
    (contDiffOn_eulerCauchyWrightSol (m := m) (n := 2) (by exact_mod_cast hα)
      (reducedCoeffs α m d A B C a 2) (charRootPair α m d A B C a) (fun k ↦ (c k : ℂ)))
    (fun z hz ↦ re_eulerCauchyWrightSol_solves_real_ode (by exact_mod_cast hα) hα_not_nat _ _
      hfact (exists_perm_conj_charRootPair α m d A B C a) hs_pole c hz)
    fun y s hy hs ↦ ?_
  have h := congrArg Complex.re
    (anomalousWrightSol_eq_ansatz_eulerCauchyWrightSol α m d A B C a hαm.ne'
      (fun k ↦ (c k : ℂ)) hy hs)
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h

/-- Real PDE theorem for `realAnomalousWrightSol` on $(0, \infty)^2$ when
$0 \le \mathrm{charDiscriminant}\, A\, B\, C$. -/
theorem realAnomalousWrightSol_solves_real_pde {α : ℝ} (hα : 2 < α)
    (hα_not_nat : ¬ ∃ N : ℕ, α = N) (m : ℕ) {d A : ℝ} (hA : 0 < A) (hd : d ≠ 2)
    {B C : ℝ} (hD : 0 ≤ charDiscriminant A B C) (a : ℝ)
    (hs_pole : ∀ k ∈ Finset.Icc 1 (⌊α⌋₊ + 1), ∀ (i : Fin 2) (r : ℕ),
      (((α - (k : ℝ) : ℝ) : ℂ) - charRootPair α m d A B C a i) /
        ((α + (m : ℝ) : ℝ) : ℂ) + (r : ℂ) ≠ 0)
    (c : ℕ → ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0
        (fun s ↦ realAnomalousWrightSol α m d A B C a c x s) t =
      t ^ m * realAnomalousSpatialOp d A B C (realAnomalousWrightSol α m d A B C a c) x t := by
  have hαm : 0 < α + (m : ℝ) := by positivity
  refine real_pde_congr_on_pos
    (realAnomalousWrightSol α m d A B C a c)
    (fun y s ↦ (anomalousWrightSol α m d A B C a (fun k ↦ (c k : ℂ)) y s).re)
    hx ht
    (re_anomalousWrightSol_solves_real_pde hα hα_not_nat m hA hd B C a hs_pole c hx ht)
    fun y s hy hs ↦ ?_
  have hre := realAnomalousWrightSol_eq_re_ansatz_eulerCauchyWrightSol α m d A B C a hD hαm.ne'
    c hy hs
  have hc := congrArg Complex.re
    (anomalousWrightSol_eq_ansatz_eulerCauchyWrightSol α m d A B C a hαm.ne'
      (fun k ↦ (c k : ℂ)) hy hs)
  rw [hre]
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
    hc.symm

end Part2Wright

/-! ### 3. Theorem 1 Part 3: Critical Exponent $d = 2$ Solutions ($\alpha > 0$) -/

section Part3Degenerate

/-- Temporal $C^\infty$ regularity of `anomalousDegenerateMode` on $(0, \infty)$ for $\alpha > 0$.
-/
theorem contDiffOn_t_anomalousDegenerateMode {α : ℝ} (hα : 0 < α)
    (m : ℕ) (A B C a : ℝ) (k : ℕ) (x : ℝ) :
    ContDiffOn ℝ ∞ (fun s ↦ anomalousDegenerateMode α m A B C a k x s) (Set.Ioi 0) := by
  have hcd := (contDiffOn_const (c := ((x ^ a : ℝ) : ℂ))).mul
    (contDiffOn_eulerCauchyWrightMode (m := m) (n := 0) (by exact_mod_cast hα)
      (charConstantK A B C a) Fin.elim0 k)
  exact hcd.congr fun s _ ↦ by
    rw [anomalousDegenerateMode_eq_ansatz_eulerCauchyWrightMode, similarityVar_d_eq_two]

/-- Spatial $C^\infty$ regularity of `anomalousDegenerateMode` on $(0, \infty)$. -/
theorem contDiffOn_x_anomalousDegenerateMode (α : ℝ) (m : ℕ) (A B C a : ℝ) (k : ℕ) (t : ℝ) :
    ContDiffOn ℝ ∞ (fun y ↦ anomalousDegenerateMode α m A B C a k y t) (Set.Ioi 0) := by
  have hcd := (contDiffOn_ofReal_rpow a).mul
    (contDiffOn_const (c := eulerCauchyWrightMode α m 0 (charConstantK A B C a) Fin.elim0 k t))
  exact hcd.congr fun y _ ↦ by
    rw [anomalousDegenerateMode_eq_ansatz_eulerCauchyWrightMode, similarityVar_d_eq_two]

/-- Temporal $C^\infty$ regularity of `anomalousDegenerateSol` on $(0, \infty)$ for $\alpha > 0$.
-/
theorem contDiffOn_t_anomalousDegenerateSol {α : ℝ} (hα : 0 < α)
    (m : ℕ) (A B C a : ℝ) (c : ℕ → ℂ) (x : ℝ) :
    ContDiffOn ℝ ∞ (fun s ↦ anomalousDegenerateSol α m A B C a c x s) (Set.Ioi 0) := by
  have hcd := (contDiffOn_const (c := ((x ^ a : ℝ) : ℂ))).mul
    (contDiffOn_eulerCauchyWrightSol (m := m) (n := 0) (by exact_mod_cast hα)
      (charConstantK A B C a) Fin.elim0 c)
  exact hcd.congr fun s _ ↦ by
    rw [anomalousDegenerateSol_eq_ansatz_eulerCauchyWrightSol, similarityVar_d_eq_two]

/-- Spatial $C^\infty$ regularity of `anomalousDegenerateSol` on $(0, \infty)$. -/
theorem contDiffOn_x_anomalousDegenerateSol (α : ℝ) (m : ℕ) (A B C a : ℝ)
    (c : ℕ → ℂ) (t : ℝ) :
    ContDiffOn ℝ ∞ (fun y ↦ anomalousDegenerateSol α m A B C a c y t) (Set.Ioi 0) := by
  have hcd := (contDiffOn_ofReal_rpow a).mul
    (contDiffOn_const (c := eulerCauchyWrightSol α m 0 (charConstantK A B C a) Fin.elim0 c t))
  exact hcd.congr fun y _ ↦ by
    rw [anomalousDegenerateSol_eq_ansatz_eulerCauchyWrightSol, similarityVar_d_eq_two]

/-- Single-mode $d = 2$ generalized Wright solution of the anomalous diffusion PDE `(1)` on
$(0, \infty)^2$ for $\alpha > 0$ and $1 \le k < 1 + \alpha$. -/
theorem anomalousDegenerateMode_solves_pde {α : ℝ} (hα : 0 < α)
    (m : ℕ) (A B C a : ℝ) {k : ℕ} (hk_ge : 1 ≤ k) (hk_lt : (k : ℝ) < 1 + α)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0
        (fun s ↦ anomalousDegenerateMode α m A B C a k x s) t =
      ((t ^ m : ℝ) : ℂ) *
        anomalousSpatialOp 2 A B C (anomalousDegenerateMode α m A B C a k) x t := by
  have hαm : 0 < α + (m : ℝ) := by positivity
  exact complex_ansatz_pde_of_reduced_ode
    (anomalousDegenerateMode α m A B C a k)
    (eulerCauchyWrightMode α m 0 (charConstantK A B C a) Fin.elim0 k)
    hx ht hαm.ne'
    (contDiffOn_eulerCauchyWrightMode (m := m) (n := 0) (by exact_mod_cast hα)
      (charConstantK A B C a) Fin.elim0 k)
    (fun z hz ↦ by
      rw [eulerCauchyOp_reducedCoeffs_d_eq_two]
      exact eulerCauchyWrightMode_solves_ode (by exact_mod_cast hα)
        (fun _ ↦ charConstantK A B C a) (charConstantK A B C a) Fin.elim0
        (eulerCauchyCharPoly_zero_fact (charConstantK A B C a))
        hk_ge hk_lt (fun i _ ↦ i.elim0) hz)
    (fun y s _ _ ↦
      anomalousDegenerateMode_eq_ansatz_eulerCauchyWrightMode α m A B C a k y s)

/-- Superposition over `Finset.Icc 1 ⌈α⌉₊` at $d = 2$ solves the anomalous diffusion PDE `(1)` on
$(0, \infty)^2$ for all $\alpha > 0$ (including $\alpha \in \mathbb{N}$). -/
theorem anomalousDegenerate_Icc_ceil_solves_pde {α : ℝ} (hα : 0 < α)
    (m : ℕ) (A B C a : ℝ) (c : ℕ → ℂ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0
        (fun s ↦ ∑ k ∈ Finset.Icc 1 ⌈α⌉₊, c k * anomalousDegenerateMode α m A B C a k x s) t =
      ((t ^ m : ℝ) : ℂ) * anomalousSpatialOp 2 A B C
        (fun y s ↦ ∑ k ∈ Finset.Icc 1 ⌈α⌉₊,
          c k * anomalousDegenerateMode α m A B C a k y s) x t := by
  have hαm : 0 < α + (m : ℝ) := by positivity
  refine complex_ansatz_pde_of_reduced_ode
    (fun y s ↦ ∑ k ∈ Finset.Icc 1 ⌈α⌉₊, c k * anomalousDegenerateMode α m A B C a k y s)
    (fun z ↦ ∑ k ∈ Finset.Icc 1 ⌈α⌉₊,
      c k * eulerCauchyWrightMode α m 0 (charConstantK A B C a) Fin.elim0 k z)
    hx ht hαm.ne'
    (ContDiffOn.sum fun k _ ↦ contDiffOn_const.mul
      (contDiffOn_eulerCauchyWrightMode (m := m) (n := 0) (by exact_mod_cast hα)
        (charConstantK A B C a) Fin.elim0 k))
    (fun z hz ↦ by
      rw [eulerCauchyOp_reducedCoeffs_d_eq_two]
      exact eulerCauchyWright_Icc_ceil_solves_ode (by exact_mod_cast hα)
        (fun _ ↦ charConstantK A B C a) (charConstantK A B C a) Fin.elim0
        (eulerCauchyCharPoly_zero_fact (charConstantK A B C a)) (fun _ _ i _ ↦ i.elim0) c hz)
    fun y s _ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [anomalousDegenerateMode_eq_ansatz_eulerCauchyWrightMode α m A B C a k y s]
  ring

/-- **Theorem 1 Part 3 (`\label{main}`, critical $d = 2$)**: for non-integer $\alpha > 0$,
`anomalousDegenerateSol` solves the $d = 2$ anomalous diffusion PDE `(1)` on $(0, \infty)^2$. -/
theorem anomalousDegenerateSol_solves_pde {α : ℝ} (hα : 0 < α) (hα_not_nat : ¬ ∃ N : ℕ, α = N)
    (m : ℕ) (A B C a : ℝ) (c : ℕ → ℂ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0
        (fun s ↦ anomalousDegenerateSol α m A B C a c x s) t =
      ((t ^ m : ℝ) : ℂ) *
        anomalousSpatialOp 2 A B C (anomalousDegenerateSol α m A B C a c) x t := by
  have hαm : 0 < α + (m : ℝ) := by positivity
  exact complex_ansatz_pde_of_reduced_ode
    (anomalousDegenerateSol α m A B C a c)
    (eulerCauchyWrightSol α m 0 (charConstantK A B C a) Fin.elim0 c)
    hx ht hαm.ne'
    (contDiffOn_eulerCauchyWrightSol (m := m) (n := 0) (by exact_mod_cast hα)
      (charConstantK A B C a) Fin.elim0 c)
    (fun z hz ↦ by
      rw [eulerCauchyOp_reducedCoeffs_d_eq_two]
      exact eulerCauchyWrightSol_solves_ode (by exact_mod_cast hα) hα_not_nat
        (fun _ ↦ charConstantK A B C a) (charConstantK A B C a) Fin.elim0
        (eulerCauchyCharPoly_zero_fact (charConstantK A B C a)) (fun _ _ i _ ↦ i.elim0) c hz)
    (fun y s _ _ ↦
      anomalousDegenerateSol_eq_ansatz_eulerCauchyWrightSol α m A B C a c y s)

/-- Specialization of `anomalousDegenerateSol_solves_pde` to $0 < \alpha < 1$ using
`MeasureTheory.riemannLiouvilleDeriv`. -/
theorem anomalousDegenerateSol_solves_pde_of_lt_one {α : ℝ} (hα : 0 < α) (hα_lt : α < 1)
    (m : ℕ) (A B C a : ℝ) (c : ℕ → ℂ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleDeriv α 0
        (fun s ↦ anomalousDegenerateSol α m A B C a c x s) t =
      ((t ^ m : ℝ) : ℂ) *
        anomalousSpatialOp 2 A B C (anomalousDegenerateSol α m A B C a c) x t := by
  have hpde := anomalousDegenerateSol_solves_pde hα (not_nat_of_pos_of_lt_one hα hα_lt)
    m A B C a c hx ht
  rwa [Nat.floor_eq_zero.mpr hα_lt, zero_add,
    MeasureTheory.riemannLiouvilleDerivOrder_one] at hpde

/-- Real-valuedness of `anomalousDegenerateMode`. -/
theorem im_anomalousDegenerateMode_eq_zero (α : ℝ) (m : ℕ) (A B C a : ℝ) (k : ℕ) (x t : ℝ) :
    (anomalousDegenerateMode α m A B C a k x t).im = 0 := by
  rw [← ofReal_realAnomalousDegenerateMode, Complex.ofReal_im]

/-- Real-valuedness of `anomalousDegenerateSol` for real coefficients
$c : \mathbb{N} \to \mathbb{R}$. -/
theorem im_anomalousDegenerateSol_eq_zero (α : ℝ) (m : ℕ) (A B C a : ℝ)
    (c : ℕ → ℝ) (x t : ℝ) :
    (anomalousDegenerateSol α m A B C a (fun k ↦ (c k : ℂ)) x t).im = 0 := by
  rw [← ofReal_realAnomalousDegenerateSol, Complex.ofReal_im]

/-- Real PDE theorem for the `Finset.Icc 1 ⌈α⌉₊` superposition of `realAnomalousDegenerateMode`s
at $d = 2$ for all $\alpha > 0$. -/
theorem realAnomalousDegenerate_Icc_ceil_solves_real_pde {α : ℝ} (hα : 0 < α)
    (m : ℕ) (A B C a : ℝ) (c : ℕ → ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0
        (fun s ↦ ∑ k ∈ Finset.Icc 1 ⌈α⌉₊,
          c k * realAnomalousDegenerateMode α m A B C a k x s) t =
      t ^ m * realAnomalousSpatialOp 2 A B C
        (fun y s ↦ ∑ k ∈ Finset.Icc 1 ⌈α⌉₊,
          c k * realAnomalousDegenerateMode α m A B C a k y s) x t := by
  have hαm : 0 < α + (m : ℝ) := by positivity
  refine real_ansatz_pde_of_reduced_ode
    (fun y s ↦ ∑ k ∈ Finset.Icc 1 ⌈α⌉₊, c k * realAnomalousDegenerateMode α m A B C a k y s)
    (fun z ↦ ∑ k ∈ Finset.Icc 1 ⌈α⌉₊,
      (c k : ℂ) * eulerCauchyWrightMode α m 0 (charConstantK A B C a) Fin.elim0 k z)
    hx ht hαm.ne'
    (ContDiffOn.sum fun k _ ↦ contDiffOn_const.mul
      (contDiffOn_eulerCauchyWrightMode (m := m) (n := 0) (by exact_mod_cast hα)
        (charConstantK A B C a) Fin.elim0 k))
    (fun z hz ↦ by
      rw [realEulerCauchyOp_reducedCoeffs_d_eq_two]
      exact re_eulerCauchyWright_Icc_ceil_solves_real_ode (by exact_mod_cast hα)
        (fun _ ↦ charConstantK A B C a) (charConstantK A B C a)
        (eulerCauchyCharPoly_zero_fact (charConstantK A B C a)) ⟨Equiv.refl _, fun i ↦ i.elim0⟩
        (fun _ _ i _ ↦ i.elim0) c hz)
    fun y s _ _ ↦ ?_
  have hre_sum : (∑ k ∈ Finset.Icc 1 ⌈α⌉₊, (c k : ℂ) *
        eulerCauchyWrightMode α m 0 (charConstantK A B C a) Fin.elim0 k
          (similarityVar α m 2 y s)).re =
      ∑ k ∈ Finset.Icc 1 ⌈α⌉₊, c k * (eulerCauchyWrightMode α m 0 (charConstantK A B C a)
        Fin.elim0 k (similarityVar α m 2 y s)).re := by
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [hre_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [realAnomalousDegenerateMode_eq_re_ansatz_eulerCauchyWrightMode]
  ring

/-- Real PDE theorem for `realAnomalousDegenerateSol` at $d = 2$ for non-integer $\alpha > 0$. -/
theorem realAnomalousDegenerateSol_solves_real_pde {α : ℝ} (hα : 0 < α)
    (hα_not_nat : ¬ ∃ N : ℕ, α = N) (m : ℕ) (A B C a : ℝ) (c : ℕ → ℝ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleDerivOrder (⌊α⌋₊ + 1) α 0
        (fun s ↦ realAnomalousDegenerateSol α m A B C a c x s) t =
      t ^ m * realAnomalousSpatialOp 2 A B C (realAnomalousDegenerateSol α m A B C a c) x t := by
  have hαm : 0 < α + (m : ℝ) := by positivity
  exact real_ansatz_pde_of_reduced_ode
    (realAnomalousDegenerateSol α m A B C a c)
    (eulerCauchyWrightSol α m 0 (charConstantK A B C a) Fin.elim0 (fun k ↦ (c k : ℂ)))
    hx ht hαm.ne'
    (contDiffOn_eulerCauchyWrightSol (m := m) (n := 0) (by exact_mod_cast hα)
      (charConstantK A B C a) Fin.elim0 (fun k ↦ (c k : ℂ)))
    (fun z hz ↦ by
      rw [realEulerCauchyOp_reducedCoeffs_d_eq_two]
      exact re_eulerCauchyWrightSol_solves_real_ode (by exact_mod_cast hα) hα_not_nat
        (fun _ ↦ charConstantK A B C a) (charConstantK A B C a)
        (eulerCauchyCharPoly_zero_fact (charConstantK A B C a)) ⟨Equiv.refl _, fun i ↦ i.elim0⟩
        (fun _ _ i _ ↦ i.elim0) c hz)
    (fun y s _ _ ↦
      realAnomalousDegenerateSol_eq_re_ansatz_eulerCauchyWrightSol α m A B C a c y s)

/-- Specialization of `realAnomalousDegenerateSol_solves_real_pde` to $0 < \alpha < 1$ using
`MeasureTheory.riemannLiouvilleDeriv`. -/
theorem realAnomalousDegenerateSol_solves_real_pde_of_lt_one {α : ℝ} (hα : 0 < α)
    (hα_lt : α < 1) (m : ℕ) (A B C a : ℝ) (c : ℕ → ℝ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleDeriv α 0
        (fun s ↦ realAnomalousDegenerateSol α m A B C a c x s) t =
      t ^ m * realAnomalousSpatialOp 2 A B C (realAnomalousDegenerateSol α m A B C a c) x t := by
  have hpde := realAnomalousDegenerateSol_solves_real_pde hα (not_nat_of_pos_of_lt_one hα hα_lt)
    m A B C a c hx ht
  rwa [Nat.floor_eq_zero.mpr hα_lt, zero_add,
    MeasureTheory.riemannLiouvilleDerivOrder_one] at hpde

end Part3Degenerate

/-! ### 4. Joint Non-Vacuity Witnesses (Theorem 1 Parts 1–3 and Exponential Corollary) -/

section NonVacuousWitnesses

/-- Joint non-vacuity witness for **Theorem 1 Part 1** ($0 < \alpha < 2$, $d \ne 2$), exhibiting
concrete nontrivial parameters for both $0 \le \Delta$ (`(1/2, 1, 3, 1, 5, 3, 1)`, $\Delta = 4$)
and $\Delta < 0$ (`(3/2, 2, 4, 1, 1, 1, 1)`, $\Delta = -4$), verifying both complex and real
`riemannLiouvilleDerivOrder` and $0 < \alpha < 1$ `riemannLiouvilleDeriv` PDE identities. -/
theorem theorem1_part1_nonvacuous_witness :
    0 ≤ charDiscriminant 1 5 3 ∧ charDiscriminant 1 1 1 < 0 ∧
      MeasureTheory.riemannLiouvilleDerivOrder (⌊(1 / 2 : ℝ)⌋₊ + 1) (1 / 2) 0
          (fun s ↦ anomalousFoxHSol (1 / 2) 1 3 1 5 3 1 (1 : ℂ) 1 s) 1 =
        ((1 ^ 1 : ℝ) : ℂ) * anomalousSpatialOp 3 1 5 3
          (anomalousFoxHSol (1 / 2) 1 3 1 5 3 1 (1 : ℂ)) 1 1 ∧
      MeasureTheory.riemannLiouvilleDeriv (1 / 2) 0
          (fun s ↦ (anomalousFoxHSol (1 / 2) 1 3 1 5 3 1 (1 : ℂ) 1 s).re) 1 =
        (1 : ℝ) ^ 1 * realAnomalousSpatialOp 3 1 5 3
          (fun y s ↦ (anomalousFoxHSol (1 / 2) 1 3 1 5 3 1 (1 : ℂ) y s).re) 1 1 ∧
      MeasureTheory.riemannLiouvilleDerivOrder (⌊(3 / 2 : ℝ)⌋₊ + 1) (3 / 2) 0
          (fun s ↦ anomalousFoxHSol (3 / 2) 2 4 1 1 1 1 (1 : ℂ) 1 s) 1 =
        ((1 ^ 2 : ℝ) : ℂ) * anomalousSpatialOp 4 1 1 1
          (anomalousFoxHSol (3 / 2) 2 4 1 1 1 1 (1 : ℂ)) 1 1 ∧
      MeasureTheory.riemannLiouvilleDerivOrder (⌊(3 / 2 : ℝ)⌋₊ + 1) (3 / 2) 0
          (fun s ↦ (anomalousFoxHSol (3 / 2) 2 4 1 1 1 1 (1 : ℂ) 1 s).re) 1 =
        (1 : ℝ) ^ 2 * realAnomalousSpatialOp 4 1 1 1
          (fun y s ↦ (anomalousFoxHSol (3 / 2) 2 4 1 1 1 1 (1 : ℂ) y s).re) 1 1 := by
  have hD1 : 0 ≤ charDiscriminant 1 5 3 := by rw [charDiscriminant_apply]; norm_num
  have hD2 : charDiscriminant 1 1 1 < 0 := by rw [charDiscriminant_apply]; norm_num
  exact ⟨hD1, hD2,
    anomalousFoxHSol_solves_pde (by norm_num) (by norm_num) 1 one_pos (by norm_num)
      5 3 1 (1 : ℂ) one_pos one_pos,
    re_anomalousFoxHSol_solves_real_pde_of_lt_one (by norm_num) (by norm_num) 1 one_pos
      (by norm_num) 5 3 1 1 one_pos one_pos,
    anomalousFoxHSol_solves_pde (by norm_num) (by norm_num) 2 one_pos (by norm_num)
      1 1 1 (1 : ℂ) one_pos one_pos,
    re_anomalousFoxHSol_solves_real_pde (by norm_num) (by norm_num) 2 one_pos (by norm_num)
      1 1 1 1 one_pos one_pos⟩

/-- Joint non-vacuity witness for **Theorem 1 Part 2** ($\alpha > 2$, $d \ne 2$) at
`(α = 5/2, m = 1, d = 3, A = 1, B = 5, C = 3, a = 1)`, where `charDiscriminant 1 5 3 = 4 ≥ 0`,
`s₁ = -14`, `s₂ = -7`, verifying every hypothesis including `hs_pole` and concluding both
`anomalousWrightSol_solves_pde` and `realAnomalousWrightSol_solves_real_pde`. -/
theorem theorem1_part2_nonvacuous_witness :
    charDiscriminant 1 5 3 = 4 ∧ 0 ≤ charDiscriminant 1 5 3 ∧
      realCharRootPlus (5 / 2) 1 3 1 5 3 1 = -14 ∧
      realCharRootMinus (5 / 2) 1 3 1 5 3 1 = -7 ∧
      MeasureTheory.riemannLiouvilleDerivOrder (⌊(5 / 2 : ℝ)⌋₊ + 1) (5 / 2) 0
          (fun s ↦ anomalousWrightSol (5 / 2) 1 3 1 5 3 1 (fun _ ↦ (1 : ℂ)) 1 s) 1 =
        ((1 ^ 1 : ℝ) : ℂ) * anomalousSpatialOp 3 1 5 3
          (anomalousWrightSol (5 / 2) 1 3 1 5 3 1 (fun _ ↦ (1 : ℂ))) 1 1 ∧
      MeasureTheory.riemannLiouvilleDerivOrder (⌊(5 / 2 : ℝ)⌋₊ + 1) (5 / 2) 0
          (fun s ↦ realAnomalousWrightSol (5 / 2) 1 3 1 5 3 1 (fun _ ↦ 1) 1 s) 1 =
        (1 : ℝ) ^ 1 * realAnomalousSpatialOp 3 1 5 3
          (realAnomalousWrightSol (5 / 2) 1 3 1 5 3 1 (fun _ ↦ 1)) 1 1 := by
  have hdisc : charDiscriminant 1 5 3 = 4 := by rw [charDiscriminant_apply]; norm_num
  have hD : 0 ≤ charDiscriminant 1 5 3 := by linarith
  have hsqrt : Real.sqrt (charDiscriminant 1 5 3) = 2 := by
    rw [hdisc, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs1 : realCharRootPlus (5 / 2) 1 3 1 5 3 1 = -14 := by
    rw [realCharRootPlus_def, hsqrt]; norm_num
  have hs2 : realCharRootMinus (5 / 2) 1 3 1 5 3 1 = -7 := by
    rw [realCharRootMinus_def, hsqrt]; norm_num
  have hfloor : ⌊(5 / 2 : ℝ)⌋₊ = 2 :=
    (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hnot : ¬ ∃ N : ℕ, (5 / 2 : ℝ) = N := fun ⟨N, hN⟩ ↦ by
    have h2 : 5 = 2 * N := by
      have : (5 : ℝ) = 2 * (N : ℝ) := by linarith
      exact_mod_cast this
    omega
  have hs_pole : ∀ k ∈ Finset.Icc 1 (⌊(5 / 2 : ℝ)⌋₊ + 1), ∀ (i : Fin 2) (r : ℕ),
      ((((5 / 2 : ℝ) - (k : ℝ) : ℝ) : ℂ) - charRootPair (5 / 2) 1 3 1 5 3 1 i) /
        (((5 / 2 : ℝ) + (1 : ℕ) : ℝ) : ℂ) + (r : ℂ) ≠ 0 := by
    intro k hk i r hr
    have hk_le : (k : ℝ) ≤ 3 := by
      have hmem := (Finset.mem_Icc.mp hk).2
      rw [hfloor] at hmem
      exact_mod_cast hmem
    have hsi : realCharRootPair (5 / 2) 1 3 1 5 3 1 i ≤ -7 := by
      fin_cases i <;> simp [hs1, hs2]
      norm_num
    have hre : ((((5 / 2 : ℝ) - (k : ℝ) : ℝ) : ℂ) - charRootPair (5 / 2) 1 3 1 5 3 1 i) /
          (((5 / 2 : ℝ) + (1 : ℕ) : ℝ) : ℂ) + (r : ℂ) =
        (((5 / 2 - (k : ℝ) - realCharRootPair (5 / 2) 1 3 1 5 3 1 i) / (7 / 2) +
          (r : ℝ) : ℝ) : ℂ) := by
      rw [charRootPair_of_nonneg _ _ _ _ _ _ _ hD]
      push_cast; norm_num
    rw [hre] at hr
    have hreal : (5 / 2 - (k : ℝ) - realCharRootPair (5 / 2) 1 3 1 5 3 1 i) / (7 / 2) +
        (r : ℝ) = 0 := Complex.ofReal_eq_zero.mp hr
    have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  exact ⟨hdisc, hD, hs1, hs2,
    anomalousWrightSol_solves_pde (by norm_num) hnot 1 one_pos (by norm_num) 5 3 1 hs_pole
      (fun _ ↦ (1 : ℂ)) one_pos one_pos,
    realAnomalousWrightSol_solves_real_pde (by norm_num) hnot 1 one_pos (by norm_num) hD 1 hs_pole
      (fun _ ↦ 1) one_pos one_pos⟩

/-- Joint non-vacuity witness for **Theorem 1 Part 3** ($d = 2$, $\alpha > 0$) at
`(α = 1/2, m = 1, A = 1, B = 2, C = 1, a = 1)`, showing `realAnomalousDegenerateSol` solves the
$d = 2$ `MeasureTheory.riemannLiouvilleDeriv` PDE. -/
theorem theorem1_part3_nonvacuous_witness :
    charConstantK 1 2 1 1 = 3 ∧
      MeasureTheory.riemannLiouvilleDeriv (1 / 2) 0
          (fun s ↦ realAnomalousDegenerateSol (1 / 2) 1 1 2 1 1 (fun _ ↦ 1) 1 s) 1 =
        (1 : ℝ) ^ 1 * realAnomalousSpatialOp 2 1 2 1
          (realAnomalousDegenerateSol (1 / 2) 1 1 2 1 1 (fun _ ↦ 1)) 1 1 :=
  ⟨by rw [charConstantK_apply]; norm_num,
    realAnomalousDegenerateSol_solves_real_pde_of_lt_one (by norm_num) (by norm_num) 1 1 2 1 1
      (fun _ ↦ 1) one_pos one_pos⟩

/-- Joint non-vacuity witness for the **$\alpha = 1$ Exponential Corollary** at
`(m = 1, d = 3, A = 1, B = 5, C = 3, ε = 1, c₁ = 1, x = 1, t = 1)`, verifying that
`realAnomalousExpSol` matches `(anomalousFoxHSol ...).re`, is nonzero, and solves both classical
(`deriv`) and Riemann–Liouville PDEs. -/
theorem corollary_exp_nonvacuous_witness :
    let c₀ : ℝ := (2 * Real.pi) ^ ((1 : ℝ) / 2) / Real.sqrt (1 + (1 : ℝ)) *
      ((1 + (1 : ℝ)) / (1 * (3 - 2) ^ 2)) ^
        ((3 - 2 + 1 * Real.sqrt (charDiscriminant 1 5 3)) / (3 - 2))
    realAnomalousExpSol 1 3 1 5 3 1 c₀ 1 1 =
        (anomalousFoxHSol 1 1 3 1 5 3 (expChoiceA 3 1 5 3 1) (1 : ℂ) 1 1).re ∧
      realAnomalousExpSol 1 3 1 5 3 1 c₀ 1 1 ≠ 0 ∧
      deriv (fun s ↦ realAnomalousExpSol 1 3 1 5 3 1 c₀ 1 s) 1 =
        (1 : ℝ) ^ 1 * realAnomalousSpatialOp 3 1 5 3 (realAnomalousExpSol 1 3 1 5 3 1 c₀) 1 1 ∧
      MeasureTheory.riemannLiouvilleDerivOrder (⌊(1 : ℝ)⌋₊ + 1) 1 0
          (fun s ↦ realAnomalousExpSol 1 3 1 5 3 1 c₀ 1 s) 1 =
        (1 : ℝ) ^ 1 * realAnomalousSpatialOp 3 1 5 3
          (realAnomalousExpSol 1 3 1 5 3 1 c₀) 1 1 := by
  intro c₀
  have hD : 0 ≤ charDiscriminant 1 5 3 := by rw [charDiscriminant_apply]; norm_num
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hval_pos : 0 < realAnomalousExpSol 1 3 1 5 3 1 c₀ 1 1 := by
    rw [realAnomalousExpSol_def]
    positivity
  refine ⟨?_, hval_pos.ne', ?_, ?_⟩
  · have heq := realAnomalousExpSol_eq_re_anomalousFoxHSol 1 (d := 3) (A := 1)
      (B := 5) (C := 3) (ε := 1) one_pos (by norm_num) hD (Or.inl rfl) 1 one_pos one_pos
    dsimp only [c₀]
    simpa only [Nat.cast_one, Complex.ofReal_one, one_mul] using heq
  · exact realAnomalousExpSol_solves_classical_pde 1 one_pos (by norm_num) hD (Or.inl rfl)
      c₀ one_pos one_pos
  · exact realAnomalousExpSol_solves_rl_pde 1 one_pos (by norm_num) hD (Or.inl rfl)
      c₀ one_pos one_pos

end NonVacuousWitnesses

end Papers.arxiv_2405_07285
