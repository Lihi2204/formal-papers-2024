module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica Bertolini, Hyungrok Kim, "Strings as
   Hyper-Fractons", arXiv:2410.11678 (v1), https://arxiv.org/abs/2410.11678, DOI:
   https://doi.org/10.1007/JHEP10(2025)058. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2410_11678.SubrepKernels
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Polyharmonic Equations and $p$-Form Electrodynamics

This module formalizes Section 4.1 (`\label{ssec:polyharmonic}`, `forme-frattoniche2.tex`,
lines 301–335) and the general $p$-form action, equations of motion, Gauss law,
symmetric/traceless multipole moments, and closed-string charge vanishing of Section 4.2
(`forme-frattoniche2.tex`, lines 336–374, 421–431) of Erica Bertolini and Hyungrok Kim,
*"Strings as Hyper-Fractons"* (`arXiv:2410.11678v1`), proved under standard Lean axioms:

1. **Polyharmonic equation (`Section 4.1`, `forme-frattoniche2.tex`, lines 301–335)**:
   $\Delta^m E = \rho$ admits the exact cokernel characterization
   `polyharmonic_poly_mem_iff`, an infinite tower of conserved moments
   $Q^{(l,n)} = \int |x|^{2n} x^{\langle i_1}\dots x^{i_l\rangle}\rho$ for all $l \ge 0$ and
   $0 \le n < m$ (`polyharmonic_conserved_moments`, repairing the literal $|x|^n$ weight in
   `\label{eq:polyharmonic_conserved_moments}`, disproved by
   `polyharmonic_literal_norm_pow_counterexample`), specializing for $m = 1$ (Poisson equation) to
   all harmonic polynomials (`poisson_harmonic_conserved`), and satisfies `IsHyperFractonic`
   (`isHyperFractonic_polyharmonicKernel`).
2. **$p$-form electrodynamics action, EOM, and Gauss law (`Section 4.2`, lines 336–359)**:
   relativistic $(d + 1)$-spacetime Lagrangian density `pFormLagrangianDensity`, field strength
   $F = (p + 1)\,\partial A$ (`pFormFieldStrength`), Euler–Lagrange first variation
   `pFormAction_firstVariation_eq`, equation of motion `IsPFormEOM`, and spatial Gauss law
   $\partial^j E_{j i_1\dots i_{p-1}} = \rho_{i_1\dots i_{p-1}}$ (`pForm_gaussLaw_of_eom`).
3. **Symmetric/traceless moments and closed strings (`Section 4.2`, lines 360–374, 421–431)**:
   infinite towers of conserved totally symmetric (`pForm_conserved_sym_moments`) and totally
   traceless symmetric (`pForm_conserved_traceless_moments`) multipole moments, together with
   vanishing of closed-string charge (`closed_string_charge_eq_zero`,
   `integral_mollifiedStringChargeDensity_eq_zero`,
   line 370). Cartan hook moments and intrinsic $p$-form hyper-fractonicity are formalized in
   `Papers.arxiv_2410_11678.PFormCartanHooks`.

## Source correspondence

* Section 4.1 (`\label{ssec:polyharmonic}`, `forme-frattoniche2.tex`, lines 301–335).
* Section 4.2 (`forme-frattoniche2.tex`, lines 336–374, 421–431).

## Formalization Notes

* In `\label{eq:polyharmonic_conserved_moments}` (`forme-frattoniche2.tex`, line 327), the radial
  weight in $Q^{(l,n)}$ is printed as $|x|^n$ rather than $|x|^{2n}$ (compare lines 207 and 319).
  Here `polyharmonic_conserved_moments` uses $|x|^{2n}$, and
  `polyharmonic_literal_norm_pow_counterexample` constructs a smooth ($C^\infty$) compactly
  supported scalar field on $\mathbb{R}^2$ ($m = 2$, $l = 0$, $n = 1$) with
  $\int_{\mathbb{R}^2} \|x\| \cdot \Delta^2 E(x)\,dx \neq 0$, disproving the literal $|x|^n$
  exponent. See `README.md#formalization-notes`.
-/

public section

open scoped TensorProduct BigOperators

namespace Papers.arxiv_2410_11678

/-! ### 1. Inhomogeneous polyharmonic equation $\Delta^m E = \rho$ and exact cokernel -/

/-- Polyharmonic Gauss law operator $\rho(x) = \Delta^m E(x)$. -/
noncomputable def polyharmonicGaussLawOp (d m : ℕ) (E : Space d → ℝ) (x : Space d) : ℝ :=
  polyharmonicOp d m E x

@[simp]
theorem polyharmonicGaussLawOp_apply (d m : ℕ) (E : Space d → ℝ) (x : Space d) :
    polyharmonicGaussLawOp d m E x = polyharmonicOp d m E x := by
  unfold polyharmonicGaussLawOp; rfl

private noncomputable def laplacianIterLinearMap (d : ℕ) :
    ℕ → (MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ)
  | 0 => LinearMap.id
  | m + 1 => MvPolynomial.laplacian.comp (laplacianIterLinearMap d m)

private lemma laplacianIterLinearMap_apply {d : ℕ} :
    ∀ (m : ℕ) (p : MvPolynomial (Fin d) ℝ),
      laplacianIterLinearMap d m p = (MvPolynomial.laplacian)^[m] p
  | 0, _ => rfl
  | m + 1, p => by
    change MvPolynomial.laplacian (laplacianIterLinearMap d m p) = _
    rw [laplacianIterLinearMap_apply m p, Function.iterate_succ_apply']

private lemma exists_harmonic_sum_of_isHomogeneous {d : ℕ} (hd : 1 ≤ d) :
    ∀ {l : ℕ} {Q : MvPolynomial (Fin d) ℝ}, Q.IsHomogeneous l →
      ∃ H : ℕ → MvPolynomial (Fin d) ℝ,
        (∀ n ≤ l / 2, H n ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ (l - 2 * n)) ∧
          Q = ∑ n ∈ Finset.range (l / 2 + 1), MvPolynomial.normSq (Fin d) ℝ ^ n * H n := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro Q hQ
    rcases lt_or_ge l 2 with hl2 | hl2
    · refine ⟨fun _ ↦ Q, fun n hn ↦ ?_, ?_⟩
      · have hn0 : n = 0 := by omega
        subst hn0
        rw [Nat.mul_zero, Nat.sub_zero,
          MvPolynomial.harmonicSubmodule_eq_of_le_one (by omega),
          MvPolynomial.mem_homogeneousSubmodule]
        exact hQ
      · have hdiv : l / 2 = 0 := by omega
        simp [hdiv]
    · obtain ⟨e, rfl⟩ : ∃ e, l = e + 2 := ⟨l - 2, by omega⟩
      have hmem : Q ∈ MvPolynomial.homogeneousSubmodule (Fin d) ℝ (e + 2) :=
        (MvPolynomial.mem_homogeneousSubmodule (e + 2) Q).2 hQ
      rw [← MvPolynomial.harmonicSubmodule_sup_map_mulLeft_normSq e, Submodule.mem_sup] at hmem
      rcases hmem with ⟨H₀, hH₀, R, ⟨Q₁, hQ₁, rfl⟩, hsum⟩
      change Q₁ ∈ MvPolynomial.homogeneousSubmodule (Fin d) ℝ e at hQ₁
      rw [MvPolynomial.mem_homogeneousSubmodule] at hQ₁
      obtain ⟨H', hH'_mem, hQ₁_eq⟩ := ih e (by omega) hQ₁
      let H : ℕ → MvPolynomial (Fin d) ℝ
        | 0 => H₀
        | k + 1 => H' k
      refine ⟨H, fun n hn ↦ ?_, ?_⟩
      · cases n with
        | zero => simpa [H] using hH₀
        | succ k =>
          have hsub : e + 2 - 2 * (k + 1) = e - 2 * k := by omega
          simpa [H, hsub] using hH'_mem k (by omega)
      · have hdiv : (e + 2) / 2 = e / 2 + 1 := by omega
        rw [hdiv, Finset.sum_range_succ']
        have hmul :
            (∑ k ∈ Finset.range (e / 2 + 1),
                MvPolynomial.normSq (Fin d) ℝ ^ (k + 1) * H (k + 1)) =
              MvPolynomial.normSq (Fin d) ℝ * Q₁ := by
          rw [hQ₁_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp [H]; rw [pow_succ', mul_assoc]
        rw [hmul, pow_zero, one_mul, add_comm]
        exact hsum.symm

private lemma eq_zero_of_sum_normSq_pow_mul_harmonic_eq_zero {d : ℕ} (hd : 1 ≤ d) :
    ∀ {e : ℕ} {G : ℕ → MvPolynomial (Fin d) ℝ},
      (∀ k ≤ e / 2, G k ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ (e - 2 * k)) →
      (∑ k ∈ Finset.range (e / 2 + 1), MvPolynomial.normSq (Fin d) ℝ ^ k * G k) = 0 →
      ∀ k ≤ e / 2, G k = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro G hG hsum
    rcases lt_or_ge e 2 with he2 | he2
    · have hdiv : e / 2 = 0 := by omega
      rw [hdiv] at hsum ⊢
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul] at hsum
      intro k hk
      have hk0 : k = 0 := by omega
      rwa [hk0]
    · obtain ⟨e', rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
      have hdiv : (e' + 2) / 2 = e' / 2 + 1 := by omega
      rw [hdiv, Finset.sum_range_succ', pow_zero, one_mul] at hsum
      let R : MvPolynomial (Fin d) ℝ :=
        ∑ k ∈ Finset.range (e' / 2 + 1), MvPolynomial.normSq (Fin d) ℝ ^ k * G (k + 1)
      have hR_eq :
          (∑ k ∈ Finset.range (e' / 2 + 1),
              MvPolynomial.normSq (Fin d) ℝ ^ (k + 1) * G (k + 1)) =
            MvPolynomial.normSq (Fin d) ℝ * R := by
        dsimp [R]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ', mul_assoc]
      rw [hR_eq] at hsum
      have hG0_ker :
          MvPolynomial.laplacian (MvPolynomial.normSq (Fin d) ℝ * R) = 0 := by
        have hneg : MvPolynomial.normSq (Fin d) ℝ * R = -G 0 := eq_neg_of_add_eq_zero_left hsum
        rw [hneg, map_neg,
          (MvPolynomial.mem_harmonicSubmodule_iff.1 (hG 0 (by omega))).2, neg_zero]
      have hR0 : R = 0 := MvPolynomial.eq_zero_of_laplacian_normSq_mul_eq_zero hG0_ker
      have hG0 : G 0 = 0 := by rwa [hR0, mul_zero, zero_add] at hsum
      have hG_succ : ∀ k ≤ e' / 2, G (k + 1) = 0 :=
        ih e' (by omega)
          (fun k hk ↦ by
            have hsub : e' - 2 * k = e' + 2 - 2 * (k + 1) := by omega
            rw [hsub]; exact hG (k + 1) (by omega))
          hR0
      intro k hk
      cases k with
      | zero => exact hG0
      | succ k' => exact hG_succ k' (by omega)

private lemma exists_pos_iterate_laplacian_normSq_pow_mul_of_ge {d l n m : ℕ} (hd : 1 ≤ d)
    {H : MvPolynomial (Fin d) ℝ} (hH : H ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ l)
    (hmn : m ≤ n) :
    ∃ c : ℕ, 0 < c ∧
      (MvPolynomial.laplacian)^[m] (MvPolynomial.normSq (Fin d) ℝ ^ n * H) =
        c • (MvPolynomial.normSq (Fin d) ℝ ^ (n - m) * H) := by
  rcases MvPolynomial.mem_harmonicSubmodule_iff.1 hH with ⟨hhom, hΔ⟩
  induction m generalizing n with
  | zero => exact ⟨1, Nat.zero_lt_one, by simp⟩
  | succ m' ih =>
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [Function.iterate_succ_apply]
    rw [MvPolynomial.laplacian_normSq_pow_mul hhom hΔ n']
    obtain ⟨c', hc'_pos, hc'⟩ := ih (n := n') (by omega)
    have hnsmul : ∀ (a : ℕ) (p : MvPolynomial (Fin d) ℝ),
        (MvPolynomial.laplacian)^[m'] (a • p) = a • (MvPolynomial.laplacian)^[m'] p := by
      intro a p
      rw [← laplacianIterLinearMap_apply, map_nsmul, laplacianIterLinearMap_apply]
    rw [hnsmul, hc', Nat.add_sub_add_right n' 1 m', smul_smul]
    refine ⟨(2 * (n' + 1) * (2 * l + Fintype.card (Fin d) + 2 * n')) * c', ?_, rfl⟩
    rw [Fintype.card_fin]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hc'_pos

/-- **Exact polynomial cokernel characterization for the polyharmonic Gauss law**: in dimension
$d \ge 1$, a degree-$l$ homogeneous polynomial $Q \in \mathbb{R}[X_1,\dots,X_d]$ satisfies
$\Delta^m Q = 0$ if and only if $Q$ belongs to the radial-harmonic direct sum
$\bigoplus_{2n \le l,\, n < m} |x|^{2n} \mathcal{H}_{l - 2n}(\mathbb{R}^d)$. -/
theorem polyharmonic_poly_mem_iff {d m l : ℕ} (hd : 1 ≤ d)
    {Q : MvPolynomial (Fin d) ℝ} (hQ : Q.IsHomogeneous l) :
    (MvPolynomial.laplacian)^[m] Q = 0 ↔
      Q ∈ ⨆ (n : ℕ) (_ : 2 * n ≤ l) (_ : n < m),
        (MvPolynomial.harmonicSubmodule (Fin d) ℝ (l - 2 * n)).map
          (LinearMap.mulLeft ℝ (MvPolynomial.normSq (Fin d) ℝ ^ n)) := by
  let S : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
    ⨆ (n : ℕ) (_ : 2 * n ≤ l) (_ : n < m),
      (MvPolynomial.harmonicSubmodule (Fin d) ℝ (l - 2 * n)).map
        (LinearMap.mulLeft ℝ (MvPolynomial.normSq (Fin d) ℝ ^ n))
  have hterm_mem : ∀ {n : ℕ}, 2 * n ≤ l → n < m →
      ∀ {H : MvPolynomial (Fin d) ℝ},
        H ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ (l - 2 * n) →
        MvPolynomial.normSq (Fin d) ℝ ^ n * H ∈ S := fun hnl hnm _ hH ↦
    Submodule.mem_iSup_of_mem _ <| Submodule.mem_iSup_of_mem hnl <|
      Submodule.mem_iSup_of_mem hnm ⟨_, hH, rfl⟩
  refine ⟨fun hΔ ↦ ?_, fun hmem ↦ ?_⟩
  · obtain ⟨H, hH_mem, hQ_sum⟩ := exists_harmonic_sum_of_isHomogeneous hd hQ
    by_cases hlm : l / 2 < m
    · rw [hQ_sum]
      refine Submodule.sum_mem S fun n hn ↦ ?_
      rw [Finset.mem_range] at hn
      exact hterm_mem (by omega) (by omega) (hH_mem n (by omega))
    · have hsplit_len : l / 2 + 1 = m + ((l - 2 * m) / 2 + 1) := by omega
      have hΔ_sum : (MvPolynomial.laplacian)^[m] Q =
          ∑ n ∈ Finset.range (l / 2 + 1),
            (MvPolynomial.laplacian)^[m] (MvPolynomial.normSq (Fin d) ℝ ^ n * H n) := by
        rw [← laplacianIterLinearMap_apply, hQ_sum, map_sum]
        exact Finset.sum_congr rfl fun n _ ↦ laplacianIterLinearMap_apply m _
      rw [hsplit_len, Finset.sum_range_add] at hΔ_sum
      have hlow0 :
          (∑ n ∈ Finset.range m,
              (MvPolynomial.laplacian)^[m] (MvPolynomial.normSq (Fin d) ℝ ^ n * H n)) = 0 :=
        Finset.sum_eq_zero fun n hn ↦
          iterate_laplacian_normSq_pow_mul_eq_zero_of_lt
            (hH_mem n (by have := Finset.mem_range.1 hn; omega))
            (Finset.mem_range.1 hn)
      rw [hlow0, zero_add, hΔ] at hΔ_sum
      let coeff : ∀ k ≤ (l - 2 * m) / 2,
          {c : ℕ // 0 < c ∧
            (MvPolynomial.laplacian)^[m]
                (MvPolynomial.normSq (Fin d) ℝ ^ (m + k) * H (m + k)) =
              c • (MvPolynomial.normSq (Fin d) ℝ ^ k * H (m + k))} :=
        fun k hk ↦ by
          classical
          have hex := exists_pos_iterate_laplacian_normSq_pow_mul_of_ge hd
            (hH_mem (m + k) (by omega)) (Nat.le_add_right m k)
          rw [Nat.add_sub_cancel_left] at hex
          exact ⟨Classical.choose hex, Classical.choose_spec hex⟩
      let G : ℕ → MvPolynomial (Fin d) ℝ := fun k ↦
        if hk : k ≤ (l - 2 * m) / 2 then ((coeff k hk).1 : ℝ) • H (m + k) else 0
      have hG_mem : ∀ k ≤ (l - 2 * m) / 2,
          G k ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ ((l - 2 * m) - 2 * k) := by
        intro k hk
        simp only [G, hk, ↓reduceDIte]
        have hsub : (l - 2 * m) - 2 * k = l - 2 * (m + k) := by omega
        rw [hsub]
        exact Submodule.smul_mem
          (MvPolynomial.harmonicSubmodule (Fin d) ℝ (l - 2 * (m + k)))
          ((coeff k hk).1 : ℝ) (hH_mem (m + k) (by omega))
      have hG_sum :
          (∑ k ∈ Finset.range ((l - 2 * m) / 2 + 1),
              MvPolynomial.normSq (Fin d) ℝ ^ k * G k) = 0 := by
        rw [hΔ_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k ≤ (l - 2 * m) / 2 := by rw [Finset.mem_range] at hk; omega
        simp only [G, hk', ↓reduceDIte, mul_smul_comm, Nat.cast_smul_eq_nsmul]
        exact ((coeff k hk').2.2).symm
      have hG_zero := eq_zero_of_sum_normSq_pow_mul_harmonic_eq_zero hd hG_mem hG_sum
      have hH_high_zero : ∀ k ≤ (l - 2 * m) / 2, H (m + k) = 0 := by
        intro k hk
        have hGk := hG_zero k hk
        simp only [G, hk, ↓reduceDIte] at hGk
        have hc_ne : ((coeff k hk).1 : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.2 (coeff k hk).2.1.ne'
        exact (smul_eq_zero.1 hGk).resolve_left hc_ne
      rw [hQ_sum, hsplit_len, Finset.sum_range_add]
      have htail0 :
          (∑ k ∈ Finset.range ((l - 2 * m) / 2 + 1),
              MvPolynomial.normSq (Fin d) ℝ ^ (m + k) * H (m + k)) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [hH_high_zero k (by rw [Finset.mem_range] at hk; omega), mul_zero]
      rw [htail0, add_zero]
      refine Submodule.sum_mem S fun n hn ↦ ?_
      rw [Finset.mem_range] at hn
      exact hterm_mem (by omega) hn (hH_mem n (by omega))
  · rw [← laplacianIterLinearMap_apply, ← LinearMap.mem_ker]
    have hle : S ≤ LinearMap.ker (laplacianIterLinearMap d m) :=
      iSup_le fun n ↦ iSup_le fun _ ↦ iSup_le fun hnm ↦ by
        rintro _ ⟨H, hH, rfl⟩
        rw [LinearMap.mem_ker, laplacianIterLinearMap_apply]
        exact iterate_laplacian_normSq_pow_mul_eq_zero_of_lt hH hnm
    exact hle hmem

/-- **Conserved moments of the polyharmonic equation**: for all $l \ge 0$, all
$n < m$, and every harmonic homogeneous polynomial $H \in \mathcal{H}_l(\mathbb{R}^d)$,
$$Q^{(l, n)}_H = \int_{\mathbb{R}^d} |x|^{2n} H(x) \, \Delta^m E(x) \, dx = 0$$
on compactly supported $C^{2m}$ scalar fields $E$. -/
theorem polyharmonic_conserved_moments {d m l n : ℕ} (hnm : n < m)
    {H : MvPolynomial (Fin d) ℝ} (hH : H ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ l)
    (E : Space d → ℝ) (hE_smooth : ContDiff ℝ (2 * m) E) (hE_supp : HasCompactSupport E) :
    (∫ x : Space d,
      polyToField (MvPolynomial.normSq (Fin d) ℝ ^ n * H) x *
        polyharmonicGaussLawOp d m E x) = 0 := by
  let M : Space d → ℝ := polyToField (MvPolynomial.normSq (Fin d) ℝ ^ n * H)
  have hM_cd : ContDiff ℝ ⊤ M := contDiff_polyToField _
  simp only [polyharmonicGaussLawOp_apply]
  rw [integral_mul_polyharmonicOp_eq (hM_cd.of_le le_top) hE_smooth hE_supp]
  have hlap0 : polyharmonicOp d m M = 0 := by
    dsimp only [M]
    rw [polyharmonicOp_polyToField,
      iterate_laplacian_normSq_pow_mul_eq_zero_of_lt hH hnm, polyToField_zero]
  simp [hlap0]

private lemma partialDeriv_congr_open {d : ℕ} {U : Set (Space d)} (hU : IsOpen U)
    {f g : Space d → ℝ} (hfg : ∀ y ∈ U, f y = g y) (i : Fin d) {x : Space d} (hx : x ∈ U) :
    partialDeriv d i f x = partialDeriv d i g x := by
  simp only [partialDeriv_apply,
    Filter.EventuallyEq.fderiv_eq (Filter.Eventually.mono (hU.mem_nhds hx) hfg)]

private lemma laplacianField_congr_open {d : ℕ} {U : Set (Space d)} (hU : IsOpen U)
    {f g : Space d → ℝ} (hfg : ∀ y ∈ U, f y = g y) {x : Space d} (hx : x ∈ U) :
    laplacianField d f x = laplacianField d g x := by
  simp only [laplacianField_apply]
  exact Finset.sum_congr rfl fun i _ ↦
    partialDeriv_congr_open hU (fun y hy ↦ partialDeriv_congr_open hU hfg i hy) i hx

private lemma polyharmonicOp_congr_open {d : ℕ} {U : Set (Space d)} (hU : IsOpen U) :
    ∀ (m : ℕ) {f g : Space d → ℝ}, (∀ y ∈ U, f y = g y) →
      ∀ {x : Space d}, x ∈ U → polyharmonicOp d m f x = polyharmonicOp d m g x
  | 0, _, _, hfg, x, hx => by simp [polyharmonicOp_zero, hfg x hx]
  | m + 1, f, g, hfg, x, hx => by
    simp only [polyharmonicOp_succ]
    exact polyharmonicOp_congr_open hU m (fun y hy ↦ laplacianField_congr_open hU hfg hy) hx

/-- **Counterexample to the literal `|x|^n` radial exponent in
`\label{eq:polyharmonic_conserved_moments}` (`forme-frattoniche2.tex`, line 327)**:
for `d = 2`, `m = 2`, `l = 0`, and `n = 1` (`1 < 2`), there exists a smooth ($C^\infty$)
compactly supported scalar field $E : \mathbb{R}^2 \to \mathbb{R}$ such that
$\int_{\mathbb{R}^2} \|x\| \cdot \Delta^2 E(x)\,dx \neq 0$, disproving the printed
$|x|^n$ weight for odd $n$ (compare the repaired `polyharmonic_conserved_moments` with
$|x|^{2n}$). -/
theorem polyharmonic_literal_norm_pow_counterexample :
    let d := 2
    let m := 2
    let l := 0
    let n := 1
    n < m ∧
    (1 : MvPolynomial (Fin d) ℝ) ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ l ∧
    ∃ E : Space d → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) E ∧
      HasCompactSupport E ∧
      (∫ x : Space d,
        ‖x‖ ^ n * polyToField (1 : MvPolynomial (Fin d) ℝ) x *
          polyharmonicGaussLawOp d m E x) ≠ 0 := by
  dsimp only
  have h1 : (1 : MvPolynomial (Fin 2) ℝ) ∈ MvPolynomial.harmonicSubmodule (Fin 2) ℝ 0 := by
    rw [MvPolynomial.mem_harmonicSubmodule_iff]
    exact ⟨by simpa using (@MvPolynomial.isHomogeneous_C (Fin 2) ℝ _ (1 : ℝ)),
      by rw [← MvPolynomial.C_1]; simp [MvPolynomial.laplacian_apply]⟩
  refine ⟨by omega, h1, ?_⟩
  let x₀ : Space 2 := EuclideanSpace.single (0 : Fin 2) (2 : ℝ)
  have hx₀_norm : ‖x₀‖ = 2 := by simp [x₀, PiLp.norm_single]
  let χ : ContDiffBump x₀ := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let E : Space 2 → ℝ := fun x ↦ χ x
  refine ⟨E, χ.contDiff, χ.hasCompactSupport, ?_⟩
  let ψ : ContDiffBump x₀ := ⟨1, 3 / 2, by norm_num, by norm_num⟩
  let s : Space 2 → ℝ := fun x ↦ (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2
  let r : Space 2 → ℝ := fun x ↦ Real.sqrt (s x)
  let g : Space 2 → ℝ := fun x ↦ ψ x * r x
  have hr_eq_norm : ∀ x : Space 2, r x = ‖x‖ := fun x ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [r, s, Real.norm_eq_abs, sq_abs]
  have hr_sq : ∀ x : Space 2, (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 = r x ^ 2 := fun x ↦
    (Real.sq_sqrt (by dsimp [s]; positivity)).symm
  have hr_ne : ∀ {x : Space 2}, x ≠ 0 → r x ≠ 0 := fun hx ↦ by
    rw [hr_eq_norm]; exact norm_ne_zero_iff.2 hx
  have hs_ne : ∀ {x : Space 2}, x ≠ 0 → s x ≠ 0 := fun {x} hx h0 ↦
    hr_ne hx (sq_eq_zero_iff.1 (by dsimp [s] at h0; rw [← hr_sq x, h0]))
  have hball_ne : ∀ {R : ℝ}, R < 2 → ∀ {y : Space 2}, y ∈ Metric.ball x₀ R → y ≠ 0 :=
    fun hR y hy ↦ norm_ne_zero_iff.1 <| by
      have := norm_sub_norm_le x₀ y
      rw [hx₀_norm, ← dist_eq_norm, dist_comm] at this; linarith [Metric.mem_ball.1 hy]
  have hout : ∀ {R δ : ℝ} {x y : Space 2},
      R + δ ≤ dist x x₀ → y ∈ Metric.ball x δ → R ≤ dist y x₀ := fun {R δ x y} hxd hy ↦ by
    have := dist_triangle x y x₀; rw [dist_comm x y] at this; linarith [Metric.mem_ball.1 hy]
  let π : Fin 2 → (Space 2 →L[ℝ] ℝ) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hπ_single : ∀ i j : Fin 2, π i (EuclideanSpace.single j 1) = if i = j then 1 else 0 :=
    fun i j ↦ by simp [π, EuclideanSpace.single, PiLp.single_apply]
  have hs_cd : ContDiff ℝ (⊤ : ℕ∞) s := ((π 0).contDiff.pow 2).add ((π 1).contDiff.pow 2)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Metric.ball x₀ (7 / 4)
    · exact ψ.contDiffAt.mul (hs_cd.contDiffAt.sqrt (hs_ne (hball_ne (by norm_num) hx)))
    · have : 7 / 4 ≤ dist x x₀ := by simpa [Metric.mem_ball] using hx
      have hev : g =ᶠ[nhds x] 0 := Filter.Eventually.mono
        (Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 4)) fun y hy ↦ by
          simp [g, ψ.zero_of_le_dist (by simpa [ψ] using hout (by linarith) hy)]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hint_rew :
      (∫ x : Space 2,
          ‖x‖ ^ 1 * polyToField (1 : MvPolynomial (Fin 2) ℝ) x *
            polyharmonicGaussLawOp 2 2 E x) =
        ∫ x : Space 2, polyharmonicOp 2 2 g x * E x := by
    have hpt : ∀ x : Space 2,
        ‖x‖ ^ 1 * polyToField (1 : MvPolynomial (Fin 2) ℝ) x *
            polyharmonicGaussLawOp 2 2 E x =
          g x * polyharmonicOp 2 2 E x := fun x ↦ by
      simp only [pow_one, polyToField_apply, map_one, mul_one, polyharmonicGaussLawOp_apply]
      by_cases hx : x ∈ Metric.ball x₀ 1
      · simp [g, ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), hr_eq_norm x]
      · have : 1 ≤ dist x x₀ := by simpa [Metric.mem_ball] using hx
        have hE0 : ∀ y ∈ Metric.ball x (1 / 2), E y = (0 : Space 2 → ℝ) y := fun y hy ↦
          χ.zero_of_le_dist (by simpa [χ] using hout (by linarith) hy)
        rw [polyharmonicOp_congr_open Metric.isOpen_ball 2 hE0
          (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)),
          ← polyToField_zero (d := 2), polyharmonicOp_polyToField]
        simp
    simp_rw [hpt]
    exact integral_mul_polyharmonicOp_eq (m := 2)
      (hg_cd.of_le (by norm_cast)) (χ.contDiff.of_le (by norm_cast)) χ.hasCompactSupport
  let U₀ : Set (Space 2) := {y | y ≠ 0}
  have hπ_fd : ∀ (i : Fin 2) (y : Space 2),
      HasFDerivAt (fun z : Space 2 ↦ z.ofLp i) (π i) y := fun i y ↦ (π i).hasFDerivAt
  have hs_fd : ∀ y : Space 2,
      HasFDerivAt s ((2 * y.ofLp 0) • π 0 + (2 * y.ofLp 1) • π 1) y := fun y ↦ by
    refine (((hπ_fd 0 y).pow 2).add ((hπ_fd 1 y).pow 2)).congr_fderiv ?_
    ext z; simp [smul_apply, smul_eq_mul]
  have hr_fd : ∀ (y : Space 2), y ∈ U₀ →
      HasFDerivAt r ((1 / (2 * r y)) • ((2 * y.ofLp 0) • π 0 + (2 * y.ofLp 1) • π 1)) y :=
    fun y hy ↦ (hs_fd y).sqrt (hs_ne hy)
  have hp_r : ∀ (i : Fin 2) (y : Space 2), y ∈ U₀ →
      partialDeriv 2 i r y = y.ofLp i * (r y)⁻¹ := fun i y hy ↦ by
    rw [partialDeriv_apply, (hr_fd y hy).fderiv]
    fin_cases i <;> · simp [hπ_single, smul_apply, smul_eq_mul]; ring
  have hrinv_fd : ∀ (y : Space 2), y ∈ U₀ →
      HasFDerivAt (fun z ↦ (r z)⁻¹)
        (-(r y ^ 2)⁻¹ •
          ((1 / (2 * r y)) • ((2 * y.ofLp 0) • π 0 + (2 * y.ofLp 1) • π 1))) y :=
    fun y hy ↦ (hasDerivAt_inv (hr_ne hy)).comp_hasFDerivAt y (hr_fd y hy)
  have hp_rinv : ∀ (i : Fin 2) (y : Space 2), y ∈ U₀ →
      partialDeriv 2 i (fun z ↦ (r z)⁻¹) y = -y.ofLp i * (r y)⁻¹ ^ 3 := fun i y hy ↦ by
    rw [partialDeriv_apply, (hrinv_fd y hy).fderiv]
    have hr0 : r y ≠ 0 := hr_ne hy
    fin_cases i <;> · simp [hπ_single, smul_apply, smul_eq_mul]; field_simp [hr0]
  have hlap_r : ∀ (y : Space 2), y ∈ U₀ → laplacianField 2 r y = (r y)⁻¹ := fun y hy ↦ by
    have hr0 : r y ≠ 0 := hr_ne hy
    have hterm : ∀ i : Fin 2,
        partialDeriv 2 i (partialDeriv 2 i r) y = (r y)⁻¹ - (y.ofLp i) ^ 2 * (r y)⁻¹ ^ 3 :=
      fun i ↦ by
        rw [partialDeriv_congr_open isOpen_ne (fun z hz ↦ hp_r i z hz) i hy, partialDeriv_apply]
        change (fderiv ℝ ((fun z : Space 2 ↦ z.ofLp i) * fun z ↦ (r z)⁻¹) y)
          (EuclideanSpace.single i 1) = _
        rw [((hπ_fd i y).mul (hrinv_fd y hy)).fderiv]
        fin_cases i <;> · simp [hπ_single, smul_apply, smul_eq_mul]; field_simp [hr0]; ring
    rw [laplacianField_apply, Fin.sum_univ_two, hterm 0, hterm 1]
    have hsum : ((y.ofLp 0) ^ 2 + (y.ofLp 1) ^ 2) * (r y)⁻¹ ^ 3 = (r y)⁻¹ := by
      rw [hr_sq y]; field_simp [hr0]
    linear_combination -hsum
  have hlap_rinv : ∀ (y : Space 2), y ∈ U₀ →
      laplacianField 2 (fun z ↦ (r z)⁻¹) y = (r y)⁻¹ ^ 3 := fun y hy ↦ by
    have hr0 : r y ≠ 0 := hr_ne hy
    have hterm : ∀ i : Fin 2,
        partialDeriv 2 i (partialDeriv 2 i (fun z ↦ (r z)⁻¹)) y =
          3 * (y.ofLp i) ^ 2 * (r y)⁻¹ ^ 5 - (r y)⁻¹ ^ 3 := fun i ↦ by
      rw [partialDeriv_congr_open isOpen_ne (fun z hz ↦ hp_rinv i z hz) i hy, partialDeriv_apply]
      change (fderiv ℝ ((-fun z : Space 2 ↦ z.ofLp i) * fun z ↦ (r z)⁻¹ ^ 3) y)
        (EuclideanSpace.single i 1) = _
      rw [((hπ_fd i y).neg.mul ((hrinv_fd y hy).pow 3)).fderiv]
      fin_cases i <;> · simp [hπ_single, smul_apply, smul_eq_mul]; field_simp [hr0]; ring
    rw [laplacianField_apply, Fin.sum_univ_two, hterm 0, hterm 1]
    have hsum : 3 * ((y.ofLp 0) ^ 2 + (y.ofLp 1) ^ 2) * (r y)⁻¹ ^ 5 = 3 * (r y)⁻¹ ^ 3 := by
      rw [hr_sq y]; field_simp [hr0]
    linear_combination hsum
  have hg_eq_r : ∀ y ∈ Metric.ball x₀ 1, g y = r y := fun y hy ↦ by
    simp [g, ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
  have hlap_g : ∀ y ∈ Metric.ball x₀ 1, laplacianField 2 g y = (r y)⁻¹ := fun y hy ↦ by
    rw [laplacianField_congr_open Metric.isOpen_ball hg_eq_r hy]
    exact hlap_r y (hball_ne one_lt_two hy)
  have hpoly_g : ∀ {x : Space 2}, x ∈ Metric.ball x₀ 1 →
      polyharmonicOp 2 2 g x = (r x)⁻¹ ^ 3 := fun hx ↦ by
    rw [polyharmonicOp_succ, polyharmonicOp_succ, polyharmonicOp_zero,
      laplacianField_congr_open Metric.isOpen_ball hlap_g hx]
    exact hlap_rinv _ (hball_ne one_lt_two hx)
  have hF_cont : Continuous (fun x : Space 2 ↦ polyharmonicOp 2 2 g x * E x) :=
    ((contDiff_polyharmonicOp (d := 2) (r := 0) (m := 2)
      (hg_cd.of_le (by norm_cast))).continuous).mul χ.continuous
  have hF_nonneg : ∀ x : Space 2, 0 ≤ polyharmonicOp 2 2 g x * E x := fun x ↦ by
    by_cases hx : x ∈ Metric.ball x₀ (1 / 2)
    · rw [hpoly_g (Metric.ball_subset_ball (by norm_num) hx)]
      exact mul_nonneg (pow_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) 3) χ.nonneg
    · simp [E, χ.zero_of_le_dist (by simpa [χ, Metric.mem_ball] using hx)]
  have hF_x₀ : polyharmonicOp 2 2 g x₀ * E x₀ ≠ 0 := by
    have hE1 : E x₀ = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    rw [hpoly_g (Metric.mem_ball_self zero_lt_one), hE1]
    rw [show r x₀ = 2 by rw [hr_eq_norm, hx₀_norm]]; norm_num
  rw [hint_rew]
  exact (hF_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    χ.hasCompactSupport.mul_left hF_nonneg hF_x₀).ne'

/-- **Hyper-fractonicity tower of $\Delta^m E = \rho$ for $m \ge 1$**: for every
degree $l \ge 0$ and every $H \in \mathcal{H}_l(\mathbb{R}^d)$,
$\int H(x)\Delta^m E(x)\,dx = 0$. -/
theorem polyharmonic_harmonic_tower {d m : ℕ} (hm : 1 ≤ m) (l : ℕ)
    {H : MvPolynomial (Fin d) ℝ} (hH : H ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ l)
    (E : Space d → ℝ) (hE_smooth : ContDiff ℝ (2 * m) E) (hE_supp : HasCompactSupport E) :
    (∫ x : Space d, polyToField H x * polyharmonicGaussLawOp d m E x) = 0 := by
  have h0 := polyharmonic_conserved_moments (n := 0) hm hH E hE_smooth hE_supp
  simpa using h0

/-- **Poisson equation special case ($m = 1$)**: for $\Delta E = \rho$, every
harmonic polynomial $H \in \mathcal{H}_l(\mathbb{R}^d)$ yields a conserved charge moment. -/
theorem poisson_harmonic_conserved {d l : ℕ}
    {H : MvPolynomial (Fin d) ℝ} (hH : H ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ l)
    (E : Space d → ℝ) (hE_smooth : ContDiff ℝ 2 E) (hE_supp : HasCompactSupport E) :
    (∫ x : Space d, polyToField H x * laplacianField d E x) = 0 := by
  have h1 := polyharmonic_harmonic_tower (m := 1) le_rfl l hH E
    (by simpa using hE_smooth) hE_supp
  simpa [polyharmonicGaussLawOp_apply, polyharmonicOp_succ, polyharmonicOp_zero] using h1

/-- Rank-$2m$ `GaussKernel` representing the scalar polyharmonic Gauss law $\Delta^m E = \rho$. -/
def polyharmonicKernel (d m : ℕ) : GaussKernel d (0 + 2 * m) 1 1 :=
  laplacianFactoredKernel m (fun _ _ _ ↦ (1 : ℝ))

@[simp]
theorem polyharmonicKernel_apply (d m : ℕ) (idx : Fin (0 + 2 * m) → Fin d) (a A : Fin 1) :
    polyharmonicKernel d m idx a A =
      laplacianFactoredKernel m (fun _ _ _ ↦ (1 : ℝ) : GaussKernel d 0 1 1) idx a A := by
  unfold polyharmonicKernel; rfl

/-- On $C^{2m}$ scalar fields, `gaussLawOp (polyharmonicKernel d m)` evaluates to
`polyharmonicGaussLawOp d m`. -/
theorem gaussLawOp_polyharmonicKernel_eq {d m : ℕ} {E : Space d → ℝ}
    (hE : ContDiff ℝ (2 * m) E) (x : Space d) :
    gaussLawOp (polyharmonicKernel d m) (fun y _ ↦ E y) x 0 =
      polyharmonicGaussLawOp d m E x := by
  have hEq : ∀ _ : Fin 1, ContDiff ℝ (0 + 2 * m) E := fun _ ↦ by simpa using hE
  have h := gaussLawOp_laplacianFactoredKernel_eq
    (fun _ _ _ ↦ (1 : ℝ) : GaussKernel d 0 1 1) hEq x 0
  unfold polyharmonicKernel
  rw [h, Fin.sum_univ_one]
  have h0 : (Finset.univ : Finset (Fin 0 → Fin d)) = {Fin.elim0} := by
    ext idx
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim _ _
  rw [h0, Finset.sum_singleton]
  simp [iteratedPartial_zero]

/-- **Hyper-fractonicity of the polyharmonic Gauss law**: for $d \ge 2$ and $m \ge 1$, the scalar
polyharmonic kernel `polyharmonicKernel d m` ($\Delta^m E = \rho$) satisfies `IsHyperFractonic`. -/
theorem isHyperFractonic_polyharmonicKernel {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) :
    IsHyperFractonic (polyharmonicKernel d m) := by
  unfold polyharmonicKernel
  exact isHyperFractonic_laplacianFactoredKernel hd hm le_rfl _ fun _ _ _ _ ↦ rfl

/-! ### 2. Relativistic $p$-form electrodynamics action, EOM, and spatial Gauss law -/

private lemma continuous_partialDeriv {d : ℕ} {f : Space d → ℝ}
    (hf : ContDiff ℝ 1 f) (i : Fin d) : Continuous (partialDeriv d i f) := by
  have heq : iteratedPartial d ![i] f = partialDeriv d i f := by
    simp [iteratedPartial_succ, iteratedPartial_zero]
  rw [← heq]
  exact (contDiff_iteratedPartial (r := 0) ![i] (by simpa using hf)).continuous

private lemma hasCompactSupport_partialDeriv {d : ℕ} {f : Space d → ℝ}
    (hf : HasCompactSupport f) (i : Fin d) : HasCompactSupport (partialDeriv d i f) := by
  have heq : iteratedPartial d ![i] f = partialDeriv d i f := by
    simp [iteratedPartial_succ, iteratedPartial_zero]
  rw [← heq]
  exact hasCompactSupport_iteratedPartial ![i] hf

private lemma integral_sum_mul_partialDeriv_eq_neg {d : ℕ} {ι : Type*} [Fintype ι]
    (a : ι → Fin d) {F G : ι → Space d → ℝ}
    (hF : ∀ k, ContDiff ℝ 1 (F k)) (hG : ∀ k, ContDiff ℝ 1 (G k))
    (hG_supp : ∀ k, HasCompactSupport (G k)) :
    (∫ x : Space d, ∑ k : ι, F k x * partialDeriv d (a k) (G k) x) =
      -∫ x : Space d, ∑ k : ι, partialDeriv d (a k) (F k) x * G k x := by
  have hint1 : ∀ k : ι, MeasureTheory.Integrable (fun x ↦ F k x * partialDeriv d (a k) (G k) x) :=
    fun k ↦ ((hF k).continuous.mul
      (continuous_partialDeriv (hG k) (a k))).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv (hG_supp k) (a k)).mul_left
  have hint2 : ∀ k : ι, MeasureTheory.Integrable (fun x ↦ partialDeriv d (a k) (F k) x * G k x) :=
    fun k ↦ ((continuous_partialDeriv (hF k) (a k)).mul
      (hG k).continuous).integrable_of_hasCompactSupport
      (hG_supp k).mul_left
  rw [MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hint1 k]
  simp_rw [fun k ↦ integral_mul_partialDeriv_eq_neg (a k) (hF k) (hG k) (hG_supp k)]
  rw [Finset.sum_neg_distrib, ← MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hint2 k]

/-- Gauss law operator for $p$-form electrodynamics:
$$\rho_{i_1 \dots i_{p-1}}(x) = \sum_{j=1}^d \partial_j E_{j i_1 \dots i_{p-1}}(x)$$
where $E_{j i_1 \dots i_{p-1}}$ is totally antisymmetric of rank $p$. -/
noncomputable def pFormGaussLawOp (d p : ℕ) (E : Space d → Tensor d p)
    (x : Space d) (idx : Fin (p - 1) → Fin d) : ℝ :=
  if hp : 1 ≤ p then
    ∑ j : Fin d,
      partialDeriv d j
        (fun y ↦ E y ((Fin.cons j idx) ∘ Fin.cast (by omega : p = (p - 1) + 1))) x
  else 0

@[simp]
theorem pFormGaussLawOp_apply (d p : ℕ) (E : Space d → Tensor d p)
    (x : Space d) (idx : Fin (p - 1) → Fin d) :
    pFormGaussLawOp d p E x idx =
      if hp : 1 ≤ p then
        ∑ j : Fin d,
          partialDeriv d j
            (fun y ↦ E y ((Fin.cons j idx) ∘ Fin.cast (by omega : p = (p - 1) + 1))) x
      else 0 := by
  unfold pFormGaussLawOp; rfl

private lemma altTensor_antisymm_first_two {d m : ℕ} {T : Tensor d (m + 2)}
    (hT : T ∈ altTensor d (m + 2)) (a b : Fin d) (tail : Fin m → Fin d) :
    T (Fin.cons a (Fin.cons b tail)) = -T (Fin.cons b (Fin.cons a tail)) := by
  have h := hT (Equiv.swap 0 1) (Fin.cons b (Fin.cons a tail))
  have hsgn : Equiv.Perm.sign (Equiv.swap (0 : Fin (m + 2)) 1) = -1 :=
    Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by simp))
  have hcomp :
      (Fin.cons b (Fin.cons a tail) : Fin (m + 2) → Fin d) ∘ Equiv.swap (0 : Fin (m + 2)) 1 =
        Fin.cons a (Fin.cons b tail) := by
    ext x
    refine Fin.cases rfl (fun y ↦ Fin.cases rfl (fun _ ↦ rfl) y) x
  rw [hcomp, hsgn] at h
  simpa using h

private lemma sum_antisymmetrize_mul_eq_of_mem_altTensor {d k : ℕ}
    (F G : Tensor d k) (hG : G ∈ altTensor d k) :
    (∑ v : Fin k → Fin d, antisymmetrize F v * G v) = ∑ v : Fin k → Fin d, F v * G v := by
  simp only [antisymmetrize_apply]
  have hpull :
      (∑ v : Fin k → Fin d,
          (((Nat.factorial k : ℝ))⁻¹ *
              ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) * F (v ∘ σ)) * G v) =
        ((Nat.factorial k : ℝ))⁻¹ *
          ∑ σ : Equiv.Perm (Fin k),
            ∑ v : Fin k → Fin d, ((Equiv.Perm.sign σ : ℤ) : ℝ) * F (v ∘ σ) * G v := by
    have h1 : ∀ v : Fin k → Fin d,
        (((Nat.factorial k : ℝ))⁻¹ *
            ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) * F (v ∘ σ)) * G v =
          ((Nat.factorial k : ℝ))⁻¹ *
            ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) * F (v ∘ σ) * G v := by
      intro v; rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    simp_rw [h1, ← Finset.mul_sum]; rw [Finset.sum_comm]
  rw [hpull]
  have hσ_inv : ∀ σ : Equiv.Perm (Fin k),
      (∑ v : Fin k → Fin d, ((Equiv.Perm.sign σ : ℤ) : ℝ) * F (v ∘ σ) * G v) =
        ∑ v : Fin k → Fin d, F v * G v := by
    intro σ
    refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin d))) _ _ fun v ↦ ?_
    have harg : (Equiv.arrowCongr σ.symm (Equiv.refl (Fin d))) v = v ∘ σ := by ext r; simp
    rw [harg]
    change ((Equiv.Perm.sign σ : ℤ) : ℝ) * F (v ∘ σ) * G v = F (v ∘ σ) * G (v ∘ σ)
    rw [hG σ v]; ring
  simp_rw [hσ_inv, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

/-- Minkowski metric diagonal signs $\eta_{\mu\mu} = \mathrm{diag}(-1, +1, \dots, +1)$ on
$(d + 1)$-dimensional spacetime with time index `0 : Fin (d + 1)` and spatial indices `i.succ`. -/
def minkowskiSign {d : ℕ} : Fin (d + 1) → ℝ :=
  Fin.cases (-1) (fun _ ↦ 1)

@[simp]
theorem minkowskiSign_zero {d : ℕ} : minkowskiSign (0 : Fin (d + 1)) = -1 := by
  unfold minkowskiSign; simp

@[simp]
theorem minkowskiSign_succ {d : ℕ} (i : Fin d) : minkowskiSign i.succ = 1 := by
  unfold minkowskiSign; simp

/-- Relativistic $(p + 1)$-form field strength
$F_{\mu\nu_1\dots\nu_p} = (p + 1)\,\partial_{[\mu} A_{\nu_1\dots\nu_p]}$ on $(d + 1)$-dimensional
spacetime. -/
noncomputable def pFormFieldStrength (d p : ℕ)
    (A : Space (d + 1) → Tensor (d + 1) p) (x : Space (d + 1)) : Tensor (d + 1) (p + 1) :=
  ((p + 1 : ℕ) : ℝ) •
    antisymmetrize (fun μ ↦ partialDeriv (d + 1) (μ 0) (fun y ↦ A y (fun s ↦ μ s.succ)) x)

@[simp]
theorem pFormFieldStrength_apply (d p : ℕ)
    (A : Space (d + 1) → Tensor (d + 1) p) (x : Space (d + 1))
    (μ : Fin (p + 1) → Fin (d + 1)) :
    pFormFieldStrength d p A x μ =
      ((p + 1 : ℕ) : ℝ) *
        antisymmetrize
          (fun ν ↦ partialDeriv (d + 1) (ν 0) (fun y ↦ A y (fun s ↦ ν s.succ)) x) μ := by
  unfold pFormFieldStrength; rfl

theorem pFormFieldStrength_mem_altTensor (d p : ℕ)
    (A : Space (d + 1) → Tensor (d + 1) p) (x : Space (d + 1)) :
    pFormFieldStrength d p A x ∈ altTensor (d + 1) (p + 1) := by
  unfold pFormFieldStrength
  exact Submodule.smul_mem _ _ (antisymmetrize_mem_altTensor _)

/-- Relativistic Lagrangian density
$$\mathcal{L}(A, J) = -\frac{1}{2(p+1)!} F_{\mu_0\dots\mu_p} F^{\mu_0\dots\mu_p}
  + \frac{1}{p!} A_{\nu_1\dots\nu_p} J^{\nu_1\dots\nu_p}$$
of $p$-form electrodynamics on $(d + 1)$-dimensional Minkowski spacetime. -/
noncomputable def pFormLagrangianDensity (d p : ℕ)
    (A J : Space (d + 1) → Tensor (d + 1) p) (z : Space (d + 1)) : ℝ :=
  -(2 * (Nat.factorial (p + 1) : ℝ))⁻¹ *
      (∑ μ : Fin (p + 1) → Fin (d + 1),
        (∏ r : Fin (p + 1), minkowskiSign (μ r)) * (pFormFieldStrength d p A z μ) ^ 2) +
    ((Nat.factorial p : ℝ))⁻¹ *
      (∑ ν : Fin p → Fin (d + 1),
        (∏ r : Fin p, minkowskiSign (ν r)) * A z ν * J z ν)

@[simp]
theorem pFormLagrangianDensity_apply (d p : ℕ)
    (A J : Space (d + 1) → Tensor (d + 1) p) (z : Space (d + 1)) :
    pFormLagrangianDensity d p A J z =
      -(2 * (Nat.factorial (p + 1) : ℝ))⁻¹ *
          (∑ μ : Fin (p + 1) → Fin (d + 1),
            (∏ r : Fin (p + 1), minkowskiSign (μ r)) * (pFormFieldStrength d p A z μ) ^ 2) +
        ((Nat.factorial p : ℝ))⁻¹ *
          (∑ ν : Fin p → Fin (d + 1),
            (∏ r : Fin p, minkowskiSign (ν r)) * A z ν * J z ν) := by
  unfold pFormLagrangianDensity; rfl

/-- Relativistic $p$-form equation of motion
$\partial^\mu F_{\mu\nu_1\dots\nu_p} + J_{\nu_1\dots\nu_p} = 0$ on $(d + 1)$-dimensional Minkowski
spacetime with mostly-plus signature $\eta = \mathrm{diag}(-1, +1, \dots, +1)$. -/
def IsPFormEOM (d p : ℕ) (F : Space (d + 1) → Tensor (d + 1) (p + 1))
    (J : Space (d + 1) → Tensor (d + 1) p) : Prop :=
  ∀ (x : Space (d + 1)) (ν : Fin p → Fin (d + 1)),
    (∑ μ : Fin (d + 1),
      minkowskiSign μ * partialDeriv (d + 1) μ (fun y ↦ F y (Fin.cons μ ν)) x) + J x ν = 0

@[simp]
theorem isPFormEOM_iff {d p : ℕ} {F : Space (d + 1) → Tensor (d + 1) (p + 1)}
    {J : Space (d + 1) → Tensor (d + 1) p} :
    IsPFormEOM d p F J ↔
      ∀ (x : Space (d + 1)) (ν : Fin p → Fin (d + 1)),
        (∑ μ : Fin (d + 1),
          minkowskiSign μ * partialDeriv (d + 1) μ (fun y ↦ F y (Fin.cons μ ν)) x) +
          J x ν = 0 := by
  unfold IsPFormEOM; rfl

private lemma contDiff_pFormFieldStrength {d p r : ℕ}
    {A : Space (d + 1) → Tensor (d + 1) p}
    (hA : ∀ ν, ContDiff ℝ (1 + r) (fun z ↦ A z ν))
    (μ : Fin (p + 1) → Fin (d + 1)) :
    ContDiff ℝ r (fun z ↦ pFormFieldStrength d p A z μ) := by
  have hfn :
      (fun z ↦ pFormFieldStrength d p A z μ) =
        fun z ↦ ((p + 1 : ℕ) : ℝ) * (((Nat.factorial (p + 1) : ℝ))⁻¹ *
          ∑ σ : Equiv.Perm (Fin (p + 1)),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              iteratedPartial (d + 1) ![μ (σ 0)]
                (fun y ↦ A y (fun s ↦ μ (σ s.succ))) z) := by
    ext z
    simp [pFormFieldStrength_apply, antisymmetrize_apply, iteratedPartial_succ,
      iteratedPartial_zero]
  rw [hfn]
  refine contDiff_const.mul (contDiff_const.mul (ContDiff.sum fun σ _ ↦ ?_))
  exact contDiff_const.mul (contDiff_iteratedPartial (r := r) ![μ (σ 0)] (hA _))

private lemma hasCompactSupport_pFormFieldStrength {d p : ℕ}
    {δA : Space (d + 1) → Tensor (d + 1) p}
    (hδA_supp : ∀ ν, HasCompactSupport (fun z ↦ δA z ν))
    (μ : Fin (p + 1) → Fin (d + 1)) :
    HasCompactSupport (fun z ↦ pFormFieldStrength d p δA z μ) := by
  have hfn :
      (fun z ↦ pFormFieldStrength d p δA z μ) =
        ∑ σ : Equiv.Perm (Fin (p + 1)),
          fun z ↦ (((p + 1 : ℕ) : ℝ) * ((Nat.factorial (p + 1) : ℝ))⁻¹ *
              ((Equiv.Perm.sign σ : ℤ) : ℝ)) *
            partialDeriv (d + 1) (μ (σ 0))
              (fun y ↦ δA y (fun s ↦ μ (σ s.succ))) z := by
    ext z
    simp only [pFormFieldStrength_apply, antisymmetrize_apply, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    change _ = _ * partialDeriv (d + 1) ((μ ∘ σ) 0) (fun y ↦ δA y (fun s ↦ (μ ∘ σ) s.succ)) z
    ring
  rw [hfn]
  exact HasCompactSupport.finset_sum fun σ _ ↦
    (hasCompactSupport_partialDeriv (hδA_supp _) _).comp_left (mul_zero _)

private lemma pFormFieldStrength_add_smul {d p : ℕ}
    {A δA : Space (d + 1) → Tensor (d + 1) p}
    (hA : ∀ ν, Differentiable ℝ (fun z ↦ A z ν))
    (hδA : ∀ ν, Differentiable ℝ (fun z ↦ δA z ν))
    (ε : ℝ) (z : Space (d + 1)) (μ : Fin (p + 1) → Fin (d + 1)) :
    pFormFieldStrength d p (fun y ν ↦ A y ν + ε * δA y ν) z μ =
      pFormFieldStrength d p A z μ + ε * pFormFieldStrength d p δA z μ := by
  simp only [pFormFieldStrength_apply]
  have hpderiv :
      (fun ν : Fin (p + 1) → Fin (d + 1) ↦
          partialDeriv (d + 1) (ν 0)
            (fun y ↦ A y (fun s ↦ ν s.succ) + ε * δA y (fun s ↦ ν s.succ)) z) =
        (fun ν ↦ partialDeriv (d + 1) (ν 0) (fun y ↦ A y (fun s ↦ ν s.succ)) z) +
          ε • (fun ν ↦ partialDeriv (d + 1) (ν 0) (fun y ↦ δA y (fun s ↦ ν s.succ)) z) := by
    ext ν
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, partialDeriv_apply]
    have hfd :
        fderiv ℝ (fun y ↦ A y (fun s ↦ ν s.succ) + ε * δA y (fun s ↦ ν s.succ)) z =
          fderiv ℝ (fun y ↦ A y (fun s ↦ ν s.succ)) z +
            ε • fderiv ℝ (fun y ↦ δA y (fun s ↦ ν s.succ)) z :=
      ((hA (fun s ↦ ν s.succ) z).hasFDerivAt.add
        ((hδA (fun s ↦ ν s.succ) z).hasFDerivAt.const_mul ε)).fderiv
    rw [hfd, add_apply, smul_apply, smul_eq_mul]
  rw [hpderiv, map_add, map_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Euler–Lagrange first variation of the $p$-form action**: for any $C^2$ potential $A$,
continuous source current $J$, and compactly supported $C^1$ variation $\delta A$ on
$(d + 1)$-dimensional Minkowski spacetime, differentiating the action difference
$\int (\mathcal{L}(A + \varepsilon\,\delta A, J) - \mathcal{L}(A, J))\,d^{d+1}z$ at
$\varepsilon = 0$ yields the relativistic Euler–Lagrange pairing
$$\frac{1}{p!}\int_{\mathbb{R}^{d+1}} \sum_{\nu_1,\dots,\nu_p}
  \left(\prod_{r=1}^p \eta_{\nu_r}\right) \delta A_{\nu_1\dots\nu_p}(z)
  \left(\partial^\mu F_{\mu\nu_1\dots\nu_p}(z) + J_{\nu_1\dots\nu_p}(z)\right) dz.$$ -/
theorem pFormAction_firstVariation_eq {d p : ℕ}
    (A J δA : Space (d + 1) → Tensor (d + 1) p)
    (hA : ∀ ν, ContDiff ℝ 2 (fun z ↦ A z ν))
    (hJ : ∀ ν, Continuous (fun z ↦ J z ν))
    (hδA_smooth : ∀ ν, ContDiff ℝ 1 (fun z ↦ δA z ν))
    (hδA_supp : ∀ ν, HasCompactSupport (fun z ↦ δA z ν)) :
    deriv (fun ε : ℝ ↦
        ∫ z : Space (d + 1),
          (pFormLagrangianDensity d p (fun y ν ↦ A y ν + ε * δA y ν) J z -
            pFormLagrangianDensity d p A J z)) 0 =
      ((Nat.factorial p : ℝ))⁻¹ *
        ∫ z : Space (d + 1),
          ∑ ν : Fin p → Fin (d + 1),
            (∏ r : Fin p, minkowskiSign (ν r)) * δA z ν *
              ((∑ μ : Fin (d + 1),
                  minkowskiSign μ *
                    partialDeriv (d + 1) μ
                      (fun y ↦ pFormFieldStrength d p A y (Fin.cons μ ν)) z) +
                J z ν) := by
  have hA_diff : ∀ ν, Differentiable ℝ (fun z ↦ A z ν) :=
    fun ν ↦ (hA ν).differentiable (by norm_num)
  have hδA_diff : ∀ ν, Differentiable ℝ (fun z ↦ δA z ν) :=
    fun ν ↦ (hδA_smooth ν).differentiable one_ne_zero
  let gKin : Space (d + 1) → ℝ := fun z ↦
    -((Nat.factorial (p + 1) : ℝ))⁻¹ *
      ∑ μ : Fin (p + 1) → Fin (d + 1),
        (∏ r : Fin (p + 1), minkowskiSign (μ r)) *
          pFormFieldStrength d p A z μ * pFormFieldStrength d p δA z μ
  let gSrc : Space (d + 1) → ℝ := fun z ↦
    ((Nat.factorial p : ℝ))⁻¹ *
      ∑ ν : Fin p → Fin (d + 1),
        (∏ r : Fin p, minkowskiSign (ν r)) * δA z ν * J z ν
  let g₂ : Space (d + 1) → ℝ := fun z ↦
    -(2 * (Nat.factorial (p + 1) : ℝ))⁻¹ *
      ∑ μ : Fin (p + 1) → Fin (d + 1),
        (∏ r : Fin (p + 1), minkowskiSign (μ r)) * (pFormFieldStrength d p δA z μ) ^ 2
  have hF_A_cd1 : ∀ μ, ContDiff ℝ 1 (fun z ↦ pFormFieldStrength d p A z μ) :=
    fun μ ↦ contDiff_pFormFieldStrength (r := 1) (fun ν ↦ (hA ν).of_le (by norm_num)) μ
  have hF_δ_cont : ∀ μ, Continuous (fun z ↦ pFormFieldStrength d p δA z μ) :=
    fun μ ↦
      (contDiff_pFormFieldStrength (r := 0) (fun ν ↦ by simpa using hδA_smooth ν) μ).continuous
  have hF_δ_supp : ∀ μ, HasCompactSupport (fun z ↦ pFormFieldStrength d p δA z μ) :=
    hasCompactSupport_pFormFieldStrength hδA_supp
  have hgKin_int : MeasureTheory.Integrable gKin :=
    (MeasureTheory.integrable_finsetSum Finset.univ fun μ _ ↦
      ((continuous_const.mul (hF_A_cd1 μ).continuous).mul
        (hF_δ_cont μ)).integrable_of_hasCompactSupport (hF_δ_supp μ).mul_left).const_mul _
  have hgSrc_int : MeasureTheory.Integrable gSrc :=
    (MeasureTheory.integrable_finsetSum Finset.univ fun ν _ ↦
      ((continuous_const.mul (hδA_smooth ν).continuous).mul
        (hJ ν)).integrable_of_hasCompactSupport (((hδA_supp ν).mul_left).mul_right)).const_mul _
  have hg₂_int : MeasureTheory.Integrable g₂ :=
    (MeasureTheory.integrable_finsetSum Finset.univ fun μ _ ↦
      (continuous_const.mul ((hF_δ_cont μ).pow 2)).integrable_of_hasCompactSupport
        ((hF_δ_supp μ).comp_left (sq_eq_zero_iff.2 rfl)).mul_left).const_mul _
  have hquad : ∀ (ε : ℝ) (z : Space (d + 1)),
      pFormLagrangianDensity d p (fun y ν ↦ A y ν + ε * δA y ν) J z -
          pFormLagrangianDensity d p A J z =
        ε * (gKin z + gSrc z) + ε ^ 2 * g₂ z := by
    intro ε z
    simp only [pFormLagrangianDensity_apply, gKin, gSrc, g₂,
      pFormFieldStrength_add_smul hA_diff hδA_diff ε z]
    have hkin_diff :
        -(2 * (Nat.factorial (p + 1) : ℝ))⁻¹ *
            (∑ μ : Fin (p + 1) → Fin (d + 1),
              (∏ r : Fin (p + 1), minkowskiSign (μ r)) *
                (pFormFieldStrength d p A z μ + ε * pFormFieldStrength d p δA z μ) ^ 2) -
          -(2 * (Nat.factorial (p + 1) : ℝ))⁻¹ *
            (∑ μ : Fin (p + 1) → Fin (d + 1),
              (∏ r : Fin (p + 1), minkowskiSign (μ r)) *
                (pFormFieldStrength d p A z μ) ^ 2) =
        ε * (-((Nat.factorial (p + 1) : ℝ))⁻¹ *
            ∑ μ : Fin (p + 1) → Fin (d + 1),
              (∏ r : Fin (p + 1), minkowskiSign (μ r)) *
                pFormFieldStrength d p A z μ * pFormFieldStrength d p δA z μ) +
          ε ^ 2 * (-(2 * (Nat.factorial (p + 1) : ℝ))⁻¹ *
            ∑ μ : Fin (p + 1) → Fin (d + 1),
              (∏ r : Fin (p + 1), minkowskiSign (μ r)) *
                (pFormFieldStrength d p δA z μ) ^ 2) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [mul_inv]; ring
    have hsrc_diff :
        ((Nat.factorial p : ℝ))⁻¹ *
            (∑ ν : Fin p → Fin (d + 1),
              (∏ r : Fin p, minkowskiSign (ν r)) * (A z ν + ε * δA z ν) * J z ν) -
          ((Nat.factorial p : ℝ))⁻¹ *
            (∑ ν : Fin p → Fin (d + 1),
              (∏ r : Fin p, minkowskiSign (ν r)) * A z ν * J z ν) =
        ε * (((Nat.factorial p : ℝ))⁻¹ *
          ∑ ν : Fin p → Fin (d + 1),
            (∏ r : Fin p, minkowskiSign (ν r)) * δA z ν * J z ν) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ν _ ↦ by ring
    linarith [hkin_diff, hsrc_diff]
  have hint_ε : ∀ ε : ℝ,
      (∫ z : Space (d + 1),
          (pFormLagrangianDensity d p (fun y ν ↦ A y ν + ε * δA y ν) J z -
            pFormLagrangianDensity d p A J z)) =
        ε * (∫ z, gKin z + gSrc z) + ε ^ 2 * (∫ z, g₂ z) := by
    intro ε; simp_rw [hquad ε]
    rw [MeasureTheory.integral_add (f := fun z ↦ ε * (gKin z + gSrc z))
        (g := fun z ↦ ε ^ 2 * g₂ z) ((hgKin_int.add hgSrc_int).const_mul ε)
        (hg₂_int.const_mul (ε ^ 2)), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul]
  have hderiv_quad :
      deriv (fun ε : ℝ ↦ ε * (∫ z, gKin z + gSrc z) + ε ^ 2 * (∫ z, g₂ z)) 0 =
        ∫ z, gKin z + gSrc z := by
    have hd12 := ((hasDerivAt_id (0 : ℝ)).mul_const (∫ z, gKin z + gSrc z)).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (∫ z, g₂ z))
    have hval : 1 * (∫ z, gKin z + gSrc z) + ((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) * (∫ z, g₂ z) =
        ∫ z, gKin z + gSrc z := by norm_num
    rw [hval] at hd12
    exact hd12.deriv
  simp_rw [hint_ε]
  rw [hderiv_quad, MeasureTheory.integral_add hgKin_int hgSrc_int]
  have hgKin_unantisym : ∀ z : Space (d + 1),
      gKin z =
        -((Nat.factorial p : ℝ))⁻¹ *
          ∑ k : Fin (d + 1) × (Fin p → Fin (d + 1)),
            (minkowskiSign k.1 * (∏ r : Fin p, minkowskiSign (k.2 r)) *
              pFormFieldStrength d p A z (Fin.cons k.1 k.2)) *
              partialDeriv (d + 1) k.1 (fun y ↦ δA y k.2) z := by
    intro z
    dsimp only [gKin]
    let Dδ : Tensor (d + 1) (p + 1) :=
      fun α ↦ partialDeriv (d + 1) (α 0) (fun y ↦ δA y (fun s ↦ α s.succ)) z
    let FA_up : Tensor (d + 1) (p + 1) :=
      fun α ↦ (∏ r : Fin (p + 1), minkowskiSign (α r)) * pFormFieldStrength d p A z α
    have hFA_up_alt : FA_up ∈ altTensor (d + 1) (p + 1) := fun σ α ↦ by
      dsimp only [FA_up]
      have hprod : (∏ r, minkowskiSign ((α ∘ ⇑σ) r)) = ∏ r, minkowskiSign (α r) :=
        Fintype.prod_equiv σ (fun r ↦ minkowskiSign (α (σ r)))
          (fun r ↦ minkowskiSign (α r)) fun _ ↦ rfl
      rw [hprod, (pFormFieldStrength_mem_altTensor d p A z) σ α]
      ring
    have hsum_anti :
        (∑ μ : Fin (p + 1) → Fin (d + 1),
            (∏ r : Fin (p + 1), minkowskiSign (μ r)) *
              pFormFieldStrength d p A z μ * pFormFieldStrength d p δA z μ) =
          ((p + 1 : ℕ) : ℝ) * ∑ α : Fin (p + 1) → Fin (d + 1), Dδ α * FA_up α := by
      rw [← sum_antisymmetrize_mul_eq_of_mem_altTensor Dδ FA_up hFA_up_alt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      simp only [pFormFieldStrength_apply d p δA z]
      dsimp [Dδ, FA_up]; ring
    rw [hsum_anti]
    let split1 : (Fin (p + 1) → Fin (d + 1)) ≃ Fin (d + 1) × (Fin p → Fin (d + 1)) :=
      { toFun := fun α ↦ (α 0, fun s ↦ α s.succ)
        invFun := fun ⟨μ₀, ν⟩ ↦ Fin.cons μ₀ ν
        left_inv := fun α ↦ Fin.cons_self_tail α
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hsplit_sum :
        (∑ α : Fin (p + 1) → Fin (d + 1), Dδ α * FA_up α) =
          ∑ k : Fin (d + 1) × (Fin p → Fin (d + 1)),
            (minkowskiSign k.1 * (∏ r : Fin p, minkowskiSign (k.2 r)) *
              pFormFieldStrength d p A z (Fin.cons k.1 k.2)) *
              partialDeriv (d + 1) k.1 (fun y ↦ δA y k.2) z := by
      rw [← split1.symm.sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change Dδ (Fin.cons k.1 k.2) * FA_up (Fin.cons k.1 k.2) = _
      dsimp only [Dδ, FA_up]
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    rw [hsplit_sum, Nat.factorial_succ, Nat.cast_mul, mul_inv]
    have hp1_ne : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hp1_ne]
  have hkin_ibp :
      (∫ z : Space (d + 1), gKin z) =
        ((Nat.factorial p : ℝ))⁻¹ *
          ∫ z : Space (d + 1),
            ∑ k : Fin (d + 1) × (Fin p → Fin (d + 1)),
              (∏ r : Fin p, minkowskiSign (k.2 r)) * δA z k.2 *
                (minkowskiSign k.1 *
                  partialDeriv (d + 1) k.1
                    (fun y ↦ pFormFieldStrength d p A y (Fin.cons k.1 k.2)) z) := by
    simp_rw [hgKin_unantisym]
    rw [MeasureTheory.integral_const_mul]
    rw [integral_sum_mul_partialDeriv_eq_neg
      (a := fun k : Fin (d + 1) × (Fin p → Fin (d + 1)) ↦ k.1)
      (F := fun k z ↦ minkowskiSign k.1 * (∏ r : Fin p, minkowskiSign (k.2 r)) *
        pFormFieldStrength d p A z (Fin.cons k.1 k.2))
      (G := fun k z ↦ δA z k.2)
      (fun k ↦ contDiff_const.mul (hF_A_cd1 _))
      (fun k ↦ hδA_smooth k.2) (fun k ↦ hδA_supp k.2)]
    rw [mul_neg, neg_mul, neg_neg]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconst :
        partialDeriv (d + 1) k.1
            (fun y ↦ minkowskiSign k.1 * (∏ r : Fin p, minkowskiSign (k.2 r)) *
              pFormFieldStrength d p A y (Fin.cons k.1 k.2)) z =
          (minkowskiSign k.1 * (∏ r : Fin p, minkowskiSign (k.2 r))) *
            partialDeriv (d + 1) k.1
              (fun y ↦ pFormFieldStrength d p A y (Fin.cons k.1 k.2)) z := by
      simp only [partialDeriv_apply]
      rw [fderiv_const_mul ((hF_A_cd1 _).differentiable one_ne_zero z),
        smul_apply, smul_eq_mul]
    rw [hconst]; ring
  rw [hkin_ibp]
  dsimp only [gSrc]
  rw [MeasureTheory.integral_const_mul, ← mul_add]
  congr 1
  have hint_kin2 : MeasureTheory.Integrable
      (fun z : Space (d + 1) ↦
        ∑ k : Fin (d + 1) × (Fin p → Fin (d + 1)),
          (∏ r : Fin p, minkowskiSign (k.2 r)) * δA z k.2 *
            (minkowskiSign k.1 *
              partialDeriv (d + 1) k.1
                (fun y ↦ pFormFieldStrength d p A y (Fin.cons k.1 k.2)) z)) :=
    MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦
      ((continuous_const.mul (hδA_smooth k.2).continuous).mul
        (continuous_const.mul
          (continuous_partialDeriv (hF_A_cd1 _) k.1))).integrable_of_hasCompactSupport
        ((hδA_supp k.2).mul_left.mul_right)
  have hint_src2 : MeasureTheory.Integrable
      (fun z : Space (d + 1) ↦
        ∑ ν : Fin p → Fin (d + 1), (∏ r : Fin p, minkowskiSign (ν r)) * δA z ν * J z ν) :=
    MeasureTheory.integrable_finsetSum Finset.univ fun ν _ ↦
      ((continuous_const.mul (hδA_smooth ν).continuous).mul
        (hJ ν)).integrable_of_hasCompactSupport (((hδA_supp ν).mul_left).mul_right)
  rw [← MeasureTheory.integral_add hint_kin2 hint_src2]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [mul_add, Finset.mul_sum]

/-- Constant-time slice embedding $(t, x) \mapsto (t, x^1, \dots, x^d) \in \mathbb{R}^{d+1}$. -/
def spacetimePoint {d : ℕ} (t : ℝ) (x : Space d) : Space (d + 1) :=
  WithLp.toLp 2 (Fin.cons t (fun i ↦ x.ofLp i))

@[simp]
theorem spacetimePoint_ofLp_zero {d : ℕ} (t : ℝ) (x : Space d) :
    (spacetimePoint t x).ofLp 0 = t := by
  unfold spacetimePoint; simp

@[simp]
theorem spacetimePoint_ofLp_succ {d : ℕ} (t : ℝ) (x : Space d) (i : Fin d) :
    (spacetimePoint t x).ofLp i.succ = x.ofLp i := by
  unfold spacetimePoint; simp

/-- Spatial $p$-form electric field slice $E_{i_1\dots i_p}(x) := F_{0 i_1\dots i_p}(t, x)$. -/
def pFormElectricSlice (d p : ℕ) (F : Space (d + 1) → Tensor (d + 1) (p + 1))
    (t : ℝ) (x : Space d) : Tensor d p :=
  fun idx ↦ F (spacetimePoint t x) (Fin.cons 0 (fun s ↦ (idx s).succ))

@[simp]
theorem pFormElectricSlice_apply (d p : ℕ) (F : Space (d + 1) → Tensor (d + 1) (p + 1))
    (t : ℝ) (x : Space d) (idx : Fin p → Fin d) :
    pFormElectricSlice d p F t x idx =
      F (spacetimePoint t x) (Fin.cons 0 (fun s ↦ (idx s).succ)) := by
  unfold pFormElectricSlice; rfl

/-- Spatial $(p - 1)$-form charge density slice
$\rho_{i_1\dots i_{p-1}}(x) := J_{0 i_1\dots i_{p-1}}(t, x)$ for $p = q + 1$. -/
def pFormChargeSlice (d q : ℕ) (J : Space (d + 1) → Tensor (d + 1) (q + 1))
    (t : ℝ) (x : Space d) : Tensor d q :=
  fun idx ↦ J (spacetimePoint t x) (Fin.cons 0 (fun s ↦ (idx s).succ))

@[simp]
theorem pFormChargeSlice_apply (d q : ℕ) (J : Space (d + 1) → Tensor (d + 1) (q + 1))
    (t : ℝ) (x : Space d) (idx : Fin q → Fin d) :
    pFormChargeSlice d q J t x idx =
      J (spacetimePoint t x) (Fin.cons 0 (fun s ↦ (idx s).succ)) := by
  unfold pFormChargeSlice; rfl

private noncomputable def spatialEmbedLin (d : ℕ) : Space d →ₗ[ℝ] Space (d + 1) where
  toFun x := WithLp.toLp 2 (Fin.cons 0 (fun i ↦ x.ofLp i))
  map_add' x y := by ext μ; refine Fin.cases ?_ (fun i ↦ ?_) μ <;> simp
  map_smul' c x := by ext μ; refine Fin.cases ?_ (fun i ↦ ?_) μ <;> simp

private lemma partialDeriv_comp_spacetimePoint {d : ℕ} (t : ℝ) (x : Space d) (j : Fin d)
    {g : Space (d + 1) → ℝ} (hg : DifferentiableAt ℝ g (spacetimePoint t x)) :
    partialDeriv d j (fun y ↦ g (spacetimePoint t y)) x =
      partialDeriv (d + 1) j.succ g (spacetimePoint t x) := by
  let L : Space d →L[ℝ] Space (d + 1) := (spatialEmbedLin d).toContinuousLinearMap
  have hsp : (fun y : Space d ↦ spacetimePoint t y) = fun y ↦ spacetimePoint t 0 + L y := by
    ext y μ; refine Fin.cases ?_ (fun i ↦ ?_) μ <;> simp [L, spatialEmbedLin]
  have hchain :
      fderiv ℝ (fun y : Space d ↦ g (spacetimePoint t y)) x =
        (fderiv ℝ g (spacetimePoint t x)).comp L := by
    have hsp' : HasFDerivAt (fun y : Space d ↦ spacetimePoint t y) L x := by
      rw [hsp]; exact L.hasFDerivAt.const_add (spacetimePoint t 0)
    exact (hg.hasFDerivAt.comp x hsp').fderiv
  have hsingle : L (EuclideanSpace.single j 1) = EuclideanSpace.single j.succ 1 := by
    ext μ
    refine Fin.cases ?_ (fun i ↦ ?_) μ <;>
      simp [L, spatialEmbedLin, EuclideanSpace.single, PiLp.single_apply,
        (Fin.succ_ne_zero _).symm]
  rw [partialDeriv_apply, hchain, ContinuousLinearMap.comp_apply, hsingle, partialDeriv_apply]

/-- **Derivation of the spatial $p$-form Gauss law from the relativistic equation of motion**:
for $p = q + 1 \ge 1$, if $F$ is differentiable on $(d + 1)$-dimensional spacetime, totally
antisymmetric (`∀ z, F z ∈ altTensor (d + 1) (q + 2)`), and satisfies `IsPFormEOM d (q + 1) F J`,
then its electric and charge time-slices satisfy
$\partial^j E_{j i_1\dots i_q} = \rho_{i_1\dots i_q}$. -/
theorem pForm_gaussLaw_of_eom {d q : ℕ}
    {F : Space (d + 1) → Tensor (d + 1) (q + 2)}
    {J : Space (d + 1) → Tensor (d + 1) (q + 1)}
    (hF_diff : Differentiable ℝ F)
    (hF_alt : ∀ z : Space (d + 1), F z ∈ altTensor (d + 1) (q + 2))
    (heom : IsPFormEOM d (q + 1) F J)
    (t : ℝ) (x : Space d) (idx : Fin q → Fin d) :
    pFormGaussLawOp d (q + 1) (pFormElectricSlice d (q + 1) F t) x idx =
      pFormChargeSlice d q J t x idx := by
  let ν : Fin (q + 1) → Fin (d + 1) := Fin.cons 0 (fun s ↦ (idx s).succ)
  have h0 := heom (spacetimePoint t x) ν
  rw [Fin.sum_univ_succ] at h0
  have htime_zero : (fun y : Space (d + 1) ↦ F y (Fin.cons 0 ν)) = 0 := by
    ext y
    have ha := altTensor_antisymm_first_two (hF_alt y) 0 0 (fun s ↦ (idx s).succ)
    change F y (Fin.cons 0 ν) = -F y (Fin.cons 0 ν) at ha
    change F y (Fin.cons 0 ν) = (0 : Space (d + 1) → ℝ) y
    dsimp only [Pi.zero_apply]; linarith
  have htime_deriv :
      partialDeriv (d + 1) 0 (fun y ↦ F y (Fin.cons 0 ν)) (spacetimePoint t x) = 0 := by
    rw [htime_zero, partialDeriv_apply]; simp
  have hspace_term : ∀ j : Fin d,
      minkowskiSign j.succ *
          partialDeriv (d + 1) j.succ (fun y ↦ F y (Fin.cons j.succ ν)) (spacetimePoint t x) =
        -partialDeriv d j
          (fun y ↦
            pFormElectricSlice d (q + 1) F t y
              ((Fin.cons j idx) ∘ Fin.cast (by omega : q + 1 = (q + 1 - 1) + 1))) x := by
    intro j
    rw [minkowskiSign_succ, one_mul]
    have hflip :
        (fun y : Space (d + 1) ↦ F y (Fin.cons j.succ ν)) =
          fun y ↦ -F y (Fin.cons 0 (Fin.cons j.succ (fun s ↦ (idx s).succ))) :=
      funext fun y ↦ altTensor_antisymm_first_two (hF_alt y) j.succ 0 (fun s ↦ (idx s).succ)
    have hneg_deriv :
        partialDeriv (d + 1) j.succ
            (fun y ↦ -F y (Fin.cons 0 (Fin.cons j.succ (fun s ↦ (idx s).succ))))
            (spacetimePoint t x) =
          -partialDeriv (d + 1) j.succ
            (fun y ↦ F y (Fin.cons 0 (Fin.cons j.succ (fun s ↦ (idx s).succ))))
            (spacetimePoint t x) := by
      simp [partialDeriv_apply]
    have hcomp_diff :
        DifferentiableAt ℝ
          (fun y ↦ F y (Fin.cons 0 (Fin.cons j.succ (fun s ↦ (idx s).succ))))
          (spacetimePoint t x) :=
      (differentiable_pi.1 hF_diff _) (spacetimePoint t x)
    rw [hflip, hneg_deriv, ← partialDeriv_comp_spacetimePoint t x j hcomp_diff]
    congr 2; ext y; simp only [pFormElectricSlice_apply]; congr 1
    ext r; refine Fin.cases rfl (fun s ↦ Fin.cases rfl (fun _ ↦ rfl) s) r
  rw [htime_deriv, mul_zero, zero_add] at h0
  simp_rw [hspace_term, Finset.sum_neg_distrib] at h0
  simp only [pFormGaussLawOp_apply, Nat.le_add_left, ↓reduceDIte, pFormChargeSlice_apply]
  change (∑ j : Fin d,
      partialDeriv d j
        (fun y ↦
          pFormElectricSlice d (q + 1) F t y
            ((Fin.cons j idx) ∘ Fin.cast (by omega : q + 1 = (q + 1 - 1) + 1))) x) =
    J (spacetimePoint t x) ν
  linarith

/-! ### 3. Cartan hook representations, $p$-form hyper-fractonicity, and closed strings -/

/-- **Infinite tower of symmetric conserved moments in $p$-form electrodynamics**:
for any $p = q + 2 \ge 2$, any $l \ge 0$, and any totally symmetric rank-$(l + 1)$ tensor
$S \in \mathrm{symTensor}\,d\,(l + 1)$, the multipole moment
$$\int_{\mathbb{R}^d} \sum_{j_0, \dots, j_l} S_{j_0 j_1 \dots j_l} \, x^{j_1} \dots x^{j_l} \,
\rho_{j_0 i_1 \dots i_q}(x) \, dx$$
vanishes identically on compactly supported $C^1$ antisymmetric $p$-form fields $E$. -/
theorem pForm_conserved_sym_moments {d q l : ℕ}
    {S : Tensor d (l + 1)} (hS : S ∈ symTensor d (l + 1))
    (E : Space d → Tensor d (q + 2))
    (hE_alt : ∀ x : Space d, E x ∈ altTensor d (q + 2))
    (hE_smooth : ∀ idx : Fin (q + 2) → Fin d, ContDiff ℝ 1 (fun x ↦ E x idx))
    (hE_supp : ∀ idx : Fin (q + 2) → Fin d, HasCompactSupport (fun x ↦ E x idx))
    (tail : Fin q → Fin d) :
    (∫ x : Space d,
      ∑ j0 : Fin d, ∑ j : Fin l → Fin d,
        S (Fin.cons j0 j) * coordMonomial j x *
          pFormGaussLawOp d (q + 2) E x (Fin.cons j0 tail)) = 0 := by
  let P : Fin d → Space d → ℝ := fun j0 ↦
    polyToField (tensorToPoly (fun j : Fin l → Fin d ↦ S (Fin.cons j0 j)))
  have hP_eq : ∀ j0 x, P j0 x = ∑ j : Fin l → Fin d, S (Fin.cons j0 j) * coordMonomial j x := by
    intro j0 x; simp [P, tensorToPoly_apply, coordMonomial_apply]
  have hP_cd : ∀ j0 : Fin d, ContDiff ℝ ⊤ (P j0) := fun j0 ↦ contDiff_polyToField _
  have hP_deriv : ∀ (a j0 : Fin d) (x : Space d),
      partialDeriv d a (P j0) x = partialDeriv d j0 (P a) x := by
    intro a j0 x; dsimp only [P]
    rw [partialDeriv_polyToField, partialDeriv_polyToField]
    cases l with
    | zero =>
      have h0 : ∀ b : Fin d,
          tensorToPoly (fun j : Fin 0 → Fin d ↦ S (Fin.cons b j)) =
            MvPolynomial.C (σ := Fin d) (S (Fin.cons b Fin.elim0)) := fun b ↦ by
        have hdef : (default : Fin 0 → Fin d) = Fin.elim0 := Subsingleton.elim _ _
        simp [tensorToPoly_apply, hdef, MvPolynomial.smul_eq_C_mul]
      rw [h0 j0, h0 a, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C]
    | succ l' =>
      have hsym_slice : ∀ b : Fin d,
          (fun j : Fin (l' + 1) → Fin d ↦ S (Fin.cons b j)) ∈ symTensor d (l' + 1) := by
        intro b σ idx
        let σ' : Equiv.Perm (Fin (l' + 2)) :=
          { toFun := Fin.cases 0 (fun s ↦ (σ s).succ)
            invFun := Fin.cases 0 (fun s ↦ (σ.symm s).succ)
            left_inv := fun z ↦ Fin.cases rfl (fun s ↦ by simp) z
            right_inv := fun z ↦ Fin.cases rfl (fun s ↦ by simp) z }
        have hcomp : (Fin.cons b (idx ∘ σ) : Fin (l' + 2) → Fin d) =
            (Fin.cons b idx) ∘ σ' := funext fun z ↦ Fin.cases rfl (fun _ ↦ rfl) z
        change S (Fin.cons b (idx ∘ σ)) = S (Fin.cons b idx)
        rw [hcomp]; exact hS σ' (Fin.cons b idx)
      rw [pderiv_tensorToPoly (hsym_slice j0) a, pderiv_tensorToPoly (hsym_slice a) j0]
      refine congrArg
        (fun T ↦ polyToField (((l' + 1 : ℕ) : ℝ) • tensorToPoly T) x) (funext fun idx' ↦ ?_)
      have heq : (Fin.cons a (Fin.cons j0 idx') : Fin (l' + 2) → Fin d) ∘ Equiv.swap 0 1 =
          Fin.cons j0 (Fin.cons a idx') := by
        ext z; refine Fin.cases rfl (fun y ↦ Fin.cases rfl (fun _ ↦ rfl) y) z
      rw [← heq]; exact hS (Equiv.swap 0 1) _
  have hintegrand : ∀ x : Space d,
      (∑ j0 : Fin d, ∑ j : Fin l → Fin d,
          S (Fin.cons j0 j) * coordMonomial j x *
            pFormGaussLawOp d (q + 2) E x (Fin.cons j0 tail)) =
        ∑ k : Fin d × Fin d,
          P k.1 x * partialDeriv d k.2 (fun y ↦ E y (Fin.cons k.2 (Fin.cons k.1 tail))) x := by
    intro x
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j0 _ ↦ ?_
    rw [← Finset.sum_mul, ← hP_eq j0 x, pFormGaussLawOp_apply]
    split_ifs with hp
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hidx : ((Fin.cons a (Fin.cons j0 tail : Fin (q + 1) → Fin d)) ∘
          Fin.cast (by omega : q + 2 = (q + 2 - 1) + 1)) = Fin.cons a (Fin.cons j0 tail) := by
        ext z; refine Fin.cases rfl (fun _ ↦ rfl) z
      rw [hidx]
    · omega
  simp_rw [hintegrand]
  rw [integral_sum_mul_partialDeriv_eq_neg (a := fun k : Fin d × Fin d ↦ k.2)
    (F := fun k ↦ P k.1) (G := fun k y ↦ E y (Fin.cons k.2 (Fin.cons k.1 tail)))
    (fun k ↦ (hP_cd k.1).of_le le_top) (fun _ ↦ hE_smooth _) (fun _ ↦ hE_supp _)]
  have hpointwise : ∀ x : Space d,
      (∑ k : Fin d × Fin d,
        partialDeriv d k.2 (P k.1) x * E x (Fin.cons k.2 (Fin.cons k.1 tail))) = 0 := by
    intro x
    rw [Fintype.sum_prod_type]
    have hflip :
        (∑ j0 : Fin d, ∑ a : Fin d,
          partialDeriv d a (P j0) x * E x (Fin.cons a (Fin.cons j0 tail))) =
        -(∑ j0 : Fin d, ∑ a : Fin d,
          partialDeriv d a (P j0) x * E x (Fin.cons a (Fin.cons j0 tail))) := by
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      conv_rhs => rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j0 _ ↦ ?_
      rw [hP_deriv a j0 x, altTensor_antisymm_first_two (hE_alt x) a j0 tail]; ring
    linarith
  simp_rw [hpointwise]; simp

/-- **Conserved traceless symmetric moments of $p$-form electrodynamics**:
specializing `pForm_conserved_sym_moments` to $S \in \mathrm{tracelessSymTensor}\,d\,(l + 1)$
yields the infinite tower
$Q^{(l)i_0\dots i_l} = \int \rho^{\langle i_0} x^{i_1}\dots x^{i_l\rangle}$. -/
theorem pForm_conserved_traceless_moments {d q l : ℕ}
    {S : Tensor d (l + 1)} (hS : S ∈ tracelessSymTensor d (l + 1))
    (E : Space d → Tensor d (q + 2))
    (hE_alt : ∀ x : Space d, E x ∈ altTensor d (q + 2))
    (hE_smooth : ∀ idx : Fin (q + 2) → Fin d, ContDiff ℝ 1 (fun x ↦ E x idx))
    (hE_supp : ∀ idx : Fin (q + 2) → Fin d, HasCompactSupport (fun x ↦ E x idx))
    (tail : Fin q → Fin d) :
    (∫ x : Space d,
      ∑ j0 : Fin d, ∑ j : Fin l → Fin d,
        S (Fin.cons j0 j) * coordMonomial j x *
          pFormGaussLawOp d (q + 2) E x (Fin.cons j0 tail)) = 0 :=
  pForm_conserved_sym_moments (tracelessSymTensor_le_symTensor d (l + 1) hS) E hE_alt
    hE_smooth hE_supp tail

/-- **Closed string total vector charge vanishes (`eq. (40)`)**: for any $C^1$ closed loop
$\gamma : [0, 1] \to \mathbb{R}^d$ with $\gamma(1) = \gamma(0)$, the integrated string current
$\oint_\gamma dx^i = \int_0^1 \dot\gamma^i(t)\,dt = 0$. -/
theorem closed_string_charge_eq_zero {d : ℕ} (γ : ℝ → Space d)
    (hγ_closed : γ 1 = γ 0)
    (hγ_diff : ∀ t ∈ Set.uIcc (0 : ℝ) 1, DifferentiableAt ℝ γ t)
    (hγ_cont : ContinuousOn (fun t ↦ deriv γ t) (Set.uIcc 0 1)) (i : Fin d) :
    (∫ t in (0 : ℝ)..1, (deriv γ t).ofLp i) = 0 := by
  let proj_i : Space d →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hderiv_proj : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ (γ s).ofLp i) ((deriv γ t).ofLp i) t := fun t ht ↦
    proj_i.hasFDerivAt.comp_hasDerivAt t (hγ_diff t ht).hasDerivAt
  have hint : IntervalIntegrable (fun t ↦ (deriv γ t).ofLp i) MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hγ_cont)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_proj hint, hγ_closed, sub_self]

/-- Spatially mollified $1$-form string charge density
$J_{0i}(x) = \int_0^1 \eta(x - \gamma(t))\,\dot\gamma^i(t)\,dt$ of a worldsheet loop
$\gamma : [0, 1] \to \mathbb{R}^d$ against a spatial profile $\eta : \mathbb{R}^d \to \mathbb{R}$.
-/
noncomputable def mollifiedStringChargeDensity {d : ℕ} (η : Space d → ℝ) (γ : ℝ → Space d)
    (x : Space d) (i : Fin d) : ℝ :=
  ∫ t in (0 : ℝ)..1, η (x - γ t) * (deriv γ t).ofLp i

@[simp]
theorem mollifiedStringChargeDensity_apply {d : ℕ} (η : Space d → ℝ) (γ : ℝ → Space d)
    (x : Space d) (i : Fin d) :
    mollifiedStringChargeDensity η γ x i =
      ∫ t in (0 : ℝ)..1, η (x - γ t) * (deriv γ t).ofLp i := by
  unfold mollifiedStringChargeDensity; rfl

/-- **Spatial volume integral of a closed string's mollified charge density vanishes**:
for any closed $C^1$ loop $\gamma : \mathbb{R} \to \mathbb{R}^d$ with $\gamma(1) = \gamma(0)$ and
any continuous compactly supported mollifier $\eta : \mathbb{R}^d \to \mathbb{R}$,
$\int_{\mathbb{R}^d} J_{0i}(x)\,dx = 0$. -/
theorem integral_mollifiedStringChargeDensity_eq_zero {d : ℕ}
    (η : Space d → ℝ) (hη_cont : Continuous η) (hη_supp : HasCompactSupport η)
    (γ : ℝ → Space d) (hγ_closed : γ 1 = γ 0) (hγ_smooth : ContDiff ℝ 1 γ) :
    ∀ i : Fin d, (∫ x : Space d, mollifiedStringChargeDensity η γ x i) = 0 := by
  intro i
  let f : ℝ → Space d → ℝ := fun t x ↦ η (x - γ t) * (deriv γ t).ofLp i
  let ψ : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  let F : ℝ × Space d → ℝ := fun p ↦ ψ p.1 * η (p.2 - γ p.1) * (deriv γ p.1).ofLp i
  have hγ_cont : Continuous γ := hγ_smooth.continuous
  have hdγ_cont : Continuous (fun t ↦ (deriv γ t).ofLp i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (hγ_smooth.continuous_deriv le_rfl)
  have hF_cont : Continuous F :=
    ((ψ.continuous.comp continuous_fst).mul
      (hη_cont.comp (continuous_snd.sub (hγ_cont.comp continuous_fst)))).mul
      (hdγ_cont.comp continuous_fst)
  have hF_supp : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact
      (ψ.hasCompactSupport.isCompact.prod
        (hη_supp.isCompact.add (ψ.hasCompactSupport.isCompact.image hγ_cont))) ?_
    intro p hp
    rw [Function.mem_support] at hp
    have hψ_ne : ψ p.1 ≠ 0 := fun h0 ↦ hp (by simp [F, h0])
    have hη_ne : η (p.2 - γ p.1) ≠ 0 := fun h0 ↦ hp (by simp [F, h0])
    have ht : p.1 ∈ tsupport ψ := subset_tsupport ψ (Function.mem_support.2 hψ_ne)
    have hx : p.2 - γ p.1 ∈ tsupport η := subset_tsupport η (Function.mem_support.2 hη_ne)
    exact ⟨ht, ⟨p.2 - γ p.1, hx, γ p.1, Set.mem_image_of_mem γ ht, sub_add_cancel p.2 (γ p.1)⟩⟩
  have hF_int : MeasureTheory.Integrable F
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    rw [← MeasureTheory.Measure.volume_eq_prod]
    exact hF_cont.integrable_of_hasCompactSupport hF_supp
  have hf_int : MeasureTheory.Integrable (Function.uncurry f)
      ((MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1)).prod MeasureTheory.volume) := by
    rw [MeasureTheory.Measure.restrict_prod_eq_prod_univ]
    refine hF_int.integrableOn.congr_fun (fun p hp ↦ ?_)
      (measurableSet_uIoc.prod MeasurableSet.univ)
    have hp1 : p.1 ∈ Set.Ioc (0 : ℝ) 1 := by
      simpa [Set.uIoc_of_le zero_le_one] using hp.1
    have hball : p.1 ∈ Metric.closedBall (0 : ℝ) 2 := by
      rw [Metric.mem_closedBall, Real.dist_0_eq_abs, abs_of_nonneg hp1.1.le]
      linarith [hp1.2]
    have hψ1 : ψ p.1 = 1 := ψ.one_of_mem_closedBall hball
    simp [Function.uncurry, f, F, hψ1]
  simp only [mollifiedStringChargeDensity_apply]
  change (∫ x : Space d, ∫ t in (0 : ℝ)..1, f t x) = 0
  rw [← MeasureTheory.intervalIntegral_integral_swap hf_int]
  have hinner : ∀ t : ℝ,
      (∫ x : Space d, f t x) = (∫ x : Space d, η x) * (deriv γ t).ofLp i := fun t ↦ by
    dsimp only [f]
    rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_sub_right_eq_self η (γ t)]
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul,
    closed_string_charge_eq_zero γ hγ_closed
      (fun t _ ↦ hγ_smooth.differentiable one_ne_zero t)
      (hγ_smooth.continuous_deriv le_rfl).continuousOn i,
    mul_zero]

end Papers.arxiv_2410_11678
