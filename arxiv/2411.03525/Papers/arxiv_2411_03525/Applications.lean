module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gedeana Pantoja da Silva, Alexandre
   Casassola Gonçalves, Ferreira da Silva Rafael, "On the Calculus of the Spectrum of the
   Laplacian for functions in Lens Spaces", arXiv:2411.03525, https://arxiv.org/abs/2411.03525.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03525.LensSpaceSpectrum
public import Papers.arxiv_2411_03525.MainFormula

/-!
# Applications: Parity of Eigenspace Dimensions on Even-Order Lens Spaces

This module formalizes Section 4 (*Applications*, lines 346–360) of Gedeana Pantoja da Silva,
Alexandre Casassola Gonçalves, and Ferreira da Silva Rafael, *"On the Calculus of the spectrum of
the Laplacian for functions in Lens Spaces"* (`arXiv:2411.03525`, 2025-03-12 revision), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_03525.even_totalCongruenceCount_of_even_of_odd`: for even modulus `p > 0`
  and odd `s : ℕ`, the congruence lattice count $N_{\mathcal{L}}(s)$ is even, proved via the
  main counting formula (`totalCongruenceCount_add_mul_eq_sum_of_two_le`) and the parity of
  $\gamma(U, k + t p)$ for $k + t p \ge 1$ (`even_gammaCoeff_of_pos`).
- `Papers.arxiv_2411_03525.even_dim_lensSpaceEigenspace_of_even_of_odd`: Corollary 4.1 — for a
  lens space $L(p; q_1, \dots, q_m)$ ($m \ge 2$) of even order $p$ and any odd index $i \in
  \mathbb{N}$, the eigenspace dimension $\dim(\lambda_i)$ of the Laplace–Beltrami operator is
  even.
- `Papers.arxiv_2411_03525.nonvacuous_even_order_lens_space_four_one_one`: concrete non-vacuity
  and evaluation checks on $L(4; 1, 1)$ at $i = 1, 2, 3$.

## Source correspondence

- Source file: `article-Gede-v5_4-3-2025.tex` (Section 4, lines
  346–360).
- Corollary 4.1 (unlabelled corollary, lines 348–360):
  `even_totalCongruenceCount_of_even_of_odd`, `even_dim_lensSpaceEigenspace_of_even_of_odd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_03525

/-! ### Parity of congruence counts and eigenspace multiplicities -/

section Applications

/-- Intermediate parity step of Corollary 4.1 (lines 354–357): if `p > 0` is even, `2 ≤ m`, and
`s : ℕ` is odd, writing `s = k + n * p` with `k = s % p < p` odd, every term `k + t * p` in
Theorem 3.2 is odd (hence `≥ 1`), so $\gamma(U, k + t p)$ is even and $N_{\mathcal{L}}(s)$ is
even. -/
theorem even_totalCongruenceCount_of_even_of_odd {p m : ℕ} [NeZero p] (hp_even : Even p)
    (hm : 2 ≤ m) (q : Fin m → ℕ) {s : ℕ} (hs_odd : Odd s) :
    Even (totalCongruenceCount p q s) := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hs_decomp : s % p + (s / p) * p = s := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  rw [← hs_decomp,
    totalCongruenceCount_add_mul_eq_sum_of_two_le hp_pos hm q (Nat.mod_lt s hp_pos) (s / p)]
  refine Finset.even_sum _ fun t _ ↦ Finset.even_sum _ fun U _ ↦ Even.mul_left ?_ _
  have hkt_odd : Odd (s % p + t * p) := by
    have hmul_even : Even (t * p) := hp_even.mul_left t
    have hmod_odd : Odd (s % p) := by
      have : Odd (s % p + (s / p) * p) := hs_decomp.symm ▸ hs_odd
      exact (Nat.odd_add.mp this).mpr (hp_even.mul_left (s / p))
    exact Nat.odd_add.mpr ⟨fun _ ↦ hmul_even, fun _ ↦ hmod_odd⟩
  have hkt_pos : 1 ≤ s % p + t * p := by
    obtain ⟨r, hr⟩ := hkt_odd
    omega
  exact even_gammaCoeff_of_pos p q U hkt_pos

/-- **Corollary 4.1** (lines 348–360): Let $p \in \mathbb{N}$ be an even positive integer and
$L(p; q_1, \dots, q_m)$ ($m \ge 2$, $\gcd(q_r, p) = 1$) a lens space of order $p$. Then for any
odd integer $i \in \mathbb{N}$, the dimension $\dim(\lambda_i)$ of the $i$-th eigenspace of the
Laplace–Beltrami operator on $L(p; q_1, \dots, q_m)$ is even. -/
theorem even_dim_lensSpaceEigenspace_of_even_of_odd {p m : ℕ} [NeZero p] (hp_even : Even p)
    (hm : 2 ≤ m) (q : Fin m → ℕ) (hq : ∀ r : Fin m, Nat.Coprime (q r) p)
    {i : ℕ} (hi_odd : Odd i) :
    Even (dimLensSpaceEigenspace p q hq i) := by
  rw [dim_lensSpaceEigenspace_eq hm q hq i]
  refine Finset.even_sum _ fun s hs ↦ Even.mul_left ?_ _
  have hs_le : 2 * s ≤ i := by
    rw [Finset.mem_range] at hs
    omega
  have his_odd : Odd (i - 2 * s) := by
    obtain ⟨r, hr⟩ := hi_odd
    exact ⟨r - s, by omega⟩
  exact even_totalCongruenceCount_of_even_of_odd hp_even hm q his_odd

end Applications

/-! ### Non-vacuity and concrete parity checks on $L(4; 1, 1)$ -/

section NonVacuityChecks

/-- Concrete intended-domain non-vacuity check on $L(4; 1, 1)$ ($p = 4$ even, $m = 2$,
$q = (1, 1)$ coprime to $4$): for odd $s = 1, 3$ and odd $i = 1, 3$,
$N_{\mathcal{L}}(1) = 0$, $N_{\mathcal{L}}(3) = 0$, $\dim(\lambda_1) = 0$, and
$\dim(\lambda_3) = 0$, while for even $i = 2$, $N_{\mathcal{L}}(2) = 2$ and
$\dim(\lambda_2) = 3$. -/
theorem nonvacuous_even_order_lens_space_four_one_one
    (hq : ∀ r : Fin 2, Nat.Coprime (![1, 1] r) 4) :
    Even 4 ∧
      totalCongruenceCount 4 ![1, 1] 1 = 0 ∧
      totalCongruenceCount 4 ![1, 1] 3 = 0 ∧
      dimLensSpaceEigenspace 4 ![1, 1] hq 1 = 0 ∧
      dimLensSpaceEigenspace 4 ![1, 1] hq 3 = 0 ∧
      dimLensSpaceEigenspace 4 ![1, 1] hq 2 = 3 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · rw [dim_lensSpaceEigenspace_eq (by decide) ![1, 1] hq 1]
    decide
  · rw [dim_lensSpaceEigenspace_eq (by decide) ![1, 1] hq 3]
    decide
  · rw [dim_lensSpaceEigenspace_eq (by decide) ![1, 1] hq 2]
    decide

end NonVacuityChecks

end Papers.arxiv_2411_03525

end
