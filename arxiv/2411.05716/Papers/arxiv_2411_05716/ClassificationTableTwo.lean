module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basdouri Imed, Bouzid Mosbahi,
   "Classification of ($\rho,\tau,\sigma$)-derivations of two-dimensional left-symmetric
   dialgebras", arXiv:2411.05716, https://arxiv.org/abs/2411.05716. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05716.MatrixEquations
import Mathlib.Tactic.LinearCombination

/-!
# Classification of $(\rho,\tau,\sigma)$-Derivations: Table 2 ($L^4_2$–$L^6_2$)

Explicit matrix characterizations and `Module.finrank K` dimensions for the spaces of
$(\rho,\tau,\sigma)$-derivations $\mathrm{Der}_{(\rho,\tau,\sigma)}(L^k_2)$ ($k = 4, 5, 6$)
across the eight normalized parameter triples `(1,1,1)`, `(1,1,0)`, `(1,0,1)`, `(1,0,0)`,
`(0,1,1)`, `(0,0,1)`, `(0,1,0)`, and `(0,1,\delta)` from Table 2 of `arXiv:2411.05716v1`
(`main.tex`, lines 424–471).

## Main declarations

- `Papers.arxiv_2411_05716.L4Algebra.mem_rhoTauSigmaDer_one_one_one_iff` and dimension theorems
  for $L^4_2(c)$ across all eight parameter triples (`L4Algebra.finrank_rhoTauSigmaDer_*`).
- `Papers.arxiv_2411_05716.L5Algebra.mem_rhoTauSigmaDer_one_one_one_iff` and dimension theorems
  for $L^5_2(a, c)$ across all eight parameter triples (`L5Algebra.finrank_rhoTauSigmaDer_*`).
- `Papers.arxiv_2411_05716.L6Algebra.mem_rhoTauSigmaDer_one_one_one_iff` and dimension theorems
  for $L^6_2(a)$ across all eight parameter triples (`L6Algebra.finrank_rhoTauSigmaDer_*`).

## Source correspondence

- `main.tex` (`arXiv:2411.05716v1`):
  - Section 4, Table 2 (lines 424–471).

## Formalization Notes

- For $L^4_2(c)$ at `(1, 1, 0)` (`main.tex:426`), Table 2 prints a two-dimensional matrix family
  involving an undefined parameter `b` (a typographical copy-paste from $L^3_2(b)$ at `(1, 1, 0)`
  in Table 1); the exact solution space is scalar matrices `m11 d = m22 d`, `m12 d = m21 d = 0` of
  dimension `1`.
- For `(0, 1, \delta)`, the paper lists a single generic formula (`dim = 1` for $L^4_2, L^5_2$ and
  `dim = 2` for $L^6_2$), omitting the splitting between `\delta \notin \{0, -1\}` (`dim = 0`),
  `\delta = -1` (`dim = 1`), and `\delta = 0` (`dim = 2`, coinciding with `(0, 1, 0)`).
- For `(0, 1, 1)`, triviality (`dim = 0`) requires `char(K) \neq 2` (`(2 : K) \neq 0`); for
  $L^5_2(a, c)$ and $L^6_2(a)$, the classifications at `(1, 1, 0)`, `(1, 0, 0)`, `(0, 1, 1)`,
  `(0, 0, 1)`, and `(0, 1, \delta)` require `a \neq 0`.
-/

public section

namespace Papers.arxiv_2411_05716

open TwoDimBase

universe u

section ShapeHelpers

variable {K : Type u} [Field K] {M : Type u} [AddCommGroup M] [Module K M] [TwoDimBase K M]

private theorem finrank_eq_one_of_antiDiag_c (W : Submodule K (Module.End K M)) (c : K)
    (hW : ∀ d : Module.End K M, d ∈ W ↔ m12 d = -c * m11 d ∧ m21 d = 0 ∧ m22 d = 0) :
    Module.finrank K W = 1 := by
  refine finrank_eq_one_of_param W 1 (-c) 0 0 m11 (fun t ↦ by simp) (fun d ↦ ?_)
  rw [hW]
  exact ⟨fun ⟨h12, h21, h22⟩ ↦ ⟨m11 d, by ring, h12, by simp [h21], by simp [h22]⟩,
    fun ⟨t, h11, h12, h21, h22⟩ ↦
      ⟨by linear_combination h12 + c * h11, by simpa using h21, by simpa using h22⟩⟩

private theorem finrank_eq_one_of_scalar (W : Submodule K (Module.End K M))
    (hW : ∀ d : Module.End K M, d ∈ W ↔ m11 d = m22 d ∧ m12 d = 0 ∧ m21 d = 0) :
    Module.finrank K W = 1 := by
  refine finrank_eq_one_of_param W 1 0 0 1 m11 (fun t ↦ by simp) (fun d ↦ ?_)
  rw [hW]
  exact ⟨fun ⟨hd, h12, h21⟩ ↦ ⟨m11 d, by ring, by simp [h12], by simp [h21], by rw [one_mul, hd]⟩,
    fun ⟨t, h11, h12, h21, h22⟩ ↦
      ⟨by linear_combination h11 - h22, by simpa using h12, by simpa using h21⟩⟩

private theorem finrank_eq_one_of_e11 (W : Submodule K (Module.End K M))
    (hW : ∀ d : Module.End K M, d ∈ W ↔ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0) :
    Module.finrank K W = 1 := by
  refine finrank_eq_one_of_param W 1 0 0 0 m11 (fun t ↦ by simp) (fun d ↦ ?_)
  rw [hW]
  exact ⟨fun ⟨h12, h21, h22⟩ ↦ ⟨m11 d, by ring, by simp [h12], by simp [h21], by simp [h22]⟩,
    fun ⟨t, _, h12, h21, h22⟩ ↦ ⟨by simpa using h12, by simpa using h21, by simpa using h22⟩⟩

private theorem finrank_eq_two_of_c_upper (W : Submodule K (Module.End K M)) (c : K)
    (hW : ∀ d : Module.End K M, d ∈ W ↔ m12 d = -c * m11 d + c * m22 d ∧ m21 d = 0) :
    Module.finrank K W = 2 := by
  refine finrank_eq_two_of_param W 1 (-c) 0 0 0 c 0 1 m11 m22
    (fun t₁ t₂ ↦ by simp) (fun t₁ t₂ ↦ by simp) (fun d ↦ ?_)
  rw [hW]
  exact ⟨fun ⟨h12, h21⟩ ↦ ⟨m11 d, m22 d, by ring, h12, by simp [h21], by ring⟩,
    fun ⟨t₁, t₂, h11, h12, h21, h22⟩ ↦
      ⟨by linear_combination h12 + c * h11 - c * h22, by simpa using h21⟩⟩

private theorem finrank_eq_two_of_diag (W : Submodule K (Module.End K M))
    (hW : ∀ d : Module.End K M, d ∈ W ↔ m12 d = 0 ∧ m21 d = 0) :
    Module.finrank K W = 2 := by
  refine finrank_eq_two_of_param W 1 0 0 0 0 0 0 1 m11 m22
    (fun t₁ t₂ ↦ by simp) (fun t₁ t₂ ↦ by simp) (fun d ↦ ?_)
  rw [hW]
  exact ⟨fun ⟨h12, h21⟩ ↦ ⟨m11 d, m22 d, by ring, by simp [h12], by simp [h21], by ring⟩,
    fun ⟨t₁, t₂, _, h12, h21, _⟩ ↦ ⟨by simpa using h12, by simpa using h21⟩⟩

private theorem finrank_eq_two_of_top_row (W : Submodule K (Module.End K M))
    (hW : ∀ d : Module.End K M, d ∈ W ↔ m21 d = 0 ∧ m22 d = 0) :
    Module.finrank K W = 2 := by
  refine finrank_eq_two_of_param W 1 0 0 0 0 1 0 0 m11 m12
    (fun t₁ t₂ ↦ by simp) (fun t₁ t₂ ↦ by simp) (fun d ↦ ?_)
  rw [hW]
  exact ⟨fun ⟨h21, h22⟩ ↦ ⟨m11 d, m12 d, by ring, by ring, by simp [h21], by simp [h22]⟩,
    fun ⟨t₁, t₂, _, _, h21, h22⟩ ↦ ⟨by simpa using h21, by simpa using h22⟩⟩

private theorem eq_zero_of_delta_system (δ : K) (hδ0 : δ ≠ 0) (hδ1 : δ + 1 ≠ 0)
    (d : Module.End K M)
    (h : m22 d = -δ * m11 d ∧ m21 d = 0 ∧ δ * m12 d = 0 ∧ (δ + 1) * m22 d = 0) :
    m11 d = 0 ∧ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0 := by
  rcases h with ⟨hdiag, h21, h12, h22⟩
  have hm22 : m22 d = 0 := (mul_eq_zero.mp h22).resolve_left hδ1
  rw [hm22] at hdiag
  have hδ11 : δ * m11 d = 0 := by linear_combination hdiag
  exact ⟨(mul_eq_zero.mp hδ11).resolve_left hδ0,
    (mul_eq_zero.mp h12).resolve_left hδ0, h21, hm22⟩

private theorem scalar_iff_of_neg_one_system (d : Module.End K M) :
    (m22 d = -(-1 : K) * m11 d ∧ m21 d = 0 ∧ (-1 : K) * m12 d = 0 ∧ ((-1 : K) + 1) * m22 d = 0) ↔
      m11 d = m22 d ∧ m12 d = 0 ∧ m21 d = 0 := by
  constructor
  · rintro ⟨hdiag, h21, h12, _⟩
    exact ⟨by linear_combination -hdiag, by linear_combination -h12, h21⟩
  · rintro ⟨hdiag, h12, h21⟩
    exact ⟨by linear_combination -hdiag, h21, by linear_combination -h12, by ring⟩

end ShapeHelpers

/-! ### 1. Classification for $L^4_2(c)$ (Table 2, lines 424–438) -/

section L4Table

variable {K : Type u} [Field K]

/-- Matrix characterization of `(1, 1, 1)`-derivations of $L^4_2(c)$ (Table 2, line 424). -/
theorem L4Algebra.mem_rhoTauSigmaDer_one_one_one_iff (c : K) (d : Module.End K (L4Algebra K c)) :
    d ∈ RhoTauSigmaDer K (L4Algebra K c) 1 1 1 ↔
      m12 d = -c * m11 d ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L4Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨e1, _, _, e4, _, _, e7⟩
    have hm21 : m21 d = 0 := by linear_combination e1
    have hm22 : m22 d = 0 := by linear_combination -e4
    exact ⟨by linear_combination e7 + 2 * c * hm22, hm21, hm22⟩
  · rintro ⟨h12, h21, h22⟩
    refine ⟨by linear_combination h21, by linear_combination h21, by linear_combination h21,
      by linear_combination -h22, by ring, by linear_combination -h22,
      by linear_combination h12 - 2 * c * h22⟩

/-- Dimension of `(1, 1, 1)`-derivations of $L^4_2(c)$ is `1` (Table 2, line 424). -/
theorem L4Algebra.finrank_rhoTauSigmaDer_one_one_one (c : K) :
    Module.finrank K (RhoTauSigmaDer K (L4Algebra K c) 1 1 1) = 1 :=
  finrank_eq_one_of_antiDiag_c _ c (L4Algebra.mem_rhoTauSigmaDer_one_one_one_iff c)

/-- Matrix characterization of `(1, 1, 0)`-derivations of $L^4_2(c)$, correcting Table 2
(`main.tex:426`, which contained a copy-paste typo from $L^3_2(b)$). -/
theorem L4Algebra.mem_rhoTauSigmaDer_one_one_zero_iff (c : K) (d : Module.End K (L4Algebra K c)) :
    d ∈ RhoTauSigmaDer K (L4Algebra K c) 1 1 0 ↔
      m11 d = m22 d ∧ m12 d = 0 ∧ m21 d = 0 := by
  rw [L4Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨_, e2, _, e4, e5, _, _⟩
    exact ⟨by linear_combination e4, by linear_combination e5, by linear_combination e2⟩
  · rintro ⟨hd, h12, h21⟩
    refine ⟨by ring, by linear_combination h21, by linear_combination h21,
      by linear_combination hd, by linear_combination h12, by ring,
      by linear_combination c * hd + h12⟩

/-- Dimension of `(1, 1, 0)`-derivations of $L^4_2(c)$ is `1` (correcting Table 2, line 426). -/
theorem L4Algebra.finrank_rhoTauSigmaDer_one_one_zero (c : K) :
    Module.finrank K (RhoTauSigmaDer K (L4Algebra K c) 1 1 0) = 1 :=
  finrank_eq_one_of_scalar _ (L4Algebra.mem_rhoTauSigmaDer_one_one_zero_iff c)

/-- Matrix characterization of `(1, 0, 1)`-derivations of $L^4_2(c)$ (Table 2, line 428). -/
theorem L4Algebra.mem_rhoTauSigmaDer_one_zero_one_iff (c : K) (d : Module.End K (L4Algebra K c)) :
    d ∈ RhoTauSigmaDer K (L4Algebra K c) 1 0 1 ↔
      m12 d = -c * m11 d + c * m22 d ∧ m21 d = 0 := by
  rw [L4Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨e1, _, _, _, _, _, e7⟩
    exact ⟨by linear_combination e7, by linear_combination e1⟩
  · rintro ⟨h12, h21⟩
    refine ⟨by linear_combination h21, by ring, by linear_combination h21,
      by ring, by ring, by ring, by linear_combination h12⟩

/-- Dimension of `(1, 0, 1)`-derivations of $L^4_2(c)$ is `2` (Table 2, line 428). -/
theorem L4Algebra.finrank_rhoTauSigmaDer_one_zero_one (c : K) :
    Module.finrank K (RhoTauSigmaDer K (L4Algebra K c) 1 0 1) = 2 :=
  finrank_eq_two_of_c_upper _ c (L4Algebra.mem_rhoTauSigmaDer_one_zero_one_iff c)

/-- Matrix characterization of `(1, 0, 0)`-derivations of $L^4_2(c)$ (Table 2, line 430). -/
theorem L4Algebra.mem_rhoTauSigmaDer_one_zero_zero_iff (c : K) (d : Module.End K (L4Algebra K c)) :
    d ∈ RhoTauSigmaDer K (L4Algebra K c) 1 0 0 ↔
      m11 d = 0 ∧ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L4Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨_, _, e3, e4, e5, e6, _⟩
    exact ⟨by linear_combination e4, by linear_combination e5,
      by linear_combination e3, by linear_combination e6⟩
  · rintro ⟨h11, h12, h21, h22⟩
    refine ⟨by ring, by ring, by linear_combination h21, by linear_combination h11,
      by linear_combination h12, by linear_combination h22, by linear_combination c * h11 + h12⟩

/-- Dimension of `(1, 0, 0)`-derivations of $L^4_2(c)$ is `0` (Table 2, line 430). -/
theorem L4Algebra.finrank_rhoTauSigmaDer_one_zero_zero (c : K) :
    Module.finrank K (RhoTauSigmaDer K (L4Algebra K c) 1 0 0) = 0 :=
  finrank_eq_zero_of_eq_zero _ fun d hd ↦
    (L4Algebra.mem_rhoTauSigmaDer_one_zero_zero_iff c d).mp hd

/-- Matrix characterization of `(0, 1, 1)`-derivations of $L^4_2(c)$ for `char(K) ≠ 2`
(Table 2, line 432). -/
theorem L4Algebra.mem_rhoTauSigmaDer_zero_one_one_iff (c : K) (h2 : (2 : K) ≠ 0)
    (d : Module.End K (L4Algebra K c)) :
    d ∈ RhoTauSigmaDer K (L4Algebra K c) 0 1 1 ↔
      m11 d = 0 ∧ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L4Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨e1, _, _, e4, e5, e6, _⟩
    have h2m22 : (2 : K) * m22 d = 0 := by linear_combination -e6
    have hm22 : m22 d = 0 := (mul_eq_zero.mp h2m22).resolve_left h2
    exact ⟨by linear_combination -e4 - hm22, by linear_combination -e5,
      by linear_combination e1, hm22⟩
  · rintro ⟨h11, h12, h21, h22⟩
    refine ⟨by linear_combination h21, by linear_combination h21, by ring,
      by linear_combination -h11 - h22, by linear_combination -h12,
      by linear_combination -2 * h22, by linear_combination -2 * c * h22⟩

/-- Dimension of `(0, 1, 1)`-derivations of $L^4_2(c)$ is `0` for `char(K) ≠ 2`
(Table 2, line 432). -/
theorem L4Algebra.finrank_rhoTauSigmaDer_zero_one_one (c : K) (h2 : (2 : K) ≠ 0) :
    Module.finrank K (RhoTauSigmaDer K (L4Algebra K c) 0 1 1) = 0 :=
  finrank_eq_zero_of_eq_zero _ fun d hd ↦
    (L4Algebra.mem_rhoTauSigmaDer_zero_one_one_iff c h2 d).mp hd

/-- Matrix characterization of `(0, 0, 1)`-derivations of $L^4_2(c)$ (Table 2, line 434). -/
theorem L4Algebra.mem_rhoTauSigmaDer_zero_zero_one_iff (c : K) (d : Module.End K (L4Algebra K c)) :
    d ∈ RhoTauSigmaDer K (L4Algebra K c) 0 0 1 ↔
      m11 d = 0 ∧ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L4Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨e1, _, _, e4, e5, e6, _⟩
    exact ⟨by linear_combination -e4, by linear_combination -e5,
      by linear_combination e1, by linear_combination -e6⟩
  · rintro ⟨h11, h12, h21, h22⟩
    refine ⟨by linear_combination h21, by ring, by ring, by linear_combination -h11,
      by linear_combination -h12, by linear_combination -h22, by linear_combination -c * h22⟩

/-- Dimension of `(0, 0, 1)`-derivations of $L^4_2(c)$ is `0` (Table 2, line 434). -/
theorem L4Algebra.finrank_rhoTauSigmaDer_zero_zero_one (c : K) :
    Module.finrank K (RhoTauSigmaDer K (L4Algebra K c) 0 0 1) = 0 :=
  finrank_eq_zero_of_eq_zero _ fun d hd ↦
    (L4Algebra.mem_rhoTauSigmaDer_zero_zero_one_iff c d).mp hd

/-- Matrix characterization of `(0, 1, 0)`-derivations of $L^4_2(c)$ (Table 2, line 436). -/
theorem L4Algebra.mem_rhoTauSigmaDer_zero_one_zero_iff (c : K) (d : Module.End K (L4Algebra K c)) :
    d ∈ RhoTauSigmaDer K (L4Algebra K c) 0 1 0 ↔ m21 d = 0 ∧ m22 d = 0 := by
  rw [L4Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨_, e2, _, e4, _, _, _⟩
    exact ⟨by linear_combination e2, by linear_combination -e4⟩
  · rintro ⟨h21, h22⟩
    refine ⟨by ring, by linear_combination h21, by ring, by linear_combination -h22,
      by ring, by linear_combination -h22, by linear_combination -c * h22⟩

/-- Dimension of `(0, 1, 0)`-derivations of $L^4_2(c)$ is `2` (Table 2, line 436). -/
theorem L4Algebra.finrank_rhoTauSigmaDer_zero_one_zero (c : K) :
    Module.finrank K (RhoTauSigmaDer K (L4Algebra K c) 0 1 0) = 2 :=
  finrank_eq_two_of_top_row _ (L4Algebra.mem_rhoTauSigmaDer_zero_one_zero_iff c)

/-- General matrix system for `(0, 1, δ)`-derivations of $L^4_2(c)$ (Table 2, line 438). -/
theorem L4Algebra.mem_rhoTauSigmaDer_zero_one_delta_iff (c δ : K)
    (d : Module.End K (L4Algebra K c)) :
    d ∈ RhoTauSigmaDer K (L4Algebra K c) 0 1 δ ↔
      m22 d = -δ * m11 d ∧ m21 d = 0 ∧ δ * m12 d = 0 ∧ (δ + 1) * m22 d = 0 := by
  rw [L4Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨_, e2, _, e4, e5, e6, _⟩
    exact ⟨by linear_combination -e4, by linear_combination e2,
      by linear_combination -e5, by linear_combination -e6⟩
  · rintro ⟨hd, h21, h12, h22⟩
    refine ⟨by linear_combination δ * h21, by linear_combination h21, by ring,
      by linear_combination -hd, by linear_combination -h12,
      by linear_combination -h22, by linear_combination -c * h22⟩

/-- Vanishing of `(0, 1, δ)`-derivations of $L^4_2(c)$ when `δ ≠ 0` and `δ + 1 ≠ 0`. -/
theorem L4Algebra.mem_rhoTauSigmaDer_zero_one_delta_eq_zero (c δ : K) (hδ0 : δ ≠ 0)
    (hδ1 : δ + 1 ≠ 0) (d : Module.End K (L4Algebra K c))
    (hd : d ∈ RhoTauSigmaDer K (L4Algebra K c) 0 1 δ) :
    m11 d = 0 ∧ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0 :=
  eq_zero_of_delta_system δ hδ0 hδ1 d
    ((L4Algebra.mem_rhoTauSigmaDer_zero_one_delta_iff c δ d).mp hd)

/-- Dimension of `(0, 1, δ)`-derivations of $L^4_2(c)$ is `0` when `δ ≠ 0` and `δ + 1 ≠ 0`. -/
theorem L4Algebra.finrank_rhoTauSigmaDer_zero_one_delta (c δ : K) (hδ0 : δ ≠ 0) (hδ1 : δ + 1 ≠ 0) :
    Module.finrank K (RhoTauSigmaDer K (L4Algebra K c) 0 1 δ) = 0 :=
  finrank_eq_zero_of_eq_zero _ (L4Algebra.mem_rhoTauSigmaDer_zero_one_delta_eq_zero c δ hδ0 hδ1)

/-- Matrix characterization of `(0, 1, -1)`-derivations of $L^4_2(c)$ (Table 2, line 438). -/
theorem L4Algebra.mem_rhoTauSigmaDer_zero_one_neg_one_iff (c : K)
    (d : Module.End K (L4Algebra K c)) :
    d ∈ RhoTauSigmaDer K (L4Algebra K c) 0 1 (-1) ↔
      m11 d = m22 d ∧ m12 d = 0 ∧ m21 d = 0 :=
  (L4Algebra.mem_rhoTauSigmaDer_zero_one_delta_iff c (-1) d).trans
    (scalar_iff_of_neg_one_system d)

/-- Dimension of `(0, 1, -1)`-derivations of $L^4_2(c)$ is `1` (Table 2, line 438). -/
theorem L4Algebra.finrank_rhoTauSigmaDer_zero_one_neg_one (c : K) :
    Module.finrank K (RhoTauSigmaDer K (L4Algebra K c) 0 1 (-1)) = 1 :=
  finrank_eq_one_of_scalar _ (L4Algebra.mem_rhoTauSigmaDer_zero_one_neg_one_iff c)

end L4Table

/-! ### 2. Classification for $L^5_2(a, c)$ (Table 2, lines 440–454) -/

section L5Table

variable {K : Type u} [Field K]

/-- Matrix characterization of `(1, 1, 1)`-derivations of $L^5_2(a, c)$ (Table 2, line 440). -/
theorem L5Algebra.mem_rhoTauSigmaDer_one_one_one_iff (a c : K)
    (d : Module.End K (L5Algebra K a c)) :
    d ∈ RhoTauSigmaDer K (L5Algebra K a c) 1 1 1 ↔
      m12 d = -c * m11 d ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L5Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨e1, _, _, e4, e5, _, _⟩
    have hm21 : m21 d = 0 := by linear_combination e1
    have hm22 : m22 d = 0 := by linear_combination -e4 + c * hm21
    exact ⟨by linear_combination e5 + 2 * c * hm22, hm21, hm22⟩
  · rintro ⟨h12, h21, h22⟩
    refine ⟨by linear_combination h21, by linear_combination h21,
      by linear_combination (a - 1) * h21, by linear_combination c * h21 - h22,
      by linear_combination h12 - 2 * c * h22, by linear_combination -a * h22,
      by linear_combination (1 - a) * h12 - 2 * c * (1 - a) * h22⟩

/-- Dimension of `(1, 1, 1)`-derivations of $L^5_2(a, c)$ is `1` (Table 2, line 440). -/
theorem L5Algebra.finrank_rhoTauSigmaDer_one_one_one (a c : K) :
    Module.finrank K (RhoTauSigmaDer K (L5Algebra K a c) 1 1 1) = 1 :=
  finrank_eq_one_of_antiDiag_c _ c (L5Algebra.mem_rhoTauSigmaDer_one_one_one_iff a c)

/-- Matrix characterization of `(1, 1, 0)`-derivations of $L^5_2(a, c)$ for `a ≠ 0`
(Table 2, line 442). -/
theorem L5Algebra.mem_rhoTauSigmaDer_one_one_zero_iff (a c : K) (ha : a ≠ 0)
    (d : Module.End K (L5Algebra K a c)) :
    d ∈ RhoTauSigmaDer K (L5Algebra K a c) 1 1 0 ↔
      m11 d = m22 d ∧ m12 d = 0 ∧ m21 d = 0 := by
  rw [L5Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨_, e2, _, _, e5, e6, _⟩
    have hadiff : a * (m11 d - m22 d) = 0 := by linear_combination e6
    have hd : m11 d = m22 d := sub_eq_zero.mp ((mul_eq_zero.mp hadiff).resolve_left ha)
    exact ⟨hd, by linear_combination e5 - c * hd, by linear_combination e2⟩
  · rintro ⟨hd, h12, h21⟩
    refine ⟨by ring, by linear_combination h21, by linear_combination a * h21,
      by linear_combination c * h21, by linear_combination c * hd + h12,
      by linear_combination a * hd, by linear_combination c * (1 - a) * hd + h12⟩

/-- Dimension of `(1, 1, 0)`-derivations of $L^5_2(a, c)$ is `1` for `a ≠ 0`
(Table 2, line 442). -/
theorem L5Algebra.finrank_rhoTauSigmaDer_one_one_zero (a c : K) (ha : a ≠ 0) :
    Module.finrank K (RhoTauSigmaDer K (L5Algebra K a c) 1 1 0) = 1 :=
  finrank_eq_one_of_scalar _ (L5Algebra.mem_rhoTauSigmaDer_one_one_zero_iff a c ha)

/-- Matrix characterization of `(1, 0, 1)`-derivations of $L^5_2(a, c)$ (Table 2, line 444). -/
theorem L5Algebra.mem_rhoTauSigmaDer_one_zero_one_iff (a c : K)
    (d : Module.End K (L5Algebra K a c)) :
    d ∈ RhoTauSigmaDer K (L5Algebra K a c) 1 0 1 ↔
      m12 d = -c * m11 d + c * m22 d ∧ m21 d = 0 := by
  rw [L5Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨e1, _, _, _, e5, _, _⟩
    exact ⟨by linear_combination e5, by linear_combination e1⟩
  · rintro ⟨h12, h21⟩
    refine ⟨by linear_combination h21, by ring, by linear_combination (a - 1) * h21,
      by linear_combination c * h21, by linear_combination h12, by ring,
      by linear_combination (1 - a) * h12⟩

/-- Dimension of `(1, 0, 1)`-derivations of $L^5_2(a, c)$ is `2` (Table 2, line 444). -/
theorem L5Algebra.finrank_rhoTauSigmaDer_one_zero_one (a c : K) :
    Module.finrank K (RhoTauSigmaDer K (L5Algebra K a c) 1 0 1) = 2 :=
  finrank_eq_two_of_c_upper _ c (L5Algebra.mem_rhoTauSigmaDer_one_zero_one_iff a c)

/-- Matrix characterization of `(1, 0, 0)`-derivations of $L^5_2(a, c)$ for `a ≠ 0`
(Table 2, line 446). -/
theorem L5Algebra.mem_rhoTauSigmaDer_one_zero_zero_iff (a c : K) (ha : a ≠ 0)
    (d : Module.End K (L5Algebra K a c)) :
    d ∈ RhoTauSigmaDer K (L5Algebra K a c) 1 0 0 ↔
      m11 d = 0 ∧ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L5Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨_, _, e3, e4, e5, e6, _⟩
    have ha21 : a * m21 d = 0 := by linear_combination e3
    have ha11 : a * m11 d = 0 := by linear_combination e6
    have hm21 : m21 d = 0 := (mul_eq_zero.mp ha21).resolve_left ha
    have hm11 : m11 d = 0 := (mul_eq_zero.mp ha11).resolve_left ha
    exact ⟨hm11, by linear_combination e5 - c * hm11, hm21, by linear_combination e4 - c * hm21⟩
  · rintro ⟨h11, h12, h21, h22⟩
    refine ⟨by ring, by ring, by linear_combination a * h21,
      by linear_combination c * h21 + h22, by linear_combination c * h11 + h12,
      by linear_combination a * h11, by linear_combination c * (1 - a) * h11 + h12⟩

/-- Dimension of `(1, 0, 0)`-derivations of $L^5_2(a, c)$ is `0` for `a ≠ 0`
(Table 2, line 446). -/
theorem L5Algebra.finrank_rhoTauSigmaDer_one_zero_zero (a c : K) (ha : a ≠ 0) :
    Module.finrank K (RhoTauSigmaDer K (L5Algebra K a c) 1 0 0) = 0 :=
  finrank_eq_zero_of_eq_zero _ fun d hd ↦
    (L5Algebra.mem_rhoTauSigmaDer_one_zero_zero_iff a c ha d).mp hd

/-- Matrix characterization of `(0, 1, 1)`-derivations of $L^5_2(a, c)$ for `a ≠ 0` and
`char(K) ≠ 2` (Table 2, line 448). -/
theorem L5Algebra.mem_rhoTauSigmaDer_zero_one_one_iff (a c : K) (ha : a ≠ 0) (h2 : (2 : K) ≠ 0)
    (d : Module.End K (L5Algebra K a c)) :
    d ∈ RhoTauSigmaDer K (L5Algebra K a c) 0 1 1 ↔
      m11 d = 0 ∧ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L5Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨e1, _, _, e4, _, e6, e7⟩
    have h2m22 : (2 : K) * m22 d = 0 := by linear_combination -e4
    have hm22 : m22 d = 0 := (mul_eq_zero.mp h2m22).resolve_left h2
    have ha11 : a * m11 d = 0 := by linear_combination -e6 - a * hm22
    have ha12 : a * m12 d = 0 := by linear_combination -e7 - 2 * c * (1 - a) * hm22
    exact ⟨(mul_eq_zero.mp ha11).resolve_left ha, (mul_eq_zero.mp ha12).resolve_left ha,
      by linear_combination e1, hm22⟩
  · rintro ⟨h11, h12, h21, h22⟩
    refine ⟨by linear_combination h21, by linear_combination h21, by linear_combination -h21,
      by linear_combination -2 * h22, by linear_combination -2 * c * h22,
      by linear_combination -a * h11 - a * h22,
      by linear_combination -2 * c * (1 - a) * h22 - a * h12⟩

/-- Dimension of `(0, 1, 1)`-derivations of $L^5_2(a, c)$ is `0` for `a ≠ 0` and `char(K) ≠ 2`
(Table 2, line 448). -/
theorem L5Algebra.finrank_rhoTauSigmaDer_zero_one_one (a c : K) (ha : a ≠ 0) (h2 : (2 : K) ≠ 0) :
    Module.finrank K (RhoTauSigmaDer K (L5Algebra K a c) 0 1 1) = 0 :=
  finrank_eq_zero_of_eq_zero _ fun d hd ↦
    (L5Algebra.mem_rhoTauSigmaDer_zero_one_one_iff a c ha h2 d).mp hd

/-- Matrix characterization of `(0, 0, 1)`-derivations of $L^5_2(a, c)$ for `a ≠ 0`
(Table 2, line 450). -/
theorem L5Algebra.mem_rhoTauSigmaDer_zero_zero_one_iff (a c : K) (ha : a ≠ 0)
    (d : Module.End K (L5Algebra K a c)) :
    d ∈ RhoTauSigmaDer K (L5Algebra K a c) 0 0 1 ↔
      m11 d = 0 ∧ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L5Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨e1, _, _, e4, _, e6, e7⟩
    have hm22 : m22 d = 0 := by linear_combination -e4
    have ha11 : a * m11 d = 0 := by linear_combination -e6
    have ha12 : a * m12 d = 0 := by linear_combination -e7 - c * (1 - a) * hm22
    exact ⟨(mul_eq_zero.mp ha11).resolve_left ha, (mul_eq_zero.mp ha12).resolve_left ha,
      by linear_combination e1, hm22⟩
  · rintro ⟨h11, h12, h21, h22⟩
    refine ⟨by linear_combination h21, by ring, by linear_combination -h21,
      by linear_combination -h22, by linear_combination -c * h22,
      by linear_combination -a * h11, by linear_combination -c * (1 - a) * h22 - a * h12⟩

/-- Dimension of `(0, 0, 1)`-derivations of $L^5_2(a, c)$ is `0` for `a ≠ 0`
(Table 2, line 450). -/
theorem L5Algebra.finrank_rhoTauSigmaDer_zero_zero_one (a c : K) (ha : a ≠ 0) :
    Module.finrank K (RhoTauSigmaDer K (L5Algebra K a c) 0 0 1) = 0 :=
  finrank_eq_zero_of_eq_zero _ fun d hd ↦
    (L5Algebra.mem_rhoTauSigmaDer_zero_zero_one_iff a c ha d).mp hd

/-- Matrix characterization of `(0, 1, 0)`-derivations of $L^5_2(a, c)$ (Table 2, line 452). -/
theorem L5Algebra.mem_rhoTauSigmaDer_zero_one_zero_iff (a c : K)
    (d : Module.End K (L5Algebra K a c)) :
    d ∈ RhoTauSigmaDer K (L5Algebra K a c) 0 1 0 ↔ m21 d = 0 ∧ m22 d = 0 := by
  rw [L5Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨_, e2, _, e4, _, _, _⟩
    exact ⟨by linear_combination e2, by linear_combination -e4⟩
  · rintro ⟨h21, h22⟩
    refine ⟨by ring, by linear_combination h21, by ring, by linear_combination -h22,
      by linear_combination -c * h22, by linear_combination -a * h22,
      by linear_combination -c * (1 - a) * h22⟩

/-- Dimension of `(0, 1, 0)`-derivations of $L^5_2(a, c)$ is `2` (Table 2, line 452). -/
theorem L5Algebra.finrank_rhoTauSigmaDer_zero_one_zero (a c : K) :
    Module.finrank K (RhoTauSigmaDer K (L5Algebra K a c) 0 1 0) = 2 :=
  finrank_eq_two_of_top_row _ (L5Algebra.mem_rhoTauSigmaDer_zero_one_zero_iff a c)

/-- General matrix system for `(0, 1, δ)`-derivations of $L^5_2(a, c)$ for `a ≠ 0`
(Table 2, line 454). -/
theorem L5Algebra.mem_rhoTauSigmaDer_zero_one_delta_iff (a c δ : K) (ha : a ≠ 0)
    (d : Module.End K (L5Algebra K a c)) :
    d ∈ RhoTauSigmaDer K (L5Algebra K a c) 0 1 δ ↔
      m22 d = -δ * m11 d ∧ m21 d = 0 ∧ δ * m12 d = 0 ∧ (δ + 1) * m22 d = 0 := by
  rw [L5Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨_, e2, _, e4, _, e6, e7⟩
    have h22 : (δ + 1) * m22 d = 0 := by linear_combination -e4
    have ha_diag : a * (m22 d + δ * m11 d) = 0 := by linear_combination -e6
    have hd : m22 d = -δ * m11 d := by
      have h0 := (mul_eq_zero.mp ha_diag).resolve_left ha
      linear_combination h0
    have ha12 : a * (δ * m12 d) = 0 := by linear_combination -e7 - c * (1 - a) * h22
    exact ⟨hd, by linear_combination e2, (mul_eq_zero.mp ha12).resolve_left ha, h22⟩
  · rintro ⟨hd, h21, h12, h22⟩
    refine ⟨by linear_combination δ * h21, by linear_combination h21,
      by linear_combination -δ * h21, by linear_combination -h22,
      by linear_combination -c * h22, by linear_combination -a * hd,
      by linear_combination -c * (1 - a) * h22 - a * h12⟩

/-- Vanishing of `(0, 1, δ)`-derivations of $L^5_2(a, c)$ when `a ≠ 0`, `δ ≠ 0`, and `δ + 1 ≠ 0`. -/
theorem L5Algebra.mem_rhoTauSigmaDer_zero_one_delta_eq_zero (a c δ : K) (ha : a ≠ 0) (hδ0 : δ ≠ 0)
    (hδ1 : δ + 1 ≠ 0) (d : Module.End K (L5Algebra K a c))
    (hd : d ∈ RhoTauSigmaDer K (L5Algebra K a c) 0 1 δ) :
    m11 d = 0 ∧ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0 :=
  eq_zero_of_delta_system δ hδ0 hδ1 d
    ((L5Algebra.mem_rhoTauSigmaDer_zero_one_delta_iff a c δ ha d).mp hd)

/-- Dimension of `(0, 1, δ)`-derivations of $L^5_2(a, c)$ is `0` when `a ≠ 0`, `δ ≠ 0`, and
`δ + 1 ≠ 0`. -/
theorem L5Algebra.finrank_rhoTauSigmaDer_zero_one_delta (a c δ : K) (ha : a ≠ 0) (hδ0 : δ ≠ 0)
    (hδ1 : δ + 1 ≠ 0) :
    Module.finrank K (RhoTauSigmaDer K (L5Algebra K a c) 0 1 δ) = 0 :=
  finrank_eq_zero_of_eq_zero _
    (L5Algebra.mem_rhoTauSigmaDer_zero_one_delta_eq_zero a c δ ha hδ0 hδ1)

/-- Matrix characterization of `(0, 1, -1)`-derivations of $L^5_2(a, c)$ for `a ≠ 0`
(Table 2, line 454). -/
theorem L5Algebra.mem_rhoTauSigmaDer_zero_one_neg_one_iff (a c : K) (ha : a ≠ 0)
    (d : Module.End K (L5Algebra K a c)) :
    d ∈ RhoTauSigmaDer K (L5Algebra K a c) 0 1 (-1) ↔
      m11 d = m22 d ∧ m12 d = 0 ∧ m21 d = 0 :=
  (L5Algebra.mem_rhoTauSigmaDer_zero_one_delta_iff a c (-1) ha d).trans
    (scalar_iff_of_neg_one_system d)

/-- Dimension of `(0, 1, -1)`-derivations of $L^5_2(a, c)$ is `1` for `a ≠ 0`
(Table 2, line 454). -/
theorem L5Algebra.finrank_rhoTauSigmaDer_zero_one_neg_one (a c : K) (ha : a ≠ 0) :
    Module.finrank K (RhoTauSigmaDer K (L5Algebra K a c) 0 1 (-1)) = 1 :=
  finrank_eq_one_of_scalar _ (L5Algebra.mem_rhoTauSigmaDer_zero_one_neg_one_iff a c ha)

end L5Table

/-! ### 3. Classification for $L^6_2(a)$ (Table 2, lines 457–471) -/

section L6Table

variable {K : Type u} [Field K]

/-- Matrix characterization of `(1, 1, 1)`-derivations of $L^6_2(a)$ (Table 2, line 457). -/
theorem L6Algebra.mem_rhoTauSigmaDer_one_one_one_iff (a : K) (d : Module.End K (L6Algebra K a)) :
    d ∈ RhoTauSigmaDer K (L6Algebra K a) 1 1 1 ↔
      m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L6Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨e1, _, _, e4, e5, _, _⟩
    exact ⟨by linear_combination e4, by linear_combination e1, by linear_combination -e5⟩
  · rintro ⟨h12, h21, h22⟩
    refine ⟨by linear_combination h21, by linear_combination h21,
      by linear_combination (a - 1) * h21, by linear_combination h12,
      by linear_combination -h22, by linear_combination -a * h22, by linear_combination a * h12⟩

/-- Dimension of `(1, 1, 1)`-derivations of $L^6_2(a)$ is `1` (Table 2, line 457). -/
theorem L6Algebra.finrank_rhoTauSigmaDer_one_one_one (a : K) :
    Module.finrank K (RhoTauSigmaDer K (L6Algebra K a) 1 1 1) = 1 :=
  finrank_eq_one_of_e11 _ (L6Algebra.mem_rhoTauSigmaDer_one_one_one_iff a)

/-- Matrix characterization of `(1, 1, 0)`-derivations of $L^6_2(a)$ for `a ≠ 0`
(Table 2, line 459). -/
theorem L6Algebra.mem_rhoTauSigmaDer_one_one_zero_iff (a : K) (ha : a ≠ 0)
    (d : Module.End K (L6Algebra K a)) :
    d ∈ RhoTauSigmaDer K (L6Algebra K a) 1 1 0 ↔
      m11 d = m22 d ∧ m12 d = 0 ∧ m21 d = 0 := by
  rw [L6Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨_, e2, _, e4, _, e6, _⟩
    have hadiff : a * (m11 d - m22 d) = 0 := by linear_combination e6
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hadiff).resolve_left ha),
      by linear_combination e4, by linear_combination e2⟩
  · rintro ⟨hd, h12, h21⟩
    refine ⟨by ring, by linear_combination h21, by linear_combination a * h21,
      by linear_combination h12, by ring, by linear_combination a * hd, by ring⟩

/-- Dimension of `(1, 1, 0)`-derivations of $L^6_2(a)$ is `1` for `a ≠ 0`
(Table 2, line 459). -/
theorem L6Algebra.finrank_rhoTauSigmaDer_one_one_zero (a : K) (ha : a ≠ 0) :
    Module.finrank K (RhoTauSigmaDer K (L6Algebra K a) 1 1 0) = 1 :=
  finrank_eq_one_of_scalar _ (L6Algebra.mem_rhoTauSigmaDer_one_one_zero_iff a ha)

/-- Matrix characterization of `(1, 0, 1)`-derivations of $L^6_2(a)$ (Table 2, line 461). -/
theorem L6Algebra.mem_rhoTauSigmaDer_one_zero_one_iff (a : K) (d : Module.End K (L6Algebra K a)) :
    d ∈ RhoTauSigmaDer K (L6Algebra K a) 1 0 1 ↔ m12 d = 0 ∧ m21 d = 0 := by
  rw [L6Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨e1, _, _, e4, _, _, _⟩
    exact ⟨by linear_combination e4, by linear_combination e1⟩
  · rintro ⟨h12, h21⟩
    refine ⟨by linear_combination h21, by ring, by linear_combination (a - 1) * h21,
      by linear_combination h12, by ring, by ring, by linear_combination a * h12⟩

/-- Dimension of `(1, 0, 1)`-derivations of $L^6_2(a)$ is `2` (Table 2, line 461). -/
theorem L6Algebra.finrank_rhoTauSigmaDer_one_zero_one (a : K) :
    Module.finrank K (RhoTauSigmaDer K (L6Algebra K a) 1 0 1) = 2 :=
  finrank_eq_two_of_diag _ (L6Algebra.mem_rhoTauSigmaDer_one_zero_one_iff a)

/-- Matrix characterization of `(1, 0, 0)`-derivations of $L^6_2(a)$ for `a ≠ 0`
(Table 2, line 463). -/
theorem L6Algebra.mem_rhoTauSigmaDer_one_zero_zero_iff (a : K) (ha : a ≠ 0)
    (d : Module.End K (L6Algebra K a)) :
    d ∈ RhoTauSigmaDer K (L6Algebra K a) 1 0 0 ↔
      m11 d = 0 ∧ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L6Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨_, _, e3, e4, e5, e6, _⟩
    have ha21 : a * m21 d = 0 := by linear_combination e3
    have ha11 : a * m11 d = 0 := by linear_combination e6
    exact ⟨(mul_eq_zero.mp ha11).resolve_left ha, by linear_combination e4,
      (mul_eq_zero.mp ha21).resolve_left ha, by linear_combination e5⟩
  · rintro ⟨h11, h12, h21, h22⟩
    refine ⟨by ring, by ring, by linear_combination a * h21, by linear_combination h12,
      by linear_combination h22, by linear_combination a * h11, by ring⟩

/-- Dimension of `(1, 0, 0)`-derivations of $L^6_2(a)$ is `0` for `a ≠ 0`
(Table 2, line 463). -/
theorem L6Algebra.finrank_rhoTauSigmaDer_one_zero_zero (a : K) (ha : a ≠ 0) :
    Module.finrank K (RhoTauSigmaDer K (L6Algebra K a) 1 0 0) = 0 :=
  finrank_eq_zero_of_eq_zero _ fun d hd ↦
    (L6Algebra.mem_rhoTauSigmaDer_one_zero_zero_iff a ha d).mp hd

/-- Matrix characterization of `(0, 1, 1)`-derivations of $L^6_2(a)$ for `a ≠ 0` and
`char(K) ≠ 2` (Table 2, line 465). -/
theorem L6Algebra.mem_rhoTauSigmaDer_zero_one_one_iff (a : K) (ha : a ≠ 0) (h2 : (2 : K) ≠ 0)
    (d : Module.End K (L6Algebra K a)) :
    d ∈ RhoTauSigmaDer K (L6Algebra K a) 0 1 1 ↔
      m11 d = 0 ∧ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L6Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨e1, _, _, _, e5, e6, e7⟩
    have h2m22 : (2 : K) * m22 d = 0 := by linear_combination -e5
    have hm22 : m22 d = 0 := (mul_eq_zero.mp h2m22).resolve_left h2
    have ha11 : a * m11 d = 0 := by linear_combination -e6 - a * hm22
    have ha12 : a * m12 d = 0 := by linear_combination e7
    exact ⟨(mul_eq_zero.mp ha11).resolve_left ha, (mul_eq_zero.mp ha12).resolve_left ha,
      by linear_combination e1, hm22⟩
  · rintro ⟨h11, h12, h21, h22⟩
    refine ⟨by linear_combination h21, by linear_combination h21, by linear_combination -h21,
      by ring, by linear_combination -2 * h22, by linear_combination -a * h11 - a * h22,
      by linear_combination a * h12⟩

/-- Dimension of `(0, 1, 1)`-derivations of $L^6_2(a)$ is `0` for `a ≠ 0` and `char(K) ≠ 2`
(Table 2, line 465). -/
theorem L6Algebra.finrank_rhoTauSigmaDer_zero_one_one (a : K) (ha : a ≠ 0) (h2 : (2 : K) ≠ 0) :
    Module.finrank K (RhoTauSigmaDer K (L6Algebra K a) 0 1 1) = 0 :=
  finrank_eq_zero_of_eq_zero _ fun d hd ↦
    (L6Algebra.mem_rhoTauSigmaDer_zero_one_one_iff a ha h2 d).mp hd

/-- Matrix characterization of `(0, 0, 1)`-derivations of $L^6_2(a)$ for `a ≠ 0`
(Table 2, line 467). -/
theorem L6Algebra.mem_rhoTauSigmaDer_zero_zero_one_iff (a : K) (ha : a ≠ 0)
    (d : Module.End K (L6Algebra K a)) :
    d ∈ RhoTauSigmaDer K (L6Algebra K a) 0 0 1 ↔
      m11 d = 0 ∧ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L6Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨e1, _, _, _, e5, e6, e7⟩
    have ha11 : a * m11 d = 0 := by linear_combination -e6
    have ha12 : a * m12 d = 0 := by linear_combination e7
    exact ⟨(mul_eq_zero.mp ha11).resolve_left ha, (mul_eq_zero.mp ha12).resolve_left ha,
      by linear_combination e1, by linear_combination -e5⟩
  · rintro ⟨h11, h12, h21, h22⟩
    refine ⟨by linear_combination h21, by ring, by linear_combination -h21, by ring,
      by linear_combination -h22, by linear_combination -a * h11, by linear_combination a * h12⟩

/-- Dimension of `(0, 0, 1)`-derivations of $L^6_2(a)$ is `0` for `a ≠ 0`
(Table 2, line 467). -/
theorem L6Algebra.finrank_rhoTauSigmaDer_zero_zero_one (a : K) (ha : a ≠ 0) :
    Module.finrank K (RhoTauSigmaDer K (L6Algebra K a) 0 0 1) = 0 :=
  finrank_eq_zero_of_eq_zero _ fun d hd ↦
    (L6Algebra.mem_rhoTauSigmaDer_zero_zero_one_iff a ha d).mp hd

/-- Matrix characterization of `(0, 1, 0)`-derivations of $L^6_2(a)$ (Table 2, line 469). -/
theorem L6Algebra.mem_rhoTauSigmaDer_zero_one_zero_iff (a : K) (d : Module.End K (L6Algebra K a)) :
    d ∈ RhoTauSigmaDer K (L6Algebra K a) 0 1 0 ↔ m21 d = 0 ∧ m22 d = 0 := by
  rw [L6Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨_, e2, _, _, e5, _, _⟩
    exact ⟨by linear_combination e2, by linear_combination -e5⟩
  · rintro ⟨h21, h22⟩
    refine ⟨by ring, by linear_combination h21, by ring, by ring,
      by linear_combination -h22, by linear_combination -a * h22, by ring⟩

/-- Dimension of `(0, 1, 0)`-derivations of $L^6_2(a)$ is `2` (Table 2, line 469). -/
theorem L6Algebra.finrank_rhoTauSigmaDer_zero_one_zero (a : K) :
    Module.finrank K (RhoTauSigmaDer K (L6Algebra K a) 0 1 0) = 2 :=
  finrank_eq_two_of_top_row _ (L6Algebra.mem_rhoTauSigmaDer_zero_one_zero_iff a)

/-- General matrix system for `(0, 1, δ)`-derivations of $L^6_2(a)$ for `a ≠ 0`
(Table 2, line 471). -/
theorem L6Algebra.mem_rhoTauSigmaDer_zero_one_delta_iff (a δ : K) (ha : a ≠ 0)
    (d : Module.End K (L6Algebra K a)) :
    d ∈ RhoTauSigmaDer K (L6Algebra K a) 0 1 δ ↔
      m22 d = -δ * m11 d ∧ m21 d = 0 ∧ δ * m12 d = 0 ∧ (δ + 1) * m22 d = 0 := by
  rw [L6Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨_, e2, _, _, e5, e6, e7⟩
    have ha_diag : a * (m22 d + δ * m11 d) = 0 := by linear_combination -e6
    have hd : m22 d = -δ * m11 d := by
      have h0 := (mul_eq_zero.mp ha_diag).resolve_left ha
      linear_combination h0
    have ha12 : a * (δ * m12 d) = 0 := by linear_combination e7
    exact ⟨hd, by linear_combination e2,
      (mul_eq_zero.mp ha12).resolve_left ha, by linear_combination -e5⟩
  · rintro ⟨hd, h21, h12, h22⟩
    refine ⟨by linear_combination δ * h21, by linear_combination h21,
      by linear_combination -δ * h21, by ring, by linear_combination -h22,
      by linear_combination -a * hd, by linear_combination a * h12⟩

/-- Vanishing of `(0, 1, δ)`-derivations of $L^6_2(a)$ when `a ≠ 0`, `δ ≠ 0`, and `δ + 1 ≠ 0`. -/
theorem L6Algebra.mem_rhoTauSigmaDer_zero_one_delta_eq_zero (a δ : K) (ha : a ≠ 0) (hδ0 : δ ≠ 0)
    (hδ1 : δ + 1 ≠ 0) (d : Module.End K (L6Algebra K a))
    (hd : d ∈ RhoTauSigmaDer K (L6Algebra K a) 0 1 δ) :
    m11 d = 0 ∧ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0 :=
  eq_zero_of_delta_system δ hδ0 hδ1 d
    ((L6Algebra.mem_rhoTauSigmaDer_zero_one_delta_iff a δ ha d).mp hd)

/-- Dimension of `(0, 1, δ)`-derivations of $L^6_2(a)$ is `0` when `a ≠ 0`, `δ ≠ 0`, and
`δ + 1 ≠ 0`. -/
theorem L6Algebra.finrank_rhoTauSigmaDer_zero_one_delta (a δ : K) (ha : a ≠ 0) (hδ0 : δ ≠ 0)
    (hδ1 : δ + 1 ≠ 0) :
    Module.finrank K (RhoTauSigmaDer K (L6Algebra K a) 0 1 δ) = 0 :=
  finrank_eq_zero_of_eq_zero _
    (L6Algebra.mem_rhoTauSigmaDer_zero_one_delta_eq_zero a δ ha hδ0 hδ1)

/-- Matrix characterization of `(0, 1, -1)`-derivations of $L^6_2(a)$ for `a ≠ 0`
(Table 2, line 471). -/
theorem L6Algebra.mem_rhoTauSigmaDer_zero_one_neg_one_iff (a : K) (ha : a ≠ 0)
    (d : Module.End K (L6Algebra K a)) :
    d ∈ RhoTauSigmaDer K (L6Algebra K a) 0 1 (-1) ↔
      m11 d = m22 d ∧ m12 d = 0 ∧ m21 d = 0 :=
  (L6Algebra.mem_rhoTauSigmaDer_zero_one_delta_iff a (-1) ha d).trans
    (scalar_iff_of_neg_one_system d)

/-- Dimension of `(0, 1, -1)`-derivations of $L^6_2(a)$ is `1` for `a ≠ 0`
(Table 2, line 471). -/
theorem L6Algebra.finrank_rhoTauSigmaDer_zero_one_neg_one (a : K) (ha : a ≠ 0) :
    Module.finrank K (RhoTauSigmaDer K (L6Algebra K a) 0 1 (-1)) = 1 :=
  finrank_eq_one_of_scalar _ (L6Algebra.mem_rhoTauSigmaDer_zero_one_neg_one_iff a ha)

end L6Table

end Papers.arxiv_2411_05716
