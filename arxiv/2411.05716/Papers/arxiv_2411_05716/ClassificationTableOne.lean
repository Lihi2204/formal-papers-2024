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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Classification of $(\rho,\tau,\sigma)$-Derivations: Table 1 ($L^1_2$–$L^3_2$)

Matrix-entry characterizations and `Module.finrank K` dimensions of
$\mathrm{Der}_{(\rho,\tau,\sigma)}(S)$ over a field `K` for the first three families of
two-dimensional left-symmetric dialgebras $L^1_2(a, b)$, $L^2_2(b, c)$, and $L^3_2(b)$ across the
eight normalized parameter triples $(1,1,1)$, $(1,1,0)$, $(1,0,1)$, $(1,0,0)$, $(0,1,1)$,
$(0,0,1)$, $(0,1,0)$, and $(0,1,\delta)$ (Section 4, Table 1, lines 364–418).

## Main declarations

- `Papers.arxiv_2411_05716.L1Algebra.mem_rhoTauSigmaDer_one_one_one_iff`,
  `Papers.arxiv_2411_05716.L1Algebra.finrank_rhoTauSigmaDer_one_one_one`, and the remaining
  parameter triples for $L^1_2(a, b)$.
- `Papers.arxiv_2411_05716.L2Algebra.mem_rhoTauSigmaDer_one_one_one_iff`,
  `Papers.arxiv_2411_05716.L2Algebra.finrank_rhoTauSigmaDer_one_one_one`, and the remaining
  parameter triples for $L^2_2(b, c)$.
- `Papers.arxiv_2411_05716.L3Algebra.mem_rhoTauSigmaDer_one_one_one_iff`,
  `Papers.arxiv_2411_05716.L3Algebra.finrank_rhoTauSigmaDer_one_one_one`, and the remaining
  parameter triples for $L^3_2(b)$.

## Source correspondence

- `main.tex` (`arXiv:2411.05716v1`):
  - Section 4, Table 1 (lines 364–418): explicit matrix forms and dimensions for $L^1_2(a, b)$
    (lines 368–383), $L^2_2(b, c)$ (lines 385–400), and $L^3_2(b)$ (lines 401–416).

## Mathematical remarks

- For $(0, 1, \delta)$ on $L^1_2(a, b)$, $L^2_2(b, c)$, and $L^3_2(b)$, Table 1 (`main.tex:382`,
  `399`, `415`) lists scalar matrices of dimension `1` for arbitrary $\delta$; the defining system
  requires $(\delta + 1) d_{22} = 0$, so dimension `1` holds at $\delta = -1$ whereas
  $\delta \neq -1$ gives the trivial space of dimension `0` (see `ErrataCounterexamples.lean`).
- For $(1, 1, 1)$ on $L^1_2(a, b)$, Table 1 (`main.tex:368`) divides by $b$ without excluding
  $b = 0$ (which is permitted in Theorem 4.1, `main.tex:354`).
- For $(0, 1, 1)$ on $L^1_2(a, b)$, $L^2_2(b, c)$, and $L^3_2(b)$, Table 1 (`main.tex:376`, `393`,
  `409`) requires $2 \neq 0$ in `K` (characteristic $\neq 2$).
-/

public section

namespace Papers.arxiv_2411_05716

open TwoDimBase

universe u

section Helpers

variable {K : Type u} [Field K] {M : Type u} [AddCommGroup M] [Module K M] [TwoDimBase K M]

private theorem finrank_eq_one_of_diag (W : Submodule K (Module.End K M))
    (hW : ∀ d : Module.End K M, d ∈ W ↔ m11 d = m22 d ∧ m12 d = 0 ∧ m21 d = 0) :
    Module.finrank K W = 1 :=
  finrank_eq_one_of_param W 1 0 0 1 m22 (by simp) fun d ↦ by
    rw [hW]
    exact ⟨fun ⟨h11, h12, h21⟩ ↦ ⟨m22 d, by simpa using h11, by simpa using h12,
      by simpa using h21, by simp⟩,
      fun ⟨t, h11, h12, h21, h22⟩ ↦
        ⟨by linear_combination h11 - h22, by simpa using h12, by simpa using h21⟩⟩

private theorem finrank_eq_two_of_topRow (W : Submodule K (Module.End K M))
    (hW : ∀ d : Module.End K M, d ∈ W ↔ m21 d = 0 ∧ m22 d = 0) :
    Module.finrank K W = 2 :=
  finrank_eq_two_of_param W 1 0 0 0 0 1 0 0 m11 m12 (by simp) (by simp) fun d ↦ by
    rw [hW]
    exact ⟨fun ⟨h21, h22⟩ ↦ ⟨m11 d, m12 d, by simp, by simp, by simpa using h21,
      by simpa using h22⟩,
      fun ⟨t₁, t₂, _, _, h21, h22⟩ ↦ ⟨by simpa using h21, by simpa using h22⟩⟩

end Helpers

/-! ### 1. Classification on $L^1_2(a, b)$ -/

section L1

variable {K : Type u} [Field K]

/-- Multiplicative `(1, 1, 1)`-derivation criterion on `L1Algebra K a b` for all `a, b : K`. -/
theorem L1Algebra.mem_rhoTauSigmaDer_one_one_one_iff_mul (a b : K)
    (d : Module.End K (L1Algebra K a b)) :
    d ∈ RhoTauSigmaDer K (L1Algebra K a b) 1 1 1 ↔
      b * m11 d = (a - 1) * m12 d ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L1Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨h1, h2, _, _, _, _, _, _, h9⟩
    have hm21 : m21 d = 0 := by linear_combination h1
    have hm22 : m22 d = 0 := by linear_combination -h2
    exact ⟨by linear_combination h9 + 2 * b * hm22, hm21, hm22⟩
  · rintro ⟨h11, h21, h22⟩
    simp only [h21, h22, mul_zero, sub_zero, sub_self, true_and]
    linear_combination h11

/-- Characterization of `(1, 1, 1)`-derivations of `L1Algebra K a b` when `b ≠ 0`. -/
theorem L1Algebra.mem_rhoTauSigmaDer_one_one_one_iff (a b : K) (hb : b ≠ 0)
    (d : Module.End K (L1Algebra K a b)) :
    d ∈ RhoTauSigmaDer K (L1Algebra K a b) 1 1 1 ↔
      m11 d = (a - 1) / b * m12 d ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L1Algebra.mem_rhoTauSigmaDer_one_one_one_iff_mul]
  have hdiv : b * m11 d = (a - 1) * m12 d ↔ m11 d = (a - 1) / b * m12 d := by
    constructor
    · intro h
      calc
        m11 d = b⁻¹ * (b * m11 d) := by rw [inv_mul_cancel_left₀ hb]
        _ = b⁻¹ * ((a - 1) * m12 d) := by rw [h]
        _ = (a - 1) / b * m12 d := by ring
    · intro h
      rw [h, ← mul_assoc, mul_div_cancel₀ _ hb]
  rw [hdiv]

/-- `Module.finrank K (RhoTauSigmaDer K (L1Algebra K a b) 1 1 1) = 1` when `b ≠ 0`. -/
theorem L1Algebra.finrank_rhoTauSigmaDer_one_one_one (a b : K) (hb : b ≠ 0) :
    Module.finrank K (RhoTauSigmaDer K (L1Algebra K a b) 1 1 1) = 1 :=
  finrank_eq_one_of_param _ ((a - 1) / b) 1 0 0 m12 (by simp) fun d ↦ by
    rw [L1Algebra.mem_rhoTauSigmaDer_one_one_one_iff a b hb]
    exact ⟨fun ⟨h11, h21, h22⟩ ↦ ⟨m12 d, h11, by simp, by simpa using h21, by simpa using h22⟩,
      fun ⟨t, h11, h12, h21, h22⟩ ↦
        ⟨by simp [h11, h12], by simpa using h21, by simpa using h22⟩⟩

/-- Characterization of `(1, 1, 0)`-derivations of `L1Algebra K a b` when `a ≠ 0`. -/
theorem L1Algebra.mem_rhoTauSigmaDer_one_one_zero_iff (a b : K) (ha : a ≠ 0)
    (d : Module.End K (L1Algebra K a b)) :
    d ∈ RhoTauSigmaDer K (L1Algebra K a b) 1 1 0 ↔
      m11 d = m22 d ∧ m12 d = 0 ∧ m21 d = 0 := by
  rw [L1Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨_, _, _, _, _, h6, h7, _, h9⟩
    have hadiff : a * (m11 d - m22 d) = 0 := by linear_combination h7
    have hdiff : m11 d - m22 d = 0 := (mul_eq_zero.mp hadiff).resolve_left ha
    exact ⟨sub_eq_zero.mp hdiff, by linear_combination h9 - b * hdiff, by linear_combination h6⟩
  · rintro ⟨h11, h12, h21⟩
    simp only [h11, h12, h21]
    repeat' first | refine ⟨by ring, ?_⟩ | ring

/-- `Module.finrank K (RhoTauSigmaDer K (L1Algebra K a b) 1 1 0) = 1` when `a ≠ 0`. -/
theorem L1Algebra.finrank_rhoTauSigmaDer_one_one_zero (a b : K) (ha : a ≠ 0) :
    Module.finrank K (RhoTauSigmaDer K (L1Algebra K a b) 1 1 0) = 1 :=
  finrank_eq_one_of_diag _ (L1Algebra.mem_rhoTauSigmaDer_one_one_zero_iff a b ha)

/-- Characterization of `(1, 0, 1)`-derivations of `L1Algebra K a b`. -/
theorem L1Algebra.mem_rhoTauSigmaDer_one_zero_one_iff (a b : K)
    (d : Module.End K (L1Algebra K a b)) :
    d ∈ RhoTauSigmaDer K (L1Algebra K a b) 1 0 1 ↔
      m11 d = m22 d ∧ m12 d = 0 ∧ m21 d = 0 := by
  rw [L1Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨h1, h2, _, h4, _, _, _, _, _⟩
    exact ⟨sub_eq_zero.mp (by linear_combination h2),
      by linear_combination h4, by linear_combination h1⟩
  · rintro ⟨h11, h12, h21⟩
    simp only [h11, h12, h21]
    repeat' first | refine ⟨by ring, ?_⟩ | ring

/-- `Module.finrank K (RhoTauSigmaDer K (L1Algebra K a b) 1 0 1) = 1`. -/
theorem L1Algebra.finrank_rhoTauSigmaDer_one_zero_one (a b : K) :
    Module.finrank K (RhoTauSigmaDer K (L1Algebra K a b) 1 0 1) = 1 :=
  finrank_eq_one_of_diag _ (L1Algebra.mem_rhoTauSigmaDer_one_zero_one_iff a b)

/-- Characterization of `(1, 0, 0)`-derivations of `L1Algebra K a b` when `a ≠ 0`. -/
theorem L1Algebra.mem_rhoTauSigmaDer_one_zero_zero_iff (a b : K) (ha : a ≠ 0)
    (d : Module.End K (L1Algebra K a b)) :
    d ∈ RhoTauSigmaDer K (L1Algebra K a b) 1 0 0 ↔
      m11 d = 0 ∧ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L1Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨_, h2, _, h4, h5, _, _, h8, _⟩
    have ha21 : a * m21 d = 0 := by linear_combination h8
    exact ⟨by linear_combination h2, by linear_combination h4,
      (mul_eq_zero.mp ha21).resolve_left ha, by linear_combination h5⟩
  · rintro ⟨h11, h12, h21, h22⟩
    simp [h11, h12, h21, h22]

/-- `Module.finrank K (RhoTauSigmaDer K (L1Algebra K a b) 1 0 0) = 0` when `a ≠ 0`. -/
theorem L1Algebra.finrank_rhoTauSigmaDer_one_zero_zero (a b : K) (ha : a ≠ 0) :
    Module.finrank K (RhoTauSigmaDer K (L1Algebra K a b) 1 0 0) = 0 :=
  finrank_eq_zero_of_eq_zero _ fun d hd ↦
    (L1Algebra.mem_rhoTauSigmaDer_one_zero_zero_iff a b ha d).mp hd

/-- Characterization of `(0, 1, 1)`-derivations of `L1Algebra K a b` when `(2 : K) ≠ 0`. -/
theorem L1Algebra.mem_rhoTauSigmaDer_zero_one_one_iff (a b : K) (h2 : (2 : K) ≠ 0)
    (d : Module.End K (L1Algebra K a b)) :
    d ∈ RhoTauSigmaDer K (L1Algebra K a b) 0 1 1 ↔
      m11 d = 0 ∧ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L1Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨h1, h2e, _, h4, h5, _, _, _, _⟩
    have h2m22 : (2 : K) * m22 d = 0 := by linear_combination -h5
    have hm22 : m22 d = 0 := (mul_eq_zero.mp h2m22).resolve_left h2
    exact ⟨by linear_combination -h2e - hm22, by linear_combination -h4,
      by linear_combination h1, hm22⟩
  · rintro ⟨h11, h12, h21, h22⟩
    simp [h11, h12, h21, h22]

/-- `Module.finrank K (RhoTauSigmaDer K (L1Algebra K a b) 0 1 1) = 0` when `(2 : K) ≠ 0`. -/
theorem L1Algebra.finrank_rhoTauSigmaDer_zero_one_one (a b : K) (h2 : (2 : K) ≠ 0) :
    Module.finrank K (RhoTauSigmaDer K (L1Algebra K a b) 0 1 1) = 0 :=
  finrank_eq_zero_of_eq_zero _ fun d hd ↦
    (L1Algebra.mem_rhoTauSigmaDer_zero_one_one_iff a b h2 d).mp hd

/-- Characterization of `(0, 0, 1)`-derivations of `L1Algebra K a b` when `a ≠ 0`. -/
theorem L1Algebra.mem_rhoTauSigmaDer_zero_zero_one_iff (a b : K) (ha : a ≠ 0)
    (d : Module.End K (L1Algebra K a b)) :
    d ∈ RhoTauSigmaDer K (L1Algebra K a b) 0 0 1 ↔
      m11 d = 0 ∧ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L1Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨h1, h2, _, _, _, _, h7, _, h9⟩
    have hm21 : m21 d = 0 := by linear_combination h1
    have hm22 : m22 d = 0 := by linear_combination -h2
    have ha11 : a * m11 d = 0 := by linear_combination -h7 - b * hm21
    have ha12 : a * m12 d = 0 := by linear_combination -h9 - b * hm22
    exact ⟨(mul_eq_zero.mp ha11).resolve_left ha, (mul_eq_zero.mp ha12).resolve_left ha,
      hm21, hm22⟩
  · rintro ⟨h11, h12, h21, h22⟩
    simp [h11, h12, h21, h22]

/-- `Module.finrank K (RhoTauSigmaDer K (L1Algebra K a b) 0 0 1) = 0` when `a ≠ 0`. -/
theorem L1Algebra.finrank_rhoTauSigmaDer_zero_zero_one (a b : K) (ha : a ≠ 0) :
    Module.finrank K (RhoTauSigmaDer K (L1Algebra K a b) 0 0 1) = 0 :=
  finrank_eq_zero_of_eq_zero _ fun d hd ↦
    (L1Algebra.mem_rhoTauSigmaDer_zero_zero_one_iff a b ha d).mp hd

/-- Characterization of `(0, 1, 0)`-derivations of `L1Algebra K a b`. -/
theorem L1Algebra.mem_rhoTauSigmaDer_zero_one_zero_iff (a b : K)
    (d : Module.End K (L1Algebra K a b)) :
    d ∈ RhoTauSigmaDer K (L1Algebra K a b) 0 1 0 ↔
      m11 d = 0 ∧ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L1Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨_, h2, h3, h4, h5, _, _, _, _⟩
    exact ⟨by linear_combination -h2, by linear_combination -h4,
      by linear_combination -h3, by linear_combination -h5⟩
  · rintro ⟨h11, h12, h21, h22⟩
    simp [h11, h12, h21, h22]

/-- `Module.finrank K (RhoTauSigmaDer K (L1Algebra K a b) 0 1 0) = 0`. -/
theorem L1Algebra.finrank_rhoTauSigmaDer_zero_one_zero (a b : K) :
    Module.finrank K (RhoTauSigmaDer K (L1Algebra K a b) 0 1 0) = 0 :=
  finrank_eq_zero_of_eq_zero _ fun d hd ↦
    (L1Algebra.mem_rhoTauSigmaDer_zero_one_zero_iff a b d).mp hd

/-- General characterization of `(0, 1, δ)`-derivations of `L1Algebra K a b`. -/
theorem L1Algebra.mem_rhoTauSigmaDer_zero_one_delta_iff (a b δ : K)
    (d : Module.End K (L1Algebra K a b)) :
    d ∈ RhoTauSigmaDer K (L1Algebra K a b) 0 1 δ ↔
      m11 d = -δ * m22 d ∧ m12 d = 0 ∧ m21 d = 0 ∧
      (δ + 1) * m22 d = 0 ∧ a * (δ ^ 2 - 1) * m22 d = 0 ∧ b * (δ + 1) * m22 d = 0 := by
  rw [L1Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨_, h2, h3, h4, h5, _, h7, _, h9⟩
    have hm11 : m11 d = -δ * m22 d := sub_eq_zero.mp (by linear_combination -h2)
    have hm12 : m12 d = 0 := by linear_combination -h4
    have hm21 : m21 d = 0 := by linear_combination -h3
    have hd1 : (δ + 1) * m22 d = 0 := by linear_combination -h5
    exact ⟨hm11, hm12, hm21, hd1,
      by linear_combination h7 + a * δ * hm11 + b * δ * hm21,
      by linear_combination -h9 - a * δ * hm12⟩
  · rintro ⟨h11, h12, h21, hd1, ha1, hb1⟩
    simp only [h11, h12, h21]
    exact ⟨by ring, by ring, by ring, by ring, by linear_combination -hd1,
      by ring, by linear_combination ha1, by ring, by linear_combination -hb1⟩

/-- When `δ + 1 ≠ 0`, `(0, 1, δ)`-derivations of `L1Algebra K a b` vanish. -/
theorem L1Algebra.mem_rhoTauSigmaDer_zero_one_delta_iff_of_ne_neg_one (a b δ : K) (hδ : δ + 1 ≠ 0)
    (d : Module.End K (L1Algebra K a b)) :
    d ∈ RhoTauSigmaDer K (L1Algebra K a b) 0 1 δ ↔
      m11 d = 0 ∧ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L1Algebra.mem_rhoTauSigmaDer_zero_one_delta_iff]
  constructor
  · rintro ⟨h11, h12, h21, hd1, _, _⟩
    have hm22 : m22 d = 0 := (mul_eq_zero.mp hd1).resolve_left hδ
    exact ⟨by simp [h11, hm22], h12, h21, hm22⟩
  · rintro ⟨h11, h12, h21, h22⟩
    refine ⟨by simp [h11, h22], h12, h21, by simp [h22], by simp [h22], by simp [h22]⟩

/-- `Module.finrank K (RhoTauSigmaDer K (L1Algebra K a b) 0 1 δ) = 0` when `δ + 1 ≠ 0`. -/
theorem L1Algebra.finrank_rhoTauSigmaDer_zero_one_delta_of_ne_neg_one (a b δ : K) (hδ : δ + 1 ≠ 0) :
    Module.finrank K (RhoTauSigmaDer K (L1Algebra K a b) 0 1 δ) = 0 :=
  finrank_eq_zero_of_eq_zero _ fun d hd ↦
    (L1Algebra.mem_rhoTauSigmaDer_zero_one_delta_iff_of_ne_neg_one a b δ hδ d).mp hd

/-- Characterization of `(0, 1, -1)`-derivations of `L1Algebra K a b`. -/
theorem L1Algebra.mem_rhoTauSigmaDer_zero_one_neg_one_iff (a b : K)
    (d : Module.End K (L1Algebra K a b)) :
    d ∈ RhoTauSigmaDer K (L1Algebra K a b) 0 1 (-1) ↔
      m11 d = m22 d ∧ m12 d = 0 ∧ m21 d = 0 := by
  rw [L1Algebra.mem_rhoTauSigmaDer_zero_one_delta_iff]
  simp

/-- `Module.finrank K (RhoTauSigmaDer K (L1Algebra K a b) 0 1 (-1)) = 1`. -/
theorem L1Algebra.finrank_rhoTauSigmaDer_zero_one_neg_one (a b : K) :
    Module.finrank K (RhoTauSigmaDer K (L1Algebra K a b) 0 1 (-1)) = 1 :=
  finrank_eq_one_of_diag _ (L1Algebra.mem_rhoTauSigmaDer_zero_one_neg_one_iff a b)

end L1

/-! ### 2. Classification on $L^2_2(b, c)$ -/

section L2

variable {K : Type u} [Field K]

/-- Characterization of `(1, 1, 1)`-derivations of `L2Algebra K b c` when `c ≠ 0`. -/
theorem L2Algebra.mem_rhoTauSigmaDer_one_one_one_iff (b c : K) (hc : c ≠ 0)
    (d : Module.End K (L2Algebra K b c)) :
    d ∈ RhoTauSigmaDer K (L2Algebra K b c) 1 1 1 ↔
      m11 d = 0 ∧ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L2Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨h1, _, _, h4, _, h6, h7⟩
    have hm21 : m21 d = 0 := by linear_combination h1
    have hm22 : m22 d = 0 := by linear_combination -h4
    have hc11 : c * m11 d = 0 := by linear_combination h6 + 2 * c * hm22
    have hm11 : m11 d = 0 := (mul_eq_zero.mp hc11).resolve_left hc
    exact ⟨hm11, by linear_combination h7 - b * hm11 + 2 * b * hm22, hm21, hm22⟩
  · rintro ⟨h11, h12, h21, h22⟩
    simp [h11, h12, h21, h22]

/-- `Module.finrank K (RhoTauSigmaDer K (L2Algebra K b c) 1 1 1) = 0` when `c ≠ 0`. -/
theorem L2Algebra.finrank_rhoTauSigmaDer_one_one_one (b c : K) (hc : c ≠ 0) :
    Module.finrank K (RhoTauSigmaDer K (L2Algebra K b c) 1 1 1) = 0 :=
  finrank_eq_zero_of_eq_zero _ fun d hd ↦
    (L2Algebra.mem_rhoTauSigmaDer_one_one_one_iff b c hc d).mp hd

/-- Characterization of `(1, 1, 0)`-derivations of `L2Algebra K b c` when `c ≠ 0`. -/
theorem L2Algebra.mem_rhoTauSigmaDer_one_one_zero_iff (b c : K) (hc : c ≠ 0)
    (d : Module.End K (L2Algebra K b c)) :
    d ∈ RhoTauSigmaDer K (L2Algebra K b c) 1 1 0 ↔
      m11 d = m22 d ∧ m12 d = 0 ∧ m21 d = 0 := by
  rw [L2Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨_, h2, _, _, _, h6, h7⟩
    have hcdiff : c * (m11 d - m22 d) = 0 := by linear_combination h6
    have hdiff : m11 d - m22 d = 0 := (mul_eq_zero.mp hcdiff).resolve_left hc
    exact ⟨sub_eq_zero.mp hdiff, by linear_combination h7 - b * hdiff, by linear_combination h2⟩
  · rintro ⟨h11, h12, h21⟩
    simp only [h11, h12, h21, zero_mul, mul_zero, one_mul, sub_self, sub_zero, add_zero, and_self]

/-- `Module.finrank K (RhoTauSigmaDer K (L2Algebra K b c) 1 1 0) = 1` when `c ≠ 0`. -/
theorem L2Algebra.finrank_rhoTauSigmaDer_one_one_zero (b c : K) (hc : c ≠ 0) :
    Module.finrank K (RhoTauSigmaDer K (L2Algebra K b c) 1 1 0) = 1 :=
  finrank_eq_one_of_diag _ (L2Algebra.mem_rhoTauSigmaDer_one_one_zero_iff b c hc)

/-- Characterization of `(1, 0, 1)`-derivations of `L2Algebra K b c`. -/
theorem L2Algebra.mem_rhoTauSigmaDer_one_zero_one_iff (b c : K)
    (d : Module.End K (L2Algebra K b c)) :
    d ∈ RhoTauSigmaDer K (L2Algebra K b c) 1 0 1 ↔
      m11 d = m22 d ∧ m12 d = 0 ∧ m21 d = 0 := by
  rw [L2Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨h1, _, _, h4, _, h6, _⟩
    have hdiff : m11 d - m22 d = 0 := by linear_combination h4
    exact ⟨sub_eq_zero.mp hdiff, by linear_combination h6 - c * hdiff, by linear_combination h1⟩
  · rintro ⟨h11, h12, h21⟩
    simp only [h11, h12, h21, zero_mul, mul_zero, one_mul, sub_self, sub_zero, add_zero, and_self]

/-- `Module.finrank K (RhoTauSigmaDer K (L2Algebra K b c) 1 0 1) = 1`. -/
theorem L2Algebra.finrank_rhoTauSigmaDer_one_zero_one (b c : K) :
    Module.finrank K (RhoTauSigmaDer K (L2Algebra K b c) 1 0 1) = 1 :=
  finrank_eq_one_of_diag _ (L2Algebra.mem_rhoTauSigmaDer_one_zero_one_iff b c)

/-- Characterization of `(1, 0, 0)`-derivations of `L2Algebra K b c`. -/
theorem L2Algebra.mem_rhoTauSigmaDer_one_zero_zero_iff (b c : K)
    (d : Module.End K (L2Algebra K b c)) :
    d ∈ RhoTauSigmaDer K (L2Algebra K b c) 1 0 0 ↔
      m11 d = 0 ∧ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L2Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨_, _, h3, h4, h5, h6, _⟩
    have hm11 : m11 d = 0 := by linear_combination h4
    exact ⟨hm11, by linear_combination h6 - c * hm11,
      by linear_combination h3, by linear_combination h5⟩
  · rintro ⟨h11, h12, h21, h22⟩
    simp [h11, h12, h21, h22]

/-- `Module.finrank K (RhoTauSigmaDer K (L2Algebra K b c) 1 0 0) = 0`. -/
theorem L2Algebra.finrank_rhoTauSigmaDer_one_zero_zero (b c : K) :
    Module.finrank K (RhoTauSigmaDer K (L2Algebra K b c) 1 0 0) = 0 :=
  finrank_eq_zero_of_eq_zero _ fun d hd ↦
    (L2Algebra.mem_rhoTauSigmaDer_one_zero_zero_iff b c d).mp hd

/-- Characterization of `(0, 1, 1)`-derivations of `L2Algebra K b c` when `(2 : K) ≠ 0`. -/
theorem L2Algebra.mem_rhoTauSigmaDer_zero_one_one_iff (b c : K) (h2 : (2 : K) ≠ 0)
    (d : Module.End K (L2Algebra K b c)) :
    d ∈ RhoTauSigmaDer K (L2Algebra K b c) 0 1 1 ↔
      m11 d = 0 ∧ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L2Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨h1, _, _, h4, h5, h6, _⟩
    have h2m22 : (2 : K) * m22 d = 0 := by linear_combination -h5
    have hm22 : m22 d = 0 := (mul_eq_zero.mp h2m22).resolve_left h2
    exact ⟨by linear_combination -h4 - hm22, by linear_combination -h6 - 2 * c * hm22,
      by linear_combination h1, hm22⟩
  · rintro ⟨h11, h12, h21, h22⟩
    simp [h11, h12, h21, h22]

/-- `Module.finrank K (RhoTauSigmaDer K (L2Algebra K b c) 0 1 1) = 0` when `(2 : K) ≠ 0`. -/
theorem L2Algebra.finrank_rhoTauSigmaDer_zero_one_one (b c : K) (h2 : (2 : K) ≠ 0) :
    Module.finrank K (RhoTauSigmaDer K (L2Algebra K b c) 0 1 1) = 0 :=
  finrank_eq_zero_of_eq_zero _ fun d hd ↦
    (L2Algebra.mem_rhoTauSigmaDer_zero_one_one_iff b c h2 d).mp hd

/-- Characterization of `(0, 0, 1)`-derivations of `L2Algebra K b c`. -/
theorem L2Algebra.mem_rhoTauSigmaDer_zero_zero_one_iff (b c : K)
    (d : Module.End K (L2Algebra K b c)) :
    d ∈ RhoTauSigmaDer K (L2Algebra K b c) 0 0 1 ↔ m21 d = 0 ∧ m22 d = 0 := by
  rw [L2Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨h1, _, _, h4, _, _, _⟩
    exact ⟨by linear_combination h1, by linear_combination -h4⟩
  · rintro ⟨h21, h22⟩
    simp [h21, h22]

/-- `Module.finrank K (RhoTauSigmaDer K (L2Algebra K b c) 0 0 1) = 2`. -/
theorem L2Algebra.finrank_rhoTauSigmaDer_zero_zero_one (b c : K) :
    Module.finrank K (RhoTauSigmaDer K (L2Algebra K b c) 0 0 1) = 2 :=
  finrank_eq_two_of_topRow _ (L2Algebra.mem_rhoTauSigmaDer_zero_zero_one_iff b c)

/-- Characterization of `(0, 1, 0)`-derivations of `L2Algebra K b c`. -/
theorem L2Algebra.mem_rhoTauSigmaDer_zero_one_zero_iff (b c : K)
    (d : Module.End K (L2Algebra K b c)) :
    d ∈ RhoTauSigmaDer K (L2Algebra K b c) 0 1 0 ↔
      m11 d = 0 ∧ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L2Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨_, h2, _, h4, h5, h6, _⟩
    have hm22 : m22 d = 0 := by linear_combination -h5
    exact ⟨by linear_combination -h4, by linear_combination -h6 - c * hm22,
      by linear_combination h2, hm22⟩
  · rintro ⟨h11, h12, h21, h22⟩
    simp [h11, h12, h21, h22]

/-- `Module.finrank K (RhoTauSigmaDer K (L2Algebra K b c) 0 1 0) = 0`. -/
theorem L2Algebra.finrank_rhoTauSigmaDer_zero_one_zero (b c : K) :
    Module.finrank K (RhoTauSigmaDer K (L2Algebra K b c) 0 1 0) = 0 :=
  finrank_eq_zero_of_eq_zero _ fun d hd ↦
    (L2Algebra.mem_rhoTauSigmaDer_zero_one_zero_iff b c d).mp hd

/-- General characterization of `(0, 1, δ)`-derivations of `L2Algebra K b c`. -/
theorem L2Algebra.mem_rhoTauSigmaDer_zero_one_delta_iff (b c δ : K)
    (d : Module.End K (L2Algebra K b c)) :
    d ∈ RhoTauSigmaDer K (L2Algebra K b c) 0 1 δ ↔
      m11 d = -δ * m22 d ∧ m12 d = 0 ∧ m21 d = 0 ∧ (δ + 1) * m22 d = 0 := by
  rw [L2Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨_, h2, _, h4, h5, h6, _⟩
    have hd1 : (δ + 1) * m22 d = 0 := by linear_combination -h5
    exact ⟨sub_eq_zero.mp (by linear_combination -h4),
      by linear_combination -h6 - c * hd1, by linear_combination h2, hd1⟩
  · rintro ⟨h11, h12, h21, hd1⟩
    simp only [h11, h12, h21]
    exact ⟨by ring, by ring, by ring, by ring, by linear_combination -hd1,
      by linear_combination -c * hd1, by linear_combination -b * hd1⟩

/-- When `δ + 1 ≠ 0`, `(0, 1, δ)`-derivations of `L2Algebra K b c` vanish. -/
theorem L2Algebra.mem_rhoTauSigmaDer_zero_one_delta_iff_of_ne_neg_one (b c δ : K) (hδ : δ + 1 ≠ 0)
    (d : Module.End K (L2Algebra K b c)) :
    d ∈ RhoTauSigmaDer K (L2Algebra K b c) 0 1 δ ↔
      m11 d = 0 ∧ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L2Algebra.mem_rhoTauSigmaDer_zero_one_delta_iff]
  constructor
  · rintro ⟨h11, h12, h21, hd1⟩
    have hm22 : m22 d = 0 := (mul_eq_zero.mp hd1).resolve_left hδ
    exact ⟨by simp [h11, hm22], h12, h21, hm22⟩
  · rintro ⟨h11, h12, h21, h22⟩
    exact ⟨by simp [h11, h22], h12, h21, by simp [h22]⟩

/-- `Module.finrank K (RhoTauSigmaDer K (L2Algebra K b c) 0 1 δ) = 0` when `δ + 1 ≠ 0`. -/
theorem L2Algebra.finrank_rhoTauSigmaDer_zero_one_delta_of_ne_neg_one (b c δ : K) (hδ : δ + 1 ≠ 0) :
    Module.finrank K (RhoTauSigmaDer K (L2Algebra K b c) 0 1 δ) = 0 :=
  finrank_eq_zero_of_eq_zero _ fun d hd ↦
    (L2Algebra.mem_rhoTauSigmaDer_zero_one_delta_iff_of_ne_neg_one b c δ hδ d).mp hd

/-- Characterization of `(0, 1, -1)`-derivations of `L2Algebra K b c`. -/
theorem L2Algebra.mem_rhoTauSigmaDer_zero_one_neg_one_iff (b c : K)
    (d : Module.End K (L2Algebra K b c)) :
    d ∈ RhoTauSigmaDer K (L2Algebra K b c) 0 1 (-1) ↔
      m11 d = m22 d ∧ m12 d = 0 ∧ m21 d = 0 := by
  rw [L2Algebra.mem_rhoTauSigmaDer_zero_one_delta_iff]
  simp

/-- `Module.finrank K (RhoTauSigmaDer K (L2Algebra K b c) 0 1 (-1)) = 1`. -/
theorem L2Algebra.finrank_rhoTauSigmaDer_zero_one_neg_one (b c : K) :
    Module.finrank K (RhoTauSigmaDer K (L2Algebra K b c) 0 1 (-1)) = 1 :=
  finrank_eq_one_of_diag _ (L2Algebra.mem_rhoTauSigmaDer_zero_one_neg_one_iff b c)

end L2

/-! ### 3. Classification on $L^3_2(b)$ -/

section L3

variable {K : Type u} [Field K]

/-- Characterization of `(1, 1, 1)`-derivations of `L3Algebra K b`. -/
theorem L3Algebra.mem_rhoTauSigmaDer_one_one_one_iff (b : K)
    (d : Module.End K (L3Algebra K b)) :
    d ∈ RhoTauSigmaDer K (L3Algebra K b) 1 1 1 ↔
      m12 d = -b * m11 d ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L3Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨h1, _, _, h4, _, _, h7⟩
    have hm22 : m22 d = 0 := by linear_combination -h4
    exact ⟨sub_eq_zero.mp (by linear_combination h7 + 2 * b * hm22),
      by linear_combination h1, hm22⟩
  · rintro ⟨h12, h21, h22⟩
    simp only [h12, h21, h22, mul_zero, one_mul, sub_zero, sub_self, true_and]
    ring

/-- `Module.finrank K (RhoTauSigmaDer K (L3Algebra K b) 1 1 1) = 1`. -/
theorem L3Algebra.finrank_rhoTauSigmaDer_one_one_one (b : K) :
    Module.finrank K (RhoTauSigmaDer K (L3Algebra K b) 1 1 1) = 1 :=
  finrank_eq_one_of_param _ 1 (-b) 0 0 m11 (by simp) fun d ↦ by
    rw [L3Algebra.mem_rhoTauSigmaDer_one_one_one_iff b]
    exact ⟨fun ⟨h12, h21, h22⟩ ↦ ⟨m11 d, by simp, h12, by simpa using h21, by simpa using h22⟩,
      fun ⟨t, h11, h12, h21, h22⟩ ↦
        ⟨by simp [h11, h12], by simpa using h21, by simpa using h22⟩⟩

/-- Characterization of `(1, 1, 0)`-derivations of `L3Algebra K b`. -/
theorem L3Algebra.mem_rhoTauSigmaDer_one_one_zero_iff (b : K)
    (d : Module.End K (L3Algebra K b)) :
    d ∈ RhoTauSigmaDer K (L3Algebra K b) 1 1 0 ↔
      m12 d = -b * m11 d + b * m22 d ∧ m21 d = 0 := by
  rw [L3Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨_, h2, _, _, _, _, h7⟩
    exact ⟨sub_eq_zero.mp (by linear_combination h7), by linear_combination h2⟩
  · rintro ⟨h12, h21⟩
    simp only [h12, h21, zero_mul, mul_zero, one_mul, sub_zero, sub_self, true_and]
    ring

/-- `Module.finrank K (RhoTauSigmaDer K (L3Algebra K b) 1 1 0) = 2`. -/
theorem L3Algebra.finrank_rhoTauSigmaDer_one_one_zero (b : K) :
    Module.finrank K (RhoTauSigmaDer K (L3Algebra K b) 1 1 0) = 2 :=
  finrank_eq_two_of_param _ 1 (-b) 0 0 0 b 0 1 m11 m22 (by simp) (by simp) fun d ↦ by
    rw [L3Algebra.mem_rhoTauSigmaDer_one_one_zero_iff b]
    exact ⟨fun ⟨h12, h21⟩ ↦ ⟨m11 d, m22 d, by simp, h12, by simpa using h21, by simp⟩,
      fun ⟨t₁, t₂, h11, h12, h21, h22⟩ ↦
        ⟨by simp [h11, h12, h22], by simpa using h21⟩⟩

/-- Characterization of `(1, 0, 1)`-derivations of `L3Algebra K b`. -/
theorem L3Algebra.mem_rhoTauSigmaDer_one_zero_one_iff (b : K)
    (d : Module.End K (L3Algebra K b)) :
    d ∈ RhoTauSigmaDer K (L3Algebra K b) 1 0 1 ↔
      m11 d = m22 d ∧ m12 d = 0 ∧ m21 d = 0 := by
  rw [L3Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨h1, _, _, h4, h5, _, _⟩
    exact ⟨sub_eq_zero.mp (by linear_combination h4),
      by linear_combination h5, by linear_combination h1⟩
  · rintro ⟨h11, h12, h21⟩
    simp only [h11, h12, h21, zero_mul, mul_zero, one_mul, sub_self, sub_zero, add_zero, and_self]

/-- `Module.finrank K (RhoTauSigmaDer K (L3Algebra K b) 1 0 1) = 1`. -/
theorem L3Algebra.finrank_rhoTauSigmaDer_one_zero_one (b : K) :
    Module.finrank K (RhoTauSigmaDer K (L3Algebra K b) 1 0 1) = 1 :=
  finrank_eq_one_of_diag _ (L3Algebra.mem_rhoTauSigmaDer_one_zero_one_iff b)

/-- Characterization of `(1, 0, 0)`-derivations of `L3Algebra K b`. -/
theorem L3Algebra.mem_rhoTauSigmaDer_one_zero_zero_iff (b : K)
    (d : Module.End K (L3Algebra K b)) :
    d ∈ RhoTauSigmaDer K (L3Algebra K b) 1 0 0 ↔
      m11 d = 0 ∧ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L3Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨_, _, h3, h4, h5, h6, _⟩
    exact ⟨by linear_combination h4, by linear_combination h5,
      by linear_combination h3, by linear_combination h6⟩
  · rintro ⟨h11, h12, h21, h22⟩
    simp [h11, h12, h21, h22]

/-- `Module.finrank K (RhoTauSigmaDer K (L3Algebra K b) 1 0 0) = 0`. -/
theorem L3Algebra.finrank_rhoTauSigmaDer_one_zero_zero (b : K) :
    Module.finrank K (RhoTauSigmaDer K (L3Algebra K b) 1 0 0) = 0 :=
  finrank_eq_zero_of_eq_zero _ fun d hd ↦
    (L3Algebra.mem_rhoTauSigmaDer_one_zero_zero_iff b d).mp hd

/-- Characterization of `(0, 1, 1)`-derivations of `L3Algebra K b` when `(2 : K) ≠ 0`. -/
theorem L3Algebra.mem_rhoTauSigmaDer_zero_one_one_iff (b : K) (h2 : (2 : K) ≠ 0)
    (d : Module.End K (L3Algebra K b)) :
    d ∈ RhoTauSigmaDer K (L3Algebra K b) 0 1 1 ↔
      m11 d = 0 ∧ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L3Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨h1, _, _, h4, h5, h6, _⟩
    have h2m22 : (2 : K) * m22 d = 0 := by linear_combination -h6
    have hm22 : m22 d = 0 := (mul_eq_zero.mp h2m22).resolve_left h2
    exact ⟨by linear_combination -h4 - hm22, by linear_combination -h5,
      by linear_combination h1, hm22⟩
  · rintro ⟨h11, h12, h21, h22⟩
    simp [h11, h12, h21, h22]

/-- `Module.finrank K (RhoTauSigmaDer K (L3Algebra K b) 0 1 1) = 0` when `(2 : K) ≠ 0`. -/
theorem L3Algebra.finrank_rhoTauSigmaDer_zero_one_one (b : K) (h2 : (2 : K) ≠ 0) :
    Module.finrank K (RhoTauSigmaDer K (L3Algebra K b) 0 1 1) = 0 :=
  finrank_eq_zero_of_eq_zero _ fun d hd ↦
    (L3Algebra.mem_rhoTauSigmaDer_zero_one_one_iff b h2 d).mp hd

/-- Characterization of `(0, 0, 1)`-derivations of `L3Algebra K b`. -/
theorem L3Algebra.mem_rhoTauSigmaDer_zero_zero_one_iff (b : K)
    (d : Module.End K (L3Algebra K b)) :
    d ∈ RhoTauSigmaDer K (L3Algebra K b) 0 0 1 ↔ m21 d = 0 ∧ m22 d = 0 := by
  rw [L3Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨h1, _, _, h4, _, _, _⟩
    exact ⟨by linear_combination h1, by linear_combination -h4⟩
  · rintro ⟨h21, h22⟩
    simp [h21, h22]

/-- `Module.finrank K (RhoTauSigmaDer K (L3Algebra K b) 0 0 1) = 2`. -/
theorem L3Algebra.finrank_rhoTauSigmaDer_zero_zero_one (b : K) :
    Module.finrank K (RhoTauSigmaDer K (L3Algebra K b) 0 0 1) = 2 :=
  finrank_eq_two_of_topRow _ (L3Algebra.mem_rhoTauSigmaDer_zero_zero_one_iff b)

/-- Characterization of `(0, 1, 0)`-derivations of `L3Algebra K b`. -/
theorem L3Algebra.mem_rhoTauSigmaDer_zero_one_zero_iff (b : K)
    (d : Module.End K (L3Algebra K b)) :
    d ∈ RhoTauSigmaDer K (L3Algebra K b) 0 1 0 ↔
      m11 d = 0 ∧ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L3Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨_, h2, _, h4, h5, h6, _⟩
    exact ⟨by linear_combination -h4, by linear_combination -h5,
      by linear_combination h2, by linear_combination -h6⟩
  · rintro ⟨h11, h12, h21, h22⟩
    simp [h11, h12, h21, h22]

/-- `Module.finrank K (RhoTauSigmaDer K (L3Algebra K b) 0 1 0) = 0`. -/
theorem L3Algebra.finrank_rhoTauSigmaDer_zero_one_zero (b : K) :
    Module.finrank K (RhoTauSigmaDer K (L3Algebra K b) 0 1 0) = 0 :=
  finrank_eq_zero_of_eq_zero _ fun d hd ↦
    (L3Algebra.mem_rhoTauSigmaDer_zero_one_zero_iff b d).mp hd

/-- General characterization of `(0, 1, δ)`-derivations of `L3Algebra K b`. -/
theorem L3Algebra.mem_rhoTauSigmaDer_zero_one_delta_iff (b δ : K)
    (d : Module.End K (L3Algebra K b)) :
    d ∈ RhoTauSigmaDer K (L3Algebra K b) 0 1 δ ↔
      m11 d = -δ * m22 d ∧ m12 d = 0 ∧ m21 d = 0 ∧ (δ + 1) * m22 d = 0 := by
  rw [L3Algebra.mem_rhoTauSigmaDer_iff]
  constructor
  · rintro ⟨_, h2, _, h4, h5, h6, _⟩
    exact ⟨sub_eq_zero.mp (by linear_combination -h4), by linear_combination -h5,
      by linear_combination h2, by linear_combination -h6⟩
  · rintro ⟨h11, h12, h21, hd1⟩
    simp only [h11, h12, h21]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by linear_combination -hd1,
      by linear_combination -b * hd1⟩

/-- When `δ + 1 ≠ 0`, `(0, 1, δ)`-derivations of `L3Algebra K b` vanish. -/
theorem L3Algebra.mem_rhoTauSigmaDer_zero_one_delta_iff_of_ne_neg_one (b δ : K) (hδ : δ + 1 ≠ 0)
    (d : Module.End K (L3Algebra K b)) :
    d ∈ RhoTauSigmaDer K (L3Algebra K b) 0 1 δ ↔
      m11 d = 0 ∧ m12 d = 0 ∧ m21 d = 0 ∧ m22 d = 0 := by
  rw [L3Algebra.mem_rhoTauSigmaDer_zero_one_delta_iff]
  constructor
  · rintro ⟨h11, h12, h21, hd1⟩
    have hm22 : m22 d = 0 := (mul_eq_zero.mp hd1).resolve_left hδ
    exact ⟨by simp [h11, hm22], h12, h21, hm22⟩
  · rintro ⟨h11, h12, h21, h22⟩
    exact ⟨by simp [h11, h22], h12, h21, by simp [h22]⟩

/-- `Module.finrank K (RhoTauSigmaDer K (L3Algebra K b) 0 1 δ) = 0` when `δ + 1 ≠ 0`. -/
theorem L3Algebra.finrank_rhoTauSigmaDer_zero_one_delta_of_ne_neg_one (b δ : K) (hδ : δ + 1 ≠ 0) :
    Module.finrank K (RhoTauSigmaDer K (L3Algebra K b) 0 1 δ) = 0 :=
  finrank_eq_zero_of_eq_zero _ fun d hd ↦
    (L3Algebra.mem_rhoTauSigmaDer_zero_one_delta_iff_of_ne_neg_one b δ hδ d).mp hd

/-- Characterization of `(0, 1, -1)`-derivations of `L3Algebra K b`. -/
theorem L3Algebra.mem_rhoTauSigmaDer_zero_one_neg_one_iff (b : K)
    (d : Module.End K (L3Algebra K b)) :
    d ∈ RhoTauSigmaDer K (L3Algebra K b) 0 1 (-1) ↔
      m11 d = m22 d ∧ m12 d = 0 ∧ m21 d = 0 := by
  rw [L3Algebra.mem_rhoTauSigmaDer_zero_one_delta_iff]
  simp

/-- `Module.finrank K (RhoTauSigmaDer K (L3Algebra K b) 0 1 (-1)) = 1`. -/
theorem L3Algebra.finrank_rhoTauSigmaDer_zero_one_neg_one (b : K) :
    Module.finrank K (RhoTauSigmaDer K (L3Algebra K b) 0 1 (-1)) = 1 :=
  finrank_eq_one_of_diag _ (L3Algebra.mem_rhoTauSigmaDer_zero_one_neg_one_iff b)

end L3

end Papers.arxiv_2411_05716
