module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elliz Akindji, Julia Slipantschuk, Oscar F.
   Bandtlow, Wolfram Just, "Convergence properties of dynamic mode decomposition for analytic
   interval maps", arXiv:2404.08512, https://arxiv.org/abs/2404.08512. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Collocation Errors for Extended Dynamic Mode Decomposition

This module formalizes Section 2.2 of Akindji, Slipantschuk, Bandtlow, and Just,
*Convergence properties of dynamic mode decomposition for analytic interval maps*:
equidistant collocation nodes and the finite- and infinite-node EDMD matrices for monomial
observables, a Riemann sum error bound for piecewise $C^1$ functions, Schur's spectral-norm
inequality in summed row/column maximum form, and entrywise and Euclidean operator-norm
collocation error bounds for $\hat H_N - \hat H_N^{(M)}$ and $\hat G_N - \hat G_N^{(M)}$.

## Main declarations

- **Equidistant nodes and EDMD matrices**: `Papers.arxiv_2404_08512.equidistantNode`,
  `Papers.arxiv_2404_08512.equidistantNode_mem_subinterval`,
  `Papers.arxiv_2404_08512.equidistantNode_mem_Icc`,
  `Papers.arxiv_2404_08512.strictMono_equidistantNode`,
  `Papers.arxiv_2404_08512.injective_equidistantNode`,
  `Papers.arxiv_2404_08512.edmdHMatFinite`, `Papers.arxiv_2404_08512.edmdGMatFinite`,
  `Papers.arxiv_2404_08512.edmdHInf`, `Papers.arxiv_2404_08512.edmdHMat`,
  `Papers.arxiv_2404_08512.edmdHInf_eq`,
  `Papers.arxiv_2404_08512.edmdGInf`, `Papers.arxiv_2404_08512.edmdGMat`.
- **Piecewise $C^1$ functions and Riemann sum error**:
  `Papers.arxiv_2404_08512.IsPiecewiseC1On`,
  `Papers.arxiv_2404_08512.interiorBreakPoints`,
  `Papers.arxiv_2404_08512.IsPiecewiseC1On.intervalIntegrable`,
  `Papers.arxiv_2404_08512.IsPiecewiseC1On.bddAbove_norm`,
  `Papers.arxiv_2404_08512.IsPiecewiseC1On.bddAbove_deriv_norm`,
  `Papers.arxiv_2404_08512.IsPiecewiseC1On.riemann_sum_error_le`,
  `Papers.arxiv_2404_08512.IsPiecewiseC1On.riemann_sum_error_sSup_le`.
- **Schur's test in summed-maximum form**:
  `Papers.arxiv_2404_08512.sumMaxRow`, `Papers.arxiv_2404_08512.sumMaxCol`,
  `Papers.arxiv_2404_08512.l2_opNorm_le_sqrt_sumMaxCol_mul_sumMaxRow`,
  `Papers.arxiv_2404_08512.norm_toEuclideanCLM_le_sqrt_sumMaxCol_mul_sumMaxRow`,
  `Papers.arxiv_2404_08512.l2_opNorm_le_three_halves_mul_sq_of_entry_le`.
- **Collocation error bounds for EDMD matrices**:
  `Papers.arxiv_2404_08512.edmdHMat_sub_edmdHMatFinite_entry_le`,
  `Papers.arxiv_2404_08512.edmdHMat_sub_edmdHMatFinite_l2_opNorm_le`,
  `Papers.arxiv_2404_08512.edmdHMat_sub_edmdHMatFinite_opNorm_le`,
  `Papers.arxiv_2404_08512.one_le_sSup_deriv_of_surjOn_branch`,
  `Papers.arxiv_2404_08512.edmdGMat_sub_edmdGMatFinite_entry_le`,
  `Papers.arxiv_2404_08512.edmdGMat_sub_edmdGMatFinite_l2_opNorm_le`,
  `Papers.arxiv_2404_08512.edmdGMat_sub_edmdGMatFinite_opNorm_le`,
  `Papers.arxiv_2404_08512.edmdGMat_sub_edmdGMatFinite_entry_sSup_le`,
  `Papers.arxiv_2404_08512.edmdGMat_sub_edmdGMatFinite_l2_opNorm_sSup_le`.

## Source correspondence

- `ms.tex`, Section `\label{sec:2.2}`:
  - `\eqref{eq:2.2.1}`: `Papers.arxiv_2404_08512.equidistantNode`,
    `Papers.arxiv_2404_08512.edmdHMatFinite`, `Papers.arxiv_2404_08512.edmdGMatFinite`.
  - `\eqref{eq:2.2.2}`: `Papers.arxiv_2404_08512.edmdHInf`, `Papers.arxiv_2404_08512.edmdHMat`,
    `Papers.arxiv_2404_08512.edmdHInf_eq`, `Papers.arxiv_2404_08512.edmdGInf`,
    `Papers.arxiv_2404_08512.edmdGMat`.
  - `\label{lem:5}`: `Papers.arxiv_2404_08512.IsPiecewiseC1On`,
    `Papers.arxiv_2404_08512.IsPiecewiseC1On.riemann_sum_error_le`,
    `Papers.arxiv_2404_08512.IsPiecewiseC1On.riemann_sum_error_sSup_le`.
  - `\label{lem:6}`: `Papers.arxiv_2404_08512.sumMaxRow`, `Papers.arxiv_2404_08512.sumMaxCol`,
    `Papers.arxiv_2404_08512.l2_opNorm_le_sqrt_sumMaxCol_mul_sumMaxRow`,
    `Papers.arxiv_2404_08512.norm_toEuclideanCLM_le_sqrt_sumMaxCol_mul_sumMaxRow`.
  - `\label{lem:7}`: `Papers.arxiv_2404_08512.edmdHMat_sub_edmdHMatFinite_entry_le`,
    `Papers.arxiv_2404_08512.edmdHMat_sub_edmdHMatFinite_l2_opNorm_le`,
    `Papers.arxiv_2404_08512.edmdHMat_sub_edmdHMatFinite_opNorm_le`,
    `Papers.arxiv_2404_08512.edmdGMat_sub_edmdGMatFinite_entry_le`,
    `Papers.arxiv_2404_08512.edmdGMat_sub_edmdGMatFinite_l2_opNorm_le`,
    `Papers.arxiv_2404_08512.edmdGMat_sub_edmdGMatFinite_opNorm_le`,
    `Papers.arxiv_2404_08512.edmdGMat_sub_edmdGMatFinite_entry_sSup_le`,
    `Papers.arxiv_2404_08512.edmdGMat_sub_edmdGMatFinite_l2_opNorm_sSup_le`.

## Formalization Notes

- In `\eqref{eq:2.2.2}` (`ms.tex`, line 508), the exponent of $T(x)$ in $G_{k\ell}$ is printed
  as $(T(x))^m x^\ell$; from context and the proof of Proposition `\ref{lem:7}` (`ms.tex`,
  line 625) this is a typographical slip for $(T(x))^k x^\ell$, formalized here accordingly.
- In `\label{lem:5}` (`ms.tex`, lines 521–525), the definition of a piecewise $C^1$ function
  requires that each endpoint and interior break point agrees with one of its adjacent $C^1$
  piece extensions (`IsPiecewiseC1On`), so that a break point can spoil at most one mesh
  subinterval.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2404_08512

/-! ### Equidistant collocation nodes and EDMD matrices -/

section EquidistantNodes

/-- Equidistant collocation node `x_m = -1 + δ + 2 m / M` in `[-1, 1]`. -/
noncomputable def equidistantNode (M : ℕ) (δ : ℝ) (m : ℕ) : ℝ :=
  -1 + δ + 2 * (m : ℝ) / (M : ℝ)

/-- Definitional expansion of `equidistantNode`. -/
theorem equidistantNode_def (M : ℕ) (δ : ℝ) (m : ℕ) :
    equidistantNode M δ m = -1 + δ + 2 * (m : ℝ) / (M : ℝ) := rfl

/-- For `0 < M` and `0 ≤ δ ≤ 2 / M`, the `m`-th equidistant node lies in the `m`-th uniform
subinterval `[-1 + 2 m / M, -1 + 2 (m + 1) / M]`. -/
theorem equidistantNode_mem_subinterval {M : ℕ} {δ : ℝ} (hM : 0 < M) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 2 / (M : ℝ)) (m : ℕ) :
    equidistantNode M δ m ∈
      Icc (-1 + 2 * (m : ℝ) / (M : ℝ)) (-1 + 2 * ((m : ℝ) + 1) / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [equidistantNode_def, mem_Icc]
  refine ⟨by linarith, ?_⟩
  have hstep : 2 * ((m : ℝ) + 1) / (M : ℝ) = 2 * (m : ℝ) / (M : ℝ) + 2 / (M : ℝ) := by
    field_simp [hMpos.ne']
  linarith

/-- For `0 < M`, `0 ≤ δ ≤ 2 / M`, and `m < M`, the equidistant node `x_m` lies in `[-1, 1]`. -/
theorem equidistantNode_mem_Icc {M : ℕ} {δ : ℝ} (hM : 0 < M) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 2 / (M : ℝ)) {m : ℕ} (hm : m < M) :
    equidistantNode M δ m ∈ Icc (-1 : ℝ) 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hmem := equidistantNode_mem_subinterval hM hδ0 hδ1 m
  have hm_nonneg : (0 : ℝ) ≤ 2 * (m : ℝ) / (M : ℝ) := by positivity
  have hm1_le : (m : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm
  have htop : 2 * ((m : ℝ) + 1) / (M : ℝ) ≤ 2 := (div_le_iff₀ hMpos).mpr (by linarith)
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- For `0 < M`, the map `m ↦ equidistantNode M δ m` is strictly monotone on `ℕ`. -/
theorem strictMono_equidistantNode_nat {M : ℕ} (hM : 0 < M) (δ : ℝ) :
    StrictMono (equidistantNode M δ) := fun i j hij ↦ by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  have hdiv : 2 * (i : ℝ) / (M : ℝ) < 2 * (j : ℝ) / (M : ℝ) :=
    div_lt_div_of_pos_right (by linarith) hMpos
  simp only [equidistantNode_def]
  linarith

/-- For `0 < M`, the map `m ↦ equidistantNode M δ m` is strictly monotone on `Fin M`. -/
theorem strictMono_equidistantNode {M : ℕ} (hM : 0 < M) (δ : ℝ) :
    StrictMono (fun m : Fin M ↦ equidistantNode M δ m) :=
  fun _ _ hij ↦ strictMono_equidistantNode_nat hM δ hij

/-- For `0 < M`, the equidistant nodes on `Fin M` are pairwise distinct. -/
theorem injective_equidistantNode {M : ℕ} (hM : 0 < M) (δ : ℝ) :
    Function.Injective (fun m : Fin M ↦ equidistantNode M δ m) :=
  (strictMono_equidistantNode hM δ).injective

end EquidistantNodes

section EDMDMatrices

/-- Finite-node EDMD Gram matrix `\hat H_N^{(M)}` for `N` monomial observables and `M`
equidistant collocation nodes with shift `δ`. -/
noncomputable def edmdHMatFinite (N M : ℕ) (δ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun k ℓ ↦
    (M : ℂ)⁻¹ * ∑ m : Fin M,
      ((equidistantNode M δ m : ℂ) ^ (k : ℕ) * (equidistantNode M δ m : ℂ) ^ (ℓ : ℕ))

/-- Entrywise formula for `edmdHMatFinite`. -/
@[simp] theorem edmdHMatFinite_apply (N M : ℕ) (δ : ℝ) (k ℓ : Fin N) :
    edmdHMatFinite N M δ k ℓ =
      (M : ℂ)⁻¹ * ∑ m : Fin M,
        ((equidistantNode M δ m : ℂ) ^ (k : ℕ) * (equidistantNode M δ m : ℂ) ^ (ℓ : ℕ)) := rfl

/-- Finite-node EDMD cross-correlation matrix `\hat G_N^{(M)}` for map `T`, `N` monomial
observables, and `M` equidistant collocation nodes with shift `δ`. -/
noncomputable def edmdGMatFinite (T : ℝ → ℝ) (N M : ℕ) (δ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun k ℓ ↦
    (M : ℂ)⁻¹ * ∑ m : Fin M,
      ((T (equidistantNode M δ m) : ℂ) ^ (k : ℕ) * (equidistantNode M δ m : ℂ) ^ (ℓ : ℕ))

/-- Entrywise formula for `edmdGMatFinite`. -/
@[simp] theorem edmdGMatFinite_apply (T : ℝ → ℝ) (N M : ℕ) (δ : ℝ) (k ℓ : Fin N) :
    edmdGMatFinite T N M δ k ℓ =
      (M : ℂ)⁻¹ * ∑ m : Fin M,
        ((T (equidistantNode M δ m) : ℂ) ^ (k : ℕ) * (equidistantNode M δ m : ℂ) ^ (ℓ : ℕ)) := rfl

/-- Infinite-node EDMD Gram entry `H_{kℓ} = (1 / 2) ∫_{-1}^1 x^k x^ℓ dx`. -/
noncomputable def edmdHInf (k ℓ : ℕ) : ℂ :=
  (((1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, x ^ k * x ^ ℓ : ℝ) : ℂ)

/-- Definitional expansion of `edmdHInf`. -/
theorem edmdHInf_def (k ℓ : ℕ) :
    edmdHInf k ℓ = (((1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, x ^ k * x ^ ℓ : ℝ) : ℂ) := rfl

/-- Infinite-node `N × N` EDMD Gram matrix `\hat H_N`. -/
noncomputable def edmdHMat (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun k ℓ ↦ edmdHInf k ℓ

/-- Entrywise formula for `edmdHMat`. -/
@[simp] theorem edmdHMat_apply (N : ℕ) (k ℓ : Fin N) :
    edmdHMat N k ℓ = edmdHInf k ℓ := rfl

/-- Closed-form evaluation of `edmdHInf`: `H_{kℓ} = (k + ℓ + 1)⁻¹` when `k + ℓ` is even and
`0` when `k + ℓ` is odd. -/
theorem edmdHInf_eq (k ℓ : ℕ) :
    edmdHInf k ℓ = if Even (k + ℓ) then ((k + ℓ + 1 : ℂ))⁻¹ else 0 := by
  have hint : ∫ x in (-1 : ℝ)..1, x ^ k * x ^ ℓ =
      (1 - (-1 : ℝ) ^ (k + ℓ + 1)) / ((k : ℝ) + (ℓ : ℝ) + 1) := by
    have hpow : (fun x : ℝ ↦ x ^ k * x ^ ℓ) = fun x : ℝ ↦ x ^ (k + ℓ) := by
      ext x; rw [pow_add]
    rw [hpow, integral_pow, one_pow, Nat.cast_add]
  rw [edmdHInf_def, hint]
  by_cases he : Even (k + ℓ)
  · simp only [he, ↓reduceIte]
    have hodd : Odd (k + ℓ + 1) := he.add_odd odd_one
    rw [hodd.neg_one_pow]
    have hreal : (1 / 2 : ℝ) * ((1 - (-1 : ℝ)) / ((k : ℝ) + (ℓ : ℝ) + 1)) =
        ((k : ℝ) + (ℓ : ℝ) + 1)⁻¹ := by ring
    rw [hreal]
    push_cast
    rfl
  · simp only [he, ↓reduceIte]
    have hodd : Odd (k + ℓ) := Nat.not_even_iff_odd.mp he
    have heven : Even (k + ℓ + 1) := hodd.add_odd odd_one
    rw [heven.neg_one_pow]
    simp

/-- Infinite-node EDMD cross-correlation entry `G_{kℓ} = (1 / 2) ∫_{-1}^1 (T x)^k x^ℓ dx`. -/
noncomputable def edmdGInf (T : ℝ → ℝ) (k ℓ : ℕ) : ℂ :=
  (((1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, (T x) ^ k * x ^ ℓ : ℝ) : ℂ)

/-- Definitional expansion of `edmdGInf`. -/
theorem edmdGInf_def (T : ℝ → ℝ) (k ℓ : ℕ) :
    edmdGInf T k ℓ = (((1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, (T x) ^ k * x ^ ℓ : ℝ) : ℂ) := rfl

/-- Infinite-node `N × N` EDMD cross-correlation matrix `\hat G_N`. -/
noncomputable def edmdGMat (T : ℝ → ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun k ℓ ↦ edmdGInf T k ℓ

/-- Entrywise formula for `edmdGMat`. -/
@[simp] theorem edmdGMat_apply (T : ℝ → ℝ) (N : ℕ) (k ℓ : Fin N) :
    edmdGMat T N k ℓ = edmdGInf T k ℓ := rfl

end EDMDMatrices

/-! ### Piecewise `C^1` functions and Riemann sum error bound -/

section PiecewiseC1

/-- A function `f : ℝ → ℝ` is piecewise `C^1` relative to a strictly increasing partition
`s : Fin (d + 2) → ℝ` from `a = s 0` to `b = s (Fin.last (d + 1))` (with `d` interior break
points `s 1, ..., s d`) if there exist `C^1` piece extensions `g : Fin (d + 1) → ℝ → ℝ` on each
closed subinterval `[s ℓ, s (ℓ + 1)]` such that `f` agrees with `g ℓ` on the open subinterval
`(s ℓ, s (ℓ + 1))`, with `g 0` at `a`, with `g d` at `b`, and with either the left or right
adjacent extension at each interior break point. -/
structure IsPiecewiseC1On (f : ℝ → ℝ) {d : ℕ} (s : Fin (d + 2) → ℝ) : Prop where
  /-- The partition points `s 0 < s 1 < ... < s (d + 1)` are strictly increasing. -/
  strictMono : StrictMono s
  /-- Each closed piece admits a `C^1` extension agreeing with `f` on the open piece,
  at the outer endpoints, and on at least one side at every interior break point. -/
  exists_pieces :
    ∃ g : Fin (d + 1) → ℝ → ℝ,
      (∀ ℓ : Fin (d + 1), ContDiffOn ℝ 1 (g ℓ) (Icc (s ℓ.castSucc) (s ℓ.succ))) ∧
      (∀ ℓ : Fin (d + 1), ∀ x ∈ Ioo (s ℓ.castSucc) (s ℓ.succ), f x = g ℓ x) ∧
      f (s 0) = g 0 (s 0) ∧
      f (s (Fin.last (d + 1))) = g (Fin.last d) (s (Fin.last (d + 1))) ∧
      ∀ j : Fin d,
        f (s j.succ.castSucc) = g j.castSucc (s j.succ.castSucc) ∨
        f (s j.succ.castSucc) = g j.succ (s j.succ.castSucc)

/-- The set of interior break points `{s 1, ..., s d}` of a partition `s : Fin (d + 2) → ℝ`. -/
def interiorBreakPoints {d : ℕ} (s : Fin (d + 2) → ℝ) : Set ℝ :=
  range fun j : Fin d ↦ s j.succ.castSucc

/-- Definitional expansion of `interiorBreakPoints`. -/
theorem interiorBreakPoints_def {d : ℕ} (s : Fin (d + 2) → ℝ) :
    interiorBreakPoints s = range fun j : Fin d ↦ s j.succ.castSucc := rfl

/-- Any globally `C^1` function on `[a, b]` with `a < b` is piecewise `C^1` with `d = 0` interior
break points. -/
theorem isPiecewiseC1On_of_contDiffOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    IsPiecewiseC1On f (![a, b] : Fin 2 → ℝ) := by
  refine ⟨?_, ⟨fun _ ↦ f, ?_, fun _ _ _ ↦ rfl, rfl, rfl, fun j ↦ Fin.elim0 j⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro ℓ
    fin_cases ℓ
    simpa using hf

/-- Product of a piecewise `C^1` function with a function that is globally `C^1` on
`[s 0, s (Fin.last (d + 1))]` is piecewise `C^1` on the same partition. -/
theorem IsPiecewiseC1On.mul_contDiffOn {f h : ℝ → ℝ} {d : ℕ} {s : Fin (d + 2) → ℝ}
    (hf : IsPiecewiseC1On f s)
    (hh : ContDiffOn ℝ 1 h (Icc (s 0) (s (Fin.last (d + 1))))) :
    IsPiecewiseC1On (fun x ↦ f x * h x) s := by
  rcases hf.exists_pieces with ⟨g, hgC1, hgOpen, h0, hlast, hmid⟩
  refine ⟨hf.strictMono, ⟨fun ℓ x ↦ g ℓ x * h x, ?_, fun ℓ x hx ↦ by rw [hgOpen ℓ x hx],
    by dsimp only; rw [h0], by dsimp only; rw [hlast], fun j ↦ ?_⟩⟩
  · intro ℓ
    have hsub : Icc (s ℓ.castSucc) (s ℓ.succ) ⊆ Icc (s 0) (s (Fin.last (d + 1))) :=
      Icc_subset_Icc (hf.strictMono.monotone (Fin.zero_le _))
        (hf.strictMono.monotone (Fin.le_last _))
    exact (hgC1 ℓ).mul (hh.mono hsub)
  · rcases hmid j with hj | hj
    · exact Or.inl (by dsimp only; rw [hj])
    · exact Or.inr (by dsimp only; rw [hj])

/-- Any nonnegative integer power of a piecewise `C^1` function is piecewise `C^1` on the same
partition. -/
theorem IsPiecewiseC1On.pow {f : ℝ → ℝ} {d : ℕ} {s : Fin (d + 2) → ℝ}
    (hf : IsPiecewiseC1On f s) (k : ℕ) :
    IsPiecewiseC1On (fun x ↦ (f x) ^ k) s := by
  rcases hf.exists_pieces with ⟨g, hgC1, hgOpen, h0, hlast, hmid⟩
  refine ⟨hf.strictMono, ⟨fun ℓ x ↦ (g ℓ x) ^ k, fun ℓ ↦ (hgC1 ℓ).pow k,
    fun ℓ x hx ↦ by rw [hgOpen ℓ x hx], by dsimp only; rw [h0], by dsimp only; rw [hlast],
    fun j ↦ ?_⟩⟩
  rcases hmid j with hj | hj
  · exact Or.inl (by dsimp only; rw [hj])
  · exact Or.inr (by dsimp only; rw [hj])

private theorem exists_piece_of_mem_Icc {d : ℕ} {s : Fin (d + 2) → ℝ} (hs : StrictMono s)
    {x : ℝ} (hx : x ∈ Icc (s 0) (s (Fin.last (d + 1)))) :
    ∃ ℓ : Fin (d + 1), x ∈ Icc (s ℓ.castSucc) (s ℓ.succ) := by
  classical
  have hS : (Finset.univ.filter fun i : Fin (d + 2) ↦ s i ≤ x).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩⟩
  let i := (Finset.univ.filter fun j : Fin (d + 2) ↦ s j ≤ x).max' hS
  have hi_le : s i ≤ x := (Finset.mem_filter.mp (Finset.max'_mem _ hS)).2
  by_cases hilast : i = Fin.last (d + 1)
  · refine ⟨Fin.last d, ?_, hx.2⟩
    have hprev : s (Fin.last d).castSucc ≤ s (Fin.last (d + 1)) :=
      hs.monotone (Fin.le_last _)
    exact hprev.trans (hilast ▸ hi_le)
  · have hilt : (i : ℕ) < d + 1 := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun h ↦
      hilast (Fin.ext h))
    let ℓ : Fin (d + 1) := ⟨i, hilt⟩
    have hℓcast : ℓ.castSucc = i := Fin.ext rfl
    refine ⟨ℓ, hℓcast ▸ hi_le, ?_⟩
    by_contra hnot
    push Not at hnot
    have hmem : ℓ.succ ∈ Finset.univ.filter fun j : Fin (d + 2) ↦ s j ≤ x :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot.le⟩
    have hle : ℓ.succ ≤ i := Finset.le_max' _ _ hmem
    have hlt : i < ℓ.succ := by
      change (i : ℕ) < (ℓ : ℕ) + 1
      exact Nat.lt_succ_self (i : ℕ)
    exact not_lt_of_ge hle hlt

private theorem exists_piece_eq_of_mem_Icc {f : ℝ → ℝ} {d : ℕ} {s : Fin (d + 2) → ℝ}
    (hf : IsPiecewiseC1On f s) :
    ∃ g : Fin (d + 1) → ℝ → ℝ,
      (∀ ℓ : Fin (d + 1), ContDiffOn ℝ 1 (g ℓ) (Icc (s ℓ.castSucc) (s ℓ.succ))) ∧
      (∀ ℓ : Fin (d + 1), ∀ x ∈ Ioo (s ℓ.castSucc) (s ℓ.succ), f x = g ℓ x) ∧
      (∀ x ∈ Icc (s 0) (s (Fin.last (d + 1))),
        ∃ ℓ : Fin (d + 1), x ∈ Icc (s ℓ.castSucc) (s ℓ.succ) ∧ f x = g ℓ x) := by
  rcases hf.exists_pieces with ⟨g, hgC1, hgOpen, h0, hlast, hmid⟩
  refine ⟨g, hgC1, hgOpen, fun x hx ↦ ?_⟩
  rcases exists_piece_of_mem_Icc hf.strictMono hx with ⟨ℓ, hℓ⟩
  rcases eq_or_lt_of_le hℓ.1 with hleft | hleft
  · by_cases hℓ0 : ℓ = 0
    · subst hℓ0
      have h0c : (0 : Fin (d + 1)).castSucc = 0 := rfl
      exact ⟨0, hℓ, by rw [← hleft, h0c, h0]⟩
    · have hℓpos : 0 < (ℓ : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hℓ0 (Fin.ext h))
      let j : Fin d := ⟨(ℓ : ℕ) - 1, by omega⟩
      have hj : j.succ = ℓ := Fin.ext (by simp [j]; omega)
      have hjeq : x = s j.succ.castSucc := by rw [← hleft, hj]
      rcases hmid j with hL | hR
      · refine ⟨j.castSucc, ?_, by rw [hjeq, hL]⟩
        rw [hjeq]
        exact ⟨hf.strictMono.monotone (by simp [Fin.le_def]), le_rfl⟩
      · refine ⟨j.succ, ?_, by rw [hjeq, hR]⟩
        rw [hj]; exact hℓ
  · rcases eq_or_lt_of_le hℓ.2 with hright | hright
    · by_cases hℓlast : ℓ = Fin.last d
      · subst hℓlast
        have hsucc : (Fin.last d).succ = Fin.last (d + 1) := rfl
        exact ⟨Fin.last d, hℓ, by rw [hright, hsucc, hlast]⟩
      · have hℓlt : (ℓ : ℕ) < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp ℓ.2) (fun h ↦
          hℓlast (Fin.ext h))
        let j : Fin d := ⟨ℓ, hℓlt⟩
        have hj : j.castSucc = ℓ := Fin.ext rfl
        have hjsucc : j.succ.castSucc = ℓ.succ := Fin.ext (by simp [j])
        have hjeq : x = s j.succ.castSucc := by rw [hright, hjsucc]
        rcases hmid j with hL | hR
        · refine ⟨j.castSucc, ?_, by rw [hjeq, hL]⟩
          rw [hj]; exact hℓ
        · refine ⟨j.succ, ?_, by rw [hjeq, hR]⟩
          rw [hjeq]
          exact ⟨le_rfl, hf.strictMono.monotone (by simp [Fin.le_def])⟩
    · exact ⟨ℓ, hℓ, hgOpen ℓ x ⟨hleft, hright⟩⟩

/-- Every piecewise `C^1` function on `[s 0, s (Fin.last (d + 1))]` is interval-integrable. -/
theorem IsPiecewiseC1On.intervalIntegrable {f : ℝ → ℝ} {d : ℕ} {s : Fin (d + 2) → ℝ}
    (hf : IsPiecewiseC1On f s) :
    IntervalIntegrable f volume (s 0) (s (Fin.last (d + 1))) := by
  rcases hf.exists_pieces with ⟨g, hgC1, hgOpen, _, _, _⟩
  have hpiece : ∀ ℓ : Fin (d + 1),
      IntervalIntegrable f volume (s ℓ.castSucc) (s ℓ.succ) := fun ℓ ↦ by
    have hle : s ℓ.castSucc ≤ s ℓ.succ :=
      hf.strictMono.monotone (Fin.castSucc_le_succ ℓ)
    have hgInt : IntervalIntegrable (g ℓ) volume (s ℓ.castSucc) (s ℓ.succ) :=
      (hgC1 ℓ).continuousOn.intervalIntegrable_of_Icc hle
    refine hgInt.congr_ae ?_
    rw [uIoc_of_le hle, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    exact (hgOpen ℓ x hx).symm
  have hind : ∀ k : ℕ, (hk : k ≤ d + 1) →
      IntervalIntegrable f volume (s 0) (s ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero => intro _; exact IntervalIntegrable.refl
    | succ k ih =>
      intro hk
      exact (ih (Nat.le_of_succ_le hk)).trans (hpiece ⟨k, hk⟩)
  exact hind (d + 1) le_rfl

/-- Every piecewise `C^1` function is bounded on `[s 0, s (Fin.last (d + 1))]`. -/
theorem IsPiecewiseC1On.bddAbove_norm {f : ℝ → ℝ} {d : ℕ} {s : Fin (d + 2) → ℝ}
    (hf : IsPiecewiseC1On f s) :
    BddAbove ((fun x ↦ |f x|) '' Icc (s 0) (s (Fin.last (d + 1)))) := by
  rcases exists_piece_eq_of_mem_Icc hf with ⟨g, hgC1, _, hall⟩
  have hpiece_bdd : ∀ ℓ : Fin (d + 1),
      ∃ C : ℝ, ∀ x ∈ Icc (s ℓ.castSucc) (s ℓ.succ), |g ℓ x| ≤ C := fun ℓ ↦ by
    have hcont : ContinuousOn (fun x ↦ |g ℓ x|) (Icc (s ℓ.castSucc) (s ℓ.succ)) :=
      (hgC1 ℓ).continuousOn.abs
    rcases (isCompact_Icc.image_of_continuousOn hcont).bddAbove with ⟨C, hC⟩
    exact ⟨C, fun x hx ↦ hC ⟨x, hx, rfl⟩⟩
  choose C hC using hpiece_bdd
  refine ⟨Finset.univ.sup' Finset.univ_nonempty C, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rcases hall x hx with ⟨ℓ, hℓ, hfx⟩
  rw [hfx]
  exact (hC ℓ x hℓ).trans (Finset.le_sup' C (Finset.mem_univ ℓ))

private theorem mem_open_piece_of_mem_Ioo_diff {d : ℕ} {s : Fin (d + 2) → ℝ} (hs : StrictMono s)
    {x : ℝ} (hx : x ∈ Ioo (s 0) (s (Fin.last (d + 1))) \ interiorBreakPoints s) :
    ∃ ℓ : Fin (d + 1), x ∈ Ioo (s ℓ.castSucc) (s ℓ.succ) := by
  rcases exists_piece_of_mem_Icc hs ⟨hx.1.1.le, hx.1.2.le⟩ with ⟨ℓ, hℓ⟩
  have hleft : s ℓ.castSucc < x := by
    rcases eq_or_lt_of_le hℓ.1 with hEq | hLt
    · exfalso
      by_cases hℓ0 : ℓ = 0
      · subst hℓ0; exact hx.1.1.ne hEq
      · have hℓpos : 0 < (ℓ : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hℓ0 (Fin.ext h))
        let j : Fin d := ⟨(ℓ : ℕ) - 1, by omega⟩
        have hj : j.succ.castSucc = ℓ.castSucc := Fin.ext (by simp [j]; omega)
        exact hx.2 ⟨j, by dsimp only; rw [hj, hEq]⟩
    · exact hLt
  have hright : x < s ℓ.succ := by
    rcases eq_or_lt_of_le hℓ.2 with hEq | hLt
    · exfalso
      by_cases hℓl : ℓ = Fin.last d
      · subst hℓl; exact hx.1.2.ne hEq
      · have hℓlt : (ℓ : ℕ) < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp ℓ.2) (fun h ↦
          hℓl (Fin.ext h))
        let j : Fin d := ⟨ℓ, hℓlt⟩
        have hj : j.succ.castSucc = ℓ.succ := Fin.ext (by simp [j])
        exact hx.2 ⟨j, by dsimp only; rw [hj, ← hEq]⟩
    · exact hLt
  exact ⟨ℓ, hleft, hright⟩

private theorem mem_Ioo_diff_of_mem_open_piece {d : ℕ} {s : Fin (d + 2) → ℝ} (hs : StrictMono s)
    {ℓ : Fin (d + 1)} {x : ℝ} (hx : x ∈ Ioo (s ℓ.castSucc) (s ℓ.succ)) :
    x ∈ Ioo (s 0) (s (Fin.last (d + 1))) \ interiorBreakPoints s := by
  refine ⟨⟨lt_of_le_of_lt (hs.monotone (Fin.zero_le _)) hx.1,
    lt_of_lt_of_le hx.2 (hs.monotone (Fin.le_last _))⟩, ?_⟩
  rintro ⟨j, hj⟩
  dsimp only at hj
  have h1 : ℓ.castSucc < j.succ.castSucc := hs.lt_iff_lt.mp (by rw [hj]; exact hx.1)
  have h2 : j.succ.castSucc < ℓ.succ := hs.lt_iff_lt.mp (by rw [hj]; exact hx.2)
  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2
  omega

/-- Every piecewise `C^1` function on `[s 0, s (Fin.last (d + 1))]` is differentiable at every
point of `(s 0, s (Fin.last (d + 1))) \ interiorBreakPoints s`. -/
theorem IsPiecewiseC1On.differentiableAt_of_mem_Ioo_diff {f : ℝ → ℝ} {d : ℕ}
    {s : Fin (d + 2) → ℝ} (hf : IsPiecewiseC1On f s) {x : ℝ}
    (hx : x ∈ Ioo (s 0) (s (Fin.last (d + 1))) \ interiorBreakPoints s) :
    DifferentiableAt ℝ f x := by
  rcases hf.exists_pieces with ⟨g, hgC1, hgOpen, _, _, _⟩
  rcases mem_open_piece_of_mem_Ioo_diff hf.strictMono hx with ⟨ℓ, hℓ⟩
  have hgDiff : DifferentiableAt ℝ (g ℓ) x :=
    (((hgC1 ℓ x ⟨hℓ.1.le, hℓ.2.le⟩).differentiableWithinAt one_ne_zero).differentiableAt
      (Icc_mem_nhds hℓ.1 hℓ.2))
  have hfg : f =ᶠ[nhds x] g ℓ :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, Ioo_mem_nhds hℓ.1 hℓ.2, hgOpen ℓ⟩
  exact hgDiff.congr_of_eventuallyEq hfg

/-- The derivative of a piecewise `C^1` function is bounded on
`[s 0, s (Fin.last (d + 1))] \ interiorBreakPoints s`. -/
theorem IsPiecewiseC1On.bddAbove_deriv_norm {f : ℝ → ℝ} {d : ℕ} {s : Fin (d + 2) → ℝ}
    (hf : IsPiecewiseC1On f s) :
    BddAbove ((fun x ↦ |deriv f x|) ''
      (Icc (s 0) (s (Fin.last (d + 1))) \ interiorBreakPoints s)) := by
  rcases hf.exists_pieces with ⟨g, hgC1, hgOpen, _, _, _⟩
  have hpiece_bdd : ∀ ℓ : Fin (d + 1),
      ∃ C : ℝ, ∀ x ∈ Ioo (s ℓ.castSucc) (s ℓ.succ), |deriv f x| ≤ C := fun ℓ ↦ by
    have hlt : s ℓ.castSucc < s ℓ.succ := hf.strictMono (Fin.castSucc_lt_succ (i := ℓ))
    have hcont : ContinuousOn (fun x ↦ |derivWithin (g ℓ) (Icc (s ℓ.castSucc) (s ℓ.succ)) x|)
        (Icc (s ℓ.castSucc) (s ℓ.succ)) :=
      ((hgC1 ℓ).derivWithin (m := 0) (uniqueDiffOn_Icc hlt) (by simp)).continuousOn.abs
    rcases (isCompact_Icc.image_of_continuousOn hcont).bddAbove with ⟨C, hC⟩
    refine ⟨C, fun x hx ↦ ?_⟩
    have hfg : f =ᶠ[nhds x] g ℓ :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, Ioo_mem_nhds hx.1 hx.2, hgOpen ℓ⟩
    rw [hfg.deriv_eq, ← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    exact hC ⟨x, ⟨hx.1.le, hx.2.le⟩, rfl⟩
  choose C hC using hpiece_bdd
  let M0 := max (Finset.univ.sup' Finset.univ_nonempty C)
    (max |deriv f (s 0)| |deriv f (s (Fin.last (d + 1)))|)
  refine ⟨M0, ?_⟩
  rintro _ ⟨x, ⟨hxIcc, hxNot⟩, rfl⟩
  by_cases hx0 : x = s 0
  · subst hx0
    exact (le_max_left _ _).trans (le_max_right _ _)
  · by_cases hxl : x = s (Fin.last (d + 1))
    · subst hxl
      exact (le_max_right _ _).trans (le_max_right _ _)
    · have hxIoo : x ∈ Ioo (s 0) (s (Fin.last (d + 1))) :=
        ⟨lt_of_le_of_ne hxIcc.1 (Ne.symm hx0), lt_of_le_of_ne hxIcc.2 hxl⟩
      rcases mem_open_piece_of_mem_Ioo_diff hf.strictMono ⟨hxIoo, hxNot⟩ with ⟨ℓ, hℓ⟩
      exact ((hC ℓ x hℓ).trans (Finset.le_sup' C (Finset.mem_univ ℓ))).trans (le_max_left _ _)

/-- The derivative of a piecewise `C^1` function is bounded on the open pieces
`(s 0, s (Fin.last (d + 1))) \ interiorBreakPoints s`. -/
theorem IsPiecewiseC1On.bddAbove_deriv_norm_Ioo {f : ℝ → ℝ} {d : ℕ} {s : Fin (d + 2) → ℝ}
    (hf : IsPiecewiseC1On f s) :
    BddAbove ((fun x ↦ |deriv f x|) ''
      (Ioo (s 0) (s (Fin.last (d + 1))) \ interiorBreakPoints s)) :=
  hf.bddAbove_deriv_norm.mono (image_mono (sdiff_subset_sdiff_left Ioo_subset_Icc_self))

private theorem integral_abs_sub_le_half_sq {u v t : ℝ} (ht : t ∈ Icc u v) :
    ∫ x in u..v, |x - t| ≤ (1 / 2 : ℝ) * (v - u) ^ 2 := by
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ |x - t|) volume u t :=
    (continuous_id.sub continuous_const).abs.intervalIntegrable u t
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ |x - t|) volume t v :=
    (continuous_id.sub continuous_const).abs.intervalIntegrable t v
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have h1 : ∫ x in u..t, |x - t| = (t - u) ^ 2 / 2 := by
    have hcongr : ∫ x in u..t, |x - t| = ∫ x in u..t, (t - x) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le ht.1] at hx
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
    have hInt_x : IntervalIntegrable (fun x : ℝ ↦ x) volume u t :=
      (continuous_id : Continuous (fun x : ℝ ↦ x)).intervalIntegrable u t
    rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const hInt_x,
      intervalIntegral.integral_const, smul_eq_mul, integral_id]
    ring
  have h2 : ∫ x in t..v, |x - t| = (v - t) ^ 2 / 2 := by
    have hcongr : ∫ x in t..v, |x - t| = ∫ x in t..v, (x - t) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le ht.2] at hx
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    have hInt_x : IntervalIntegrable (fun x : ℝ ↦ x) volume t v :=
      (continuous_id : Continuous (fun x : ℝ ↦ x)).intervalIntegrable t v
    rw [hcongr, intervalIntegral.integral_sub hInt_x intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [h1, h2]
  have hprod : 0 ≤ (t - u) * (v - t) := mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
  nlinarith

private theorem exists_deriv_slope_bound {f g : ℝ → ℝ} {p q a b Bdf : ℝ}
    (hab : a < b) (ha : a ∈ Icc p q) (hb : b ∈ Icc p q)
    (hgC1 : ContDiffOn ℝ 1 g (Icc p q)) (hgOpen : ∀ x ∈ Ioo p q, f x = g x)
    (hBdf : ∀ x ∈ Ioo p q, |deriv f x| ≤ Bdf) :
    |g b - g a| ≤ Bdf * (b - a) := by
  have hcont : ContinuousOn g (Icc a b) := hgC1.continuousOn.mono (Icc_subset_Icc ha.1 hb.2)
  have hdiff : DifferentiableOn ℝ g (Ioo a b) := fun y hy ↦ by
    have hypq : y ∈ Ioo p q := ⟨lt_of_le_of_lt ha.1 hy.1, lt_of_lt_of_le hy.2 hb.2⟩
    exact (((hgC1 y ⟨hypq.1.le, hypq.2.le⟩).differentiableWithinAt one_ne_zero).differentiableAt
      (Icc_mem_nhds hypq.1 hypq.2)).differentiableWithinAt
  rcases exists_deriv_eq_slope g hab hcont hdiff with ⟨c, hc, hce⟩
  have hcpq : c ∈ Ioo p q := ⟨lt_of_le_of_lt ha.1 hc.1, lt_of_lt_of_le hc.2 hb.2⟩
  have hfg : f =ᶠ[nhds c] g :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, Ioo_mem_nhds hcpq.1 hcpq.2, hgOpen⟩
  have hdc : |deriv g c| ≤ Bdf := by rw [← hfg.deriv_eq]; exact hBdf c hcpq
  have hsub_eq : g b - g a = deriv g c * (b - a) := by
    rw [hce, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
  rw [hsub_eq, abs_mul, abs_of_pos (sub_pos.mpr hab)]
  exact mul_le_mul_of_nonneg_right hdc (sub_pos.mpr hab).le

private theorem subinterval_error_of_contained_in_piece {f g : ℝ → ℝ} {p q u v t Bdf : ℝ}
    (huv : u < v) (hsub : Icc u v ⊆ Icc p q) (ht : t ∈ Icc u v)
    (hgC1 : ContDiffOn ℝ 1 g (Icc p q)) (hgOpen : ∀ x ∈ Ioo p q, f x = g x)
    (hft : f t = g t) (hBdf : ∀ x ∈ Ioo p q, |deriv f x| ≤ Bdf) (hBdf0 : 0 ≤ Bdf) :
    |(∫ x in u..v, f x) - f t * (v - u)| ≤ (1 / 2 : ℝ) * Bdf * (v - u) ^ 2 := by
  have hInt_eq : ∫ x in u..v, f x = ∫ x in u..v, g x := by
    rw [intervalIntegral.integral_of_le huv.le, intervalIntegral.integral_of_le huv.le]
    refine MeasureTheory.integral_congr_ae ?_
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    exact hgOpen x ⟨lt_of_le_of_lt (hsub ⟨le_rfl, huv.le⟩).1 hx.1,
      lt_of_lt_of_le hx.2 (hsub ⟨huv.le, le_rfl⟩).2⟩
  have hgLip : ∀ x ∈ Icc u v, |g x - g t| ≤ Bdf * |x - t| := fun x hx ↦ by
    rcases lt_trichotomy x t with hxt | rfl | htx
    · rw [abs_sub_comm (g x) (g t), abs_sub_comm x t, abs_of_pos (sub_pos.mpr hxt)]
      exact exists_deriv_slope_bound hxt (hsub hx) (hsub ht) hgC1 hgOpen hBdf
    · simp
    · rw [abs_of_pos (sub_pos.mpr htx)]
      exact exists_deriv_slope_bound htx (hsub ht) (hsub hx) hgC1 hgOpen hBdf
  have hconst : g t * (v - u) = ∫ _ in u..v, g t := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hgInt : IntervalIntegrable g volume u v :=
    (hgC1.continuousOn.mono hsub).intervalIntegrable_of_Icc huv.le
  rw [hInt_eq, hft, hconst, ← intervalIntegral.integral_sub hgInt intervalIntegrable_const]
  calc |∫ x in u..v, (g x - g t)|
      ≤ ∫ x in u..v, |g x - g t| := intervalIntegral.abs_integral_le_integral_abs huv.le
    _ ≤ ∫ x in u..v, Bdf * |x - t| := by
        refine intervalIntegral.integral_mono_on huv.le ?_ ?_ (fun x hx ↦ hgLip x hx)
        · exact ((hgC1.continuousOn.mono hsub).sub continuousOn_const).abs.intervalIntegrable_of_Icc
            huv.le
        · exact ((continuous_id.sub continuous_const).abs.const_mul Bdf).intervalIntegrable u v
    _ = Bdf * ∫ x in u..v, |x - t| := intervalIntegral.integral_const_mul Bdf _
    _ ≤ Bdf * ((1 / 2 : ℝ) * (v - u) ^ 2) :=
        mul_le_mul_of_nonneg_left (integral_abs_sub_le_half_sq ht) hBdf0
    _ = (1 / 2 : ℝ) * Bdf * (v - u) ^ 2 := by ring

private theorem subinterval_error_coarse {f : ℝ → ℝ} {u v t Bf : ℝ}
    (huv : u ≤ v) (ht : t ∈ Icc u v)
    (hInt : IntervalIntegrable f volume u v)
    (hBf : ∀ x ∈ Icc u v, |f x| ≤ Bf) :
    |(∫ x in u..v, f x) - f t * (v - u)| ≤ 2 * Bf * (v - u) := by
  have h1 : |∫ x in u..v, f x| ≤ Bf * (v - u) := by
    calc |∫ x in u..v, f x|
        ≤ ∫ x in u..v, |f x| := intervalIntegral.abs_integral_le_integral_abs huv
      _ ≤ ∫ _ in u..v, Bf :=
          intervalIntegral.integral_mono_on huv hInt.abs intervalIntegrable_const hBf
      _ = Bf * (v - u) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have h2 : |f t * (v - u)| ≤ Bf * (v - u) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact mul_le_mul_of_nonneg_right (hBf t ht) (sub_nonneg.mpr huv)
  calc |(∫ x in u..v, f x) - f t * (v - u)|
      ≤ |∫ x in u..v, f x| + |f t * (v - u)| := abs_sub _ _
    _ ≤ Bf * (v - u) + Bf * (v - u) := add_le_add h1 h2
    _ = 2 * Bf * (v - u) := by ring

private theorem exists_badCell_owner {f : ℝ → ℝ} {d M : ℕ} {s : Fin (d + 2) → ℝ}
    {g : Fin (d + 1) → ℝ → ℝ} (hs : StrictMono s)
    (hgOpen : ∀ ℓ : Fin (d + 1), ∀ x ∈ Ioo (s ℓ.castSucc) (s ℓ.succ), f x = g ℓ x)
    (hf0 : f (s 0) = g 0 (s 0))
    (hflast : f (s (Fin.last (d + 1))) = g (Fin.last d) (s (Fin.last (d + 1))))
    {x : ℕ → ℝ} {t : Fin M → ℝ}
    (hx_mem : ∀ k : ℕ, k ≤ M → x k ∈ Icc (s 0) (s (Fin.last (d + 1))))
    (hx_lt : ∀ k : Fin M, x k < x (k + 1))
    (ht : ∀ k : Fin M, t k ∈ Icc (x k) (x (k + 1)))
    {k : Fin M}
    (hnotgood : ¬ ∃ ℓ : Fin (d + 1),
      Icc (x k) (x (k + 1)) ⊆ Icc (s ℓ.castSucc) (s ℓ.succ) ∧ f (t k) = g ℓ (t k)) :
    ∃ j : Fin d,
      (x k < s j.succ.castSucc ∧ s j.succ.castSucc < x (k + 1)) ∨
      (s j.succ.castSucc = x (k + 1) ∧ f (s j.succ.castSucc) ≠ g j.castSucc (s j.succ.castSucc)) ∨
      (s j.succ.castSucc = x k ∧ f (s j.succ.castSucc) ≠ g j.succ (s j.succ.castSucc)) := by
  have hxk_lt := hx_lt k
  by_cases hstrict : ∃ j : Fin d, x k < s j.succ.castSucc ∧ s j.succ.castSucc < x (k + 1)
  · rcases hstrict with ⟨j, hj⟩
    exact ⟨j, Or.inl hj⟩
  · push Not at hstrict
    have hsub_ab : Icc (x k) (x (k + 1)) ⊆ Icc (s 0) (s (Fin.last (d + 1))) :=
      Icc_subset_Icc (hx_mem k k.2.le).1 (hx_mem (k + 1) (Nat.succ_le_of_lt k.2)).2
    have hmid_pt : (x k + x (k + 1)) / 2 ∈ Icc (s 0) (s (Fin.last (d + 1))) :=
      hsub_ab ⟨by linarith, by linarith⟩
    rcases exists_piece_of_mem_Icc hs hmid_pt with ⟨ℓ, hℓ⟩
    have hsub_ℓ : Icc (x k) (x (k + 1)) ⊆ Icc (s ℓ.castSucc) (s ℓ.succ) := by
      refine Icc_subset_Icc ?_ ?_
      · by_contra hgt
        push Not at hgt
        have hlt_mid : s ℓ.castSucc < x (k + 1) := lt_of_le_of_lt hℓ.1 (by linarith)
        by_cases hℓ0 : ℓ = 0
        · subst hℓ0
          have h0c : (0 : Fin (d + 1)).castSucc = 0 := rfl
          rw [h0c] at hgt
          linarith [(hx_mem k k.2.le).1]
        · have hℓpos : 0 < (ℓ : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hℓ0 (Fin.ext h))
          let j : Fin d := ⟨(ℓ : ℕ) - 1, by omega⟩
          have hj : j.succ.castSucc = ℓ.castSucc := Fin.ext (by simp [j]; omega)
          have hle := hstrict j (hj.symm ▸ hgt)
          linarith [hj ▸ hle]
      · by_contra hlt
        push Not at hlt
        have hgt_mid : x k < s ℓ.succ := lt_of_lt_of_le (by linarith) hℓ.2
        by_cases hℓlast : ℓ = Fin.last d
        · subst hℓlast
          have hsucc : (Fin.last d).succ = Fin.last (d + 1) := rfl
          rw [hsucc] at hlt
          linarith [(hx_mem (k + 1) (Nat.succ_le_of_lt k.2)).2]
        · have hℓlt : (ℓ : ℕ) < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp ℓ.2) (fun h ↦
            hℓlast (Fin.ext h))
          let j : Fin d := ⟨ℓ, hℓlt⟩
          have hj : j.succ.castSucc = ℓ.succ := Fin.ext (by simp [j])
          have hle := hstrict j (hj.symm ▸ hgt_mid)
          linarith [hj ▸ hle]
    have hfne : f (t k) ≠ g ℓ (t k) := fun heq ↦ hnotgood ⟨ℓ, hsub_ℓ, heq⟩
    have htk_mem := ht k
    have htk_piece : t k ∈ Icc (s ℓ.castSucc) (s ℓ.succ) := hsub_ℓ htk_mem
    rcases eq_or_lt_of_le htk_piece.1 with hL | hL
    · have hxk_eq : s ℓ.castSucc = x k :=
        le_antisymm (hsub_ℓ ⟨le_rfl, hxk_lt.le⟩).1 (hL ▸ htk_mem.1)
      by_cases hℓ0 : ℓ = 0
      · subst hℓ0
        have h0c : (0 : Fin (d + 1)).castSucc = 0 := rfl
        rw [h0c] at hL
        exact absurd (hL ▸ hf0) hfne
      · have hℓpos : 0 < (ℓ : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hℓ0 (Fin.ext h))
        let j : Fin d := ⟨(ℓ : ℕ) - 1, by omega⟩
        have hj : j.succ = ℓ := Fin.ext (by simp [j]; omega)
        refine ⟨j, Or.inr (Or.inr ⟨by rw [hj]; exact hxk_eq, ?_⟩)⟩
        rw [hj, hL]; exact hfne
    · rcases eq_or_lt_of_le htk_piece.2 with hR | hR
      · have hxk1_eq : s ℓ.succ = x (k + 1) :=
          le_antisymm (hR ▸ htk_mem.2) (hsub_ℓ ⟨hxk_lt.le, le_rfl⟩).2
        by_cases hℓlast : ℓ = Fin.last d
        · subst hℓlast
          have hsucc : (Fin.last d).succ = Fin.last (d + 1) := rfl
          exact absurd (by rw [hR, hsucc]; exact hflast) hfne
        · have hℓlt : (ℓ : ℕ) < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp ℓ.2) (fun h ↦
            hℓlast (Fin.ext h))
          let j : Fin d := ⟨ℓ, hℓlt⟩
          have hj : j.castSucc = ℓ := Fin.ext rfl
          have hjsucc : j.succ.castSucc = ℓ.succ := Fin.ext (by simp [j])
          refine ⟨j, Or.inr (Or.inl ⟨by rw [hjsucc]; exact hxk1_eq, ?_⟩)⟩
          rw [hj, hjsucc, ← hR]; exact hfne
      · exact absurd (hgOpen ℓ (t k) ⟨hL, hR⟩) hfne

private theorem badCell_owner_unique {f : ℝ → ℝ} {d M : ℕ} {s : Fin (d + 2) → ℝ}
    {g : Fin (d + 1) → ℝ → ℝ} {x : ℕ → ℝ} (hx_mono : StrictMono x)
    (hfmid : ∀ j : Fin d,
      f (s j.succ.castSucc) = g j.castSucc (s j.succ.castSucc) ∨
      f (s j.succ.castSucc) = g j.succ (s j.succ.castSucc))
    {k₁ k₂ : Fin M} {j : Fin d}
    (h1 : (x k₁ < s j.succ.castSucc ∧ s j.succ.castSucc < x (k₁ + 1)) ∨
      (s j.succ.castSucc = x (k₁ + 1) ∧ f (s j.succ.castSucc) ≠ g j.castSucc (s j.succ.castSucc)) ∨
      (s j.succ.castSucc = x k₁ ∧ f (s j.succ.castSucc) ≠ g j.succ (s j.succ.castSucc)))
    (h2 : (x k₂ < s j.succ.castSucc ∧ s j.succ.castSucc < x (k₂ + 1)) ∨
      (s j.succ.castSucc = x (k₂ + 1) ∧ f (s j.succ.castSucc) ≠ g j.castSucc (s j.succ.castSucc)) ∨
      (s j.succ.castSucc = x k₂ ∧ f (s j.succ.castSucc) ≠ g j.succ (s j.succ.castSucc))) :
    k₁ = k₂ := by
  have hnot_lt : ∀ {u v : Fin M},
      ((x u < s j.succ.castSucc ∧ s j.succ.castSucc < x (u + 1)) ∨
       (s j.succ.castSucc = x (u + 1) ∧ f (s j.succ.castSucc) ≠ g j.castSucc (s j.succ.castSucc)) ∨
       (s j.succ.castSucc = x u ∧ f (s j.succ.castSucc) ≠ g j.succ (s j.succ.castSucc))) →
      ((x v < s j.succ.castSucc ∧ s j.succ.castSucc < x (v + 1)) ∨
       (s j.succ.castSucc = x (v + 1) ∧ f (s j.succ.castSucc) ≠ g j.castSucc (s j.succ.castSucc)) ∨
       (s j.succ.castSucc = x v ∧ f (s j.succ.castSucc) ≠ g j.succ (s j.succ.castSucc))) →
      ¬ (u : ℕ) < (v : ℕ) := by
    intro u v hu hv hlt
    have hx12 : x ((u : ℕ) + 1) ≤ x (v : ℕ) := hx_mono.monotone (Nat.succ_le_of_lt hlt)
    have hx1_lt : x (u : ℕ) < x ((u : ℕ) + 1) := hx_mono (Nat.lt_succ_self _)
    have hx2_lt : x (v : ℕ) < x ((v : ℕ) + 1) := hx_mono (Nat.lt_succ_self _)
    rcases hu with ⟨_, h1r⟩ | ⟨h1e, h1ne⟩ | ⟨h1e, _⟩ <;>
    rcases hv with ⟨h2l, _⟩ | ⟨h2e, _⟩ | ⟨h2e, h2ne⟩
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · rcases hfmid j with hL | hR
      · exact h1ne hL
      · exact h2ne hR
    · linarith
    · linarith
    · linarith
  rcases lt_trichotomy (k₁ : ℕ) (k₂ : ℕ) with hlt | heq | hgt
  · exact absurd hlt (hnot_lt h1 h2)
  · exact Fin.ext heq
  · exact absurd hgt (hnot_lt h2 h1)

/-- **Riemann sum error bound for piecewise `C^1` functions** (explicit-bound version):
for `f` piecewise `C^1` on `[a, b]` with `d` interior break points `S`, `0 < M`, uniform mesh
`x_k = a + k h` with `h = (b - a) / M`, and sample points `t_k ∈ [x_k, x_{k+1}]`, if
`|f(x)| ≤ Bf` on `[a, b]` and `|f'(x)| ≤ Bdf` on `(a, b) \ S`, then
`|∫_a^b f(x) dx - ∑_{k=0}^{M-1} f(t_k) h| ≤ (1 / 2) Bdf (b - a)^2 / M + 2 d Bf (b - a) / M`. -/
theorem IsPiecewiseC1On.riemann_sum_error_le {f : ℝ → ℝ} {d M : ℕ} {s : Fin (d + 2) → ℝ}
    (hf : IsPiecewiseC1On f s) (hM : 0 < M)
    {t : Fin M → ℝ}
    (ht : ∀ k : Fin M,
      t k ∈ Icc (s 0 + (k : ℝ) * ((s (Fin.last (d + 1)) - s 0) / M))
                (s 0 + ((k : ℝ) + 1) * ((s (Fin.last (d + 1)) - s 0) / M)))
    {Bf Bdf : ℝ} (hBf0 : 0 ≤ Bf) (hBdf0 : 0 ≤ Bdf)
    (hBf : ∀ x ∈ Icc (s 0) (s (Fin.last (d + 1))), |f x| ≤ Bf)
    (hBdf : ∀ x ∈ Ioo (s 0) (s (Fin.last (d + 1))) \ interiorBreakPoints s, |deriv f x| ≤ Bdf) :
    |(∫ x in s 0..s (Fin.last (d + 1)), f x) -
        ∑ k : Fin M, f (t k) * ((s (Fin.last (d + 1)) - s 0) / M)| ≤
      (1 / 2 : ℝ) * Bdf * (s (Fin.last (d + 1)) - s 0) ^ 2 / M +
      2 * (d : ℝ) * Bf * (s (Fin.last (d + 1)) - s 0) / M := by
  classical
  let a := s 0
  let b := s (Fin.last (d + 1))
  let h := (b - a) / (M : ℝ)
  let x : ℕ → ℝ := fun k ↦ a + (k : ℝ) * h
  have hab : a < b := hf.strictMono (by simp [Fin.lt_def])
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hhpos : 0 < h := div_pos (sub_pos.mpr hab) hMpos
  have hx0 : x 0 = a := by simp [x]
  have hxM : x M = b := by simp only [x, h]; field_simp [hMpos.ne']; ring
  have hx_sub : ∀ k : ℕ, x (k + 1) - x k = h := fun k ↦ by
    simp only [x, Nat.cast_add, Nat.cast_one]; ring
  have hx_mono : StrictMono x := fun u v huv ↦ by
    simp only [x]
    have : (u : ℝ) * h < (v : ℝ) * h := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr huv) hhpos
    linarith
  have hx_mem : ∀ k : ℕ, k ≤ M → x k ∈ Icc a b := fun k hk ↦ by
    have hMh : (M : ℝ) * h = b - a := by simp only [h]; field_simp [hMpos.ne']
    have hle : (k : ℝ) * h ≤ (M : ℝ) * h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hhpos.le
    exact ⟨by simp only [x]; linarith [mul_nonneg (Nat.cast_nonneg k) hhpos.le],
      by simp only [x]; linarith⟩
  have hsub_ab : ∀ k : Fin M, Icc (x k) (x (k + 1)) ⊆ Icc a b := fun k ↦
    Icc_subset_Icc (hx_mem k k.2.le).1 (hx_mem (k + 1) (Nat.succ_le_of_lt k.2)).2
  have hInt_k : ∀ k : ℕ, k < M → IntervalIntegrable f volume (x k) (x (k + 1)) := fun k hk ↦
    hf.intervalIntegrable.mono_set (by
      rw [uIcc_of_le (by linarith [hx_sub k] : x k ≤ x (k + 1)), uIcc_of_le hab.le]
      exact hsub_ab ⟨k, hk⟩)
  have hsplit : ∫ y in a..b, f y = ∑ k : Fin M, ∫ y in x k..x (k + 1), f y := by
    rw [← hx0, ← hxM, ← intervalIntegral.sum_integral_adjacent_intervals hInt_k]
    exact (Fin.sum_univ_eq_sum_range (fun k ↦ ∫ y in x k..x (k + 1), f y) M).symm
  rcases hf.exists_pieces with ⟨g, hgC1, hgOpen, hf0, hflast, hfmid⟩
  let isGood : Fin M → Prop := fun k ↦
    ∃ ℓ : Fin (d + 1), Icc (x k) (x (k + 1)) ⊆ Icc (s ℓ.castSucc) (s ℓ.succ) ∧ f (t k) = g ℓ (t k)
  let badCells : Finset (Fin M) := Finset.univ.filter fun k ↦ ¬ isGood k
  have ht_x : ∀ k : Fin M, t k ∈ Icc (x k) (x (k + 1)) := fun k ↦ by
    simpa only [x, h, a, b, Nat.cast_add, Nat.cast_one] using ht k
  have howns_exists : ∀ k ∈ badCells, ∃ j : Fin d,
      (x k < s j.succ.castSucc ∧ s j.succ.castSucc < x (k + 1)) ∨
      (s j.succ.castSucc = x (k + 1) ∧ f (s j.succ.castSucc) ≠ g j.castSucc (s j.succ.castSucc)) ∨
      (s j.succ.castSucc = x k ∧ f (s j.succ.castSucc) ≠ g j.succ (s j.succ.castSucc)) :=
    fun k hk ↦ exists_badCell_owner hf.strictMono hgOpen hf0 hflast hx_mem
      (fun m ↦ by linarith [hx_sub m]) ht_x (Finset.mem_filter.mp hk).2
  have hbad_card : badCells.card ≤ d := by
    by_cases hd0 : d = 0
    · subst hd0
      have hempty : badCells = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
        rcases howns_exists k hk with ⟨j, _⟩
        exact Fin.elim0 j
      simp [hempty]
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
      choose φ hφ using fun k (hk : k ∈ badCells) ↦ howns_exists k hk
      let ψ : Fin M → Fin d := fun k ↦ if hk : k ∈ badCells then φ k hk else ⟨0, hdpos⟩
      have hcard := Finset.card_le_card_of_injOn (s := badCells)
        (t := (Finset.univ : Finset (Fin d))) ψ (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by
          have hφeq : φ k₁ hk₁ = φ k₂ hk₂ := by
            have h1 : ψ k₁ = φ k₁ hk₁ := dite_eq_left_of_eq_true (eq_true hk₁)
            have h2 : ψ k₂ = φ k₂ hk₂ := dite_eq_left_of_eq_true (eq_true hk₂)
            exact h1.symm.trans (heq.trans h2)
          exact badCell_owner_unique hx_mono hfmid (hφ k₁ hk₁) (hφeq ▸ hφ k₂ hk₂))
      simpa using hcard
  have hcell : ∀ k : Fin M,
      |(∫ y in x k..x (k + 1), f y) - f (t k) * h| ≤
        (1 / 2 : ℝ) * Bdf * h ^ 2 + (if k ∈ badCells then 2 * Bf * h else 0) := fun k ↦ by
    have hxk_lt : x k < x (k + 1) := by linarith [hx_sub k]
    by_cases hk : k ∈ badCells
    · simp only [hk, ↓reduceIte]
      have hcoarse := subinterval_error_coarse hxk_lt.le (ht_x k) (hInt_k k k.2)
        (fun y hy ↦ hBf y (hsub_ab k hy))
      rw [hx_sub k] at hcoarse
      have hnn : 0 ≤ (1 / 2 : ℝ) * Bdf * h ^ 2 := by positivity
      linarith
    · simp only [hk, ↓reduceIte]
      have hgood : isGood k := by
        simpa only [badCells, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hk
      rcases hgood with ⟨ℓ, hsub_ℓ, hft⟩
      have herr := subinterval_error_of_contained_in_piece hxk_lt hsub_ℓ (ht_x k)
        (hgC1 ℓ) (hgOpen ℓ) hft
        (fun y hy ↦ hBdf y (mem_Ioo_diff_of_mem_open_piece hf.strictMono hy)) hBdf0
      rw [hx_sub k] at herr
      linarith
  have hsum_eq : (∫ y in a..b, f y) - ∑ k : Fin M, f (t k) * h =
      ∑ k : Fin M, ((∫ y in x k..x (k + 1), f y) - f (t k) * h) := by
    rw [hsplit, ← Finset.sum_sub_distrib]
  change |(∫ y in a..b, f y) - ∑ k : Fin M, f (t k) * h| ≤ _
  rw [hsum_eq]
  calc |∑ k : Fin M, ((∫ y in x k..x (k + 1), f y) - f (t k) * h)|
      ≤ ∑ k : Fin M, |(∫ y in x k..x (k + 1), f y) - f (t k) * h| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin M, ((1 / 2 : ℝ) * Bdf * h ^ 2 + (if k ∈ badCells then 2 * Bf * h else 0)) :=
          Finset.sum_le_sum fun k _ ↦ hcell k
    _ = (M : ℝ) * ((1 / 2 : ℝ) * Bdf * h ^ 2) + (badCells.card : ℝ) * (2 * Bf * h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) * ((1 / 2 : ℝ) * Bdf * h ^ 2) + (d : ℝ) * (2 * Bf * h) := by
          have hcardR : (badCells.card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hbad_card
          have hnn : 0 ≤ 2 * Bf * h := by positivity
          linarith [mul_le_mul_of_nonneg_right hcardR hnn]
    _ = (1 / 2 : ℝ) * Bdf * (b - a) ^ 2 / (M : ℝ) + 2 * (d : ℝ) * Bf * (b - a) / (M : ℝ) := by
          simp only [h]
          field_simp [hMpos.ne']

/-- **Riemann sum error bound for piecewise `C^1` functions** (exact `sSup` version):
for `f` piecewise `C^1` on `[a, b]` with `d` interior break points `S`,
`|∫_a^b f(x) dx - ∑_{k=0}^{M-1} f(t_k) h| ≤ (1 / 2) ‖f'‖ (b - a)^2 / M + 2 d ‖f‖ (b - a) / M`
where `‖f‖ = sSup {|f(x)| : x ∈ [a, b]}` and `‖f'‖ = sSup {|f'(x)| : x ∈ [a, b] \ S}`. -/
theorem IsPiecewiseC1On.riemann_sum_error_sSup_le {f : ℝ → ℝ} {d M : ℕ} {s : Fin (d + 2) → ℝ}
    (hf : IsPiecewiseC1On f s) (hM : 0 < M)
    {t : Fin M → ℝ}
    (ht : ∀ k : Fin M,
      t k ∈ Icc (s 0 + (k : ℝ) * ((s (Fin.last (d + 1)) - s 0) / M))
                (s 0 + ((k : ℝ) + 1) * ((s (Fin.last (d + 1)) - s 0) / M))) :
    |(∫ x in s 0..s (Fin.last (d + 1)), f x) -
        ∑ k : Fin M, f (t k) * ((s (Fin.last (d + 1)) - s 0) / M)| ≤
      (1 / 2 : ℝ) *
        sSup ((fun x ↦ |deriv f x|) ''
          (Icc (s 0) (s (Fin.last (d + 1))) \ interiorBreakPoints s)) *
        (s (Fin.last (d + 1)) - s 0) ^ 2 / M +
      2 * (d : ℝ) *
        sSup ((fun x ↦ |f x|) '' Icc (s 0) (s (Fin.last (d + 1)))) *
        (s (Fin.last (d + 1)) - s 0) / M := by
  have hab : s 0 < s (Fin.last (d + 1)) := hf.strictMono (by simp [Fin.lt_def])
  have hBf_bdd := hf.bddAbove_norm
  have hBdf_bdd := hf.bddAbove_deriv_norm
  have hBf_nonneg : 0 ≤ sSup ((fun x ↦ |f x|) '' Icc (s 0) (s (Fin.last (d + 1)))) :=
    (abs_nonneg (f (s 0))).trans (le_csSup hBf_bdd ⟨s 0, ⟨le_rfl, hab.le⟩, rfl⟩)
  have hBdf_nonneg : 0 ≤ sSup ((fun x ↦ |deriv f x|) ''
      (Icc (s 0) (s (Fin.last (d + 1))) \ interiorBreakPoints s)) := by
    have h0_not : s 0 ∉ interiorBreakPoints s := by
      rintro ⟨j, hj⟩
      have hlt : s 0 < s j.succ.castSucc := hf.strictMono (by simp [Fin.lt_def])
      linarith
    exact (abs_nonneg (deriv f (s 0))).trans
      (le_csSup hBdf_bdd ⟨s 0, ⟨⟨le_rfl, hab.le⟩, h0_not⟩, rfl⟩)
  exact hf.riemann_sum_error_le hM ht hBf_nonneg hBdf_nonneg
    (fun x hx ↦ le_csSup hBf_bdd ⟨x, hx, rfl⟩)
    (fun x hx ↦ le_csSup hBdf_bdd ⟨x, ⟨Ioo_subset_Icc_self hx.1, hx.2⟩, rfl⟩)

end PiecewiseC1

/-! ### Schur's test in summed-maximum form -/

section SchurSumMax

/-- Sum over rows of the maximum entry modulus in each row:
`R(A) = ∑_{m : Fin N} max_{n : Fin N} ‖A m n‖` (equal to `0` when `N = 0`). -/
noncomputable def sumMaxRow {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ m : Fin N, ((Finset.univ.sup fun n : Fin N ↦ ‖A m n‖₊ : ℝ≥0) : ℝ)

/-- Definitional expansion of `sumMaxRow`. -/
theorem sumMaxRow_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    sumMaxRow A = ∑ m : Fin N, ((Finset.univ.sup fun n : Fin N ↦ ‖A m n‖₊ : ℝ≥0) : ℝ) := rfl

/-- Sum over columns of the maximum entry modulus in each column:
`C(A) = ∑_{n : Fin N} max_{m : Fin N} ‖A m n‖` (equal to `0` when `N = 0`). -/
noncomputable def sumMaxCol {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ n : Fin N, ((Finset.univ.sup fun m : Fin N ↦ ‖A m n‖₊ : ℝ≥0) : ℝ)

/-- Definitional expansion of `sumMaxCol`. -/
theorem sumMaxCol_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    sumMaxCol A = ∑ n : Fin N, ((Finset.univ.sup fun m : Fin N ↦ ‖A m n‖₊ : ℝ≥0) : ℝ) := rfl

/-- `sumMaxRow A` is nonnegative. -/
theorem sumMaxRow_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ sumMaxRow A :=
  Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _

/-- `sumMaxCol A` is nonnegative. -/
theorem sumMaxCol_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ sumMaxCol A :=
  Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _

/-- Every row `ℓ¹` norm of `A` is bounded above by `sumMaxCol A`. -/
theorem rowL1Norm_le_sumMaxCol {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (m : Fin N) :
    Matrix.rowL1Norm A m ≤ sumMaxCol A := by
  rw [Matrix.rowL1Norm_def, sumMaxCol_def]
  exact Finset.sum_le_sum fun n _ ↦
    NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun i : Fin N ↦ ‖A i n‖₊) (Finset.mem_univ m))

/-- Every column `ℓ¹` norm of `A` is bounded above by `sumMaxRow A`. -/
theorem colL1Norm_le_sumMaxRow {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (n : Fin N) :
    Matrix.colL1Norm A n ≤ sumMaxRow A := by
  rw [Matrix.colL1Norm_def, sumMaxRow_def]
  exact Finset.sum_le_sum fun m _ ↦
    NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j : Fin N ↦ ‖A m j‖₊) (Finset.mem_univ n))

/-- **Schur's test in summed-maximum form** (matrix `L2Operator` norm):
`‖A‖ ≤ Real.sqrt (sumMaxCol A * sumMaxRow A)`. -/
theorem l2_opNorm_le_sqrt_sumMaxCol_mul_sumMaxRow {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    ‖A‖ ≤ Real.sqrt (sumMaxCol A * sumMaxRow A) :=
  Matrix.l2_opNorm_le_sqrt_mul_of_rowL1_colL1 A (sumMaxCol_nonneg A) (sumMaxRow_nonneg A)
    (rowL1Norm_le_sumMaxCol A) (colL1Norm_le_sumMaxRow A)

/-- **Schur's test in summed-maximum form** (via `Matrix.toEuclideanCLM`):
`‖Matrix.toEuclideanCLM A‖ ≤ Real.sqrt (sumMaxCol A * sumMaxRow A)`. -/
theorem norm_toEuclideanCLM_le_sqrt_sumMaxCol_mul_sumMaxRow {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ≤ Real.sqrt (sumMaxCol A * sumMaxRow A) :=
  l2_opNorm_le_sqrt_sumMaxCol_mul_sumMaxRow A

/-- Vector form of Schur's test in summed-maximum form (via `Matrix.toEuclideanLin`):
`‖Matrix.toEuclideanLin A x‖ ≤ Real.sqrt (sumMaxCol A * sumMaxRow A) * ‖x‖`. -/
theorem norm_toEuclideanLin_le_sqrt_sumMaxCol_mul_sumMaxRow {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) :
    ‖Matrix.toEuclideanLin A x‖ ≤ Real.sqrt (sumMaxCol A * sumMaxRow A) * ‖x‖ :=
  Matrix.norm_toEuclideanLin_le_sqrt_mul_of_rowL1_colL1 A (sumMaxCol_nonneg A) (sumMaxRow_nonneg A)
    (rowL1Norm_le_sumMaxCol A) (colL1Norm_le_sumMaxRow A) x

private theorem sum_fin_val_le (N : ℕ) :
    ∑ k : Fin N, ((N : ℝ) + (k : ℝ)) ≤ (3 / 2 : ℝ) * (N : ℝ) ^ 2 := by
  have h1 : ∑ k : Fin N, (k : ℝ) = ((N : ℝ) * ((N : ℝ) - 1)) / 2 := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
      rw [ih]
      ring
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, h1]
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

/-- Consequence of Schur's test used in the collocation error estimates: if
`‖B k ℓ‖ ≤ K * ((k : ℝ) + (ℓ : ℝ) + 1)` for all `k, ℓ : Fin N` with `0 ≤ K`, then
`‖B‖ ≤ (3 / 2) * K * N ^ 2`. -/
theorem l2_opNorm_le_three_halves_mul_sq_of_entry_le {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ)
    {K : ℝ} (hK : 0 ≤ K) (hB : ∀ k ℓ : Fin N, ‖B k ℓ‖ ≤ K * ((k : ℝ) + (ℓ : ℝ) + 1)) :
    ‖B‖ ≤ (3 / 2 : ℝ) * K * (N : ℝ) ^ 2 := by
  have hrow_max : ∀ m : Fin N,
      ((Finset.univ.sup fun n : Fin N ↦ ‖B m n‖₊ : ℝ≥0) : ℝ) ≤ K * ((N : ℝ) + (m : ℝ)) := by
    intro m
    have hnn : 0 ≤ K * ((N : ℝ) + (m : ℝ)) := by positivity
    have hsup : (Finset.univ.sup fun n : Fin N ↦ ‖B m n‖₊) ≤
        (⟨K * ((N : ℝ) + (m : ℝ)), hnn⟩ : ℝ≥0) := Finset.sup_le fun n _ ↦ by
      change ‖B m n‖ ≤ K * ((N : ℝ) + (m : ℝ))
      have hn1 : (n : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt n.2
      exact (hB m n).trans (mul_le_mul_of_nonneg_left (by linarith) hK)
    exact NNReal.coe_le_coe.mpr hsup
  have hcol_max : ∀ n : Fin N,
      ((Finset.univ.sup fun m : Fin N ↦ ‖B m n‖₊ : ℝ≥0) : ℝ) ≤ K * ((N : ℝ) + (n : ℝ)) := by
    intro n
    have hnn : 0 ≤ K * ((N : ℝ) + (n : ℝ)) := by positivity
    have hsup : (Finset.univ.sup fun m : Fin N ↦ ‖B m n‖₊) ≤
        (⟨K * ((N : ℝ) + (n : ℝ)), hnn⟩ : ℝ≥0) := Finset.sup_le fun m _ ↦ by
      change ‖B m n‖ ≤ K * ((N : ℝ) + (n : ℝ))
      have hm1 : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt m.2
      exact (hB m n).trans (mul_le_mul_of_nonneg_left (by linarith) hK)
    exact NNReal.coe_le_coe.mpr hsup
  have hR : sumMaxRow B ≤ (3 / 2 : ℝ) * K * (N : ℝ) ^ 2 := by
    calc sumMaxRow B
        ≤ ∑ m : Fin N, K * ((N : ℝ) + (m : ℝ)) := Finset.sum_le_sum fun m _ ↦ hrow_max m
      _ = K * ∑ m : Fin N, ((N : ℝ) + (m : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ K * ((3 / 2 : ℝ) * (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (sum_fin_val_le N) hK
      _ = (3 / 2 : ℝ) * K * (N : ℝ) ^ 2 := by ring
  have hC : sumMaxCol B ≤ (3 / 2 : ℝ) * K * (N : ℝ) ^ 2 := by
    calc sumMaxCol B
        ≤ ∑ n : Fin N, K * ((N : ℝ) + (n : ℝ)) := Finset.sum_le_sum fun n _ ↦ hcol_max n
      _ = K * ∑ n : Fin N, ((N : ℝ) + (n : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ K * ((3 / 2 : ℝ) * (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (sum_fin_val_le N) hK
      _ = (3 / 2 : ℝ) * K * (N : ℝ) ^ 2 := by ring
  have hbound_nn : 0 ≤ (3 / 2 : ℝ) * K * (N : ℝ) ^ 2 := by positivity
  calc ‖B‖
      ≤ Real.sqrt (sumMaxCol B * sumMaxRow B) := l2_opNorm_le_sqrt_sumMaxCol_mul_sumMaxRow B
    _ ≤ Real.sqrt (((3 / 2 : ℝ) * K * (N : ℝ) ^ 2) * ((3 / 2 : ℝ) * K * (N : ℝ) ^ 2)) :=
        Real.sqrt_le_sqrt (mul_le_mul hC hR (sumMaxRow_nonneg B) hbound_nn)
    _ = (3 / 2 : ℝ) * K * (N : ℝ) ^ 2 := Real.sqrt_mul_self hbound_nn

/-- Continuous linear map form of `l2_opNorm_le_three_halves_mul_sq_of_entry_le`. -/
theorem norm_toEuclideanCLM_le_three_halves_mul_sq_of_entry_le {N : ℕ}
    (B : Matrix (Fin N) (Fin N) ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ k ℓ : Fin N, ‖B k ℓ‖ ≤ K * ((k : ℝ) + (ℓ : ℝ) + 1)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ (3 / 2 : ℝ) * K * (N : ℝ) ^ 2 :=
  l2_opNorm_le_three_halves_mul_sq_of_entry_le B hK hB

end SchurSumMax

/-! ### Collocation error bounds for `H_N` and `G_N` -/

section CollocationBounds

private theorem riemann_sum_equidistant_eq (f : ℝ → ℝ) {M : ℕ} (hM : 0 < M) (δ : ℝ) :
    ((1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, f x) -
      ((M : ℝ)⁻¹ * ∑ m : Fin M, f (equidistantNode M δ m)) =
    (1 / 2 : ℝ) *
      ((∫ x in (-1 : ℝ)..1, f x) -
        ∑ m : Fin M, f (equidistantNode M δ m) * (((1 : ℝ) - (-1 : ℝ)) / (M : ℝ))) := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [← Finset.sum_mul]
  field_simp [hMne]
  ring

private theorem equidistantNode_mem_mesh_cell {M : ℕ} {δ : ℝ} (hM : 0 < M) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 2 / (M : ℝ)) (m : Fin M) :
    equidistantNode M δ m ∈
      Icc ((-1 : ℝ) + (m : ℝ) * (((1 : ℝ) - (-1 : ℝ)) / (M : ℝ)))
          ((-1 : ℝ) + ((m : ℝ) + 1) * (((1 : ℝ) - (-1 : ℝ)) / (M : ℝ))) := by
  have hsub := equidistantNode_mem_subinterval hM hδ0 hδ1 m
  have h1 : (-1 : ℝ) + 2 * (m : ℝ) / (M : ℝ) =
      (-1 : ℝ) + (m : ℝ) * (((1 : ℝ) - (-1 : ℝ)) / (M : ℝ)) := by ring
  have h2 : (-1 : ℝ) + 2 * ((m : ℝ) + 1) / (M : ℝ) =
      (-1 : ℝ) + ((m : ℝ) + 1) * (((1 : ℝ) - (-1 : ℝ)) / (M : ℝ)) := by ring
  rwa [← h1, ← h2]

/-- Entrywise collocation error bound for the monomial Gram matrix:
`‖(\hat H_N - \hat H_N^{(M)})_{kℓ}‖ ≤ (k + ℓ) / M`. -/
theorem edmdHMat_sub_edmdHMatFinite_entry_le {N M : ℕ} {δ : ℝ} (hM : 0 < M) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 2 / (M : ℝ)) (k ℓ : Fin N) :
    ‖(edmdHMat N - edmdHMatFinite N M δ) k ℓ‖ ≤ ((k : ℝ) + (ℓ : ℝ)) / (M : ℝ) := by
  let f : ℝ → ℝ := fun x ↦ x ^ (k : ℕ) * x ^ (ℓ : ℕ)
  have hcast : (edmdHMat N - edmdHMatFinite N M δ) k ℓ =
      (((1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, f x) -
        ((M : ℝ)⁻¹ * ∑ m : Fin M, f (equidistantNode M δ m)) : ℝ) := by
    simp only [Matrix.sub_apply, edmdHMat_apply, edmdHInf_def, edmdHMatFinite_apply, f]
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, riemann_sum_equidistant_eq f hM δ, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  have hfC1 : IsPiecewiseC1On f (![-1, 1] : Fin 2 → ℝ) :=
    isPiecewiseC1On_of_contDiffOn (by norm_num)
      ((contDiff_id.pow (k : ℕ)).mul (contDiff_id.pow (ℓ : ℕ))).contDiffOn
  have hBf : ∀ x ∈ Icc (-1 : ℝ) 1, |f x| ≤ 1 := fun x hx ↦ by
    have hx1 : |x| ≤ 1 := abs_le.mpr hx
    calc |f x| = |x| ^ (k : ℕ) * |x| ^ (ℓ : ℕ) := by simp [f, abs_mul, abs_pow]
      _ ≤ 1 ^ (k : ℕ) * 1 ^ (ℓ : ℕ) :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hx1 _)
            (pow_le_pow_left₀ (abs_nonneg x) hx1 _) (by positivity) (by positivity)
      _ = 1 := by simp
  have hBdf : ∀ x ∈ Ioo (-1 : ℝ) 1 \ interiorBreakPoints (![-1, 1] : Fin 2 → ℝ),
      |deriv f x| ≤ (k : ℝ) + (ℓ : ℝ) := fun x hx ↦ by
    have hx1 : |x| ≤ 1 := abs_le.mpr ⟨hx.1.1.le, hx.1.2.le⟩
    have hfeq : f = fun y : ℝ ↦ y ^ ((k : ℕ) + (ℓ : ℕ)) := by ext y; simp [f, pow_add]
    rw [hfeq]
    have hd : deriv (fun y : ℝ ↦ y ^ ((k : ℕ) + (ℓ : ℕ))) x =
        (((k : ℕ) + (ℓ : ℕ) : ℕ) : ℝ) * x ^ ((k : ℕ) + (ℓ : ℕ) - 1) :=
      (hasDerivAt_pow ((k : ℕ) + (ℓ : ℕ)) x).deriv
    rw [hd, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, Nat.cast_add]
    calc ((k : ℝ) + (ℓ : ℝ)) * |x| ^ ((k : ℕ) + (ℓ : ℕ) - 1)
        ≤ ((k : ℝ) + (ℓ : ℝ)) * 1 ^ ((k : ℕ) + (ℓ : ℕ) - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx1 _) (by positivity)
      _ = (k : ℝ) + (ℓ : ℝ) := by simp
  have hs0 : (![-1, 1] : Fin 2 → ℝ) 0 = -1 := rfl
  have hslast : (![-1, 1] : Fin 2 → ℝ) (Fin.last 1) = 1 := rfl
  have herr := hfC1.riemann_sum_error_le hM
    (by simpa [hs0, hslast] using equidistantNode_mem_mesh_cell hM hδ0 hδ1)
    zero_le_one (by positivity : (0 : ℝ) ≤ (k : ℝ) + (ℓ : ℝ))
    (by simpa [hs0, hslast] using hBf) (by simpa [hs0, hslast] using hBdf)
  rw [hs0, hslast] at herr
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero] at herr
  have hbound : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ((k : ℝ) + (ℓ : ℝ)) * ((1 : ℝ) - -1) ^ 2 / (M : ℝ)) =
      ((k : ℝ) + (ℓ : ℝ)) / (M : ℝ) := by ring
  linarith

/-- Euclidean spectral-norm collocation error bound for `\hat H_N - \hat H_N^{(M)}`
(`L2Operator` norm): `‖\hat H_N - \hat H_N^{(M)}‖ ≤ (3 / 2) N^2 / M`. -/
theorem edmdHMat_sub_edmdHMatFinite_l2_opNorm_le {N M : ℕ} {δ : ℝ} (hM : 0 < M) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 2 / (M : ℝ)) :
    ‖edmdHMat N - edmdHMatFinite N M δ‖ ≤ (3 / 2 : ℝ) * (N : ℝ) ^ 2 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hK : 0 ≤ ((M : ℝ)⁻¹) := inv_nonneg.mpr hMpos.le
  have hentry : ∀ k ℓ : Fin N,
      ‖(edmdHMat N - edmdHMatFinite N M δ) k ℓ‖ ≤ (M : ℝ)⁻¹ * ((k : ℝ) + (ℓ : ℝ) + 1) := by
    intro k ℓ
    have h1 := edmdHMat_sub_edmdHMatFinite_entry_le (N := N) hM hδ0 hδ1 k ℓ
    have h2 : ((k : ℝ) + (ℓ : ℝ)) / (M : ℝ) ≤ ((k : ℝ) + (ℓ : ℝ) + 1) / (M : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hMpos.le
    exact h1.trans (h2.trans_eq (by rw [div_eq_inv_mul]))
  calc ‖edmdHMat N - edmdHMatFinite N M δ‖
      ≤ (3 / 2 : ℝ) * (M : ℝ)⁻¹ * (N : ℝ) ^ 2 :=
        l2_opNorm_le_three_halves_mul_sq_of_entry_le _ hK hentry
    _ = (3 / 2 : ℝ) * (N : ℝ) ^ 2 / (M : ℝ) := by ring

/-- Euclidean operator-norm collocation error bound for `\hat H_N - \hat H_N^{(M)}`
(via `Matrix.toEuclideanCLM`). -/
theorem edmdHMat_sub_edmdHMatFinite_opNorm_le {N M : ℕ} {δ : ℝ} (hM : 0 < M) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 2 / (M : ℝ)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (edmdHMat N - edmdHMatFinite N M δ)‖ ≤
      (3 / 2 : ℝ) * (N : ℝ) ^ 2 / (M : ℝ) :=
  edmdHMat_sub_edmdHMatFinite_l2_opNorm_le hM hδ0 hδ1

private theorem branch_partition_endpoints {d : ℕ} {pts : Fin (d + 1) → ℝ} (hd : 1 ≤ d)
    (hpts0 : pts 0 = -1) (hptslast : pts (Fin.last d) = 1) :
    pts ((0 : Fin ((d - 1) + 2)).cast (by omega)) = -1 ∧
    pts ((Fin.last ((d - 1) + 1)).cast (by omega)) = 1 := by
  have hlast_eq : (Fin.last ((d - 1) + 1)).cast (by omega : (d - 1) + 2 = d + 1) = Fin.last d :=
    Fin.ext (by simp [Fin.val_last])
  exact ⟨by simpa using hpts0, by simpa [hlast_eq] using hptslast⟩

private theorem bddAbove_deriv_norm_Ioo_branch {T : ℝ → ℝ} {d : ℕ} {pts : Fin (d + 1) → ℝ}
    (hd : 1 ≤ d) (hpts0 : pts 0 = -1) (hptslast : pts (Fin.last d) = 1)
    (hT : IsPiecewiseC1On T (d := d - 1) (fun i : Fin ((d - 1) + 2) ↦ pts (i.cast (by omega)))) :
    BddAbove ((fun x ↦ |deriv T x|) ''
      (Ioo (-1 : ℝ) 1 \
        interiorBreakPoints (d := d - 1)
          (fun i : Fin ((d - 1) + 2) ↦ pts (i.cast (by omega))))) := by
  rcases branch_partition_endpoints hd hpts0 hptslast with ⟨hs0, hslast⟩
  have h := hT.bddAbove_deriv_norm_Ioo
  rwa [hs0, hslast] at h

/-- If a piecewise `C^1` map `T : ℝ → ℝ` on `[-1, 1]` has a branch whose `C^1` extension maps
`[p, q] ⊆ [-1, 1]` onto `[-1, 1]` (as for any full-branch interval map), then
`1 ≤ sSup {|T'(x)| : x ∈ (-1, 1) \ S}` follows from the Mean Value Theorem. -/
theorem one_le_sSup_deriv_of_surjOn_branch {T : ℝ → ℝ} {d : ℕ} {pts : Fin (d + 1) → ℝ}
    (hd : 1 ≤ d) (hpts0 : pts 0 = -1) (hptslast : pts (Fin.last d) = 1)
    (hT : IsPiecewiseC1On T (d := d - 1) (fun i : Fin ((d - 1) + 2) ↦ pts (i.cast (by omega))))
    (hfull : ∀ ℓ : Fin d, ∃ g : ℝ → ℝ,
      ContDiffOn ℝ 1 g (Icc (pts ℓ.castSucc) (pts ℓ.succ)) ∧
      (∀ x ∈ Ioo (pts ℓ.castSucc) (pts ℓ.succ), T x = g x) ∧
      Icc (-1 : ℝ) 1 ⊆ g '' Icc (pts ℓ.castSucc) (pts ℓ.succ)) :
    1 ≤ sSup ((fun x ↦ |deriv T x|) ''
      (Ioo (-1 : ℝ) 1 \
        interiorBreakPoints (d := d - 1)
          (fun i : Fin ((d - 1) + 2) ↦ pts (i.cast (by omega))))) := by
  let s : Fin ((d - 1) + 2) → ℝ := fun i ↦ pts (i.cast (by omega))
  have hbdd := bddAbove_deriv_norm_Ioo_branch hd hpts0 hptslast hT
  rcases branch_partition_endpoints hd hpts0 hptslast with ⟨hs0, hslast⟩
  let ℓ0 : Fin d := ⟨0, hd⟩
  rcases hfull ℓ0 with ⟨g, hgC1, hgOpen, hsurj⟩
  rcases hsurj ⟨le_rfl, by norm_num⟩ with ⟨u, hu, hgu⟩
  rcases hsurj ⟨by norm_num, le_rfl⟩ with ⟨v, hv, hgv⟩
  have hne : u ≠ v := fun heq ↦ by subst heq; linarith
  have hp_ge : -1 ≤ pts ℓ0.castSucc := by
    rw [← hs0]
    exact hT.strictMono.monotone (Fin.zero_le (ℓ0.castSucc.cast (by omega)))
  have hq_le : pts ℓ0.succ ≤ 1 := by
    rw [← hslast]
    exact hT.strictMono.monotone (Fin.le_last (ℓ0.succ.cast (by omega)))
  have hderiv_exists : ∃ c ∈ Ioo (pts ℓ0.castSucc) (pts ℓ0.succ), 1 ≤ |deriv T c| := by
    have hcase : ∀ a b : ℝ, a < b → a ∈ Icc (pts ℓ0.castSucc) (pts ℓ0.succ) →
        b ∈ Icc (pts ℓ0.castSucc) (pts ℓ0.succ) → |g b - g a| = 2 →
        ∃ c ∈ Ioo (pts ℓ0.castSucc) (pts ℓ0.succ), 1 ≤ |deriv T c| := by
      intro a b hab ha hb hgap
      have hcont : ContinuousOn g (Icc a b) := hgC1.continuousOn.mono (Icc_subset_Icc ha.1 hb.2)
      have hdiff : DifferentiableOn ℝ g (Ioo a b) := fun y hy ↦ by
        have hypq : y ∈ Ioo (pts ℓ0.castSucc) (pts ℓ0.succ) :=
          ⟨lt_of_le_of_lt ha.1 hy.1, lt_of_lt_of_le hy.2 hb.2⟩
        exact (((hgC1 y ⟨hypq.1.le, hypq.2.le⟩).differentiableWithinAt one_ne_zero).differentiableAt
          (Icc_mem_nhds hypq.1 hypq.2)).differentiableWithinAt
      rcases exists_deriv_eq_slope g hab hcont hdiff with ⟨c, hc, hce⟩
      have hcpq : c ∈ Ioo (pts ℓ0.castSucc) (pts ℓ0.succ) :=
        ⟨lt_of_le_of_lt ha.1 hc.1, lt_of_lt_of_le hc.2 hb.2⟩
      have hTg : T =ᶠ[nhds c] g :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, Ioo_mem_nhds hcpq.1 hcpq.2, hgOpen⟩
      refine ⟨c, hcpq, ?_⟩
      rw [hTg.deriv_eq, hce, abs_div, hgap, abs_of_pos (sub_pos.mpr hab),
        one_le_div (sub_pos.mpr hab)]
      linarith [ha.1, hb.2]
    rcases lt_or_gt_of_ne hne with huv | hvu
    · exact hcase u v huv hu hv (by rw [hgu, hgv]; norm_num)
    · exact hcase v u hvu hv hu (by rw [hgu, hgv]; norm_num)
  rcases hderiv_exists with ⟨c, hc, hc1⟩
  have hc_mem : c ∈ Ioo (-1 : ℝ) 1 \ interiorBreakPoints s := by
    refine ⟨⟨lt_of_le_of_lt hp_ge hc.1, lt_of_lt_of_le hc.2 hq_le⟩, ?_⟩
    rintro ⟨j, hj⟩
    dsimp only at hj
    have hlt1 : s (ℓ0.castSucc.cast (by omega)) < s j.succ.castSucc := by
      change pts ℓ0.castSucc < s j.succ.castSucc
      rw [hj]; exact hc.1
    have hlt2 : s j.succ.castSucc < s (ℓ0.succ.cast (by omega)) := by
      change s j.succ.castSucc < pts ℓ0.succ
      rw [hj]; exact hc.2
    have h1 := hT.strictMono.lt_iff_lt.mp hlt1
    have h2 := hT.strictMono.lt_iff_lt.mp hlt2
    simp only [Fin.lt_def, Fin.val_cast, Fin.val_castSucc, Fin.val_succ, ℓ0] at h1 h2
    omega
  exact hc1.trans (le_csSup hbdd ⟨c, hc_mem, rfl⟩)

/-- Entrywise collocation error bound for the cross-correlation matrix `\hat G_N - \hat G_N^{(M)}`:
for a piecewise `C^1` map `T : [-1, 1] → [-1, 1]` with `d ≥ 1` branches (`d - 1` interior critical
points) and derivative bound `DT ≥ 1` on `(-1, 1) \ S`,
`‖(\hat G_N - \hat G_N^{(M)})_{kℓ}‖ ≤ max DT (2 * (d - 1)) * (k + ℓ + 1) / M`. -/
theorem edmdGMat_sub_edmdGMatFinite_entry_le {T : ℝ → ℝ} {d N M : ℕ} {δ DT : ℝ}
    {pts : Fin (d + 1) → ℝ} (hd : 1 ≤ d) (hM : 0 < M) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 2 / (M : ℝ))
    (hpts0 : pts 0 = -1) (hptslast : pts (Fin.last d) = 1)
    (hT : IsPiecewiseC1On T (d := d - 1) (fun i : Fin ((d - 1) + 2) ↦ pts (i.cast (by omega))))
    (hMaps : MapsTo T (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1))
    (hDT1 : 1 ≤ DT)
    (hDT : ∀ x ∈ Ioo (-1 : ℝ) 1 \
      interiorBreakPoints (d := d - 1) (fun i : Fin ((d - 1) + 2) ↦ pts (i.cast (by omega))),
      |deriv T x| ≤ DT)
    (k ℓ : Fin N) :
    ‖(edmdGMat T N - edmdGMatFinite T N M δ) k ℓ‖ ≤
      max DT (2 * ((d : ℝ) - 1)) * ((k : ℝ) + (ℓ : ℝ) + 1) / (M : ℝ) := by
  let s : Fin ((d - 1) + 2) → ℝ := fun i ↦ pts (i.cast (by omega))
  have hs0 : s 0 = -1 := (branch_partition_endpoints hd hpts0 hptslast).1
  have hslast : s (Fin.last ((d - 1) + 1)) = 1 := (branch_partition_endpoints hd hpts0 hptslast).2
  let f : ℝ → ℝ := fun x ↦ (T x) ^ (k : ℕ) * x ^ (ℓ : ℕ)
  have hcast : (edmdGMat T N - edmdGMatFinite T N M δ) k ℓ =
      (((1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, f x) -
        ((M : ℝ)⁻¹ * ∑ m : Fin M, f (equidistantNode M δ m)) : ℝ) := by
    simp only [Matrix.sub_apply, edmdGMat_apply, edmdGInf_def, edmdGMatFinite_apply, f]
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, riemann_sum_equidistant_eq f hM δ, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  have hfC1 : IsPiecewiseC1On f s :=
    (hT.pow (k : ℕ)).mul_contDiffOn (contDiff_id.pow (ℓ : ℕ)).contDiffOn
  have hBf : ∀ x ∈ Icc (s 0) (s (Fin.last ((d - 1) + 1))), |f x| ≤ 1 := by
    rw [hs0, hslast]
    intro x hx
    have hx1 : |x| ≤ 1 := abs_le.mpr hx
    have hTx1 : |T x| ≤ 1 := abs_le.mpr (hMaps hx)
    calc |f x| = |T x| ^ (k : ℕ) * |x| ^ (ℓ : ℕ) := by simp [f, abs_mul, abs_pow]
      _ ≤ 1 ^ (k : ℕ) * 1 ^ (ℓ : ℕ) :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hTx1 _)
            (pow_le_pow_left₀ (abs_nonneg _) hx1 _) (by positivity) (by positivity)
      _ = 1 := by simp
  have hDT0 : 0 ≤ DT := le_trans zero_le_one hDT1
  have hBdf : ∀ x ∈ Ioo (s 0) (s (Fin.last ((d - 1) + 1))) \ interiorBreakPoints s,
      |deriv f x| ≤ ((k : ℝ) + (ℓ : ℝ)) * DT := by
    intro x hx
    have hxIoo : x ∈ Ioo (-1 : ℝ) 1 := by simpa [hs0, hslast] using hx.1
    have hxIcc : x ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hxIoo
    have hx1 : |x| ≤ 1 := abs_le.mpr hxIcc
    have hTx1 : |T x| ≤ 1 := abs_le.mpr (hMaps hxIcc)
    have hDTx : |deriv T x| ≤ DT := hDT x ⟨hxIoo, hx.2⟩
    have hDiffT : DifferentiableAt ℝ T x := hT.differentiableAt_of_mem_Ioo_diff hx
    have hd1 : HasDerivAt (fun y : ℝ ↦ (T y) ^ (k : ℕ))
        (((k : ℕ) : ℝ) * (T x) ^ ((k : ℕ) - 1) * deriv T x) x :=
      (hDiffT.hasDerivAt).pow (k : ℕ)
    have hd2 : HasDerivAt (fun y : ℝ ↦ y ^ (ℓ : ℕ))
        (((ℓ : ℕ) : ℝ) * x ^ ((ℓ : ℕ) - 1)) x :=
      hasDerivAt_pow (ℓ : ℕ) x
    have hdf : deriv f x =
        (((k : ℕ) : ℝ) * (T x) ^ ((k : ℕ) - 1) * deriv T x) * x ^ (ℓ : ℕ) +
        (T x) ^ (k : ℕ) * (((ℓ : ℕ) : ℝ) * x ^ ((ℓ : ℕ) - 1)) :=
      (hd1.mul hd2).deriv
    rw [hdf]
    have hterm1 : |(((k : ℕ) : ℝ) * (T x) ^ ((k : ℕ) - 1) * deriv T x) * x ^ (ℓ : ℕ)| ≤
        (k : ℝ) * DT := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_pow]
      have hp1 : |T x| ^ ((k : ℕ) - 1) ≤ 1 :=
        (pow_le_pow_left₀ (abs_nonneg _) hTx1 _).trans_eq (one_pow _)
      have hp2 : |x| ^ (ℓ : ℕ) ≤ 1 :=
        (pow_le_pow_left₀ (abs_nonneg _) hx1 _).trans_eq (one_pow _)
      have h12 : (k : ℝ) * |T x| ^ ((k : ℕ) - 1) ≤ (k : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg _)
      have h123 : (k : ℝ) * |T x| ^ ((k : ℕ) - 1) * |deriv T x| ≤ (k : ℝ) * 1 * DT :=
        mul_le_mul h12 hDTx (abs_nonneg _) (by positivity)
      calc (k : ℝ) * |T x| ^ ((k : ℕ) - 1) * |deriv T x| * |x| ^ (ℓ : ℕ)
          ≤ (k : ℝ) * 1 * DT * 1 := mul_le_mul h123 hp2 (by positivity) (by positivity)
        _ = (k : ℝ) * DT := by ring
    have hterm2 : |(T x) ^ (k : ℕ) * (((ℓ : ℕ) : ℝ) * x ^ ((ℓ : ℕ) - 1))| ≤ (ℓ : ℝ) := by
      have hℓabs : |((ℓ : ℕ) : ℝ)| = (ℓ : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      rw [abs_mul, abs_mul, abs_pow, hℓabs, abs_pow]
      have hp1 : |T x| ^ (k : ℕ) ≤ 1 :=
        (pow_le_pow_left₀ (abs_nonneg _) hTx1 _).trans_eq (one_pow _)
      have hp2 : |x| ^ ((ℓ : ℕ) - 1) ≤ 1 :=
        (pow_le_pow_left₀ (abs_nonneg _) hx1 _).trans_eq (one_pow _)
      calc |T x| ^ (k : ℕ) * ((ℓ : ℝ) * |x| ^ ((ℓ : ℕ) - 1))
          ≤ 1 * ((ℓ : ℝ) * 1) :=
            mul_le_mul hp1 (mul_le_mul_of_nonneg_left hp2 (Nat.cast_nonneg _))
              (by positivity) zero_le_one
        _ = (ℓ : ℝ) := by ring
    have hℓDT : (ℓ : ℝ) ≤ (ℓ : ℝ) * DT := by
      have hℓ0 : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg (ℓ : ℕ)
      nlinarith
    calc |(((k : ℕ) : ℝ) * (T x) ^ ((k : ℕ) - 1) * deriv T x) * x ^ (ℓ : ℕ) +
            (T x) ^ (k : ℕ) * (((ℓ : ℕ) : ℝ) * x ^ ((ℓ : ℕ) - 1))|
        ≤ |(((k : ℕ) : ℝ) * (T x) ^ ((k : ℕ) - 1) * deriv T x) * x ^ (ℓ : ℕ)| +
            |(T x) ^ (k : ℕ) * (((ℓ : ℕ) : ℝ) * x ^ ((ℓ : ℕ) - 1))| := abs_add_le _ _
      _ ≤ (k : ℝ) * DT + (ℓ : ℝ) := add_le_add hterm1 hterm2
      _ ≤ (k : ℝ) * DT + (ℓ : ℝ) * DT := by linarith
      _ = ((k : ℝ) + (ℓ : ℝ)) * DT := by ring
  have herr := hfC1.riemann_sum_error_le hM
    (by simpa [hs0, hslast] using equidistantNode_mem_mesh_cell hM hδ0 hδ1)
    zero_le_one (by positivity) hBf hBdf
  rw [hs0, hslast] at herr
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
  rw [hd_cast] at herr
  have hleft : (1 / 2 : ℝ) *
      ((1 / 2 : ℝ) * (((k : ℝ) + (ℓ : ℝ)) * DT) * ((1 : ℝ) - -1) ^ 2 / (M : ℝ) +
       2 * ((d : ℝ) - 1) * 1 * ((1 : ℝ) - -1) / (M : ℝ)) =
      (DT * ((k : ℝ) + (ℓ : ℝ)) + 2 * ((d : ℝ) - 1)) / (M : ℝ) := by ring
  have hmax1 : DT ≤ max DT (2 * ((d : ℝ) - 1)) := le_max_left _ _
  have hmax2 : 2 * ((d : ℝ) - 1) ≤ max DT (2 * ((d : ℝ) - 1)) := le_max_right _ _
  have hnum : DT * ((k : ℝ) + (ℓ : ℝ)) + 2 * ((d : ℝ) - 1) ≤
      max DT (2 * ((d : ℝ) - 1)) * ((k : ℝ) + (ℓ : ℝ) + 1) := by
    have hkl : 0 ≤ (k : ℝ) + (ℓ : ℝ) := by positivity
    nlinarith
  have hdiv : (DT * ((k : ℝ) + (ℓ : ℝ)) + 2 * ((d : ℝ) - 1)) / (M : ℝ) ≤
      max DT (2 * ((d : ℝ) - 1)) * ((k : ℝ) + (ℓ : ℝ) + 1) / (M : ℝ) :=
    div_le_div_of_nonneg_right hnum hMpos.le
  linarith [mul_le_mul_of_nonneg_left herr (by positivity : (0 : ℝ) ≤ 1 / 2)]

/-- Euclidean spectral-norm collocation error bound for `\hat G_N - \hat G_N^{(M)}`
(`L2Operator` norm):
`‖\hat G_N - \hat G_N^{(M)}‖ ≤ (3 / 2) * max DT (2 * (d - 1)) * N^2 / M`. -/
theorem edmdGMat_sub_edmdGMatFinite_l2_opNorm_le {T : ℝ → ℝ} {d N M : ℕ} {δ DT : ℝ}
    {pts : Fin (d + 1) → ℝ} (hd : 1 ≤ d) (hM : 0 < M) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 2 / (M : ℝ))
    (hpts0 : pts 0 = -1) (hptslast : pts (Fin.last d) = 1)
    (hT : IsPiecewiseC1On T (d := d - 1) (fun i : Fin ((d - 1) + 2) ↦ pts (i.cast (by omega))))
    (hMaps : MapsTo T (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1))
    (hDT1 : 1 ≤ DT)
    (hDT : ∀ x ∈ Ioo (-1 : ℝ) 1 \
      interiorBreakPoints (d := d - 1) (fun i : Fin ((d - 1) + 2) ↦ pts (i.cast (by omega))),
      |deriv T x| ≤ DT) :
    ‖edmdGMat T N - edmdGMatFinite T N M δ‖ ≤
      (3 / 2 : ℝ) * max DT (2 * ((d : ℝ) - 1)) * (N : ℝ) ^ 2 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hK : 0 ≤ max DT (2 * ((d : ℝ) - 1)) / (M : ℝ) :=
    div_nonneg (le_trans (le_trans zero_le_one hDT1) (le_max_left _ _)) hMpos.le
  have hentry : ∀ k ℓ : Fin N,
      ‖(edmdGMat T N - edmdGMatFinite T N M δ) k ℓ‖ ≤
        (max DT (2 * ((d : ℝ) - 1)) / (M : ℝ)) * ((k : ℝ) + (ℓ : ℝ) + 1) := fun k ℓ ↦
    (edmdGMat_sub_edmdGMatFinite_entry_le (N := N) hd hM hδ0 hδ1 hpts0 hptslast hT
      hMaps hDT1 hDT k ℓ).trans_eq (by ring)
  calc ‖edmdGMat T N - edmdGMatFinite T N M δ‖
      ≤ (3 / 2 : ℝ) * (max DT (2 * ((d : ℝ) - 1)) / (M : ℝ)) * (N : ℝ) ^ 2 :=
        l2_opNorm_le_three_halves_mul_sq_of_entry_le _ hK hentry
    _ = (3 / 2 : ℝ) * max DT (2 * ((d : ℝ) - 1)) * (N : ℝ) ^ 2 / (M : ℝ) := by ring

/-- Euclidean operator-norm collocation error bound for `\hat G_N - \hat G_N^{(M)}`
(via `Matrix.toEuclideanCLM`). -/
theorem edmdGMat_sub_edmdGMatFinite_opNorm_le {T : ℝ → ℝ} {d N M : ℕ} {δ DT : ℝ}
    {pts : Fin (d + 1) → ℝ} (hd : 1 ≤ d) (hM : 0 < M) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 2 / (M : ℝ))
    (hpts0 : pts 0 = -1) (hptslast : pts (Fin.last d) = 1)
    (hT : IsPiecewiseC1On T (d := d - 1) (fun i : Fin ((d - 1) + 2) ↦ pts (i.cast (by omega))))
    (hMaps : MapsTo T (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1))
    (hDT1 : 1 ≤ DT)
    (hDT : ∀ x ∈ Ioo (-1 : ℝ) 1 \
      interiorBreakPoints (d := d - 1) (fun i : Fin ((d - 1) + 2) ↦ pts (i.cast (by omega))),
      |deriv T x| ≤ DT) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (edmdGMat T N - edmdGMatFinite T N M δ)‖ ≤
      (3 / 2 : ℝ) * max DT (2 * ((d : ℝ) - 1)) * (N : ℝ) ^ 2 / (M : ℝ) :=
  edmdGMat_sub_edmdGMatFinite_l2_opNorm_le hd hM hδ0 hδ1 hpts0 hptslast hT hMaps hDT1 hDT

/-- Entrywise collocation error bound for `\hat G_N - \hat G_N^{(M)}` stated directly in terms of
`‖T'‖ = sSup {|T'(x)| : x ∈ (-1, 1) \ S}` for any piecewise `C^1` map `T : [-1, 1] → [-1, 1]`
whose branches cover `[-1, 1]`. -/
theorem edmdGMat_sub_edmdGMatFinite_entry_sSup_le {T : ℝ → ℝ} {d N M : ℕ} {δ : ℝ}
    {pts : Fin (d + 1) → ℝ} (hd : 1 ≤ d) (hM : 0 < M) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 2 / (M : ℝ))
    (hpts0 : pts 0 = -1) (hptslast : pts (Fin.last d) = 1)
    (hT : IsPiecewiseC1On T (d := d - 1) (fun i : Fin ((d - 1) + 2) ↦ pts (i.cast (by omega))))
    (hMaps : MapsTo T (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1))
    (hfull : ∀ ℓ : Fin d, ∃ g : ℝ → ℝ,
      ContDiffOn ℝ 1 g (Icc (pts ℓ.castSucc) (pts ℓ.succ)) ∧
      (∀ x ∈ Ioo (pts ℓ.castSucc) (pts ℓ.succ), T x = g x) ∧
      Icc (-1 : ℝ) 1 ⊆ g '' Icc (pts ℓ.castSucc) (pts ℓ.succ))
    (k ℓ : Fin N) :
    ‖(edmdGMat T N - edmdGMatFinite T N M δ) k ℓ‖ ≤
      max (sSup ((fun x ↦ |deriv T x|) ''
        (Ioo (-1 : ℝ) 1 \
          interiorBreakPoints (d := d - 1)
            (fun i : Fin ((d - 1) + 2) ↦ pts (i.cast (by omega))))))
        (2 * ((d : ℝ) - 1)) * ((k : ℝ) + (ℓ : ℝ) + 1) / (M : ℝ) :=
  edmdGMat_sub_edmdGMatFinite_entry_le hd hM hδ0 hδ1 hpts0 hptslast hT hMaps
    (one_le_sSup_deriv_of_surjOn_branch hd hpts0 hptslast hT hfull)
    (fun x hx ↦ le_csSup (bddAbove_deriv_norm_Ioo_branch hd hpts0 hptslast hT) ⟨x, hx, rfl⟩) k ℓ

/-- Spectral-norm collocation error bound for `\hat G_N - \hat G_N^{(M)}` stated directly in terms
of `‖T'‖ = sSup {|T'(x)| : x ∈ (-1, 1) \ S}` for any piecewise `C^1` map `T : [-1, 1] → [-1, 1]`
whose branches cover `[-1, 1]`. -/
theorem edmdGMat_sub_edmdGMatFinite_l2_opNorm_sSup_le {T : ℝ → ℝ} {d N M : ℕ} {δ : ℝ}
    {pts : Fin (d + 1) → ℝ} (hd : 1 ≤ d) (hM : 0 < M) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 2 / (M : ℝ))
    (hpts0 : pts 0 = -1) (hptslast : pts (Fin.last d) = 1)
    (hT : IsPiecewiseC1On T (d := d - 1) (fun i : Fin ((d - 1) + 2) ↦ pts (i.cast (by omega))))
    (hMaps : MapsTo T (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1))
    (hfull : ∀ ℓ : Fin d, ∃ g : ℝ → ℝ,
      ContDiffOn ℝ 1 g (Icc (pts ℓ.castSucc) (pts ℓ.succ)) ∧
      (∀ x ∈ Ioo (pts ℓ.castSucc) (pts ℓ.succ), T x = g x) ∧
      Icc (-1 : ℝ) 1 ⊆ g '' Icc (pts ℓ.castSucc) (pts ℓ.succ)) :
    ‖edmdGMat T N - edmdGMatFinite T N M δ‖ ≤
      (3 / 2 : ℝ) * max (sSup ((fun x ↦ |deriv T x|) ''
        (Ioo (-1 : ℝ) 1 \
          interiorBreakPoints (d := d - 1)
            (fun i : Fin ((d - 1) + 2) ↦ pts (i.cast (by omega))))))
        (2 * ((d : ℝ) - 1)) * (N : ℝ) ^ 2 / (M : ℝ) :=
  edmdGMat_sub_edmdGMatFinite_l2_opNorm_le hd hM hδ0 hδ1 hpts0 hptslast hT hMaps
    (one_le_sSup_deriv_of_surjOn_branch hd hpts0 hptslast hT hfull)
    (fun x hx ↦ le_csSup (bddAbove_deriv_norm_Ioo_branch hd hpts0 hptslast hT) ⟨x, hx, rfl⟩)

end CollocationBounds

end Papers.arxiv_2404_08512
