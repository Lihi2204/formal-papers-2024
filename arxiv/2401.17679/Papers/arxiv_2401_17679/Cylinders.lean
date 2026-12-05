module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bakhtawar, C. Carminati, S. Marmi,
   "Global and local minima of $\alpha$-Brjuno functions", arXiv:2401.17679 (v2),
   https://arxiv.org/abs/2401.17679, DOI: https://doi.org/10.1007/s00605-025-02074-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17679.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Order.IntermediateValue

/-!
# $\alpha$-Continued Fraction Cylinders and Rational Germ Expansions

Formalization of admissible blocks, Möbius matrix actions, and rational germ block constructions
for Nakada's $\alpha$-continued fractions from Bakhtawar--Carminati--Marmi
(`arXiv:2401.17679v2`, `BCM.tex`):

1. **Admissible blocks and Möbius action**: `alphaTailAction`, `alphaBlockAction`, `alphaPrefix`,
   `IsAdmissibleAlphaBlock`, `alphaCylinder`, matrix coefficients `blockCoeffs`, determinant law,
   difference formula, derivative, and irrationality invariance.
2. **Rational germ descent and single-branch block construction**:
   `alphaMod_lt_alphaBar_of_irrational`, `alphaMod_lt_of_irrational`, `BlockPrefixProps`,
   convergent denominator linear bounds (`alphaDen_linear_bounds_of_pos`,
   `alphaDen_linear_bounds`), denominator positivity (`blockCoeffs_den_pos_of_pref_of_pos`,
   `blockCoeffs_den_pos_of_pref`), and single-branch rational germ constructions
   `rat_germ_block_of_pos` ($\alpha \in (0, 1)$) and `rat_germ_block` ($\alpha \in [1/2, 1]$).

Maximal cylinder parametrization and $C^\infty$ regularity of partial sums on cylinders are
formalized in `Papers.arxiv_2401_17679.CylinderParametrization`.

## Main declarations

- `alphaTailAction`, `alphaBlockAction`, `alphaPrefix`, `IsAdmissibleAlphaBlock`, `alphaCylinder`,
  `blockCoeffs`, `blockCoeffs_det`, `blockCoeffs_eval`, `blockCoeffs_alphaPrefix`,
  `alphaBlockAction_sub`, `hasDerivAt_alphaBlockAction`, `irrational_alphaBlockAction_iff`,
  `eq_alphaBlockAction_of_orbit_ne_zero`.
- `BlockPrefixProps`, `blockPrefixProps_iff`, `alphaMod_lt_alphaBar_of_irrational`,
  `alphaMod_lt_of_irrational`, `alphaDen_linear_bounds_of_pos`, `alphaDen_linear_bounds`,
  `blockCoeffs_den_pos_of_pref_of_pos`, `blockCoeffs_den_pos_of_pref`,
  `blockAction_interval_props`, `rat_germ_block_of_pos`, `rat_germ_block`.

## Source correspondence

In `BCM.tex` (`arXiv:2401.17679v2`):
- Section 2 (`\eqref{stringaction}`, Lemma 2.2 `\label{cilindri}`, `BCM.tex:462-477`):
  `alphaBlockAction`, `IsAdmissibleAlphaBlock`, `alphaCylinder`, `blockCoeffs`,
  `rat_germ_block_of_pos`, `rat_germ_block`.

## Implementation notes

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
At integer rationals $r \in \mathbb{Z}$, the right-side (and for $\alpha < 1$, left-side)
expansion terminates immediately at `S = []` (`S.length = 0`) because $x_0 = |x - r| \to 0^+$
forces $a_1(x) \to +\infty$; for every non-integer rational $r \in \mathbb{Q} \setminus \mathbb{Z}$
(in particular $r \in (0, \bar{\alpha}) \cap \mathbb{Q}$), both expansions satisfy `1 ≤ S.length`.

## Formalization notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2401_17679

/-! ### Admissible Blocks, Möbius Action, and Matrix Coefficients -/

section BlocksAndMobius

/-- Tail Möbius action of a block `[(a₁, ε₁), …, (aₙ, εₙ)]` on `y : ℝ`. -/
noncomputable def alphaTailAction : List (ℤ × ℤ) → ℝ → ℝ
  | [], y => y
  | (a, ε) :: rest, y => ((a : ℝ) + (ε : ℝ) * alphaTailAction rest y)⁻¹

@[simp] theorem alphaTailAction_nil (y : ℝ) : alphaTailAction [] y = y := by rfl

@[simp] theorem alphaTailAction_cons (a ε : ℤ) (rest : List (ℤ × ℤ)) (y : ℝ) :
    alphaTailAction ((a, ε) :: rest) y =
      ((a : ℝ) + (ε : ℝ) * alphaTailAction rest y)⁻¹ := by rfl

/-- Full Möbius action `S · y` of a block `((a₀, ε₀); S)` on `y : ℝ`. -/
noncomputable def alphaBlockAction (a₀ε₀ : ℤ × ℤ) (S : List (ℤ × ℤ)) (y : ℝ) : ℝ :=
  (a₀ε₀.1 : ℝ) + (a₀ε₀.2 : ℝ) * alphaTailAction S y

theorem alphaBlockAction_def (a₀ε₀ : ℤ × ℤ) (S : List (ℤ × ℤ)) (y : ℝ) :
    alphaBlockAction a₀ε₀ S y = (a₀ε₀.1 : ℝ) + (a₀ε₀.2 : ℝ) * alphaTailAction S y := by rfl

@[simp] theorem alphaBlockAction_nil (a₀ε₀ : ℤ × ℤ) (y : ℝ) :
    alphaBlockAction a₀ε₀ [] y = (a₀ε₀.1 : ℝ) + (a₀ε₀.2 : ℝ) * y := by rfl

/-- The `n`-th tail block `[(a₁, ε₁), …, (aₙ, εₙ)]` of the $\alpha$-expansion of `x`. -/
noncomputable def alphaPrefix (α x : ℝ) (n : ℕ) : List (ℤ × ℤ) :=
  (List.range n).map fun i ↦ (alphaDigit α x (i + 1), alphaSign α x (i + 1))

theorem alphaPrefix_def (α x : ℝ) (n : ℕ) : alphaPrefix α x n =
    (List.range n).map fun i ↦ (alphaDigit α x (i + 1), alphaSign α x (i + 1)) := by rfl

@[simp] theorem alphaPrefix_zero (α x : ℝ) : alphaPrefix α x 0 = [] := by simp [alphaPrefix_def]

theorem alphaPrefix_succ (α x : ℝ) (n : ℕ) : alphaPrefix α x (n + 1) =
    alphaPrefix α x n ++ [(alphaDigit α x (n + 1), alphaSign α x (n + 1))] := by
  simp [alphaPrefix_def, List.range_succ]

@[simp] theorem alphaPrefix_length (α x : ℝ) (n : ℕ) : (alphaPrefix α x n).length = n := by
  simp [alphaPrefix_def]

theorem alphaPrefix_getElem (α x : ℝ) (n : ℕ) {i : ℕ} (hi : i < (alphaPrefix α x n).length) :
    (alphaPrefix α x n)[i] = (alphaDigit α x (i + 1), alphaSign α x (i + 1)) := by
  simp [alphaPrefix_def]

/-- A block `((a₀, ε₀); S)` is $\alpha$-admissible if it arises as a finite prefix of the
$\alpha$-expansion of some irrational real number. -/
def IsAdmissibleAlphaBlock (α : ℝ) (a₀ε₀ : ℤ × ℤ) (S : List (ℤ × ℤ)) : Prop :=
  ∃ x : ℝ, Irrational x ∧
    (alphaDigit α x 0, alphaSign α x 0) = a₀ε₀ ∧ alphaPrefix α x S.length = S

theorem isAdmissibleAlphaBlock_def (α : ℝ) (a₀ε₀ : ℤ × ℤ) (S : List (ℤ × ℤ)) :
    IsAdmissibleAlphaBlock α a₀ε₀ S ↔ ∃ x : ℝ, Irrational x ∧
      (alphaDigit α x 0, alphaSign α x 0) = a₀ε₀ ∧ alphaPrefix α x S.length = S := Iff.rfl

/-- The cylinder $I_S$ of irrational numbers whose $\alpha$-expansion begins with
`((a₀, ε₀); S)`. -/
def alphaCylinder (α : ℝ) (a₀ε₀ : ℤ × ℤ) (S : List (ℤ × ℤ)) : Set ℝ :=
  {x : ℝ | Irrational x ∧
    (alphaDigit α x 0, alphaSign α x 0) = a₀ε₀ ∧ alphaPrefix α x S.length = S}

theorem alphaCylinder_def (α : ℝ) (a₀ε₀ : ℤ × ℤ) (S : List (ℤ × ℤ)) :
    alphaCylinder α a₀ε₀ S = {x : ℝ | Irrational x ∧
      (alphaDigit α x 0, alphaSign α x 0) = a₀ε₀ ∧ alphaPrefix α x S.length = S} := by rfl

@[simp] theorem mem_alphaCylinder_iff (α : ℝ) (a₀ε₀ : ℤ × ℤ) (S : List (ℤ × ℤ)) (x : ℝ) :
    x ∈ alphaCylinder α a₀ε₀ S ↔ Irrational x ∧
      (alphaDigit α x 0, alphaSign α x 0) = a₀ε₀ ∧ alphaPrefix α x S.length = S := Iff.rfl

/-- Auxiliary accumulator for the $2 \times 2$ Möbius matrix `(P, P', Q, Q')` of a block. -/
def blockCoeffsAux : ℤ × ℤ × ℤ × ℤ → List (ℤ × ℤ) → ℤ × ℤ × ℤ × ℤ
  | c, [] => c
  | (P, P', Q, Q'), (a, ε) :: rest =>
    blockCoeffsAux (a * P + P', P * ε, a * Q + Q', Q * ε) rest

@[simp] theorem blockCoeffsAux_nil (c : ℤ × ℤ × ℤ × ℤ) : blockCoeffsAux c [] = c := by rfl

@[simp] theorem blockCoeffsAux_cons (P P' Q Q' a ε : ℤ) (rest : List (ℤ × ℤ)) :
    blockCoeffsAux (P, P', Q, Q') ((a, ε) :: rest) =
      blockCoeffsAux (a * P + P', P * ε, a * Q + Q', Q * ε) rest := by rfl

/-- Integer Möbius coefficients `(P, P', Q, Q')` for `alphaBlockAction a₀ε₀ S`, representing
`y ↦ (P + P' * y) / (Q + Q' * y)`. -/
def blockCoeffs (a₀ε₀ : ℤ × ℤ) (S : List (ℤ × ℤ)) : ℤ × ℤ × ℤ × ℤ :=
  blockCoeffsAux (a₀ε₀.1, a₀ε₀.2, 1, 0) S

theorem blockCoeffs_def (a₀ε₀ : ℤ × ℤ) (S : List (ℤ × ℤ)) :
    blockCoeffs a₀ε₀ S = blockCoeffsAux (a₀ε₀.1, a₀ε₀.2, 1, 0) S := by rfl

/-- Nonvanishing of all intermediate tail denominators `(a_k + ε_k * x_k)` along `S` at `y`. -/
def AlphaTailNonzero (S : List (ℤ × ℤ)) (y : ℝ) : Prop :=
  ∀ (k : ℕ) (hk : k < S.length),
    ((S[k]).1 : ℝ) + ((S[k]).2 : ℝ) * alphaTailAction (S.drop (k + 1)) y ≠ 0

theorem alphaTailNonzero_def (S : List (ℤ × ℤ)) (y : ℝ) : AlphaTailNonzero S y ↔
    ∀ (k : ℕ) (hk : k < S.length),
      ((S[k]).1 : ℝ) + ((S[k]).2 : ℝ) * alphaTailAction (S.drop (k + 1)) y ≠ 0 := Iff.rfl

@[simp] theorem alphaTailNonzero_nil (y : ℝ) : AlphaTailNonzero [] y := fun _ hk ↦ by simp at hk

@[simp] theorem alphaTailNonzero_cons (a ε : ℤ) (rest : List (ℤ × ℤ)) (y : ℝ) :
    AlphaTailNonzero ((a, ε) :: rest) y ↔
      ((a : ℝ) + (ε : ℝ) * alphaTailAction rest y ≠ 0) ∧ AlphaTailNonzero rest y := by
  refine ⟨fun h ↦ ⟨by simpa using h 0 (Nat.zero_lt_succ _), fun k hk ↦ by
    simpa using h (k + 1) (Nat.succ_lt_succ hk)⟩, fun ⟨h0, hrest⟩ k hk ↦ ?_⟩
  cases k with | zero => simpa using h0 | succ k => simpa using hrest k (Nat.lt_of_succ_lt_succ hk)

theorem alphaTailNonzero_drop {S : List (ℤ × ℤ)} {y : ℝ} (h : AlphaTailNonzero S y) (j : ℕ) :
    AlphaTailNonzero (S.drop j) y := by
  induction j generalizing S with
  | zero => simpa using h
  | succ j ih =>
    cases S with | nil => simp | cons p rest => exact ih ((alphaTailNonzero_cons _ _ _ y).mp h).2

private lemma blockCoeffsAux_append (c : ℤ × ℤ × ℤ × ℤ) (S₁ S₂ : List (ℤ × ℤ)) :
    blockCoeffsAux c (S₁ ++ S₂) = blockCoeffsAux (blockCoeffsAux c S₁) S₂ := by
  induction S₁ generalizing c with
  | nil => rfl
  | cons p rest ih => rcases c with ⟨P, P', Q, Q'⟩; rcases p with ⟨a, ε⟩; exact ih _

private lemma blockCoeffsAux_det (c : ℤ × ℤ × ℤ × ℤ) (S : List (ℤ × ℤ)) :
    let r := blockCoeffsAux c S
    r.2.1 * r.2.2.1 - r.1 * r.2.2.2 =
      (c.2.1 * c.2.2.1 - c.1 * c.2.2.2) * (S.map fun p ↦ -p.2).prod := by
  induction S generalizing c with
  | nil => rcases c with ⟨P, P', Q, Q'⟩; simp
  | cons p rest ih =>
    rcases c with ⟨P, P', Q, Q'⟩; rcases p with ⟨a, ε⟩
    have hih := ih (a * P + P', P * ε, a * Q + Q', Q * ε)
    simp only [blockCoeffsAux_cons] at hih ⊢
    rw [hih, List.map_cons, List.prod_cons]; ring

/-- Determinant law for `blockCoeffs`: `P' * Q - P * Q' = ±1`. -/
theorem blockCoeffs_det {a₀ε₀ : ℤ × ℤ} (h₀ : a₀ε₀.2 = 1 ∨ a₀ε₀.2 = -1)
    {S : List (ℤ × ℤ)} (hS : ∀ p ∈ S, p.2 = 1 ∨ p.2 = -1) :
    let r := blockCoeffs a₀ε₀ S
    r.2.1 * r.2.2.1 - r.1 * r.2.2.2 = 1 ∨ r.2.1 * r.2.2.1 - r.1 * r.2.2.2 = -1 := by
  have hprod : (S.map fun p ↦ -p.2).prod = 1 ∨ (S.map fun p ↦ -p.2).prod = -1 := by
    induction S with
    | nil => exact Or.inl rfl
    | cons p rest ih =>
      rcases hS p List.mem_cons_self with hp | hp <;>
        rcases ih (fun q hq ↦ hS q (List.mem_cons_of_mem _ hq)) with hr | hr <;> simp [hp, hr]
  have hd := blockCoeffsAux_det (a₀ε₀.1, a₀ε₀.2, 1, 0) S
  rw [← blockCoeffs_def] at hd
  rcases h₀ with h1 | h1 <;> rcases hprod with hp | hp <;> simp [h1, hp] at hd <;> omega

private lemma blockCoeffsAux_eval (c : ℤ × ℤ × ℤ × ℤ) (S : List (ℤ × ℤ)) (y : ℝ)
    (hc : (c.2.2.1 : ℝ) + (c.2.2.2 : ℝ) * alphaTailAction S y ≠ 0)
    (hsteps : AlphaTailNonzero S y) :
    let r := blockCoeffsAux c S
    ((r.2.2.1 : ℝ) + (r.2.2.2 : ℝ) * y ≠ 0) ∧
      ((c.1 : ℝ) + (c.2.1 : ℝ) * alphaTailAction S y) /
          ((c.2.2.1 : ℝ) + (c.2.2.2 : ℝ) * alphaTailAction S y) =
        ((r.1 : ℝ) + (r.2.1 : ℝ) * y) / ((r.2.2.1 : ℝ) + (r.2.2.2 : ℝ) * y) := by
  induction S generalizing c with
  | nil => rcases c with ⟨P, P', Q, Q'⟩; simpa using hc
  | cons p rest ih =>
    rcases c with ⟨P, P', Q, Q'⟩; rcases p with ⟨a, ε⟩
    rcases (alphaTailNonzero_cons a ε rest y).mp hsteps with ⟨hstep0, hrest⟩
    have hden' : ((a * Q + Q' : ℤ) : ℝ) + ((Q * ε : ℤ) : ℝ) * alphaTailAction rest y ≠ 0 := by
      push_cast; intro h0; apply hc; simp only [alphaTailAction_cons]
      rw [show (Q : ℝ) + (Q' : ℝ) * ((a : ℝ) + (ε : ℝ) * alphaTailAction rest y)⁻¹ =
        (((a : ℝ) * Q + Q') + (Q : ℝ) * ε * alphaTailAction rest y) *
          ((a : ℝ) + (ε : ℝ) * alphaTailAction rest y)⁻¹ by field_simp [hstep0]; ring, h0,
        zero_mul]
    obtain ⟨hden_r, hev⟩ := ih (a * P + P', P * ε, a * Q + Q', Q * ε) hden' hrest
    refine ⟨by simpa using hden_r, ?_⟩
    simp only [blockCoeffsAux_cons]; rw [← hev]; simp only [alphaTailAction_cons]
    push_cast; field_simp [hstep0]; ring

/-- Nonvanishing of the Möbius denominator `(Q + Q' * y)` along a valid tail evaluation. -/
theorem blockCoeffs_den_ne_zero (a₀ε₀ : ℤ × ℤ) (S : List (ℤ × ℤ)) (y : ℝ)
    (hsteps : AlphaTailNonzero S y) :
    let res := blockCoeffs a₀ε₀ S
    (res.2.2.1 : ℝ) + (res.2.2.2 : ℝ) * y ≠ 0 := by
  simpa [blockCoeffs_def] using
    (blockCoeffsAux_eval (a₀ε₀.1, a₀ε₀.2, 1, 0) S y (by norm_num) hsteps).1

/-- Möbius representation `S · y = (P + P' * y) / (Q + Q' * y)` via `blockCoeffs`. -/
theorem blockCoeffs_eval (a₀ε₀ : ℤ × ℤ) (S : List (ℤ × ℤ)) (y : ℝ)
    (hsteps : AlphaTailNonzero S y) :
    alphaBlockAction a₀ε₀ S y =
      let res := blockCoeffs a₀ε₀ S
      ((res.1 : ℝ) + (res.2.1 : ℝ) * y) / ((res.2.2.1 : ℝ) + (res.2.2.2 : ℝ) * y) := by
  simpa [alphaBlockAction_def, blockCoeffs_def] using
    (blockCoeffsAux_eval (a₀ε₀.1, a₀ε₀.2, 1, 0) S y (by norm_num) hsteps).2

/-- Correspondence between `blockCoeffs` on `alphaPrefix α x n` and
`(p_n, p_{n-1} ε_n, q_n, q_{n-1} ε_n)`. -/
theorem blockCoeffs_alphaPrefix (α x : ℝ) (n : ℕ) :
    blockCoeffs (alphaDigit α x 0, alphaSign α x 0) (alphaPrefix α x n) =
      (alphaNumSeq α x n, alphaNumPrev α x n * alphaSign α x n,
       alphaDenSeq α x n, alphaDenPrev α x n * alphaSign α x n) := by
  induction n with
  | zero => simp [blockCoeffs_def]
  | succ n ih =>
    rw [alphaPrefix_succ, blockCoeffs_def, blockCoeffsAux_append, ← blockCoeffs_def, ih]
    simp only [blockCoeffsAux_cons, blockCoeffsAux_nil, alphaNumSeq_succ,
      alphaNumPrev_succ, alphaDenSeq_succ, alphaDenPrev_succ]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring

/-- Exact difference identity for `alphaBlockAction` via the Möbius determinant. -/
theorem alphaBlockAction_sub (a₀ε₀ : ℤ × ℤ) (S : List (ℤ × ℤ)) {y₁ y₂ : ℝ}
    (h₁ : AlphaTailNonzero S y₁) (h₂ : AlphaTailNonzero S y₂) :
    let res := blockCoeffs a₀ε₀ S
    alphaBlockAction a₀ε₀ S y₂ - alphaBlockAction a₀ε₀ S y₁ =
      ((res.2.1 * res.2.2.1 - res.1 * res.2.2.2 : ℤ) : ℝ) * (y₂ - y₁) /
        (((res.2.2.1 : ℝ) + (res.2.2.2 : ℝ) * y₂) *
          ((res.2.2.1 : ℝ) + (res.2.2.2 : ℝ) * y₁)) := by
  rw [blockCoeffs_eval a₀ε₀ S y₂ h₂, blockCoeffs_eval a₀ε₀ S y₁ h₁,
    div_sub_div _ _ (blockCoeffs_den_ne_zero a₀ε₀ S y₂ h₂)
      (blockCoeffs_den_ne_zero a₀ε₀ S y₁ h₁)]
  congr 1; push_cast; ring

/-- Derivative of `y ↦ alphaBlockAction a₀ε₀ S y` on a neighborhood where tail denominators
remain nonzero. -/
theorem hasDerivAt_alphaBlockAction (a₀ε₀ : ℤ × ℤ) (S : List (ℤ × ℤ)) {y : ℝ}
    (hnhds : ∀ᶠ z in nhds y, AlphaTailNonzero S z) :
    let res := blockCoeffs a₀ε₀ S
    HasDerivAt (alphaBlockAction a₀ε₀ S)
      (((res.2.1 * res.2.2.1 - res.1 * res.2.2.2 : ℤ) : ℝ) /
        ((res.2.2.1 : ℝ) + (res.2.2.2 : ℝ) * y) ^ 2) y := by
  set res := blockCoeffs a₀ε₀ S; have hden := blockCoeffs_den_ne_zero a₀ε₀ S y hnhds.self_of_nhds
  have hn : HasDerivAt (fun z : ℝ ↦ (res.1 : ℝ) + (res.2.1 : ℝ) * z) (res.2.1 : ℝ) y := by
    simpa using ((hasDerivAt_id y).const_mul (res.2.1 : ℝ)).const_add (res.1 : ℝ)
  have hd : HasDerivAt (fun z : ℝ ↦ (res.2.2.1 : ℝ) + (res.2.2.2 : ℝ) * z) (res.2.2.2 : ℝ) y := by
    simpa using ((hasDerivAt_id y).const_mul (res.2.2.2 : ℝ)).const_add (res.2.2.1 : ℝ)
  refine HasDerivAt.congr_of_eventuallyEq ?_ (hnhds.mono fun z hz ↦ blockCoeffs_eval a₀ε₀ S z hz)
  convert hn.div hd hden using 1; push_cast; ring

/-- Irrationality is preserved and reflected by `alphaBlockAction` when signs are `±1`. -/
theorem irrational_alphaBlockAction_iff {a₀ε₀ : ℤ × ℤ} (h₀ : a₀ε₀.2 = 1 ∨ a₀ε₀.2 = -1)
    {S : List (ℤ × ℤ)} (hS : ∀ p ∈ S, p.2 = 1 ∨ p.2 = -1) {y : ℝ}
    (hsteps : AlphaTailNonzero S y) :
    Irrational (alphaBlockAction a₀ε₀ S y) ↔ Irrational y := by
  set res := blockCoeffs a₀ε₀ S; have hden := blockCoeffs_den_ne_zero a₀ε₀ S y hsteps
  have heval := blockCoeffs_eval a₀ε₀ S y hsteps
  have hdet : res.2.1 * res.2.2.1 - res.1 * res.2.2.2 ≠ 0 := by
    rcases blockCoeffs_det h₀ hS with h | h <;> rw [h] <;> decide
  refine ⟨fun hx ⟨q, hq⟩ ↦ hx ⟨((res.1 : ℚ) + (res.2.1 : ℚ) * q) /
      ((res.2.2.1 : ℚ) + (res.2.2.2 : ℚ) * q), by rw [heval, ← hq]; push_cast; rfl⟩,
    fun hy ⟨q, hq⟩ ↦ hy ?_⟩
  have heq : (q : ℝ) * ((res.2.2.1 : ℝ) + (res.2.2.2 : ℝ) * y) =
      (res.1 : ℝ) + (res.2.1 : ℝ) * y := (eq_div_iff hden).mp (hq.trans heval)
  have hcoeff_ne : (res.2.1 : ℚ) - q * (res.2.2.2 : ℚ) ≠ 0 := fun h0 ↦ by
    have h0R : (res.2.1 : ℝ) = (q : ℝ) * (res.2.2.2 : ℝ) := by
      have := congrArg (Rat.cast (K := ℝ)) h0; push_cast at this; linarith
    have h1R : (res.1 : ℝ) = (q : ℝ) * (res.2.2.1 : ℝ) := by rw [h0R] at heq; linarith
    exact hdet (by exact_mod_cast (show ((res.2.1 * res.2.2.1 - res.1 * res.2.2.2 : ℤ) : ℝ) = 0
      by push_cast; rw [h0R, h1R]; ring))
  exact ⟨(q * (res.2.2.1 : ℚ) - (res.1 : ℚ)) / ((res.2.1 : ℚ) - q * (res.2.2.2 : ℚ)), by
    push_cast; rw [div_eq_iff (by exact_mod_cast Rat.cast_ne_zero.mpr hcoeff_ne)]; linarith⟩

/-- Along any nonvanishing finite prefix of `alphaOrbit`, `x` is reconstructed by
`alphaBlockAction`. -/
theorem eq_alphaBlockAction_of_orbit_ne_zero (α x : ℝ) {n : ℕ}
    (horb : ∀ k < n, alphaOrbit α x k ≠ 0) :
    (∀ j ≤ n, alphaOrbit α x j =
      alphaTailAction ((alphaPrefix α x n).drop j) (alphaOrbit α x n)) ∧
    AlphaTailNonzero (alphaPrefix α x n) (alphaOrbit α x n) ∧
    x = alphaBlockAction (alphaDigit α x 0, alphaSign α x 0)
      (alphaPrefix α x n) (alphaOrbit α x n) := by
  have hstep_eq : ∀ j ≤ n, alphaOrbit α x j =
      alphaTailAction ((alphaPrefix α x n).drop j) (alphaOrbit α x n) := fun j hj ↦ by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
    induction d generalizing j with
    | zero => obtain rfl : j = n := (by omega); simp [List.drop_eq_nil_of_le]
    | succ d ih =>
      have hdrop : (alphaPrefix α x n).drop j =
          (alphaDigit α x (j + 1), alphaSign α x (j + 1)) ::
            (alphaPrefix α x n).drop (j + 1) := by
        rw [← List.cons_getElem_drop_succ (h := by simp; omega)]
        exact congrArg (· :: _) (alphaPrefix_getElem α x n (by simp; omega))
      rw [hdrop, alphaTailAction_cons, ← ih (j + 1) (by omega) (by omega),
        ← inv_alphaOrbit_eq_digit_add_sign_mul (horb j (by omega)), inv_inv]
  refine ⟨hstep_eq, fun j hj ↦ ?_, ?_⟩
  · have hjn : j < n := by simpa using hj
    rw [alphaPrefix_getElem α x n hj, ← hstep_eq (j + 1) hjn,
      ← inv_alphaOrbit_eq_digit_add_sign_mul (horb j hjn)]
    exact inv_ne_zero (horb j hjn)
  · rw [alphaBlockAction_def, ← List.drop_zero (l := alphaPrefix α x n),
      ← hstep_eq 0 (Nat.zero_le n)]
    exact eq_alphaDigit_zero_add_sign_mul_orbit α x

end BlocksAndMobius

/-! ### Rational Germ Descent and Single-Branch Block Construction -/

section RationalGerm

/-- Prefix and orbit stability properties for `x = alphaBlockAction a₀ε₀ S y` along `S`. -/
def BlockPrefixProps (α : ℝ) (a₀ε₀ : ℤ × ℤ) (S : List (ℤ × ℤ)) (y : ℝ) : Prop :=
  (alphaDigit α (alphaBlockAction a₀ε₀ S y) 0,
    alphaSign α (alphaBlockAction a₀ε₀ S y) 0) = a₀ε₀ ∧
  alphaPrefix α (alphaBlockAction a₀ε₀ S y) S.length = S ∧
  alphaOrbit α (alphaBlockAction a₀ε₀ S y) S.length = y ∧
  (∀ j ≤ S.length,
    alphaOrbit α (alphaBlockAction a₀ε₀ S y) j = alphaTailAction (S.drop j) y ∧
    0 < alphaTailAction (S.drop j) y)

theorem blockPrefixProps_iff (α : ℝ) (a₀ε₀ : ℤ × ℤ) (S : List (ℤ × ℤ)) (y : ℝ) :
    BlockPrefixProps α a₀ε₀ S y ↔
      (alphaDigit α (alphaBlockAction a₀ε₀ S y) 0,
        alphaSign α (alphaBlockAction a₀ε₀ S y) 0) = a₀ε₀ ∧
      alphaPrefix α (alphaBlockAction a₀ε₀ S y) S.length = S ∧
      alphaOrbit α (alphaBlockAction a₀ε₀ S y) S.length = y ∧
      (∀ j ≤ S.length,
        alphaOrbit α (alphaBlockAction a₀ε₀ S y) j = alphaTailAction (S.drop j) y ∧
        0 < alphaTailAction (S.drop j) y) := Iff.rfl

private lemma alphaSign_eq_one_or_neg_one (α x : ℝ) (n : ℕ) :
    alphaSign α x n = 1 ∨ alphaSign α x n = -1 := by
  cases n <;> simp only [alphaSign_zero, alphaSign_succ] <;> split_ifs <;> simp

/-- For any $\alpha \in \mathbb{R}$ and irrational $x$, `alphaMod α x < alphaBar α`. -/
theorem alphaMod_lt_alphaBar_of_irrational {α x : ℝ} (hx : Irrational x) :
    alphaMod α x < alphaBar α := by
  by_cases hα : α = 1 / 2
  · rw [hα, show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num]
    exact alphaMod_lt_alphaBar_of_rat_irrational (1 / 2) hx
  · exact alphaMod_lt_alphaBar_of_ne_half hα x

/-- For $\alpha \ge 1/2$ and irrational $x$, `alphaMod α x < α`. -/
theorem alphaMod_lt_of_irrational {α x : ℝ} (hα0 : 1 / 2 ≤ α) (hx : Irrational x) :
    alphaMod α x < α := by
  have h := alphaMod_lt_alphaBar_of_irrational (α := α) hx
  rwa [alphaBar_of_ge_half hα0] at h

private lemma two_le_alphaDigit_of_sign_neg {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : Irrational x) (k : ℕ) (hsign : alphaSign α x (k + 1) = -1) :
    2 ≤ alphaDigit α x (k + 1) ∧ 2 ≤ alphaDigit α x (k + 2) := by
  have hk_pos := alphaOrbit_pos_of_irrational (α := α) hx k
  have hd1 := one_le_alphaDigit_succ_of_le_alphaBar hα0.le hα1 hk_pos
  have hsig_val : (alphaSign α x (k + 1) : ℝ) = -1 := by exact_mod_cast hsign
  have hlt_inv : (alphaOrbit α x k)⁻¹ < (alphaDigit α x (k + 1) : ℝ) := by
    by_contra hle; push Not at hle
    have h1 : alphaSign α x (k + 1) = 1 := by
      simp only [alphaSign_succ, hk_pos.ne', ↓reduceIte, hle]
    omega
  have hle1 : alphaOrbit α x k ≤ 1 :=
    (alphaOrbit_le_alphaBar α x k).trans (alphaBar_le_one hα0.le hα1)
  have hd2 : 2 ≤ alphaDigit α x (k + 1) := by
    by_contra hlt
    have h1 : alphaDigit α x (k + 1) = 1 := by omega
    rw [h1, Int.cast_one, inv_lt_one_iff₀] at hlt_inv
    rcases hlt_inv with hneg | hgt1 <;> linarith
  have hinv := inv_alphaOrbit_eq_digit_add_sign_mul hk_pos.ne'
  have hfl_le : (alphaDigit α x (k + 1) : ℝ) ≤ (alphaOrbit α x k)⁻¹ - α + 1 := by
    simp only [alphaDigit_succ, hk_pos.ne', ↓reduceIte]; exact Int.floor_le _
  have horb_le : alphaOrbit α x (k + 1) ≤ 1 - α := by rw [hsig_val] at hinv; linarith
  have hk1_pos := alphaOrbit_pos_of_irrational (α := α) hx (k + 1)
  have h1α : 0 < 1 - α := by linarith
  have hinv1 : (1 - α)⁻¹ ≤ (alphaOrbit α x (k + 1))⁻¹ := inv_anti₀ hk1_pos horb_le
  have hadd : 1 + α ≤ (1 - α)⁻¹ := by
    rw [← one_div, le_div_iff₀ h1α]; nlinarith [sq_nonneg α]
  refine ⟨hd2, ?_⟩
  simp only [alphaDigit_succ, hk1_pos.ne', ↓reduceIte, Int.le_floor]; push_cast; linarith

private lemma alphaDenSeq_pos_strictMono_of_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : Irrational x) {n : ℕ} (hn : 1 ≤ n) :
    0 < alphaDenSeq α x n ∧ alphaDenSeq α x n < alphaDenSeq α x (n + 1) := by
  have h1 : 0 < alphaDenSeq α x 1 ∧ alphaDenSeq α x 1 < alphaDenSeq α x 2 := by
    have hd1 := one_le_alphaDigit_succ_of_le_alphaBar hα0.le hα1
      (alphaOrbit_pos_of_irrational (α := α) hx 0)
    have hd2 := one_le_alphaDigit_succ_of_le_alphaBar hα0.le hα1
      (alphaOrbit_pos_of_irrational (α := α) hx 1)
    rw [zero_add] at hd1
    have hq1 : alphaDenSeq α x 1 = alphaDigit α x 1 := by simp [alphaDenSeq_succ]
    have hq2 : alphaDenSeq α x 2 = alphaDigit α x 2 * alphaDenSeq α x 1 + alphaSign α x 1 := by
      simp [alphaDenSeq_succ]
    refine ⟨hq1 ▸ by omega, ?_⟩
    rcases alphaSign_eq_one_or_neg_one α x 1 with hs | hs
    · rw [hq2, hs]; nlinarith
    · obtain ⟨h21, h22⟩ := two_le_alphaDigit_of_sign_neg hα0 hα1 hx 0 hs
      rw [hq2, hs]; nlinarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    obtain ⟨hpos, hlt⟩ := ih (by omega)
    rw [show 1 + (m + 1) = 1 + m + 1 by ring]
    have hd := one_le_alphaDigit_succ_of_le_alphaBar hα0.le hα1
      (alphaOrbit_pos_of_irrational (α := α) hx (1 + m + 1))
    refine ⟨lt_trans hpos hlt, ?_⟩
    conv_rhs => rw [alphaDenSeq_succ, alphaDenPrev_succ]
    rcases alphaSign_eq_one_or_neg_one α x (1 + m + 1) with hs | hs
    · rw [hs]; nlinarith
    · obtain ⟨_, h2⟩ := two_le_alphaDigit_of_sign_neg hα0 hα1 hx (1 + m) hs
      rw [hs]; nlinarith

private lemma one_le_alphaDenSeq_of_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : Irrational x) (n : ℕ) : 1 ≤ alphaDenSeq α x n := by
  cases n with
  | zero => simp
  | succ _ => exact (alphaDenSeq_pos_strictMono_of_pos hα0 hα1 hx (by omega)).1

private lemma alphaDenSeq_le_succ_of_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : Irrational x) (n : ℕ) : alphaDenSeq α x n ≤ alphaDenSeq α x (n + 1) := by
  cases n with
  | zero => simpa using one_le_alphaDenSeq_of_pos hα0 hα1 hx 1
  | succ _ => exact (alphaDenSeq_pos_strictMono_of_pos hα0 hα1 hx (by omega)).2.le

/-- Linear denominator bounds `1 ≤ q_n + q_{n-1} ε_n y ≤ 2 q_n` for $y \in [0, 1]$ and
irrational $x$ when $\alpha \in (0, 1]$. -/
theorem alphaDen_linear_bounds_of_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : Irrational x) (n : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    1 ≤ (alphaDenSeq α x n : ℝ) + (alphaDenPrev α x n * alphaSign α x n : ℤ) * y ∧
    (alphaDenSeq α x n : ℝ) +
      (alphaDenPrev α x n * alphaSign α x n : ℤ) * y ≤ 2 * (alphaDenSeq α x n : ℝ) := by
  have hsig := alphaSign_eq_one_or_neg_one α x n
  have hq0 : (1 : ℝ) ≤ alphaDenSeq α x n := by
    exact_mod_cast one_le_alphaDenSeq_of_pos hα0 hα1 hx n
  have hqp_le : (alphaDenPrev α x n : ℝ) ≤ alphaDenSeq α x n := by
    cases n with
    | zero => simp
    | succ k =>
      rw [alphaDenPrev_succ]
      exact_mod_cast alphaDenSeq_le_succ_of_pos hα0 hα1 hx k
  have hqp0 : (0 : ℝ) ≤ alphaDenPrev α x n := by
    cases n with
    | zero => simp
    | succ k =>
      have : (1 : ℝ) ≤ alphaDenSeq α x k := by
        exact_mod_cast one_le_alphaDenSeq_of_pos hα0 hα1 hx k
      rw [alphaDenPrev_succ]; linarith
  refine ⟨?_, by push_cast; rcases hsig with hs1 | hs1 <;> rw [hs1] <;> push_cast <;> nlinarith⟩
  rcases n with _ | _ | m
  · simp
  · rw [alphaDenPrev_succ, alphaDenSeq_zero, one_mul]
    rcases eq_or_lt_of_le (one_le_alphaDenSeq_of_pos hα0 hα1 hx 1) with h1 | hgt1
    · have hd1 : alphaDigit α x 1 = 1 := by simpa [alphaDenSeq_succ] using h1.symm
      have hx0_pos := alphaOrbit_pos_of_irrational (α := α) hx 0
      have hinv : (1 : ℝ) ≤ (alphaOrbit α x 0)⁻¹ := (one_le_inv₀ hx0_pos).mpr
        ((alphaOrbit_le_alphaBar α x 0).trans (alphaBar_le_one hα0.le hα1))
      have hs1 : alphaSign α x 1 = 1 := by
        simp only [alphaSign_succ, Nat.zero_add, hx0_pos.ne', ↓reduceIte, hd1, Int.cast_one, hinv]
      rw [← h1, hs1]; push_cast; linarith
    · have : (2 : ℝ) ≤ alphaDenSeq α x 1 := by exact_mod_cast (show (2 : ℤ) ≤ _ by omega)
      rcases hsig with hs1 | hs1 <;> rw [hs1] <;> push_cast <;> linarith
  · have : (1 : ℝ) ≤ alphaDenSeq α x (m + 1) := by
      exact_mod_cast one_le_alphaDenSeq_of_pos hα0 hα1 hx (m + 1)
    have hlt := (alphaDenSeq_pos_strictMono_of_pos hα0 hα1 hx (by omega : 1 ≤ m + 1)).2
    have : (1 : ℝ) ≤ (alphaDenSeq α x (m + 1 + 1) : ℝ) - alphaDenSeq α x (m + 1) := by
      exact_mod_cast (show (1 : ℤ) ≤ _ - _ by omega)
    rw [alphaDenPrev_succ]; rcases hsig with hs1 | hs1 <;> rw [hs1] <;> push_cast <;> nlinarith

/-- Linear denominator bounds `1 ≤ q_n + q_{n-1} ε_n y ≤ 2 q_n` for $y \in [0, 1]$ and
irrational $x$ when $\alpha \in [1/2, 1]$. -/
theorem alphaDen_linear_bounds {α x : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (hx : Irrational x) (n : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    1 ≤ (alphaDenSeq α x n : ℝ) + (alphaDenPrev α x n * alphaSign α x n : ℤ) * y ∧
    (alphaDenSeq α x n : ℝ) +
      (alphaDenPrev α x n * alphaSign α x n : ℤ) * y ≤ 2 * (alphaDenSeq α x n : ℝ) :=
  alphaDen_linear_bounds_of_pos (by linarith) hα1 hx n hy0 hy1

/-- Positivity of the Möbius denominator `(Q + Q' * y)` on `[0, δ]` (`δ ≤ 1`) given prefix
stability on `(0, δ₀)`, for $\alpha \in (0, 1]$. -/
theorem blockCoeffs_den_pos_of_pref_of_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {a₀ε₀ : ℤ × ℤ} {S : List (ℤ × ℤ)} {δ₀ δ : ℝ} (hδ₀ : 0 < δ₀) (hδ1 : δ ≤ 1)
    (hε₀ : a₀ε₀.2 = 1 ∨ a₀ε₀.2 = -1) (hS : ∀ p ∈ S, p.2 = 1 ∨ p.2 = -1)
    (hnz : ∀ y ∈ Ioo 0 δ₀, AlphaTailNonzero S y)
    (hpref : ∀ y ∈ Ioo 0 δ₀, BlockPrefixProps α a₀ε₀ S y) :
    ∀ y ∈ Icc 0 δ,
      0 < ((blockCoeffs a₀ε₀ S).2.2.1 : ℝ) + ((blockCoeffs a₀ε₀ S).2.2.2 : ℝ) * y := by
  obtain ⟨y₁, hy₁_irr, hy₁_pos, hy₁_lt⟩ := exists_irrational_btwn hδ₀
  have hx₁_irr : Irrational (alphaBlockAction a₀ε₀ S y₁) :=
    (irrational_alphaBlockAction_iff hε₀ hS (hnz y₁ ⟨hy₁_pos, hy₁_lt⟩)).mpr hy₁_irr
  have hp₁ := hpref y₁ ⟨hy₁_pos, hy₁_lt⟩
  have hcoeff := blockCoeffs_alphaPrefix α (alphaBlockAction a₀ε₀ S y₁) S.length
  rw [hp₁.1, hp₁.2.1] at hcoeff; intro y hy
  have hbd := (alphaDen_linear_bounds_of_pos hα0 hα1 hx₁_irr S.length hy.1 (hy.2.trans hδ1)).1
  have hq := congrArg (fun t ↦ t.2.2.1) hcoeff; have hq' := congrArg (fun t ↦ t.2.2.2) hcoeff
  dsimp only at hq hq'; rw [hq, hq']; linarith

/-- Positivity of the Möbius denominator `(Q + Q' * y)` on `[0, δ]` (`δ ≤ 1`) given prefix
stability on `(0, δ₀)` when $\alpha \in [1/2, 1]$. -/
theorem blockCoeffs_den_pos_of_pref {α : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    {a₀ε₀ : ℤ × ℤ} {S : List (ℤ × ℤ)} {δ₀ δ : ℝ} (hδ₀ : 0 < δ₀) (hδ1 : δ ≤ 1)
    (hε₀ : a₀ε₀.2 = 1 ∨ a₀ε₀.2 = -1) (hS : ∀ p ∈ S, p.2 = 1 ∨ p.2 = -1)
    (hnz : ∀ y ∈ Ioo 0 δ₀, AlphaTailNonzero S y)
    (hpref : ∀ y ∈ Ioo 0 δ₀, BlockPrefixProps α a₀ε₀ S y) :
    ∀ y ∈ Icc 0 δ,
      0 < ((blockCoeffs a₀ε₀ S).2.2.1 : ℝ) + ((blockCoeffs a₀ε₀ S).2.2.2 : ℝ) * y :=
  blockCoeffs_den_pos_of_pref_of_pos (by linarith) hα1 hδ₀ hδ1 hε₀ hS hnz hpref

private lemma rat_inv_den_dvd_natAbs {q : ℚ} (hq : q ≠ 0) : (q⁻¹).den ∣ q.num.natAbs := by
  have h1 : (((q⁻¹).num : ℚ) / (q⁻¹).den) * ((q.num : ℚ) / q.den) = 1 := by
    rw [Rat.num_div_den, Rat.num_div_den, inv_mul_cancel₀ hq]
  have h2 : ((q⁻¹).num : ℤ) * q.num = ((q⁻¹).den : ℤ) * q.den := by
    rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero (Nat.cast_ne_zero.mpr (q⁻¹).den_nz)
      (Nat.cast_ne_zero.mpr q.den_nz))] at h1; exact_mod_cast h1
  have hdvd : (q⁻¹).den ∣ ((q⁻¹).num * q.num).natAbs :=
    h2 ▸ Int.natAbs_mul ((q⁻¹).den : ℤ) q.den ▸ dvd_mul_right _ _
  rw [Int.natAbs_mul] at hdvd; exact (q⁻¹).reduced.symm.dvd_of_dvd_mul_left hdvd

private lemma rat_sub_intCast_den_dvd (u : ℚ) (a ε : ℤ) : (ε * (u - a)).den ∣ u.den := by
  set r : ℚ := (ε : ℚ) * (u - a)
  have heq : (r.num : ℚ) / r.den = (ε : ℚ) * ((u.num : ℚ) / u.den - a) := by
    rw [Rat.num_div_den, Rat.num_div_den]
  have hdu : (u.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.den_nz
  have hdr : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hmul : r.num * (u.den : ℤ) = (r.den : ℤ) * (ε * (u.num - a * u.den)) := by
    exact_mod_cast (by field_simp [hdu, hdr] at heq ⊢; linarith :
      (r.num : ℚ) * u.den = (r.den : ℚ) * ((ε : ℚ) * ((u.num : ℚ) - (a : ℚ) * u.den)))
  have hdvd : r.den ∣ (r.num * (u.den : ℤ)).natAbs := hmul ▸ Int.natAbs_mul _ _ ▸ dvd_mul_right _ _
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hdvd; exact r.reduced.symm.dvd_of_dvd_mul_left hdvd

private lemma rat_step_eval {β : ℝ} {q q' : ℚ} {a ε s s' : ℤ} {t : ℝ}
    (hlo : (a : ℝ) ≤ (q : ℝ) + (s : ℝ) * t - β + 1)
    (hhi : (q : ℝ) + (s : ℝ) * t - β + 1 < (a : ℝ) + 1) (hε : ε = 1 ∨ ε = -1)
    (hsgn : if ε = 1 then (a : ℝ) ≤ (q : ℝ) + (s : ℝ) * t else (q : ℝ) + (s : ℝ) * t < a)
    (hq : q = (a : ℚ) + (ε : ℚ) * q') (hεs : ε * s' = s) :
    ⌊(q : ℝ) + (s : ℝ) * t - β + 1⌋ = a ∧
      (if (a : ℝ) ≤ (q : ℝ) + (s : ℝ) * t then (1 : ℤ) else -1) = ε ∧
      |(q : ℝ) + (s : ℝ) * t - (a : ℝ)| = (q' : ℝ) + (s' : ℝ) * t := by
  have hfl : ⌊(q : ℝ) + (s : ℝ) * t - β + 1⌋ = a := Int.floor_eq_iff.mpr ⟨hlo, hhi⟩
  have hqR : (q : ℝ) = (a : ℝ) + (ε : ℝ) * q' := by exact_mod_cast hq
  have hsR : (s : ℝ) = (ε : ℝ) * s' := by exact_mod_cast hεs.symm
  refine ⟨hfl, ?_, ?_⟩
  · rcases hε with rfl | rfl
    exacts [ite_eq_left_iff.mpr fun h ↦ absurd hsgn h,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hsgn)]
  · rcases hε with rfl | rfl
    · rw [abs_of_nonneg (sub_nonneg.mpr hsgn), hqR, hsR]; push_cast; ring
    · rw [abs_of_neg (sub_neg.mpr hsgn), hqR, hsR]; push_cast; ring

private lemma rat_one_step_germ_strong (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (q : ℚ) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ (a ε : ℤ) (q' : ℚ) (s' : ℤ) (δ : ℝ),
      0 < δ ∧ (ε = 1 ∨ ε = -1) ∧ (s' = 1 ∨ s' = -1) ∧
      q = (a : ℚ) + (ε : ℚ) * q' ∧ ε * s' = s ∧ 0 ≤ q' ∧ q' ≤ 1 ∧ (s = 1 → q' < 1) ∧
      (q' = 0 → s' = 1) ∧ (q' = 1 → β = 1 ∧ s' = -1) ∧
      ∀ t : ℝ, 0 < t → t < δ →
        ⌊(q : ℝ) + (s : ℝ) * t - β + 1⌋ = a ∧
        (if (a : ℝ) ≤ (q : ℝ) + (s : ℝ) * t then (1 : ℤ) else -1) = ε ∧
        |(q : ℝ) + (s : ℝ) * t - (a : ℝ)| = (q' : ℝ) + (s' : ℝ) * t := by
  set u : ℝ := (q : ℝ) - β + 1
  rcases hs with rfl | rfl
  · set a : ℤ := ⌊u⌋; have hu_lo := Int.floor_le u; have hu_hi := Int.lt_floor_add_one u
    by_cases hqa : (a : ℝ) ≤ q
    · have h1 : q - a < 1 := by exact_mod_cast (show (q : ℝ) - a < 1 by linarith)
      exact ⟨a, 1, q - a, 1, (a : ℝ) + 1 - u, by linarith, Or.inl rfl, Or.inl rfl, by ring,
        rfl, by exact_mod_cast sub_nonneg.mpr hqa, h1.le, fun _ ↦ h1, fun _ ↦ rfl,
        fun h ↦ absurd h h1.ne, fun t _ _ ↦ rat_step_eval (by push_cast; linarith)
          (by push_cast; linarith) (Or.inl rfl) (by push_cast; linarith) (by ring) rfl⟩
    · push Not at hqa; have h0 : 0 < (a : ℚ) - q := by exact_mod_cast sub_pos.mpr hqa
      have h1 : (a : ℚ) - q < 1 := by exact_mod_cast (show (a : ℝ) - q < 1 by linarith)
      exact ⟨a, -1, a - q, -1, min ((a : ℝ) + 1 - u) ((a : ℝ) - q),
        lt_min (by linarith) (by linarith), Or.inr rfl, Or.inr rfl, by ring, rfl, h0.le, h1.le,
        fun _ ↦ h1, fun h ↦ absurd h h0.ne', fun h ↦ absurd h h1.ne, fun t _ htδ ↦
        rat_step_eval (by push_cast; linarith)
          (by push_cast; linarith [lt_of_lt_of_le htδ (min_le_left _ _)]) (Or.inr rfl)
          (by push_cast; linarith [lt_of_lt_of_le htδ (min_le_right _ _)]) (by ring) rfl⟩
  · set a : ℤ := if (⌊u⌋ : ℝ) = u then ⌊u⌋ - 1 else ⌊u⌋
    have ha_bds : (a : ℝ) < u ∧ u ≤ (a : ℝ) + 1 := by
      dsimp only [a]; split_ifs with heq
      · push_cast; constructor <;> linarith
      · exact ⟨lt_of_le_of_ne (Int.floor_le u) heq, (Int.lt_floor_add_one u).le⟩
    by_cases hqa : (a : ℝ) < q
    · have h0 : 0 < q - a := by exact_mod_cast sub_pos.mpr hqa
      have hq1 : q - a = 1 → β = 1 := fun h ↦ by
        have : (q : ℝ) - a = 1 := by exact_mod_cast h
        dsimp only [u] at ha_bds; linarith
      exact ⟨a, 1, q - a, -1, min 1 (min (u - a) ((q : ℝ) - a)),
        lt_min zero_lt_one (lt_min (by linarith) (by linarith)), Or.inl rfl, Or.inr rfl, by ring,
        rfl, h0.le, by exact_mod_cast (show (q : ℝ) - a ≤ 1 by linarith),
        fun h ↦ absurd h (by decide), fun h ↦ absurd h h0.ne', fun h ↦ ⟨hq1 h, rfl⟩,
        fun t _ htδ ↦ by
          have ht1 := lt_of_lt_of_le htδ ((min_le_right _ _).trans (min_le_left _ _))
          have ht2 := lt_of_lt_of_le htδ ((min_le_right _ _).trans (min_le_right _ _))
          exact rat_step_eval (by push_cast; linarith) (by push_cast; linarith) (Or.inl rfl)
            (by push_cast; linarith) (by ring) rfl⟩
    · push Not at hqa
      have h1 : (a : ℚ) - q < 1 := by exact_mod_cast (show (a : ℝ) - q < 1 by linarith)
      exact ⟨a, -1, a - q, 1, min 1 (u - a), lt_min zero_lt_one (by linarith), Or.inr rfl,
        Or.inl rfl, by ring, rfl, by exact_mod_cast sub_nonneg.mpr hqa, h1.le,
        fun h ↦ absurd h (by decide), fun _ ↦ rfl, fun h ↦ absurd h h1.ne, fun t _ htδ ↦
        rat_step_eval (by push_cast; linarith [lt_of_lt_of_le htδ (min_le_right _ _)])
          (by push_cast; linarith) (Or.inr rfl) (by push_cast; linarith) (by ring) rfl⟩

private def ratMeasure (q : ℚ) : ℕ :=
  if q = 0 then 0 else if q = 1 then 1 else q.den + 1

private lemma rat_tail_germ {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∀ m : ℕ, ∀ (q' : ℚ) (s' : ℤ),
      ratMeasure q' = m → 0 ≤ q' → q' ≤ 1 → (s' = 1 ∨ s' = -1) →
      (q' = 0 → s' = 1) → (q' = 1 → α = 1 ∧ s' = -1) →
      ∃ (S : List (ℤ × ℤ)) (δ : ℝ) (yOfT : ℝ → ℝ),
        0 < δ ∧ (q' ≠ 0 → 1 ≤ S.length) ∧ (∀ p ∈ S, p.2 = 1 ∨ p.2 = -1) ∧
        yOfT 0 = 0 ∧ StrictMonoOn yOfT (Icc 0 δ) ∧ ContinuousOn yOfT (Icc 0 δ) ∧
        (∀ t ∈ Ico 0 δ, alphaTailAction S (yOfT t) = (q' : ℝ) + (s' : ℝ) * t) ∧
        (∀ t ∈ Ico 0 δ, AlphaTailNonzero S (yOfT t)) ∧
        (∀ t ∈ Ioo 0 δ, ∀ j ≤ S.length, 0 < alphaTailAction (S.drop j) (yOfT t)) ∧
        (∀ (x : ℝ) (k₀ : ℕ) (t : ℝ), 0 < t → t < δ →
          alphaOrbit α x k₀ = (q' : ℝ) + (s' : ℝ) * t →
          (∀ (j : ℕ) (hj : j < S.length),
            (alphaDigit α x (k₀ + j + 1), alphaSign α x (k₀ + j + 1)) = S[j]) ∧
          (∀ j ≤ S.length, alphaOrbit α x (k₀ + j) = alphaTailAction (S.drop j) (yOfT t))) := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro q' s' hm hq0 hq1 hs' h0s h1s
    by_cases hq_zero : q' = 0
    · obtain rfl : s' = 1 := h0s hq_zero
      exact ⟨[], 1, id, zero_lt_one, (absurd hq_zero ·), fun _ h ↦ by simp at h, rfl,
        strictMonoOn_id, continuousOn_id, fun t _ ↦ by simp [hq_zero], fun _ _ ↦ by simp,
        fun _ ht j hj ↦ by obtain rfl : j = 0 := Nat.le_zero.mp hj; exact ht.1,
        fun _ _ _ _ _ horb ↦ ⟨fun _ hj ↦ by simp at hj, fun j hj ↦ by
          obtain rfl : j = 0 := Nat.le_zero.mp hj; simpa [hq_zero] using horb⟩⟩
    · have hq_pos : 0 < q' := lt_of_le_of_ne hq0 (Ne.symm hq_zero)
      set u := q'⁻¹; set s_next := -s'
      have hs_next : s_next = 1 ∨ s_next = -1 := by rcases hs' with rfl | rfl <;> simp [s_next]
      obtain ⟨a, ε, q'', s'', δ_step, hδ_step, hε, hs'', hu_eq, hεs,
        hq''0, hq''1, hs1_lt, hq''_zero, hq''_one, hg⟩ :=
        rat_one_step_germ_strong α hα0 hα1 u hs_next
      have hm_lt : ratMeasure q'' < m := by
        rw [← hm]; have hεsq : (ε : ℚ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
        have hq''_eq : q'' = (ε : ℚ) * (u - a) := by
          rw [hu_eq, show (ε : ℚ) * ((a : ℚ) + ε * q'' - a) = ((ε : ℚ) * ε) * q'' by ring,
            hεsq, one_mul]
        by_cases hq'1 : q' = 1
        · obtain ⟨_, hs'_eq⟩ := h1s hq'1
          have hq''_int : q'' = ((ε * (1 - a) : ℤ) : ℚ) := by
            rw [hq''_eq, show u = 1 by simp [u, hq'1]]; push_cast; ring
          have hle : 0 ≤ ε * (1 - a) := by exact_mod_cast hq''_int ▸ hq''0
          have hlt : ε * (1 - a) < 1 := by
            exact_mod_cast hq''_int ▸ hs1_lt (by simp [s_next, hs'_eq])
          simp [ratMeasure, hq'1, show q'' = 0 by
            rw [hq''_int, show ε * (1 - a) = 0 by omega]; simp]
        · have hna : q'.num.natAbs < q'.den := by
            have := Rat.num_pos.mpr hq_pos
            have := Rat.num_lt_denom_iff.mpr (lt_of_le_of_ne hq1 hq'1); omega
          have hlt := lt_of_le_of_lt ((hq''_eq ▸ Nat.le_of_dvd u.pos
            (rat_sub_intCast_den_dvd u a ε)).trans (Nat.le_of_dvd
            (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq_zero)) (rat_inv_den_dvd_natAbs hq_zero)))
            hna
          dsimp only [ratMeasure]; simp only [hq_zero, ↓reduceIte, hq'1]; split_ifs <;> omega
      obtain ⟨S', δ₁, yOfT₁, hδ₁, _, hS', hy0, hyMono, hyCont, hTail, hNZ, hTailPos, hOrb⟩ :=
        ih (ratMeasure q'') hm_lt q'' s'' rfl hq''0 hq''1 hs'' hq''_zero hq''_one
      set qR : ℝ := (q' : ℝ); have hqR_pos : 0 < qR := Rat.cast_pos.mpr hq_pos
      set δ' := min δ_step δ₁; have hδ'_pos := lt_min hδ_step hδ₁
      set δ := min (qR / 2) (qR ^ 2 * δ' / 4)
      have hδ_pos : 0 < δ := lt_min (half_pos hqR_pos) (by positivity)
      set f : ℝ → ℝ := fun t ↦ t / (qR * (qR + (s' : ℝ) * t))
      have hf_dlb : ∀ t ∈ Icc 0 δ, qR / 2 ≤ qR + (s' : ℝ) * t := fun t ht ↦ by
        have := ht.2.trans (min_le_left _ _)
        rcases hs' with rfl | rfl <;> push_cast <;> linarith [ht.1]
      have hf_dpos : ∀ t ∈ Icc 0 δ, 0 < qR * (qR + (s' : ℝ) * t) := fun t ht ↦
        mul_pos hqR_pos (lt_of_lt_of_le (half_pos hqR_pos) (hf_dlb t ht))
      have hf_lt : ∀ t ∈ Icc 0 δ, f t < δ' := fun t ht ↦ by
        have hlb : qR ^ 2 / 2 ≤ qR * (qR + (s' : ℝ) * t) := by have := hf_dlb t ht; nlinarith
        have hle := div_le_div₀ (by positivity) (ht.2.trans (min_le_right _ _)) (by positivity) hlb
        rw [show (qR ^ 2 * δ' / 4) / (qR ^ 2 / 2) = δ' / 2 by field_simp [hqR_pos.ne']; ring]
          at hle; linarith [half_lt_self hδ'_pos]
      have hf_mono : StrictMonoOn f (Icc 0 δ) := fun t₁ ht₁ t₂ ht₂ hlt ↦ by
        dsimp only [f]; rw [div_lt_div_iff₀ (hf_dpos t₁ ht₁) (hf_dpos t₂ ht₂)]
        nlinarith [sq_pos_of_pos hqR_pos,
          show t₁ * (qR * (qR + (s' : ℝ) * t₂)) - t₂ * (qR * (qR + (s' : ℝ) * t₁)) =
            (t₁ - t₂) * qR ^ 2 by ring]
      have hf_maps : MapsTo f (Icc 0 δ) (Icc 0 δ₁) := fun t ht ↦
        ⟨div_nonneg ht.1 (hf_dpos t ht).le, (hf_lt t ht).le.trans (min_le_right _ _)⟩
      have hft_Ico : ∀ t ∈ Ico 0 δ, f t ∈ Ico 0 δ₁ := fun t ht ↦
        ⟨(hf_maps ⟨ht.1, ht.2.le⟩).1, (hf_lt t ⟨ht.1, ht.2.le⟩).trans_le (min_le_right _ _)⟩
      have hf_inv : ∀ t ∈ Icc 0 δ, ((u : ℝ) + (s_next : ℝ) * f t)⁻¹ = qR + (s' : ℝ) * t :=
        fun t ht ↦ by
          have hd_ne := (lt_of_lt_of_le (half_pos hqR_pos) (hf_dlb t ht)).ne'
          rw [show (u : ℝ) + (s_next : ℝ) * f t = (qR + (s' : ℝ) * t)⁻¹ by
            dsimp only [f]; rw [show (u : ℝ) = qR⁻¹ by simp [u, qR],
              show (s_next : ℝ) = -(s' : ℝ) by simp [s_next]]
            field_simp [hqR_pos.ne', hd_ne]; ring, inv_inv]
      have hlin_eq : ∀ t : ℝ, (a : ℝ) + (ε : ℝ) * ((q'' : ℝ) + (s'' : ℝ) * t) =
          (u : ℝ) + (s_next : ℝ) * t := fun t ↦ by
        rw [show (u : ℝ) = (a : ℝ) + (ε : ℝ) * q'' from by exact_mod_cast hu_eq,
          show (s_next : ℝ) = (ε : ℝ) * s'' from by exact_mod_cast hεs.symm]; ring
      refine ⟨(a, ε) :: S', δ, fun t ↦ yOfT₁ (f t), hδ_pos, fun _ ↦ by simp,
        fun p hp ↦ (List.mem_cons.mp hp).elim (· ▸ hε) (hS' p), by simp [f, hy0],
        hyMono.comp hf_mono hf_maps, hyCont.comp (continuousOn_id.div (continuousOn_const.mul
          (continuousOn_const.add (continuousOn_const.mul continuousOn_id)))
          fun t ht ↦ (hf_dpos t ht).ne') hf_maps,
        fun t ht ↦ by rw [alphaTailAction_cons, hTail (f t) (hft_Ico t ht), hlin_eq,
          hf_inv t ⟨ht.1, ht.2.le⟩], fun t ht ↦ ?_, fun t ht j hj ↦ ?_,
        fun x k₀ t ht0 htδ horb ↦ ?_⟩
      · rw [alphaTailNonzero_cons, hTail (f t) (hft_Ico t ht), hlin_eq]
        exact ⟨fun h0 ↦ (lt_of_lt_of_le (half_pos hqR_pos) (hf_dlb t ⟨ht.1, ht.2.le⟩)).ne'
          (by have heq := hf_inv t ⟨ht.1, ht.2.le⟩; rw [h0, inv_zero] at heq; exact heq.symm),
          hNZ (f t) (hft_Ico t ht)⟩
      · have hft : f t ∈ Ioo 0 δ₁ :=
          ⟨div_pos ht.1 (hf_dpos t ⟨ht.1.le, ht.2.le⟩), (hft_Ico t ⟨ht.1.le, ht.2⟩).2⟩
        rcases j with _ | j'
        · rw [List.drop_zero, alphaTailAction_cons, hTail (f t) ⟨hft.1.le, hft.2⟩, hlin_eq,
            hf_inv t ⟨ht.1.le, ht.2.le⟩]
          exact lt_of_lt_of_le (half_pos hqR_pos) (hf_dlb t ⟨ht.1.le, ht.2.le⟩)
        · exact hTailPos (f t) hft j' (by simpa using hj)
      · have htIcc : t ∈ Icc 0 δ := ⟨ht0.le, htδ.le⟩
        have hft_pos : 0 < f t := div_pos ht0 (hf_dpos t htIcc); have hft_lt := hf_lt t htIcc
        have hk₀_pos : 0 < alphaOrbit α x k₀ :=
          horb.symm ▸ lt_of_lt_of_le (half_pos hqR_pos) (hf_dlb t htIcc)
        have hinv_eq : (alphaOrbit α x k₀)⁻¹ = (u : ℝ) + (s_next : ℝ) * f t := by
          have := hf_inv t htIcc; rw [← horb] at this; rw [← this, inv_inv]
        obtain ⟨hfl, hsgn, horb_abs⟩ := hg (f t) hft_pos (hft_lt.trans_le (min_le_left _ _))
        have hdig1 : alphaDigit α x (k₀ + 1) = a := by
          simp only [alphaDigit_succ, hk₀_pos.ne', ↓reduceIte, hinv_eq, hfl]
        have hsig1 : alphaSign α x (k₀ + 1) = ε := by
          simp only [alphaSign_succ, hk₀_pos.ne', ↓reduceIte, hdig1, hinv_eq, hsgn]
        obtain ⟨hpref_t, horb_t⟩ := hOrb x (k₀ + 1) (f t) hft_pos
          (hft_lt.trans_le (min_le_right _ _)) (by
            rw [alphaOrbit_succ, alphaGaussMap_of_ne_zero hk₀_pos.ne', hinv_eq, hfl]
            exact horb_abs)
        refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
        · rcases j with _ | j'
          · rw [Nat.add_zero, Nat.add_zero, hdig1, hsig1]; rfl
          · rw [show k₀ + (j' + 1) + 1 = k₀ + 1 + j' + 1 by ring]
            exact hpref_t j' (by simpa using hj)
        · rcases j with _ | j'
          · rw [Nat.add_zero, List.drop_zero, horb, alphaTailAction_cons,
              hTail (f t) ⟨hft_pos.le, hft_lt.trans_le (min_le_right _ _)⟩, hlin_eq, hf_inv t htIcc]
          · rw [show k₀ + (j' + 1) = k₀ + 1 + j' by ring]; exact horb_t j' (by simpa using hj)

/-- Monotonicity/antitonicity and exact open interval image of `alphaBlockAction a₀ε₀ S` on
`(0, δ)`. -/
theorem blockAction_interval_props {a₀ε₀ : ℤ × ℤ} {S : List (ℤ × ℤ)} {r : ℚ} {s : ℤ}
    {δ : ℝ} (hs : s = 1 ∨ s = -1) (hδ : 0 < δ)
    (hdet : (blockCoeffs a₀ε₀ S).2.1 * (blockCoeffs a₀ε₀ S).2.2.1 -
      (blockCoeffs a₀ε₀ S).1 * (blockCoeffs a₀ε₀ S).2.2.2 = s)
    (h0 : alphaBlockAction a₀ε₀ S 0 = (r : ℝ)) (hnz : ∀ y ∈ Ico 0 δ, AlphaTailNonzero S y)
    (hden_pos : ∀ y ∈ Icc 0 δ,
      0 < ((blockCoeffs a₀ε₀ S).2.2.1 : ℝ) + ((blockCoeffs a₀ε₀ S).2.2.2 : ℝ) * y) :
    (if s = 1 then StrictMonoOn (alphaBlockAction a₀ε₀ S) (Ico 0 δ)
      else StrictAntiOn (alphaBlockAction a₀ε₀ S) (Ico 0 δ)) ∧ ∃ η > 0,
      if s = 1 then alphaBlockAction a₀ε₀ S '' Ioo 0 δ = Ioo (r : ℝ) ((r : ℝ) + η)
      else alphaBlockAction a₀ε₀ S '' Ioo 0 δ = Ioo ((r : ℝ) - η) (r : ℝ) := by
  set res := blockCoeffs a₀ε₀ S
  set φ : ℝ → ℝ := fun y ↦
    ((res.1 : ℝ) + (res.2.1 : ℝ) * y) / ((res.2.2.1 : ℝ) + (res.2.2.2 : ℝ) * y)
  have hφ_eq : ∀ y ∈ Ico 0 δ, alphaBlockAction a₀ε₀ S y = φ y :=
    fun y hy ↦ blockCoeffs_eval a₀ε₀ S y (hnz y hy)
  have hφ0 : φ 0 = r := by rw [← hφ_eq 0 ⟨le_rfl, hδ⟩, h0]
  have hφ_sub : ∀ y₁ ∈ Icc 0 δ, ∀ y₂ ∈ Icc 0 δ, φ y₂ - φ y₁ = (s : ℝ) * (y₂ - y₁) /
      (((res.2.2.1 : ℝ) + (res.2.2.2 : ℝ) * y₂) * ((res.2.2.1 : ℝ) + (res.2.2.2 : ℝ) * y₁)) :=
    fun y₁ hy₁ y₂ hy₂ ↦ by
      dsimp only [φ]; rw [div_sub_div _ _ (hden_pos y₂ hy₂).ne' (hden_pos y₁ hy₁).ne']
      congr 1; rw [← show ((res.2.1 * res.2.2.1 - res.1 * res.2.2.2 : ℤ) : ℝ) = s from
        by exact_mod_cast hdet]; push_cast; ring
  have hφ_cont : ContinuousOn φ (Icc 0 δ) :=
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      fun y hy ↦ (hden_pos y hy).ne'
  have himg_eq : alphaBlockAction a₀ε₀ S '' Ioo 0 δ = φ '' Ioo 0 δ := by
    ext z; constructor <;> rintro ⟨y, hy, rfl⟩
    exacts [⟨y, hy, (hφ_eq y ⟨hy.1.le, hy.2⟩).symm⟩, ⟨y, hy, hφ_eq y ⟨hy.1.le, hy.2⟩⟩]
  rcases hs with rfl | rfl
  · have hφ_m : StrictMonoOn φ (Icc 0 δ) := fun y₁ hy₁ y₂ hy₂ hlt ↦ by
      have h := hφ_sub y₁ hy₁ y₂ hy₂; simp only [Int.cast_one, one_mul] at h
      linarith [div_pos (sub_pos.mpr hlt) (mul_pos (hden_pos y₂ hy₂) (hden_pos y₁ hy₁))]
    have hm_ba : StrictMonoOn (alphaBlockAction a₀ε₀ S) (Ico 0 δ) := fun y₁ hy₁ y₂ hy₂ hlt ↦ by
      rw [hφ_eq y₁ hy₁, hφ_eq y₂ hy₂]; exact hφ_m ⟨hy₁.1, hy₁.2.le⟩ ⟨hy₂.1, hy₂.2.le⟩ hlt
    have hη : 0 < φ δ - r := by
      rw [← hφ0]; exact sub_pos.mpr (hφ_m ⟨le_rfl, hδ.le⟩ ⟨hδ.le, le_rfl⟩ hδ)
    refine ⟨by simp [hm_ba], φ δ - r, hη, ?_⟩
    simp only [↓reduceIte, himg_eq, show (r : ℝ) + (φ δ - r) = φ δ by ring]; ext z; refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨hφ0 ▸ hφ_m ⟨le_rfl, hδ.le⟩ ⟨hy.1.le, hy.2.le⟩ hy.1,
        hφ_m ⟨hy.1.le, hy.2.le⟩ ⟨hδ.le, le_rfl⟩ hy.2⟩
    · intro hz
      obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc hδ.le hφ_cont ⟨hφ0 ▸ hz.1.le, hz.2.le⟩
      exact ⟨y, ⟨lt_of_le_of_ne hy.1 fun h ↦ hz.1.ne' (by rw [← h, hφ0]),
        lt_of_le_of_ne hy.2 fun h ↦ hz.2.ne (by rw [h])⟩, rfl⟩
  · have hφ_a : StrictAntiOn φ (Icc 0 δ) := fun y₁ hy₁ y₂ hy₂ hlt ↦ by
      have h := hφ_sub y₁ hy₁ y₂ hy₂; simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at h
      linarith [div_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hlt))
        (mul_pos (hden_pos y₂ hy₂) (hden_pos y₁ hy₁))]
    have ha_ba : StrictAntiOn (alphaBlockAction a₀ε₀ S) (Ico 0 δ) := fun y₁ hy₁ y₂ hy₂ hlt ↦ by
      rw [hφ_eq y₁ hy₁, hφ_eq y₂ hy₂]; exact hφ_a ⟨hy₁.1, hy₁.2.le⟩ ⟨hy₂.1, hy₂.2.le⟩ hlt
    have hη : 0 < (r : ℝ) - φ δ := by
      rw [← hφ0]; exact sub_pos.mpr (hφ_a ⟨le_rfl, hδ.le⟩ ⟨hδ.le, le_rfl⟩ hδ)
    refine ⟨by simp [ha_ba], (r : ℝ) - φ δ, hη, ?_⟩
    simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, himg_eq,
      show (r : ℝ) - ((r : ℝ) - φ δ) = φ δ by ring]; ext z; refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨hφ_a ⟨hy.1.le, hy.2.le⟩ ⟨hδ.le, le_rfl⟩ hy.2,
        hφ0 ▸ hφ_a ⟨le_rfl, hδ.le⟩ ⟨hy.1.le, hy.2.le⟩ hy.1⟩
    · intro hz
      obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc' hδ.le hφ_cont ⟨hz.1.le, hφ0 ▸ hz.2.le⟩
      exact ⟨y, ⟨lt_of_le_of_ne hy.1 fun h ↦ hz.2.ne (by rw [← h, hφ0]),
        lt_of_le_of_ne hy.2 fun h ↦ hz.1.ne' (by rw [h])⟩, rfl⟩

private lemma rat_germ_block_aux {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (r : ℚ) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ (a₀ε₀ : ℤ × ℤ) (S : List (ℤ × ℤ)) (δ : ℝ),
      0 < δ ∧ δ ≤ α ∧ (a₀ε₀.2 = 1 ∨ a₀ε₀.2 = -1) ∧ (∀ p ∈ S, p.2 = 1 ∨ p.2 = -1) ∧
      ((blockCoeffs a₀ε₀ S).2.1 * (blockCoeffs a₀ε₀ S).2.2.1 -
        (blockCoeffs a₀ε₀ S).1 * (blockCoeffs a₀ε₀ S).2.2.2 = s) ∧
      alphaBlockAction a₀ε₀ S 0 = (r : ℝ) ∧
      (∀ y ∈ Ico 0 δ, AlphaTailNonzero S y) ∧
      (∀ y ∈ Ioo 0 δ, BlockPrefixProps α a₀ε₀ S y) ∧
      IsAdmissibleAlphaBlock α a₀ε₀ S ∧ (r.den ≠ 1 → 1 ≤ S.length) := by
  obtain ⟨a₀, ε₀, q₀', s₀', δ₀, hδ₀, hε₀, hs₀', hr_eq, hεs, hq₀0, hq₀1, _, h0s, h1s_bar, hg0⟩ :=
    rat_one_step_germ_strong (alphaBar α) (alphaBar_pos α) (alphaBar_le_one hα0.le hα1) r hs
  have h1s : q₀' = 1 → α = 1 ∧ s₀' = -1 := fun hq ↦ by
    obtain ⟨hbar1, hs'⟩ := h1s_bar hq
    refine ⟨?_, hs'⟩
    rcases le_total α (1 / 2) with hle | hge
    · rw [alphaBar_of_le_half hle] at hbar1; linarith
    · rwa [alphaBar_of_ge_half hge] at hbar1
  obtain ⟨S, δ₁, yOfT, hδ₁, hS_len, hS_signs, hy0, hyMono, hyCont, hTail, hNZ, hTailPos, hOrb⟩ :=
    rat_tail_germ hα0 hα1 (ratMeasure q₀') q₀' s₀' rfl hq₀0 hq₀1 hs₀' h0s h1s
  set δ_t := min δ₀ δ₁; have hδ_t := lt_min hδ₀ hδ₁
  have hdt2 : δ_t / 2 ≤ δ₁ := (half_lt_self hδ_t).le.trans (min_le_right _ _)
  set δ := min α (yOfT (δ_t / 2))
  have hδ_pos : 0 < δ :=
    lt_min hα0 (hy0 ▸ hyMono ⟨le_rfl, hδ₁.le⟩ ⟨(half_pos hδ_t).le, hdt2⟩ (half_pos hδ_t))
  have hinv : ∀ y ∈ Icc 0 δ, ∃ t ∈ Icc 0 (δ_t / 2), yOfT t = y := fun y hy ↦
    intermediate_value_Icc (half_pos hδ_t).le (hyCont.mono (Icc_subset_Icc_right hdt2))
      ⟨by rw [hy0]; exact hy.1, hy.2.trans (min_le_right _ _)⟩
  have hnz_Icc : ∀ y ∈ Icc 0 δ, AlphaTailNonzero S y := fun y hy ↦ by
    obtain ⟨t, ht, rfl⟩ := hinv y hy
    exact hNZ t ⟨ht.1, ht.2.trans_lt ((half_lt_self hδ_t).trans_le (min_le_right _ _))⟩
  have hev_t : ∀ t ∈ Icc 0 (δ_t / 2),
      alphaBlockAction (a₀, ε₀) S (yOfT t) = (r : ℝ) + (s : ℝ) * t := fun t ht ↦ by
    rw [alphaBlockAction_def, hTail t ⟨ht.1, ht.2.trans_lt
      ((half_lt_self hδ_t).trans_le (min_le_right _ _))⟩,
      show (r : ℝ) = (a₀ : ℝ) + (ε₀ : ℝ) * q₀' from by exact_mod_cast hr_eq,
      show (s : ℝ) = (ε₀ : ℝ) * s₀' from by exact_mod_cast hεs.symm]; ring
  have h0_eq : alphaBlockAction (a₀, ε₀) S 0 = r := by
    rw [← hy0, hev_t 0 ⟨le_rfl, (half_pos hδ_t).le⟩, mul_zero, add_zero]
  have hpref : ∀ y ∈ Ioo 0 δ, BlockPrefixProps α (a₀, ε₀) S y := fun y hy ↦ by
    obtain ⟨t, ht, rfl⟩ := hinv y ⟨hy.1.le, hy.2.le⟩
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h0 ↦ by rw [← h0, hy0] at hy; exact hy.1.ne' rfl
    have ht1 := ht.2.trans_lt ((half_lt_self hδ_t).trans_le (min_le_right _ _))
    rw [blockPrefixProps_iff, hev_t t ht]
    obtain ⟨hfl0, hsgn0, horb0⟩ :=
      hg0 t ht0 (ht.2.trans_lt ((half_lt_self hδ_t).trans_le (min_le_left _ _)))
    have hd0 : alphaDigit α ((r : ℝ) + (s : ℝ) * t) 0 = a₀ := by
      rw [alphaDigit_zero, hfl0]
    have hs0 : alphaSign α ((r : ℝ) + (s : ℝ) * t) 0 = ε₀ := by
      rw [alphaSign_zero, alphaDigit_zero, hfl0]; exact hsgn0
    have ho0 : alphaOrbit α ((r : ℝ) + (s : ℝ) * t) 0 = (q₀' : ℝ) + (s₀' : ℝ) * t := by
      rw [alphaOrbit_zero, alphaMod_def, hfl0]; exact horb0
    obtain ⟨hpt, hot⟩ := hOrb ((r : ℝ) + (s : ℝ) * t) 0 t ht0 ht1 ho0
    refine ⟨Prod.ext hd0 hs0, List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_,
      by simpa using hot S.length le_rfl,
      fun j hj ↦ ⟨by simpa using hot j hj, hTailPos t ⟨ht0, ht1⟩ j hj⟩⟩
    rw [alphaPrefix_getElem _ _ _ hj₁]; simpa using hpt j hj₂
  have hδ_le_one : δ ≤ 1 := (min_le_left _ _).trans hα1
  have hden_Icc := blockCoeffs_den_pos_of_pref_of_pos hα0 hα1 hδ_pos hδ_le_one
    (a₀ε₀ := (a₀, ε₀)) hε₀ hS_signs (fun y hy ↦ hnz_Icc y ⟨hy.1.le, hy.2.le⟩) hpref
  set res := blockCoeffs (a₀, ε₀) S
  have hdet_eq : res.2.1 * res.2.2.1 - res.1 * res.2.2.2 = s := by
    have hy_h : δ / 2 ∈ Ioo 0 δ := ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩
    obtain ⟨t, ht, hyt⟩ := hinv (δ / 2) ⟨hy_h.1.le, hy_h.2.le⟩
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h0 ↦ by rw [← h0, hy0] at hyt; exact hy_h.1.ne hyt
    have hsub := alphaBlockAction_sub (a₀, ε₀) S (hnz_Icc 0 ⟨le_rfl, hδ_pos.le⟩)
      (hnz_Icc (δ / 2) ⟨hy_h.1.le, hy_h.2.le⟩)
    have hh : alphaBlockAction (a₀, ε₀) S (δ / 2) = (r : ℝ) + (s : ℝ) * t := hyt ▸ hev_t t ht
    rw [sub_zero, hh, h0_eq, add_sub_cancel_left] at hsub
    have hdp := mul_pos (hden_Icc (δ / 2) ⟨hy_h.1.le, hy_h.2.le⟩) (hden_Icc 0 ⟨le_rfl, hδ_pos.le⟩)
    rcases blockCoeffs_det (a₀ε₀ := (a₀, ε₀)) hε₀ hS_signs with hd | hd <;>
      rcases hs with rfl | rfl
    · exact hd
    · simp only [hd, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul] at hsub
      linarith [ht0, div_pos hy_h.1 hdp]
    · simp only [hd, Int.cast_neg, Int.cast_one, neg_one_mul, neg_div, one_mul] at hsub
      linarith [ht0, div_pos hy_h.1 hdp]
    · exact hd
  refine ⟨(a₀, ε₀), S, δ, hδ_pos, min_le_left _ _, hε₀, hS_signs, hdet_eq, h0_eq,
    fun y hy ↦ hnz_Icc y ⟨hy.1, hy.2.le⟩, hpref, ?_, fun hden ↦ hS_len fun h0 ↦ ?_⟩
  · obtain ⟨y, hy_irr, hy0', hyδ⟩ := exists_irrational_btwn hδ_pos; have hp := hpref y ⟨hy0', hyδ⟩
    exact ⟨alphaBlockAction (a₀, ε₀) S y,
      (irrational_alphaBlockAction_iff hε₀ hS_signs (hnz_Icc y ⟨hy0'.le, hyδ.le⟩)).mpr hy_irr,
      hp.1, hp.2.1⟩
  · rw [h0, mul_zero, add_zero] at hr_eq; rw [hr_eq] at hden; exact hden (Rat.den_intCast a₀)

/-- Rational germ block construction (`\label{cilindri}`, `BCM.tex:462-477`): for
$\alpha \in (0, 1)$, $r \in \mathbb{Q}$, and orientation $s \in \{1, -1\}$, there exists an
$\alpha$-admissible block `(a₀ε₀, S)` with `S · 0 = r`, determinant `s`, and prefix stability on a
germ `(0, δ)` with `δ ≤ alphaBar α`. -/
theorem rat_germ_block_of_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (r : ℚ) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ (a₀ε₀ : ℤ × ℤ) (S : List (ℤ × ℤ)) (δ : ℝ),
      0 < δ ∧ δ ≤ alphaBar α ∧ (a₀ε₀.2 = 1 ∨ a₀ε₀.2 = -1) ∧
      (∀ p ∈ S, p.2 = 1 ∨ p.2 = -1) ∧
      ((blockCoeffs a₀ε₀ S).2.1 * (blockCoeffs a₀ε₀ S).2.2.1 -
        (blockCoeffs a₀ε₀ S).1 * (blockCoeffs a₀ε₀ S).2.2.2 = s) ∧
      alphaBlockAction a₀ε₀ S 0 = (r : ℝ) ∧
      (∀ y ∈ Ico 0 δ, AlphaTailNonzero S y) ∧
      (∀ y ∈ Ioo 0 δ, BlockPrefixProps α a₀ε₀ S y) ∧
      IsAdmissibleAlphaBlock α a₀ε₀ S ∧ (r.den ≠ 1 → 1 ≤ S.length) := by
  obtain ⟨a₀ε₀, S, δ, hδ_pos, hδ_α, rest⟩ := rat_germ_block_aux hα0 hα1.le r hs
  exact ⟨a₀ε₀, S, δ, hδ_pos, hδ_α.trans (le_alphaBar α), rest⟩

/-- Rational germ block construction: for $\alpha \in [1/2, 1]$, $r \in \mathbb{Q}$, and
orientation $s \in \{1, -1\}$, there exists an $\alpha$-admissible block `(a₀ε₀, S)` with
`S · 0 = r`, determinant `s`, and prefix stability on a germ `(0, δ)`. -/
theorem rat_germ_block {α : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (r : ℚ) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ (a₀ε₀ : ℤ × ℤ) (S : List (ℤ × ℤ)) (δ : ℝ),
      0 < δ ∧ δ ≤ α ∧ (a₀ε₀.2 = 1 ∨ a₀ε₀.2 = -1) ∧ (∀ p ∈ S, p.2 = 1 ∨ p.2 = -1) ∧
      ((blockCoeffs a₀ε₀ S).2.1 * (blockCoeffs a₀ε₀ S).2.2.1 -
        (blockCoeffs a₀ε₀ S).1 * (blockCoeffs a₀ε₀ S).2.2.2 = s) ∧
      alphaBlockAction a₀ε₀ S 0 = (r : ℝ) ∧
      (∀ y ∈ Ico 0 δ, AlphaTailNonzero S y) ∧
      (∀ y ∈ Ioo 0 δ, BlockPrefixProps α a₀ε₀ S y) ∧
      IsAdmissibleAlphaBlock α a₀ε₀ S ∧ (r.den ≠ 1 → 1 ≤ S.length) :=
  rat_germ_block_aux (by linarith) hα1 r hs

end RationalGerm

end Papers.arxiv_2401_17679
