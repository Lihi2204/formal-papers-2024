module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alphonse Finel, "A fast and robust discrete
   FFT-based solver for computational homogenization", arXiv:2405.11168,
   https://arxiv.org/abs/2405.11168v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.Analysis.Fourier.FiniteAbelian
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Core Definitions: Tetrahedral Stencil, Subgrids, and Discrete Fourier Transforms

Foundational definitions and APIs for the discrete tetrahedral FFT-based homogenization scheme
of Finel (`arXiv:2405.11168`, Sections 2.1–2.2):

1. **Periodic simple-cubic grid and FCC subgrids (`sec:discretization`)**:
   `Cell N` ($(\mathbb{Z}/N_1\mathbb{Z}) \times (\mathbb{Z}/N_2\mathbb{Z}) \times
   (\mathbb{Z}/N_3\mathbb{Z})$ with $N_i$ even), parity homomorphism `cellParity`, FCC strain
   subgrids `StrainSubgrid` ($A, B$) and FCC displacement subgrids `DispSubgrid` ($1, 2$), and
   exact half-grid cardinality `two_mul_card_strainSubgrid`.
2. **Tetrahedral finite-difference operators (`eq:DA1`–`eq:DA2`, `eq:deps`, `eq:eps`)**:
   `cornerOffset`, `tetSign`, `tetOpA1`, `centralSymmTetOp`, `tetOp`, `symmProd`, `fluctStrain`,
   `totalStrain`, constitutive `stressField`, subgrid localization, and zero spatial average under
   periodic boundary conditions.
3. **Full-grid and subgrid DFTs (`subsec:FT`, `eq:FT`–`eq:IFT_2`, `eq:FT_u`–`eq:IFT_u`)**:
   `cellAddCharEquiv`, `qVec`, `halfShiftPhase`, `dispChar`, `scDFT`, `scIFT`, `dispDFT`,
   `dispIFT`, `strainSubgridDFT`, `dispSubgridDFT`, exact inversion (including off-subgrid
   vanishing), and Parseval identities via `PaperLib.Analysis.Fourier.FiniteAbelian`.
4. **Reciprocal set $\Omega$, phase factors, and Fourier stencil (`eq:Omega`–`eq:Dq`)**:
   `omegaVec`, `omegaSet`, `coeffC`, `coeffE`, `tetSymbol` ($D(\underline{q})$), and
   `tetSubSymbol` ($D^{(Kk)}(\underline{q})$).

## Main declarations

* `Cell`, `cellCard`, `StrainSubgrid`, `DispSubgrid`, `cellParity`, `inStrainSubgrid`,
  `inDispSubgrid`, `two_mul_card_strainSubgrid`, `two_mul_card_dispSubgrid`.
* `tetSign`, `cornerOffset`, `cornerHalfCoord`, `tetOpA1`, `centralSymmTetOp`, `tetOp`,
  `symmProd`, `fluctStrain`, `totalStrain`, `stressField`, `sum_tetOp_eq_zero`.
* `cellAddChar`, `cellAddCharEquiv`, `qVec`, `halfShiftPhase`, `dispChar`, `scDFT`, `scIFT`,
  `dispDFT`, `dispIFT`, `strainSubgridDFT`, `dispSubgridDFT`, `scIFT_scDFT`, `dispIFT_dispDFT`,
  `sum_norm_scDFT_sq_eq`, `sum_norm_dispDFT_sq_eq`.
* `omegaVec`, `omegaSet`, `coeffC`, `coeffE`, `tetSymbol`, `tetSubSymbol`.

## Source correspondence

* `main.tex` (`arXiv:2405.11168`):
  - Section `\ref{sec:discretization}` (`\eqref{eq:r-vectors}`–`\eqref{eq:PBC}`).
  - Section `\ref{subsec:FT}` (`\eqref{eq:FT}`–`\eqref{eq:q-vectors}`,
    `\eqref{eq:IFT_1}`–`\eqref{eq:IFT_2}`, `\eqref{eq:Omega}`–`\eqref{eq:functions_C_and_E}`,
    `\eqref{eq:DKkq}`–`\eqref{eq:Dq}`).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2405_11168

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Periodic Cell, Parity Homomorphism, and FCC Subgrids -/

section GridAndSubgrids

/-- Periodic three-dimensional cell grid
$\mathbb{Z}/N_1\mathbb{Z} \times \mathbb{Z}/N_2\mathbb{Z} \times \mathbb{Z}/N_3\mathbb{Z}$. -/
abbrev Cell (N : Fin 3 → ℕ) : Type := ∀ i : Fin 3, ZMod (N i)

/-- Total number of voxels $N = N_1 N_2 N_3$ in the periodic cell. -/
def cellCard (N : Fin 3 → ℕ) : ℕ := ∏ i : Fin 3, N i

theorem cellCard_def (N : Fin 3 → ℕ) : cellCard N = ∏ i : Fin 3, N i := by rfl

@[simp, grind =]
theorem cellCard_apply (N : Fin 3 → ℕ) : cellCard N = N 0 * N 1 * N 2 := by
  simp [cellCard_def, Fin.prod_univ_three, mul_assoc]

theorem cellCard_pos (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] : 0 < cellCard N := by
  rw [cellCard_def]
  exact Finset.prod_pos fun i _ ↦ NeZero.pos (N i)

theorem cellCard_ne_zero (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] : cellCard N ≠ 0 :=
  (cellCard_pos N).ne'

theorem fintype_card_cell (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] :
    Fintype.card (Cell N) = cellCard N := by
  rw [cellCard_def]
  simp [Cell, ZMod.card]

/-- Labels $A, B$ for the two FCC strain subgrids of the simple-cubic voxel center grid. -/
inductive StrainSubgrid : Type
  | A
  | B
  deriving DecidableEq, Repr

instance : Fintype StrainSubgrid where
  elems := {.A, .B}
  complete x := by cases x <;> simp

/-- Labels $1, 2$ for the two FCC displacement subgrids of the simple-cubic corner grid. -/
inductive DispSubgrid : Type
  | one
  | two
  deriving DecidableEq, Repr

instance : Fintype DispSubgrid where
  elems := {.one, .two}
  complete x := by cases x <;> simp

/-- Parity homomorphism $(l_1, l_2, l_3) \mapsto (l_1 + l_2 + l_3) \bmod 2$ on `Cell N` when all
cell dimensions $N_i$ are even. -/
def cellParity (N : Fin 3 → ℕ) (hN : ∀ i, Even (N i)) : Cell N →+ ZMod 2 where
  toFun r := ∑ i : Fin 3, ZMod.castHom (even_iff_two_dvd.mp (hN i)) (ZMod 2) (r i)
  map_zero' := by simp
  map_add' r s := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]

theorem cellParity_def (N : Fin 3 → ℕ) (hN : ∀ i, Even (N i)) (r : Cell N) :
    cellParity N hN r =
      ∑ i : Fin 3, ZMod.castHom (even_iff_two_dvd.mp (hN i)) (ZMod 2) (r i) := by rfl

@[simp, grind =]
theorem cellParity_apply (N : Fin 3 → ℕ) (hN : ∀ i, Even (N i)) (r : Cell N) :
    cellParity N hN r =
      ∑ i : Fin 3, ZMod.castHom (even_iff_two_dvd.mp (hN i)) (ZMod 2) (r i) := by rfl

theorem cellParity_pi_single (N : Fin 3 → ℕ) (hN : ∀ i, Even (N i)) (i : Fin 3) :
    cellParity N hN (Pi.single i (1 : ZMod (N i))) = 1 := by
  rw [cellParity_apply, Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, map_one]
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem cellParity_intCast_sum (N : Fin 3 → ℕ) (hN : ∀ i, Even (N i)) (v : Fin 3 → ℤ) :
    cellParity N hN (fun i ↦ (v i : ZMod (N i))) = ((∑ i : Fin 3, v i : ℤ) : ZMod 2) := by
  simp [cellParity_apply]

/-- Target parity in `ZMod 2` for strain subgrid `K` ($0$ for $A$, $1$ for $B$). -/
def strainSubgridParity : StrainSubgrid → ZMod 2
  | .A => 0
  | .B => 1

/-- Target parity in `ZMod 2` for displacement subgrid `k` ($0$ for $1$, $1$ for $2$). -/
def dispSubgridParity : DispSubgrid → ZMod 2
  | .one => 0
  | .two => 1

@[simp] theorem strainSubgridParity_A : strainSubgridParity .A = 0 := by rfl
@[simp] theorem strainSubgridParity_B : strainSubgridParity .B = 1 := by rfl
@[simp] theorem dispSubgridParity_one : dispSubgridParity .one = 0 := by rfl
@[simp] theorem dispSubgridParity_two : dispSubgridParity .two = 1 := by rfl

/-- Membership predicate `r ∈ K` for voxel center `r` on FCC strain subgrid `K`. -/
def inStrainSubgrid (N : Fin 3 → ℕ) (hN : ∀ i, Even (N i)) (K : StrainSubgrid)
    (r : Cell N) : Prop :=
  cellParity N hN r = strainSubgridParity K

/-- Membership predicate `r ∈ k` for voxel corner index `r` (physical site $r + \frac12(1,1,1)$)
on FCC displacement subgrid `k`. -/
def inDispSubgrid (N : Fin 3 → ℕ) (hN : ∀ i, Even (N i)) (k : DispSubgrid)
    (r : Cell N) : Prop :=
  cellParity N hN r = dispSubgridParity k

instance instDecidableInStrainSubgrid (N : Fin 3 → ℕ) (hN : ∀ i, Even (N i))
    (K : StrainSubgrid) : DecidablePred (inStrainSubgrid N hN K) :=
  fun r ↦ inferInstanceAs (Decidable (cellParity N hN r = strainSubgridParity K))

instance instDecidableInDispSubgrid (N : Fin 3 → ℕ) (hN : ∀ i, Even (N i))
    (k : DispSubgrid) : DecidablePred (inDispSubgrid N hN k) :=
  fun r ↦ inferInstanceAs (Decidable (cellParity N hN r = dispSubgridParity k))

@[simp, grind =]
theorem inStrainSubgrid_iff (N : Fin 3 → ℕ) (hN : ∀ i, Even (N i)) (K : StrainSubgrid)
    (r : Cell N) : inStrainSubgrid N hN K r ↔ cellParity N hN r = strainSubgridParity K :=
  Iff.rfl

@[simp, grind =]
theorem inDispSubgrid_iff (N : Fin 3 → ℕ) (hN : ∀ i, Even (N i)) (k : DispSubgrid)
    (r : Cell N) : inDispSubgrid N hN k r ↔ cellParity N hN r = dispSubgridParity k :=
  Iff.rfl

theorem inStrainSubgrid_zero (N : Fin 3 → ℕ) (hN : ∀ i, Even (N i)) :
    inStrainSubgrid N hN .A (0 : Cell N) := by
  simp

theorem not_inStrainSubgrid_B_zero (N : Fin 3 → ℕ) (hN : ∀ i, Even (N i)) :
    ¬ inStrainSubgrid N hN .B (0 : Cell N) := by
  simp

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem not_inStrainSubgrid_A_iff (N : Fin 3 → ℕ) (hN : ∀ i, Even (N i)) (r : Cell N) :
    ¬ inStrainSubgrid N hN .A r ↔ inStrainSubgrid N hN .B r := by
  rw [inStrainSubgrid_iff, inStrainSubgrid_iff, strainSubgridParity_A, strainSubgridParity_B]
  rcases zmod2_eq_zero_or_one (cellParity N hN r) with h | h <;> simp [h]

theorem not_inStrainSubgrid_B_iff (N : Fin 3 → ℕ) (hN : ∀ i, Even (N i)) (r : Cell N) :
    ¬ inStrainSubgrid N hN .B r ↔ inStrainSubgrid N hN .A r := by
  rw [← not_inStrainSubgrid_A_iff, not_not]

theorem not_inDispSubgrid_one_iff (N : Fin 3 → ℕ) (hN : ∀ i, Even (N i)) (r : Cell N) :
    ¬ inDispSubgrid N hN .one r ↔ inDispSubgrid N hN .two r := by
  rw [inDispSubgrid_iff, inDispSubgrid_iff, dispSubgridParity_one, dispSubgridParity_two]
  rcases zmod2_eq_zero_or_one (cellParity N hN r) with h | h <;> simp [h]

theorem not_inDispSubgrid_two_iff (N : Fin 3 → ℕ) (hN : ∀ i, Even (N i)) (r : Cell N) :
    ¬ inDispSubgrid N hN .two r ↔ inDispSubgrid N hN .one r := by
  rw [← not_inDispSubgrid_one_iff, not_not]

private lemma card_parity_eq (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (p : ZMod 2) :
    (Finset.univ.filter fun r : Cell N ↦ cellParity N hN r = p).card =
      (Finset.univ.filter fun r : Cell N ↦ cellParity N hN r = p + 1).card := by
  refine Finset.card_bij (fun r _ ↦ r + Pi.single 0 1) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rw [map_add, hr, cellParity_pi_single]
  · intro r₁ _ r₂ _ h
    exact add_right_cancel h
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨s - Pi.single 0 1, ?_, sub_add_cancel _ _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [map_sub, hs, cellParity_pi_single, add_sub_cancel_right]

/-- Each FCC strain subgrid contains $N / 2$ sites. -/
theorem two_mul_card_strainSubgrid (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (K : StrainSubgrid) :
    2 * (Finset.univ.filter (inStrainSubgrid N hN K)).card = cellCard N := by
  have hdisj : Disjoint
      (Finset.univ.filter fun r : Cell N ↦ cellParity N hN r = 0)
      (Finset.univ.filter fun r : Cell N ↦ cellParity N hN r = 1) := by
    rw [Finset.disjoint_filter]
    intro r _ h0 h1
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hunion :
      (Finset.univ.filter fun r : Cell N ↦ cellParity N hN r = 0) ∪
        (Finset.univ.filter fun r : Cell N ↦ cellParity N hN r = 1) = Finset.univ := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases Fin.exists_fin_two.mp ⟨cellParity N hN r, rfl⟩ with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hsum :
      (Finset.univ.filter fun r : Cell N ↦ cellParity N hN r = 0).card +
        (Finset.univ.filter fun r : Cell N ↦ cellParity N hN r = 1).card = cellCard N := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, fintype_card_cell]
  have h01 := card_parity_eq N hN 0
  simp only [zero_add] at h01
  cases K with
  | A => simp only [inStrainSubgrid_iff, strainSubgridParity_A]; omega
  | B => simp only [inStrainSubgrid_iff, strainSubgridParity_B]; omega

/-- Each FCC displacement subgrid contains $N / 2$ sites. -/
theorem two_mul_card_dispSubgrid (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (k : DispSubgrid) :
    2 * (Finset.univ.filter (inDispSubgrid N hN k)).card = cellCard N := by
  cases k with
  | one =>
    simpa [inDispSubgrid_iff, inStrainSubgrid_iff] using two_mul_card_strainSubgrid N hN .A
  | two =>
    simpa [inDispSubgrid_iff, inStrainSubgrid_iff] using two_mul_card_strainSubgrid N hN .B

end GridAndSubgrids

/-! ### 2. Tetrahedral Finite-Difference Operators and Constitutive Law -/

section TetrahedralStencil

/-- Integer corner-index offsets corresponding to the four vertices of a type-1 tetrahedron
around $(l, m, n)$ represented in physical corner coordinates $(l' + \frac12, m' + \frac12,
n' + \frac12)$. -/
def cornerOffset : Fin 4 → Fin 3 → ℤ
  | 0 => ![0, 0, 0]
  | 1 => ![0, -1, -1]
  | 2 => ![-1, 0, -1]
  | 3 => ![-1, -1, 0]

/-- Physical displacement offsets $(\pm\frac12, \pm\frac12, \pm\frac12)$ from the voxel center
for the four vertices of a type-1 tetrahedron. -/
noncomputable def cornerHalfCoord (a : Fin 4) (i : Fin 3) : ℝ :=
  (cornerOffset a i : ℝ) + 1 / 2

/-- Reflected integer corner-index offsets under central symmetry around $(l, m, n)$. -/
def reflCornerOffset (a : Fin 4) (i : Fin 3) : ℤ :=
  -1 - cornerOffset a i

/-- Stencil sign $\pm 1$ for directional derivative component $i \in \{0, 1, 2\}$ at corner
$a \in \{0, 1, 2, 3\}$. -/
def tetSign (i : Fin 3) (a : Fin 4) : ℝ :=
  if a = 0 ∨ a.val = i.val + 1 then 1 else -1

theorem cornerOffset_sum_mod_two (a : Fin 4) :
    ((∑ i : Fin 3, cornerOffset a i : ℤ) : ZMod 2) = 0 := by
  fin_cases a <;> decide

theorem reflCornerOffset_sum_mod_two (a : Fin 4) :
    ((∑ i : Fin 3, reflCornerOffset a i : ℤ) : ZMod 2) = 1 := by
  fin_cases a <;> decide

theorem reflCornerHalfCoord_eq_neg (a : Fin 4) (i : Fin 3) :
    (reflCornerOffset a i : ℝ) + 1 / 2 = -cornerHalfCoord a i := by
  simp only [reflCornerOffset, cornerHalfCoord, Int.cast_sub, Int.cast_neg, Int.cast_one]
  ring

@[simp]
theorem tetSign_zero (i : Fin 3) : tetSign i 0 = 1 := by simp [tetSign]

@[simp]
theorem tetSign_succ (i : Fin 3) : tetSign i i.succ = 1 := by simp [tetSign]

theorem tetSign_sum_eq_zero (i : Fin 3) : ∑ a : Fin 4, tetSign i a = 0 := by
  fin_cases i <;> simp [Fin.sum_univ_four, tetSign]

/-- Cast of integer corner offset `cornerOffset a` into `Cell N`. -/
def cornerShift (N : Fin 3 → ℕ) (a : Fin 4) : Cell N :=
  fun j ↦ (cornerOffset a j : ZMod (N j))

/-- Cast of reflected integer corner offset `reflCornerOffset a` into `Cell N`. -/
def reflCornerShift (N : Fin 3 → ℕ) (a : Fin 4) : Cell N :=
  fun j ↦ (reflCornerOffset a j : ZMod (N j))

theorem cellParity_cornerShift (N : Fin 3 → ℕ) (hN : ∀ i, Even (N i)) (a : Fin 4) :
    cellParity N hN (cornerShift N a) = 0 := by
  change cellParity N hN (fun j ↦ (cornerOffset a j : ZMod (N j))) = 0
  rw [cellParity_intCast_sum, cornerOffset_sum_mod_two]

theorem cellParity_reflCornerShift (N : Fin 3 → ℕ) (hN : ∀ i, Even (N i)) (a : Fin 4) :
    cellParity N hN (reflCornerShift N a) = 1 := by
  change cellParity N hN (fun j ↦ (reflCornerOffset a j : ZMod (N j))) = 1
  rw [cellParity_intCast_sum, reflCornerOffset_sum_mod_two]

/-- Basic tetrahedral directional difference operator $D_i^{(A1)}[f](r)$ from Eq. `eq:DA1`. -/
noncomputable def tetOpA1 {N : Fin 3 → ℕ} (f : Cell N → ℝ) (i : Fin 3) (r : Cell N) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : Fin 4, tetSign i a * f (r + cornerShift N a)

theorem tetOpA1_def {N : Fin 3 → ℕ} (f : Cell N → ℝ) (i : Fin 3) (r : Cell N) :
    tetOpA1 f i r =
      (1 / 2 : ℝ) * ∑ a : Fin 4, tetSign i a * f (r + cornerShift N a) := by rfl

/-- Central-symmetry transform $C_{lmn}\{D_i^{(A1)}[f]\}(r)$ appearing in Eqs. `eq:DB1` and
`eq:DA2`. -/
noncomputable def centralSymmTetOp {N : Fin 3 → ℕ} (f : Cell N → ℝ) (i : Fin 3)
    (r : Cell N) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : Fin 4, tetSign i a * f (r + reflCornerShift N a)

theorem centralSymmTetOp_def {N : Fin 3 → ℕ} (f : Cell N → ℝ) (i : Fin 3) (r : Cell N) :
    centralSymmTetOp f i r =
      (1 / 2 : ℝ) * ∑ a : Fin 4, tetSign i a * f (r + reflCornerShift N a) := by rfl

/-- Subgrid tetrahedral finite-difference operators $D_i^{(Kk)}[f](r)$ for $K \in \{A, B\}$ and
$k \in \{1, 2\}$, matching Eqs. `eq:DA1`–`eq:DA2`. -/
noncomputable def tetOp {N : Fin 3 → ℕ} (K : StrainSubgrid) (k : DispSubgrid)
    (f : Cell N → ℝ) (i : Fin 3) (r : Cell N) : ℝ :=
  match K, k with
  | .A, .one => tetOpA1 f i r
  | .B, .one => -centralSymmTetOp f i r
  | .B, .two => tetOpA1 f i r
  | .A, .two => -centralSymmTetOp f i r

@[simp] theorem tetOp_A_one {N : Fin 3 → ℕ} (f : Cell N → ℝ) (i : Fin 3) (r : Cell N) :
    tetOp .A .one f i r = tetOpA1 f i r := by rfl

@[simp] theorem tetOp_B_one {N : Fin 3 → ℕ} (f : Cell N → ℝ) (i : Fin 3) (r : Cell N) :
    tetOp .B .one f i r = -centralSymmTetOp f i r := by rfl

@[simp] theorem tetOp_B_two {N : Fin 3 → ℕ} (f : Cell N → ℝ) (i : Fin 3) (r : Cell N) :
    tetOp .B .two f i r = tetOpA1 f i r := by rfl

@[simp] theorem tetOp_A_two {N : Fin 3 → ℕ} (f : Cell N → ℝ) (i : Fin 3) (r : Cell N) :
    tetOp .A .two f i r = -centralSymmTetOp f i r := by rfl

theorem tetOp_add {N : Fin 3 → ℕ} (K : StrainSubgrid) (k : DispSubgrid)
    (f g : Cell N → ℝ) (i : Fin 3) (r : Cell N) :
    tetOp K k (f + g) i r = tetOp K k f i r + tetOp K k g i r := by
  cases K <;> cases k <;>
    simp [tetOpA1_def, centralSymmTetOp_def, mul_add, Finset.sum_add_distrib] <;> ring

theorem tetOp_smul {N : Fin 3 → ℕ} (K : StrainSubgrid) (k : DispSubgrid)
    (c : ℝ) (f : Cell N → ℝ) (i : Fin 3) (r : Cell N) :
    tetOp K k (c • f) i r = c * tetOp K k f i r := by
  cases K <;> cases k <;>
    simp only [tetOp_A_one, tetOp_A_two, tetOp_B_one, tetOp_B_two, tetOpA1_def,
      centralSymmTetOp_def, Pi.smul_apply, smul_eq_mul]
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  · rw [mul_neg, ← neg_inj, neg_neg, neg_neg, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  · rw [mul_neg, ← neg_inj, neg_neg, neg_neg, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring

private lemma zmod2_add_one_one : (1 : ZMod 2) + 1 = 0 := by decide

/-- When `r ∈ K`, every displacement site accessed by `tetOp K k f i r` belongs to
displacement subgrid `k`. -/
theorem tetOp_depends_on_subgrid {N : Fin 3 → ℕ} (hN : ∀ i, Even (N i))
    (K : StrainSubgrid) (k : DispSubgrid) {f g : Cell N → ℝ}
    (hfg : ∀ s, inDispSubgrid N hN k s → f s = g s) (i : Fin 3) {r : Cell N}
    (hr : inStrainSubgrid N hN K r) :
    tetOp K k f i r = tetOp K k g i r := by
  rw [inStrainSubgrid_iff] at hr
  cases K <;> cases k
  · simp only [tetOp_A_one, tetOpA1_def]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hfg _ (by rw [inDispSubgrid_iff, map_add, hr, cellParity_cornerShift]; simp)]
  · simp only [tetOp_A_two, centralSymmTetOp_def]
    congr 2; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hfg _ (by rw [inDispSubgrid_iff, map_add, hr, cellParity_reflCornerShift]; simp)]
  · simp only [tetOp_B_one, centralSymmTetOp_def]
    congr 2; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hfg _ (by
      rw [inDispSubgrid_iff, map_add, hr, cellParity_reflCornerShift]
      exact zmod2_add_one_one)]
  · simp only [tetOp_B_two, tetOpA1_def]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hfg _ (by rw [inDispSubgrid_iff, map_add, hr, cellParity_cornerShift]; simp)]

/-- Under periodic boundary conditions, every subgrid tetrahedral difference operator has zero
spatial sum over its strain subgrid `K` (Section 2.1, Eq. `eq:PBC` discussion). -/
theorem sum_tetOp_eq_zero {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (K : StrainSubgrid) (k : DispSubgrid) (f : Cell N → ℝ) (i : Fin 3) :
    ∑ r ∈ Finset.univ.filter (inStrainSubgrid N hN K), tetOp K k f i r = 0 := by
  have hsum_shift : ∀ (shift : Fin 4 → Cell N),
      (∀ a, cellParity N hN (shift a) = cellParity N hN (shift 0)) →
      ∑ r ∈ Finset.univ.filter (inStrainSubgrid N hN K),
        ((1 / 2 : ℝ) * ∑ a : Fin 4, tetSign i a * f (r + shift a)) = 0 := by
    intro shift hpar
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hterm : ∀ a : Fin 4,
        ∑ r ∈ Finset.univ.filter (inStrainSubgrid N hN K), tetSign i a * f (r + shift a) =
          tetSign i a *
            ∑ r ∈ Finset.univ.filter (inStrainSubgrid N hN K), f (r + shift 0) := by
      intro a
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_bij (fun r _ ↦ r + (shift a - shift 0)) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, inStrainSubgrid_iff] at hr ⊢
        rw [map_add, map_sub, hpar a, sub_self, add_zero, hr]
      · intro r₁ _ r₂ _ h
        exact add_right_cancel h
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, inStrainSubgrid_iff] at hs
        refine ⟨s - (shift a - shift 0), ?_, sub_add_cancel _ _⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, inStrainSubgrid_iff]
        rw [map_sub, map_sub, hpar a, sub_self, sub_zero, hs]
      · intro r _
        congr 1
        abel_nf
    simp_rw [hterm, ← Finset.sum_mul, tetSign_sum_eq_zero, zero_mul, mul_zero]
  cases K <;> cases k
  · simp_rw [tetOp_A_one, tetOpA1_def]
    exact hsum_shift (cornerShift N) fun a ↦ by
      rw [cellParity_cornerShift, cellParity_cornerShift]
  · simp_rw [tetOp_A_two, Finset.sum_neg_distrib, centralSymmTetOp_def]
    rw [hsum_shift (reflCornerShift N) fun a ↦ by
      rw [cellParity_reflCornerShift, cellParity_reflCornerShift], neg_zero]
  · simp_rw [tetOp_B_one, Finset.sum_neg_distrib, centralSymmTetOp_def]
    rw [hsum_shift (reflCornerShift N) fun a ↦ by
      rw [cellParity_reflCornerShift, cellParity_reflCornerShift], neg_zero]
  · simp_rw [tetOp_B_two, tetOpA1_def]
    exact hsum_shift (cornerShift N) fun a ↦ by
      rw [cellParity_cornerShift, cellParity_cornerShift]

/-- Symmetrized tensor product `(a ⊗_s b)_{ij} = \frac{1}{2}(a_i b_j + a_j b_i)` over a field `𝕜`
with `1/2`. -/
def symmProd {𝕜 : Type*} [Field 𝕜] (a b : Fin 3 → 𝕜) : Matrix (Fin 3) (Fin 3) 𝕜 :=
  Matrix.of fun i j ↦ (1 / 2 : 𝕜) * (a i * b j + a j * b i)

theorem symmProd_def {𝕜 : Type*} [Field 𝕜] (a b : Fin 3 → 𝕜) :
    symmProd a b = Matrix.of fun i j ↦ (1 / 2 : 𝕜) * (a i * b j + a j * b i) := by rfl

@[simp, grind =]
theorem symmProd_apply {𝕜 : Type*} [Field 𝕜] (a b : Fin 3 → 𝕜) (i j : Fin 3) :
    symmProd a b i j = (1 / 2 : 𝕜) * (a i * b j + a j * b i) := by rfl

theorem isSymm_symmProd {𝕜 : Type*} [Field 𝕜] (a b : Fin 3 → 𝕜) : (symmProd a b).IsSymm := by
  ext i j; simp [add_comm]

@[simp]
theorem symmProd_zero_left {𝕜 : Type*} [Field 𝕜] (b : Fin 3 → 𝕜) : symmProd 0 b = 0 := by
  ext i j; simp

@[simp]
theorem symmProd_zero_right {𝕜 : Type*} [Field 𝕜] (a : Fin 3 → 𝕜) : symmProd a 0 = 0 := by
  ext i j; simp

theorem symmProd_add_right {𝕜 : Type*} [Field 𝕜] (a b₁ b₂ : Fin 3 → 𝕜) :
    symmProd a (b₁ + b₂) = symmProd a b₁ + symmProd a b₂ := by
  ext i j; simp; ring

theorem symmProd_smul_right {𝕜 : Type*} [Field 𝕜] (a : Fin 3 → 𝕜) (c : 𝕜) (b : Fin 3 → 𝕜) :
    symmProd a (c • b) = c • symmProd a b := by
  ext i j; simp; ring

/-- Fluctuating discrete strain field $\delta\epsilon^{(Kk)}_{ij}(\underline{r})$ from
Eq. `eq:deps`. -/
noncomputable def fluctStrain {N : Fin 3 → ℕ} (K : StrainSubgrid) (k : DispSubgrid)
    (u : Cell N → Fin 3 → ℝ) (r : Cell N) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    (1 / 2 : ℝ) * (tetOp K k (fun s ↦ u s j) i r + tetOp K k (fun s ↦ u s i) j r)

theorem fluctStrain_def {N : Fin 3 → ℕ} (K : StrainSubgrid) (k : DispSubgrid)
    (u : Cell N → Fin 3 → ℝ) (r : Cell N) :
    fluctStrain K k u r = Matrix.of fun i j ↦
      (1 / 2 : ℝ) * (tetOp K k (fun s ↦ u s j) i r + tetOp K k (fun s ↦ u s i) j r) := by rfl

@[simp, grind =]
theorem fluctStrain_apply {N : Fin 3 → ℕ} (K : StrainSubgrid) (k : DispSubgrid)
    (u : Cell N → Fin 3 → ℝ) (r : Cell N) (i j : Fin 3) :
    fluctStrain K k u r i j =
      (1 / 2 : ℝ) * (tetOp K k (fun s ↦ u s j) i r + tetOp K k (fun s ↦ u s i) j r) := by rfl

theorem isSymm_fluctStrain {N : Fin 3 → ℕ} (K : StrainSubgrid) (k : DispSubgrid)
    (u : Cell N → Fin 3 → ℝ) (r : Cell N) : (fluctStrain K k u r).IsSymm := by
  ext i j; simp [add_comm]

theorem fluctStrain_add {N : Fin 3 → ℕ} (K : StrainSubgrid) (k : DispSubgrid)
    (u v : Cell N → Fin 3 → ℝ) (r : Cell N) :
    fluctStrain K k (u + v) r = fluctStrain K k u r + fluctStrain K k v r := by
  ext i j
  have hi : (fun s ↦ (u + v) s i) = (fun s ↦ u s i) + (fun s ↦ v s i) := rfl
  have hj : (fun s ↦ (u + v) s j) = (fun s ↦ u s j) + (fun s ↦ v s j) := rfl
  simp only [fluctStrain_apply, Matrix.add_apply, hi, hj, tetOp_add]
  ring

theorem fluctStrain_smul {N : Fin 3 → ℕ} (K : StrainSubgrid) (k : DispSubgrid)
    (c : ℝ) (u : Cell N → Fin 3 → ℝ) (r : Cell N) :
    fluctStrain K k (c • u) r = c • fluctStrain K k u r := by
  ext i j
  have hi : (fun s ↦ (c • u) s i) = c • (fun s ↦ u s i) := rfl
  have hj : (fun s ↦ (c • u) s j) = c • (fun s ↦ u s j) := rfl
  simp only [fluctStrain_apply, Matrix.smul_apply, smul_eq_mul, hi, hj, tetOp_smul]
  ring

/-- The subgrid fluctuating strain `fluctStrain K k u` has zero spatial sum over `K`. -/
theorem sum_fluctStrain_eq_zero {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (K : StrainSubgrid) (k : DispSubgrid) (u : Cell N → Fin 3 → ℝ) :
    ∑ r ∈ Finset.univ.filter (inStrainSubgrid N hN K), fluctStrain K k u r = 0 := by
  ext i j
  simp only [Matrix.sum_apply, fluctStrain_apply, Matrix.zero_apply, ← Finset.mul_sum,
    Finset.sum_add_distrib, sum_tetOp_eq_zero, add_zero, mul_zero]

/-- Total strain field $\epsilon^{(Kk)}(\underline{r}) = \bar{\epsilon} +
\delta\epsilon^{(Kk)}(\underline{r})$ from Eq. `eq:eps`. -/
noncomputable def totalStrain {N : Fin 3 → ℕ} (epsBar : Matrix (Fin 3) (Fin 3) ℝ)
    (K : StrainSubgrid) (k : DispSubgrid) (u : Cell N → Fin 3 → ℝ) (r : Cell N) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  epsBar + fluctStrain K k u r

@[simp, grind =]
theorem totalStrain_apply {N : Fin 3 → ℕ} (epsBar : Matrix (Fin 3) (Fin 3) ℝ)
    (K : StrainSubgrid) (k : DispSubgrid) (u : Cell N → Fin 3 → ℝ) (r : Cell N) :
    totalStrain epsBar K k u r = epsBar + fluctStrain K k u r := by rfl

/-- Local linear-elastic stress field
$\sigma(\underline{r}) = \lambda(\underline{r}) : (\epsilon(\underline{r}) -
\epsilon^0(\underline{r}))$ from Eqs. `eq:linear_elasticity` and `eq:linear_elasticity_Kk`. -/
def stressField {N : Fin 3 → ℕ} (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 eps : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (r : Cell N) : Matrix (Fin 3) (Fin 3) ℝ :=
  Elasticity.applyMatrix (lam r) (eps r - eps0 r)

@[simp, grind =]
theorem stressField_apply {N : Fin 3 → ℕ} (lam : Cell N → Elasticity.FourthOrderTensor (Fin 3))
    (eps0 eps : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (r : Cell N) :
    stressField lam eps0 eps r = Elasticity.applyMatrix (lam r) (eps r - eps0 r) := by rfl

theorem isSymm_stressField {N : Fin 3 → ℕ} {lam : Cell N → Elasticity.FourthOrderTensor (Fin 3)}
    (hlam : ∀ r, Elasticity.HasMinorSymm (lam r))
    (eps0 eps : Cell N → Matrix (Fin 3) (Fin 3) ℝ) (r : Cell N) :
    (stressField lam eps0 eps r).IsSymm :=
  Elasticity.isSymm_applyMatrix_of_hasMinorSymm (hlam r) _

end TetrahedralStencil

/-! ### 3. Full-Grid and Subgrid Discrete Fourier Transforms -/

section DiscreteFourier

/-- Canonical additive character on `Cell N` indexed by wavevector index `h : Cell N`. -/
noncomputable def cellAddChar (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (h : Cell N) :
    AddChar (Cell N) ℂ where
  toFun r := ∏ i : Fin 3, ZMod.stdAddChar (h i * r i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' r s := by
    simp only [Pi.add_apply, mul_add, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

theorem cellAddChar_def (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (h : Cell N) :
    (cellAddChar N h : Cell N → ℂ) = fun r ↦ ∏ i : Fin 3, ZMod.stdAddChar (h i * r i) := by rfl

@[simp, grind =]
theorem cellAddChar_apply (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (h r : Cell N) :
    cellAddChar N h r = ∏ i : Fin 3, ZMod.stdAddChar (h i * r i) := by rfl

@[simp]
theorem cellAddChar_zero_left (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] :
    cellAddChar N 0 = 0 := by
  ext r; simp

theorem cellAddChar_add_left (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (h₁ h₂ : Cell N) :
    cellAddChar N (h₁ + h₂) = cellAddChar N h₁ + cellAddChar N h₂ := by
  ext r
  simp only [AddChar.add_apply, cellAddChar_apply, Pi.add_apply, add_mul,
    AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

theorem cellAddChar_neg_left (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (h : Cell N) :
    cellAddChar N (-h) = -cellAddChar N h := by
  ext r
  simp only [AddChar.neg_apply, cellAddChar_apply, Pi.neg_apply, neg_mul,
    AddChar.map_neg_eq_inv]
  rw [Finset.prod_inv_distrib]

theorem star_cellAddChar (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (h r : Cell N) :
    star (cellAddChar N h r) = cellAddChar N h (-r) := by
  rw [RCLike.star_def, ← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv]

theorem cellAddChar_injective (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] :
    Function.Injective (cellAddChar N) := by
  classical
  intro h₁ h₂ hh
  ext i
  have hi := DFunLike.congr_fun hh (Pi.single i 1)
  have hsingle : ∀ h : Cell N, cellAddChar N h (Pi.single i 1) = ZMod.stdAddChar (h i) := by
    intro h
    rw [cellAddChar_apply, Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  rw [hsingle, hsingle] at hi
  exact ZMod.injective_stdAddChar hi

/-- Group homomorphism identifying frequency indices `h : Cell N` with characters. -/
noncomputable def cellAddCharHom (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] :
    Cell N →+ AddChar (Cell N) ℂ where
  toFun := cellAddChar N
  map_zero' := cellAddChar_zero_left N
  map_add' := cellAddChar_add_left N

theorem cellAddCharHom_bijective (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] :
    Function.Bijective (cellAddCharHom N) := by
  rw [Fintype.bijective_iff_injective_and_card]
  have hcard : Fintype.card (AddChar (Cell N) ℂ) = Fintype.card (Cell N) := AddChar.card_eq
  exact ⟨cellAddChar_injective N, hcard.symm⟩

/-- Pontryagin self-duality isomorphism identifying frequency indices `h : Cell N` with
additive characters on `Cell N`. -/
noncomputable def cellAddCharEquiv (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] :
    Cell N ≃+ AddChar (Cell N) ℂ :=
  AddEquiv.ofBijective (cellAddCharHom N) (cellAddCharHom_bijective N)

@[simp, grind =]
theorem cellAddCharEquiv_apply (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (h : Cell N) :
    cellAddCharEquiv N h = cellAddChar N h := by
  rfl

@[simp]
theorem cellAddCharEquiv_symm_cellAddChar (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (h : Cell N) :
    (cellAddCharEquiv N).symm (cellAddChar N h) = h := by
  rw [← cellAddCharEquiv_apply N h]
  exact (cellAddCharEquiv N).symm_apply_apply h

@[simp]
theorem cellAddChar_cellAddCharEquiv_symm (N : Fin 3 → ℕ) [∀ i, NeZero (N i)]
    (χ : AddChar (Cell N) ℂ) :
    cellAddChar N ((cellAddCharEquiv N).symm χ) = χ := by
  rw [← cellAddCharEquiv_apply N ((cellAddCharEquiv N).symm χ)]
  exact (cellAddCharEquiv N).apply_symm_apply χ

/-- Reciprocal-space wavevector $\underline{q}(h)$ with components $q_i = 2\pi h_i / N_i \in
[0, 2\pi)$ from Eq. `eq:q-vectors`. -/
noncomputable def qVec (N : Fin 3 → ℕ) (h : Cell N) (i : Fin 3) : ℝ :=
  2 * Real.pi * ((h i).val : ℝ) / (N i : ℝ)

theorem qVec_def (N : Fin 3 → ℕ) (h : Cell N) :
    qVec N h = fun i ↦ 2 * Real.pi * ((h i).val : ℝ) / (N i : ℝ) := by rfl

@[simp]
theorem qVec_zero (N : Fin 3 → ℕ) : qVec N 0 = 0 := by
  ext i; simp [qVec]

theorem qVec_nonneg (N : Fin 3 → ℕ) (h : Cell N) (i : Fin 3) : 0 ≤ qVec N h i := by
  unfold qVec
  positivity

theorem qVec_lt_two_pi (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (h : Cell N) (i : Fin 3) :
    qVec N h i < 2 * Real.pi := by
  unfold qVec
  have hNpos : (0 : ℝ) < N i := Nat.cast_pos.mpr (NeZero.pos (N i))
  have hval : ((h i).val : ℝ) < N i := Nat.cast_lt.mpr (ZMod.val_lt (h i))
  rw [div_lt_iff₀ hNpos]
  nlinarith [Real.pi_pos]

/-- Half-voxel corner phase $\exp(i\,\underline{q}(h)\cdot \frac12(1,1,1))$ relating integer voxel
centers and corner displacement coordinates $(l_1 + \frac12, l_2 + \frac12, l_3 + \frac12)$. -/
noncomputable def halfShiftPhase (N : Fin 3 → ℕ) (h : Cell N) : ℂ :=
  Complex.exp (Complex.I * ∑ i : Fin 3, (qVec N h i : ℂ) / 2)

theorem star_halfShiftPhase (N : Fin 3 → ℕ) (h : Cell N) :
    star (halfShiftPhase N h) =
      Complex.exp (-Complex.I * ∑ i : Fin 3, (qVec N h i : ℂ) / 2) := by
  rw [halfShiftPhase, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, map_sum, map_div₀, Complex.conj_ofReal, map_ofNat, neg_mul]

@[simp]
theorem halfShiftPhase_mul_conj (N : Fin 3 → ℕ) (h : Cell N) :
    halfShiftPhase N h * starRingEnd ℂ (halfShiftPhase N h) = 1 := by
  rw [← RCLike.star_def, star_halfShiftPhase, halfShiftPhase, ← Complex.exp_add]
  have hzero : Complex.I * ∑ i : Fin 3, (qVec N h i : ℂ) / 2 +
      -Complex.I * ∑ i : Fin 3, (qVec N h i : ℂ) / 2 = 0 := by ring
  rw [hzero, Complex.exp_zero]

@[simp]
theorem conj_mul_halfShiftPhase (N : Fin 3 → ℕ) (h : Cell N) :
    starRingEnd ℂ (halfShiftPhase N h) * halfShiftPhase N h = 1 := by
  rw [mul_comm, halfShiftPhase_mul_conj]

theorem halfShiftPhase_mul_star (N : Fin 3 → ℕ) (h : Cell N) :
    halfShiftPhase N h * star (halfShiftPhase N h) = 1 := by
  simpa only [RCLike.star_def] using halfShiftPhase_mul_conj N h

theorem star_mul_halfShiftPhase (N : Fin 3 → ℕ) (h : Cell N) :
    star (halfShiftPhase N h) * halfShiftPhase N h = 1 := by
  simpa only [RCLike.star_def] using conj_mul_halfShiftPhase N h

theorem norm_halfShiftPhase (N : Fin 3 → ℕ) (h : Cell N) : ‖halfShiftPhase N h‖ = 1 := by
  rw [halfShiftPhase]
  have harg : Complex.I * ∑ i : Fin 3, (qVec N h i : ℂ) / 2 =
      (((∑ i : Fin 3, qVec N h i / 2 : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Fourier basis kernel $\exp(i\,\underline{q}(h)\cdot \underline{r}_{\mathrm{disp}})$ on the
displacement corner grid. -/
noncomputable def dispChar (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (h r : Cell N) : ℂ :=
  halfShiftPhase N h * cellAddChar N h r

theorem cellAddChar_eq_exp_int (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (h : Cell N)
    (v : Fin 3 → ℤ) :
    cellAddChar N h (fun i ↦ (v i : ZMod (N i))) =
      Complex.exp (Complex.I * ∑ i : Fin 3, (qVec N h i : ℂ) * (v i : ℂ)) := by
  rw [cellAddChar_apply]
  have hfac : ∀ i : Fin 3,
      (ZMod.stdAddChar (h i * (v i : ZMod (N i))) : ℂ) =
        Complex.exp (Complex.I * ((qVec N h i : ℂ) * (v i : ℂ))) := by
    intro i
    have hcoe : h i * (v i : ZMod (N i)) = ((((h i).val : ℤ) * v i : ℤ) : ZMod (N i)) := by
      push_cast; simp
    rw [hcoe, ZMod.stdAddChar_coe]
    congr 1
    simp only [qVec]
    push_cast
    ring
  simp_rw [hfac, ← Complex.exp_sum, Finset.mul_sum]

theorem dispChar_eq_exp_shift (N : Fin 3 → ℕ) [∀ i, NeZero (N i)] (h r : Cell N)
    (v : Fin 3 → ℤ) :
    dispChar N h (r + fun i ↦ (v i : ZMod (N i))) =
      cellAddChar N h r *
        Complex.exp (Complex.I * ∑ i : Fin 3, (qVec N h i : ℂ) * ((v i : ℂ) + 1 / 2)) := by
  rw [dispChar, AddChar.map_add_eq_mul, cellAddChar_eq_exp_int]
  calc halfShiftPhase N h * (cellAddChar N h r *
        Complex.exp (Complex.I * ∑ i : Fin 3, (qVec N h i : ℂ) * (v i : ℂ)))
      = cellAddChar N h r * (Complex.exp (Complex.I * ∑ i : Fin 3, (qVec N h i : ℂ) * (v i : ℂ)) *
          halfShiftPhase N h) := by ring
    _ = _ := by
        congr 1
        rw [halfShiftPhase, ← Complex.exp_add]
        congr 1
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

/-- Full simple-cubic discrete Fourier transform
$f(\underline{q}) = \frac{1}{N}\sum_{\underline{r}} f(\underline{r})
\exp(-i\underline{q}\cdot\underline{r})$. -/
noncomputable def scDFT {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {E : Type*} [AddCommMonoid E] [Module ℂ E] (f : Cell N → E) (h : Cell N) : E :=
  (cellCard N : ℂ)⁻¹ • AddChar.dft f (cellAddChar N h)

/-- Inverse full simple-cubic discrete Fourier transform
$F(\underline{r}) = \sum_{\underline{q}} F(\underline{q})
\exp(i\underline{q}\cdot\underline{r})$ matching Eq. `eq:IFT_u`. -/
noncomputable def scIFT {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {E : Type*} [AddCommMonoid E] [Module ℂ E] (F : Cell N → E) (r : Cell N) : E :=
  ∑ h : Cell N, cellAddChar N h r • F h

theorem scDFT_def {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {E : Type*} [AddCommMonoid E] [Module ℂ E] (f : Cell N → E) :
    scDFT f = fun h ↦ (cellCard N : ℂ)⁻¹ • ∑ r : Cell N, cellAddChar N h (-r) • f r := by
  ext h
  rw [scDFT, AddChar.dft_apply]

@[simp, grind =]
theorem scDFT_apply {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {E : Type*} [AddCommMonoid E] [Module ℂ E] (f : Cell N → E) (h : Cell N) :
    scDFT f h = (cellCard N : ℂ)⁻¹ • ∑ r : Cell N, cellAddChar N h (-r) • f r := by
  rw [scDFT, AddChar.dft_apply]

theorem scIFT_def {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {E : Type*} [AddCommMonoid E] [Module ℂ E] (F : Cell N → E) :
    scIFT F = fun r ↦ ∑ h : Cell N, cellAddChar N h r • F h := by rfl

@[simp, grind =]
theorem scIFT_apply {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {E : Type*} [AddCommMonoid E] [Module ℂ E] (F : Cell N → E) (r : Cell N) :
    scIFT F r = ∑ h : Cell N, cellAddChar N h r • F h := by rfl

@[simp]
theorem scDFT_zero {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {E : Type*} [AddCommMonoid E] [Module ℂ E] : scDFT (N := N) (0 : Cell N → E) = 0 := by
  ext h; simp

theorem scDFT_add {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {E : Type*} [AddCommMonoid E] [Module ℂ E] (f g : Cell N → E) :
    scDFT (f + g) = scDFT f + scDFT g := by
  ext h; simp [scDFT_apply, Finset.sum_add_distrib, smul_add]

theorem scDFT_smul {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {E : Type*} [AddCommMonoid E] [Module ℂ E] (c : ℂ) (f : Cell N → E) :
    scDFT (c • f) = c • scDFT f := by
  ext h; simp only [scDFT_apply, Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum]

@[simp]
theorem scIFT_zero {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {E : Type*} [AddCommMonoid E] [Module ℂ E] : scIFT (N := N) (0 : Cell N → E) = 0 := by
  ext r; simp

theorem scIFT_add {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {E : Type*} [AddCommMonoid E] [Module ℂ E] (F G : Cell N → E) :
    scIFT (F + G) = scIFT F + scIFT G := by
  ext r; simp [scIFT_apply, Finset.sum_add_distrib, smul_add]

theorem scIFT_smul {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {E : Type*} [AddCommMonoid E] [Module ℂ E] (c : ℂ) (F : Cell N → E) :
    scIFT (c • F) = c • scIFT F := by
  ext r; simp only [scIFT_apply, Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum]

theorem scDFT_const {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {E : Type*} [AddCommGroup E] [Module ℂ E] (c : E) (h : Cell N) :
    scDFT (fun _ : Cell N ↦ c) h = if h = 0 then c else 0 := by
  have hcard : (cellCard N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (cellCard_ne_zero N)
  rw [scDFT_apply]
  have hsum : (∑ r : Cell N, cellAddChar N h (-r) • c) =
      (∑ r : Cell N, cellAddChar N h r) • c := by
    rw [Finset.sum_smul]
    exact Fintype.sum_equiv (Equiv.neg (Cell N)) _ _ fun _ ↦ rfl
  rw [hsum, AddChar.sum_eq_ite]
  by_cases hh : h = 0
  · subst hh
    simp only [cellAddChar_zero_left, ↓reduceIte, fintype_card_cell N, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  · have hχ : cellAddChar N h ≠ 0 := by
      intro h0
      exact hh (cellAddChar_injective N (by simpa using h0))
    simp only [hχ, ↓reduceIte, zero_smul, smul_zero, hh]

@[simp]
theorem scIFT_scDFT {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {E : Type*} [AddCommMonoid E] [Module ℂ E] (f : Cell N → E) :
    scIFT (scDFT f) = f := by
  ext r
  rw [scIFT_apply]
  simp_rw [scDFT, smul_comm (cellAddChar N _ r) (cellCard N : ℂ)⁻¹, ← Finset.smul_sum]
  have hsum : ∑ h : Cell N, cellAddChar N h r • AddChar.dft f (cellAddChar N h) =
      ∑ χ : AddChar (Cell N) ℂ, χ r • AddChar.dft f χ :=
    Fintype.sum_equiv (cellAddCharEquiv N).toEquiv _ _ fun h ↦ by
      change (cellAddChar N h) r • AddChar.dft f (cellAddChar N h) =
        ((cellAddCharEquiv N h) r • AddChar.dft f (cellAddCharEquiv N h))
      rw [cellAddCharEquiv_apply]
  rw [hsum, ← fintype_card_cell N, ← AddChar.dftInv_apply, AddChar.dftInv_dft_apply f r]

@[simp]
theorem scDFT_scIFT {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {E : Type*} [AddCommMonoid E] [Module ℂ E] (F : Cell N → E) :
    scDFT (scIFT F) = F := by
  ext h
  rw [scDFT]
  have hcard : (cellCard N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (cellCard_ne_zero N)
  have hfun : scIFT F =
      (cellCard N : ℂ) • AddChar.dftInv (fun χ ↦ F ((cellAddCharEquiv N).symm χ)) := by
    ext r
    rw [Pi.smul_apply, AddChar.dftInv_apply, smul_smul, fintype_card_cell N,
      mul_inv_cancel₀ hcard, one_smul, scIFT_apply]
    exact Fintype.sum_equiv (cellAddCharEquiv N).toEquiv
      (fun k : Cell N ↦ cellAddChar N k r • F k)
      (fun χ : AddChar (Cell N) ℂ ↦ χ r • F ((cellAddCharEquiv N).symm χ))
      fun k ↦ by simp
  rw [hfun, AddChar.dft_smul, Pi.smul_apply, smul_smul, inv_mul_cancel₀ hcard, one_smul,
    AddChar.dft_dftInv_apply, cellAddCharEquiv_symm_cellAddChar]

/-- Sesquilinear Parseval identity for `scDFT`. -/
theorem sum_inner_scDFT_eq {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (f g : Cell N → E) :
    ∑ h : Cell N, ⟪scDFT f h, scDFT g h⟫_ℂ =
      (cellCard N : ℂ)⁻¹ * ∑ r : Cell N, ⟪f r, g r⟫_ℂ := by
  have hcard : (cellCard N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (cellCard_ne_zero N)
  have hsum :
      ∑ h : Cell N, ⟪scDFT f h, scDFT g h⟫_ℂ =
        ((cellCard N : ℂ)⁻¹ * (cellCard N : ℂ)⁻¹) *
          ∑ χ : AddChar (Cell N) ℂ, ⟪AddChar.dft f χ, AddChar.dft g χ⟫_ℂ := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (cellAddCharEquiv N).toEquiv
      (fun h : Cell N ↦ ⟪scDFT f h, scDFT g h⟫_ℂ)
      (fun χ : AddChar (Cell N) ℂ ↦
        ((cellCard N : ℂ)⁻¹ * (cellCard N : ℂ)⁻¹) * ⟪AddChar.dft f χ, AddChar.dft g χ⟫_ℂ)
      fun h ↦ ?_
    change ⟪scDFT f h, scDFT g h⟫_ℂ =
      (cellCard N : ℂ)⁻¹ * (cellCard N : ℂ)⁻¹ *
        ⟪AddChar.dft f (cellAddCharEquiv N h), AddChar.dft g (cellAddCharEquiv N h)⟫_ℂ
    simp only [scDFT, cellAddCharEquiv_apply, inner_smul_left, inner_smul_right]
    have hconj : starRingEnd ℂ ((cellCard N : ℂ)⁻¹) = (cellCard N : ℂ)⁻¹ := by
      simp
    rw [hconj]; ring
  rw [hsum, AddChar.sum_inner_dft_eq f g, fintype_card_cell N]
  field_simp [hcard]

/-- Norm-square Parseval identity for `scDFT`:
$\sum_{\underline{q}} \| \hat{f}(\underline{q}) \|^2 = \frac{1}{N} \sum_{\underline{r}}
\| f(\underline{r}) \|^2$. -/
theorem sum_norm_scDFT_sq_eq {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (f : Cell N → E) :
    ∑ h : Cell N, ‖scDFT f h‖ ^ 2 =
      (cellCard N : ℝ)⁻¹ * ∑ r : Cell N, ‖f r‖ ^ 2 := by
  have h := sum_inner_scDFT_eq f f
  have h1 : (∑ h : Cell N, ⟪scDFT f h, scDFT f h⟫_ℂ) =
      ((∑ h : Cell N, ‖scDFT f h‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
  have h2 : (cellCard N : ℂ)⁻¹ * ∑ r : Cell N, ⟪f r, f r⟫_ℂ =
      (((cellCard N : ℝ)⁻¹ * ∑ r : Cell N, ‖f r‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
  rw [h1, h2] at h
  exact Complex.ofReal_injective h

/-- Full displacement-grid DFT $\underline{u}(\underline{q}) = \frac{1}{N}
\sum_{\underline{r} \in (1)+(2)} \underline{u}(\underline{r})
\exp(-i\underline{q}\cdot\underline{r})$ from Eq. `eq:FT_u`. -/
noncomputable def dispDFT {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {E : Type*} [AddCommMonoid E] [Module ℂ E] (u : Cell N → E) (h : Cell N) : E :=
  star (halfShiftPhase N h) • scDFT u h

/-- Inverse displacement-grid DFT $\underline{u}(\underline{r}) = \sum_{\underline{q}}
\underline{u}(\underline{q})\exp(i\underline{q}\cdot\underline{r})$ from Eq. `eq:IFT_u`. -/
noncomputable def dispIFT {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {E : Type*} [AddCommMonoid E] [Module ℂ E] (uHat : Cell N → E) (r : Cell N) : E :=
  ∑ h : Cell N, dispChar N h r • uHat h

theorem dispDFT_def {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {E : Type*} [AddCommMonoid E] [Module ℂ E] (u : Cell N → E) :
    dispDFT u = fun h ↦ star (halfShiftPhase N h) • scDFT u h := by rfl

@[simp, grind =]
theorem dispDFT_apply {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {E : Type*} [AddCommMonoid E] [Module ℂ E] (u : Cell N → E) (h : Cell N) :
    dispDFT u h = star (halfShiftPhase N h) • scDFT u h := by rfl

@[simp, grind =]
theorem dispIFT_apply {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {E : Type*} [AddCommMonoid E] [Module ℂ E] (uHat : Cell N → E) (r : Cell N) :
    dispIFT uHat r = ∑ h : Cell N, dispChar N h r • uHat h := by rfl

theorem dispDFT_add {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {E : Type*} [AddCommMonoid E] [Module ℂ E] (u v : Cell N → E) :
    dispDFT (u + v) = dispDFT u + dispDFT v := by
  ext h; simp only [dispDFT_apply, Pi.add_apply, scDFT_add, smul_add]

theorem dispDFT_smul {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {E : Type*} [AddCommMonoid E] [Module ℂ E] (c : ℂ) (u : Cell N → E) :
    dispDFT (c • u) = c • dispDFT u := by
  ext h; simp only [dispDFT_apply, Pi.smul_apply, scDFT_smul, smul_comm c]

@[simp]
theorem dispIFT_dispDFT {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {E : Type*} [AddCommMonoid E] [Module ℂ E] (u : Cell N → E) :
    dispIFT (dispDFT u) = u := by
  ext r
  rw [dispIFT_apply]
  have hterm : ∀ h : Cell N,
      dispChar N h r • dispDFT u h = cellAddChar N h r • scDFT u h := by
    intro h
    rw [dispChar, dispDFT_apply, smul_smul]
    congr 1
    calc
      halfShiftPhase N h * cellAddChar N h r * star (halfShiftPhase N h)
          = (halfShiftPhase N h * star (halfShiftPhase N h)) * cellAddChar N h r := by ring
      _ = cellAddChar N h r := by rw [halfShiftPhase_mul_star, one_mul]
  simp_rw [hterm]
  exact congrFun (scIFT_scDFT u) r

@[simp]
theorem dispDFT_dispIFT {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {E : Type*} [AddCommMonoid E] [Module ℂ E] (uHat : Cell N → E) :
    dispDFT (dispIFT uHat) = uHat := by
  ext h
  have hfun : dispIFT uHat = scIFT (fun k ↦ halfShiftPhase N k • uHat k) := by
    ext r
    simp only [dispIFT_apply, scIFT_apply, dispChar, smul_smul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]
  rw [dispDFT_apply, hfun, scDFT_scIFT, smul_smul, star_mul_halfShiftPhase, one_smul]

theorem sum_norm_dispDFT_sq_eq {N : Fin 3 → ℕ} [∀ i, NeZero (N i)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u : Cell N → E) :
    ∑ h : Cell N, ‖dispDFT u h‖ ^ 2 =
      (cellCard N : ℝ)⁻¹ * ∑ r : Cell N, ‖u r‖ ^ 2 := by
  rw [← sum_norm_scDFT_sq_eq u]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [dispDFT_apply, norm_smul, norm_star, norm_halfShiftPhase, one_mul]

/-- Subgrid restriction on the strain grid: zero outside `inStrainSubgrid N hN K`. -/
def restrictStrain {N : Fin 3 → ℕ} (hN : ∀ i, Even (N i)) (K : StrainSubgrid)
    {E : Type*} [Zero E] (A : Cell N → E) (r : Cell N) : E :=
  if inStrainSubgrid N hN K r then A r else 0

/-- Subgrid restriction on the displacement grid: zero outside `inDispSubgrid N hN k`. -/
def restrictDisp {N : Fin 3 → ℕ} (hN : ∀ i, Even (N i)) (k : DispSubgrid)
    {E : Type*} [Zero E] (u : Cell N → E) (r : Cell N) : E :=
  if inDispSubgrid N hN k r then u r else 0

@[simp, grind =]
theorem restrictStrain_apply {N : Fin 3 → ℕ} (hN : ∀ i, Even (N i)) (K : StrainSubgrid)
    {E : Type*} [Zero E] (A : Cell N → E) (r : Cell N) :
    restrictStrain hN K A r = if inStrainSubgrid N hN K r then A r else 0 := by rfl

@[simp, grind =]
theorem restrictDisp_apply {N : Fin 3 → ℕ} (hN : ∀ i, Even (N i)) (k : DispSubgrid)
    {E : Type*} [Zero E] (u : Cell N → E) (r : Cell N) :
    restrictDisp hN k u r = if inDispSubgrid N hN k r then u r else 0 := by rfl

/-- FCC subgrid Fourier transform on strain subgrid `K`, matching Eq. `eq:FT_subgrid_eps`. -/
noncomputable def strainSubgridDFT {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (K : StrainSubgrid) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A : Cell N → E) (h : Cell N) : E :=
  scDFT (restrictStrain hN K A) h

/-- FCC subgrid Fourier transform on displacement subgrid `k`, matching Eq. `eq:FT_subgrid_dep`. -/
noncomputable def dispSubgridDFT {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (k : DispSubgrid) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (u : Cell N → E) (h : Cell N) : E :=
  dispDFT (restrictDisp hN k u) h

theorem strainSubgridDFT_def {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (K : StrainSubgrid) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A : Cell N → E) :
    strainSubgridDFT hN K A = scDFT (restrictStrain hN K A) := by rfl

theorem dispSubgridDFT_def {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (k : DispSubgrid) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (u : Cell N → E) :
    dispSubgridDFT hN k u = dispDFT (restrictDisp hN k u) := by rfl

theorem strainSubgridDFT_apply_sum {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (K : StrainSubgrid) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A : Cell N → E) (h : Cell N) :
    strainSubgridDFT hN K A h =
      (cellCard N : ℂ)⁻¹ •
        ∑ r ∈ Finset.univ.filter (inStrainSubgrid N hN K), cellAddChar N h (-r) • A r := by
  rw [strainSubgridDFT_def, scDFT_apply, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [restrictStrain_apply]
  split_ifs with hr
  · rfl
  · rw [smul_zero]

theorem dispSubgridDFT_apply_sum {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (k : DispSubgrid) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (u : Cell N → E) (h : Cell N) :
    dispSubgridDFT hN k u h =
      (cellCard N : ℂ)⁻¹ •
        ∑ r ∈ Finset.univ.filter (inDispSubgrid N hN k),
          star (dispChar N h r) • u r := by
  rw [dispSubgridDFT_def, dispDFT_apply, scDFT_apply, smul_comm, Finset.sum_filter]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [restrictDisp_apply]
  split_ifs with hr
  · rw [dispChar, star_mul', star_cellAddChar, smul_smul]
  · rw [smul_zero, smul_zero]

/-- Exact subgrid Fourier inversion (Eq. `eq:IFT_1_A`): `scIFT` of `strainSubgridDFT` recovers
`A` on `K`. -/
theorem strainSubgridIFT_mem {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (K : StrainSubgrid) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A : Cell N → E) {r : Cell N} (hr : inStrainSubgrid N hN K r) :
    scIFT (strainSubgridDFT hN K A) r = A r := by
  rw [strainSubgridDFT_def, scIFT_scDFT, restrictStrain_apply, ite_eq_left]
  exact hr

/-- Off-subgrid vanishing of the inverse transform (Eq. `eq:IFT_2_A`): `scIFT` of
`strainSubgridDFT` vanishes for `r ∉ K`. -/
theorem strainSubgridIFT_notMem {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (K : StrainSubgrid) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A : Cell N → E) {r : Cell N} (hr : ¬ inStrainSubgrid N hN K r) :
    scIFT (strainSubgridDFT hN K A) r = 0 := by
  rw [strainSubgridDFT_def, scIFT_scDFT, restrictStrain_apply, ite_eq_right]
  exact hr

/-- Exact displacement subgrid Fourier inversion (Eq. `eq:IFT_1_dep`). -/
theorem dispSubgridIFT_mem {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (k : DispSubgrid) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (u : Cell N → E) {r : Cell N} (hr : inDispSubgrid N hN k r) :
    dispIFT (dispSubgridDFT hN k u) r = u r := by
  rw [dispSubgridDFT_def, dispIFT_dispDFT, restrictDisp_apply, ite_eq_left]
  exact hr

/-- Off-subgrid vanishing of the inverse displacement transform (Eq. `eq:IFT_2_dep`). -/
theorem dispSubgridIFT_notMem {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    (k : DispSubgrid) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (u : Cell N → E) {r : Cell N} (hr : ¬ inDispSubgrid N hN k r) :
    dispIFT (dispSubgridDFT hN k u) r = 0 := by
  rw [dispSubgridDFT_def, dispIFT_dispDFT, restrictDisp_apply, ite_eq_right]
  exact hr

/-- Splitting a full displacement DFT into its two FCC subgrid contributions:
`dispDFT u = dispSubgridDFT .one u + dispSubgridDFT .two u`. -/
theorem dispDFT_eq_add_subgrid {N : Fin 3 → ℕ} [∀ i, NeZero (N i)] (hN : ∀ i, Even (N i))
    {E : Type*} [AddCommGroup E] [Module ℂ E] (u : Cell N → E) :
    dispDFT u = dispSubgridDFT hN .one u + dispSubgridDFT hN .two u := by
  have hsplit : u = restrictDisp hN .one u + restrictDisp hN .two u := by
    ext r
    simp only [Pi.add_apply, restrictDisp_apply]
    by_cases h1 : inDispSubgrid N hN .one r
    · have h2 : ¬ inDispSubgrid N hN .two r := (not_inDispSubgrid_two_iff N hN r).mpr h1
      rw [ite_eq_left h1, ite_eq_right h2, add_zero]
    · have h2 : inDispSubgrid N hN .two r := (not_inDispSubgrid_one_iff N hN r).mp h1
      rw [ite_eq_right h1, ite_eq_left h2, zero_add]
  conv_lhs => rw [hsplit]
  exact dispDFT_add _ _

end DiscreteFourier

/-! ### 4. Reciprocal Lattice Set $\Omega$, Phase Factors, and Fourier Stencil Symbol -/

section ReciprocalAndStencil

/-- Reciprocal-lattice vector $\underline{Q} = \pi (s_1, s_2, s_3)^*$ determined by sign choice
`b : Fin 3 → Bool` ($s_i = +1$ if `b i`, else $-1$). -/
noncomputable def omegaVec (b : Fin 3 → Bool) (i : Fin 3) : ℝ :=
  Real.pi * (if b i then (1 : ℝ) else -1)

/-- The 8-element reciprocal-lattice set $\Omega = \{\pi(s_1, s_2, s_3)^* \mid s_i \in \{-1, 1\}\}$
from Eq. `eq:Omega`. -/
noncomputable def omegaSet : Set (Fin 3 → ℝ) := Set.range omegaVec

theorem mem_omegaSet_iff {Q : Fin 3 → ℝ} :
    Q ∈ omegaSet ↔ ∀ i : Fin 3, Q i = Real.pi ∨ Q i = -Real.pi := by
  constructor
  · rintro ⟨b, rfl⟩ i
    cases hb : b i <;> simp [omegaVec, hb]
  · intro hQ
    classical
    refine ⟨fun i ↦ decide (Q i = Real.pi), funext fun i ↦ ?_⟩
    rcases hQ i with h | h
    · simp [omegaVec, h]
    · have hne : -Real.pi ≠ Real.pi := by linarith [Real.pi_pos]
      simp [omegaVec, h, hne]

/-- Phase factor $C^{(k)}(\underline{Q})$ from Eqs. `eq:functions_C` and `eq:functions_C_and_E`. -/
noncomputable def coeffC (k : DispSubgrid) (Q : Fin 3 → ℝ) : ℂ :=
  match k with
  | .one => Complex.exp (-Complex.I * (∑ i : Fin 3, (Q i : ℂ)) / 2)
  | .two => Complex.exp (Complex.I * (∑ i : Fin 3, (Q i : ℂ)) / 2)

/-- Sign factor $E^{(K)}(\underline{Q}) = \pm 1$ from Eqs. `eq:functions_E` and
`eq:functions_C_and_E`. -/
def coeffE (K : StrainSubgrid) (_Q : Fin 3 → ℝ) : ℂ :=
  match K with
  | .A => 1
  | .B => -1

theorem coeffC_one_def (Q : Fin 3 → ℝ) :
    coeffC .one Q = Complex.exp (-Complex.I * (∑ i : Fin 3, (Q i : ℂ)) / 2) := by rfl

theorem coeffC_two_def (Q : Fin 3 → ℝ) :
    coeffC .two Q = Complex.exp (Complex.I * (∑ i : Fin 3, (Q i : ℂ)) / 2) := by rfl

@[simp] theorem coeffE_A (Q : Fin 3 → ℝ) : coeffE .A Q = 1 := by rfl
@[simp] theorem coeffE_B (Q : Fin 3 → ℝ) : coeffE .B Q = -1 := by rfl

theorem star_coeffC_one (Q : Fin 3 → ℝ) : star (coeffC .one Q) = coeffC .two Q := by
  rw [coeffC_one_def, coeffC_two_def, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_neg, Complex.conj_I, map_sum, Complex.conj_ofReal, map_ofNat]
  ring

theorem star_coeffC_two (Q : Fin 3 → ℝ) : star (coeffC .two Q) = coeffC .one Q := by
  rw [← star_coeffC_one, star_star]

/-- Fourier transform $\underline{D}(\underline{q})$ of the basic tetrahedral stencil from
Eq. `eq:Dq`. -/
noncomputable def tetSymbol (q : Fin 3 → ℝ) (i : Fin 3) : ℂ :=
  (1 / 2 : ℂ) * ∑ a : Fin 4,
    (tetSign i a : ℂ) * Complex.exp (Complex.I * ∑ j : Fin 3, (q j : ℂ) * (cornerHalfCoord a j : ℂ))

theorem tetSymbol_def (q : Fin 3 → ℝ) (i : Fin 3) :
    tetSymbol q i = (1 / 2 : ℂ) * ∑ a : Fin 4,
      (tetSign i a : ℂ) *
        Complex.exp (Complex.I * ∑ j : Fin 3, (q j : ℂ) * (cornerHalfCoord a j : ℂ)) := by rfl

@[simp]
theorem tetSymbol_zero : tetSymbol 0 = 0 := by
  ext i
  rw [tetSymbol_def]
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, mul_zero,
    Complex.exp_zero, mul_one]
  have hsum : (∑ a : Fin 4, (tetSign i a : ℂ)) = ((∑ a : Fin 4, tetSign i a : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
  rw [hsum, tetSign_sum_eq_zero, Complex.ofReal_zero, mul_zero]

/-- Subgrid Fourier stencil symbols $\underline{D}^{(Kk)}(\underline{q})$ from Eqs. `eq:DKkq`. -/
noncomputable def tetSubSymbol (K : StrainSubgrid) (k : DispSubgrid) (q : Fin 3 → ℝ)
    (i : Fin 3) : ℂ :=
  match K, k with
  | .A, .one => tetSymbol q i
  | .B, .one => -star (tetSymbol q i)
  | .B, .two => tetSymbol q i
  | .A, .two => -star (tetSymbol q i)

@[simp] theorem tetSubSymbol_A_one (q : Fin 3 → ℝ) :
    tetSubSymbol .A .one q = tetSymbol q := by rfl

@[simp] theorem tetSubSymbol_B_one (q : Fin 3 → ℝ) :
    tetSubSymbol .B .one q = fun i ↦ -star (tetSymbol q i) := by rfl

@[simp] theorem tetSubSymbol_B_two (q : Fin 3 → ℝ) :
    tetSubSymbol .B .two q = tetSymbol q := by rfl

@[simp] theorem tetSubSymbol_A_two (q : Fin 3 → ℝ) :
    tetSubSymbol .A .two q = fun i ↦ -star (tetSymbol q i) := by rfl

end ReciprocalAndStencil

end Papers.arxiv_2405_11168
