module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Barquero-Sanchez, Jimmy Calvo-Monge,
   "The density and distribution of CM elliptic curves over Q", arXiv:2411.13526,
   https://arxiv.org/abs/2411.13526, DOI: https://doi.org/10.1016/j.jmaa.2024.129192. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ClassNumberOne.SingularModuliValues
public import Papers.arxiv_2411_13526.Defs

import Mathlib.Tactic.FinCases

/-!
# The Thirteen Rational CM $j$-Invariants and Table 3 Short Weierstrass Representatives

Formalizes the explicit thirteen-element set $\mathcal{J}^{\mathrm{cm}}$ of rational CM
$j$-invariants (`\label{eqn:set-of-cm-j-invariants}`) and the thirteen integral minimal-pair short
Weierstrass representatives in Table 3 (`\label{tab:fixed_cm_curves_table}`), together with their
exact correspondence with the thirteen imaginary quadratic order discriminants of Picard number one,
for Adrian Barquero-Sanchez and Jimmy Calvo-Monge, *The density and distribution of CM elliptic
curves over $\mathbb{Q}$* (`arXiv:2411.13526`, `Densities.tex`,
Section 1.2).

## Main declarations

- `Papers.arxiv_2411_13526.cmJInvariants`, `Papers.arxiv_2411_13526.cmJInvariants_def`,
  `Papers.arxiv_2411_13526.cmJInvariants_eq_rationalCMJInvariants`,
  `Papers.arxiv_2411_13526.mem_cmJInvariants_iff`,
  `Papers.arxiv_2411_13526.zero_mem_cmJInvariants`,
  `Papers.arxiv_2411_13526.mem_cmJInvariants_1728`,
  `Papers.arxiv_2411_13526.card_cmJInvariants`.
- `Papers.arxiv_2411_13526.table3Entries`, `Papers.arxiv_2411_13526.table3Entries_def`,
  `Papers.arxiv_2411_13526.orderDiscr_table3Entries_mem_heegnerOrderDiscriminants`,
  `Papers.arxiv_2411_13526.heegnerOrderJValue_table3Entries`,
  `Papers.arxiv_2411_13526.shortCurve_table3Entries_mem_minimalShortCurves`,
  `Papers.arxiv_2411_13526.instIsEllipticBaseChangeShortCurveTable3Entries`,
  `Papers.arxiv_2411_13526.j_baseChange_shortCurve_table3Entries`,
  `Papers.arxiv_2411_13526.shortCurve_table3Entries_mem_minimalShortCurvesOfJ`,
  `Papers.arxiv_2411_13526.image_j_table3Entries`,
  `Papers.arxiv_2411_13526.injective_j_table3Entries`.
- `Papers.arxiv_2411_13526.table3Curve`, `Papers.arxiv_2411_13526.table3Curve_def`,
  `Papers.arxiv_2411_13526.instIsShortNFTable3Curve`,
  `Papers.arxiv_2411_13526.table3Curve_table3Entries`,
  `Papers.arxiv_2411_13526.table3Curve_mem_minimalShortCurves`,
  `Papers.arxiv_2411_13526.table3Curve_mem_minimalShortCurvesOfJ`,
  `Papers.arxiv_2411_13526.j_baseChange_table3Curve`.

## Source correspondence

Coverage of `Densities.tex` (`arXiv:2411.13526`), Section 1.2:
- Thirteen rational CM $j$-invariants $\mathcal{J}^{\mathrm{cm}}$
  (`\label{eqn:set-of-cm-j-invariants}`, `lines 421–426`):
  `Papers.arxiv_2411_13526.cmJInvariants`,
  `Papers.arxiv_2411_13526.cmJInvariants_eq_rationalCMJInvariants`,
  `Papers.arxiv_2411_13526.card_cmJInvariants`.
- Table 3 representatives in short Weierstrass form (`\label{tab:fixed_cm_curves_table}`,
  `lines 382–407`): `Papers.arxiv_2411_13526.table3Entries`,
  `Papers.arxiv_2411_13526.orderDiscr_table3Entries_mem_heegnerOrderDiscriminants`,
  `Papers.arxiv_2411_13526.heegnerOrderJValue_table3Entries`,
  `Papers.arxiv_2411_13526.table3Curve`,
  `Papers.arxiv_2411_13526.shortCurve_table3Entries_mem_minimalShortCurves`,
  `Papers.arxiv_2411_13526.j_baseChange_shortCurve_table3Entries`,
  `Papers.arxiv_2411_13526.image_j_table3Entries`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2411_13526

open WeierstrassCurve

/-- The finite set $\mathcal{J}^{\mathrm{cm}}$ of the thirteen rational $j$-invariants corresponding
to the thirteen imaginary quadratic orders of Picard (class) number $1$. -/
def cmJInvariants : Finset ℚ :=
  {-262537412640768000, -147197952000, -884736000, -12288000, -884736, -32768, -3375,
    0, 1728, 8000, 54000, 287496, 16581375}

theorem cmJInvariants_def :
    cmJInvariants =
      {-262537412640768000, -147197952000, -884736000, -12288000, -884736, -32768, -3375,
        0, 1728, 8000, 54000, 287496, 16581375} := by
  rfl

/-- Agreement between the paper's explicit set $\mathcal{J}^{\mathrm{cm}}$ and
`WeierstrassCurve.rationalCMJInvariants`. -/
theorem cmJInvariants_eq_rationalCMJInvariants :
    cmJInvariants = WeierstrassCurve.rationalCMJInvariants := by
  rw [cmJInvariants_def, WeierstrassCurve.rationalCMJInvariants_def]

/-- Explicit membership disjunction for `cmJInvariants`. -/
@[simp, grind =]
theorem mem_cmJInvariants_iff {j : ℚ} :
    j ∈ cmJInvariants ↔
      j = -262537412640768000 ∨ j = -147197952000 ∨ j = -884736000 ∨ j = -12288000 ∨
        j = -884736 ∨ j = -32768 ∨ j = -3375 ∨ j = 0 ∨ j = 1728 ∨ j = 8000 ∨
        j = 54000 ∨ j = 287496 ∨ j = 16581375 := by
  simp [cmJInvariants_def]

theorem zero_mem_cmJInvariants : (0 : ℚ) ∈ cmJInvariants := by
  rw [mem_cmJInvariants_iff]
  norm_num

theorem mem_cmJInvariants_1728 : (1728 : ℚ) ∈ cmJInvariants := by
  rw [mem_cmJInvariants_iff]
  norm_num

/-- There are exactly $13$ rational CM $j$-invariants in $\mathcal{J}^{\mathrm{cm}}$. -/
@[simp]
theorem card_cmJInvariants : cmJInvariants.card = 13 := by
  rw [cmJInvariants_eq_rationalCMJInvariants, WeierstrassCurve.card_rationalCMJInvariants]

/-- The thirteen rows $(d_K, f, j, A, B)$ of fundamental discriminant $d_K$, conductor $f$,
rational CM $j$-invariant $j$, and short Weierstrass coefficients $(A, B) \in \mathbb{Z}^2$ for the
$\overline{\mathbb{Q}}$-isomorphism classes of CM elliptic curves over $\mathbb{Q}$. -/
def table3Entries : Fin 13 → ℤ × ℕ × ℚ × ℤ × ℤ
  | 0 => (-3, 1, 0, 0, 1)
  | 1 => (-3, 2, 54000, -15, 22)
  | 2 => (-3, 3, -12288000, -120, 506)
  | 3 => (-4, 1, 1728, 1, 0)
  | 4 => (-4, 2, 287496, -11, 14)
  | 5 => (-7, 1, -3375, -35, 98)
  | 6 => (-7, 2, 16581375, -595, 5586)
  | 7 => (-8, 1, 8000, -30, 56)
  | 8 => (-11, 1, -32768, -1056, 13552)
  | 9 => (-19, 1, -884736, -152, 722)
  | 10 => (-43, 1, -884736000, -3440, 77658)
  | 11 => (-67, 1, -147197952000, -29480, 1948226)
  | 12 => (-163, 1, -262537412640768000, -34790720, -78984748304)

theorem table3Entries_def (i : Fin 13) :
    table3Entries i =
      match i with
      | 0 => (-3, 1, 0, 0, 1)
      | 1 => (-3, 2, 54000, -15, 22)
      | 2 => (-3, 3, -12288000, -120, 506)
      | 3 => (-4, 1, 1728, 1, 0)
      | 4 => (-4, 2, 287496, -11, 14)
      | 5 => (-7, 1, -3375, -35, 98)
      | 6 => (-7, 2, 16581375, -595, 5586)
      | 7 => (-8, 1, 8000, -30, 56)
      | 8 => (-11, 1, -32768, -1056, 13552)
      | 9 => (-19, 1, -884736, -152, 722)
      | 10 => (-43, 1, -884736000, -3440, 77658)
      | 11 => (-67, 1, -147197952000, -29480, 1948226)
      | 12 => (-163, 1, -262537412640768000, -34790720, -78984748304) := by
  rfl

/-- For each entry $(d_K, f, j, A, B)$ of `table3Entries`, the negated order discriminant
$-f^2 d_K \in \mathbb{N}$ belongs to `TauCeti.heegnerOrderDiscriminants`. -/
theorem orderDiscr_table3Entries_mem_heegnerOrderDiscriminants (i : Fin 13) :
    (-(((table3Entries i).2.1 : ℤ) ^ 2 * (table3Entries i).1)).toNat ∈
      TauCeti.heegnerOrderDiscriminants := by
  rw [TauCeti.mem_heegnerOrderDiscriminants]
  fin_cases i <;> decide

/-- For each entry $(d_K, f, j, A, B)$ of `table3Entries`, the exact singular modulus
`WeierstrassCurve.heegnerOrderJValue` at $\Delta = -f^2 d_K$ equals the recorded $j$-invariant. -/
theorem heegnerOrderJValue_table3Entries (i : Fin 13) :
    (WeierstrassCurve.heegnerOrderJValue
      (-(((table3Entries i).2.1 : ℤ) ^ 2 * (table3Entries i).1)).toNat : ℚ) =
      (table3Entries i).2.2.1 := by
  fin_cases i <;> norm_num [table3Entries, WeierstrassCurve.heegnerOrderJValue_def]

private def table3Bezout : Fin 13 → ℤ × ℤ × ℕ
  | 0 => (0, 1, 1)
  | 1 => (-3, -2, 1)
  | 2 => (-97, -23, 2)
  | 3 => (1, 0, 1)
  | 4 => (5, 4, 1)
  | 5 => (-3, -1, 7)
  | 6 => (-169, -18, 7)
  | 7 => (13, 7, 2)
  | 8 => (-13, -1, 176)
  | 9 => (-5, -1, 38)
  | 10 => (158, 7, 86)
  | 11 => (-5353, -81, 134)
  | 12 => (1786712, -787, 2608)

/-- Every short Weierstrass curve recorded in `table3Entries` belongs to the minimal-pair family
`minimalShortCurves`. -/
theorem shortCurve_table3Entries_mem_minimalShortCurves (i : Fin 13) :
    shortCurve (table3Entries i).2.2.2.1 (table3Entries i).2.2.2.2 ∈ minimalShortCurves := by
  refine shortCurve_mem_minimalShortCurves_of_le_seven
    (u := (table3Bezout i).1) (v := (table3Bezout i).2.1) (g := (table3Bezout i).2.2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · fin_cases i <;> norm_num [table3Entries]
  · fin_cases i <;> norm_num [table3Bezout]
  · fin_cases i <;> norm_num [table3Bezout]
  · fin_cases i <;> norm_num [table3Entries, table3Bezout]
  · fin_cases i <;> norm_num [table3Entries]
  · fin_cases i <;> norm_num [table3Entries]
  · fin_cases i <;> norm_num [table3Entries]
  · fin_cases i <;> norm_num [table3Entries]

/-- The rational base change of each of the thirteen representative short curves in `table3Entries`
is an elliptic curve. -/
scoped instance instIsEllipticBaseChangeShortCurveTable3Entries (i : Fin 13) :
    ((shortCurve (table3Entries i).2.2.2.1 (table3Entries i).2.2.2.2).baseChange ℚ).IsElliptic :=
  (mem_minimalShortCurves_iff.mp (shortCurve_table3Entries_mem_minimalShortCurves i)).2

/-- Each of the thirteen representative short curves in `table3Entries` realizes its recorded
rational CM $j$-invariant. -/
theorem j_baseChange_shortCurve_table3Entries (i : Fin 13) :
    ((shortCurve (table3Entries i).2.2.2.1 (table3Entries i).2.2.2.2).baseChange ℚ).j =
      (table3Entries i).2.2.1 := by
  rw [j_of_isShortNF, baseChange_shortCurve, eq_intCast, eq_intCast, shortCurve_a₄, shortCurve_a₆]
  fin_cases i <;> norm_num [table3Entries]

/-- Each of the thirteen representative short curves in `table3Entries` belongs to the fixed-$j$
minimal-pair family $\mathcal{E}_j$ of its recorded $j$-invariant. -/
theorem shortCurve_table3Entries_mem_minimalShortCurvesOfJ (i : Fin 13) :
    shortCurve (table3Entries i).2.2.2.1 (table3Entries i).2.2.2.2 ∈
      minimalShortCurvesOfJ (table3Entries i).2.2.1 := by
  rw [mem_minimalShortCurvesOfJ_iff]
  exact ⟨shortCurve_table3Entries_mem_minimalShortCurves i, j_baseChange_shortCurve_table3Entries i⟩

/-- The thirteen $j$-values recorded in `table3Entries` exhaust `cmJInvariants`. -/
theorem image_j_table3Entries :
    Finset.univ.image (fun i : Fin 13 ↦ (table3Entries i).2.2.1) = cmJInvariants := by
  ext j
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
    Fin.exists_fin_zero, or_false, mem_cmJInvariants_iff]
  dsimp [table3Entries_def]
  tauto

/-- The thirteen rows of `table3Entries` have pairwise distinct $j$-invariants. -/
theorem injective_j_table3Entries :
    Function.Injective (fun i : Fin 13 ↦ (table3Entries i).2.2.1) := by
  have hcard :
      (Finset.univ.image (fun i : Fin 13 ↦ (table3Entries i).2.2.1)).card =
        (Finset.univ : Finset (Fin 13)).card := by
    rw [image_j_table3Entries, card_cmJInvariants, Finset.card_fin]
  have hinj := Finset.card_image_iff.mp hcard
  exact fun x y hxy ↦ hinj (Finset.mem_univ x) (Finset.mem_univ y) hxy

/-- Canonical minimal-pair short Weierstrass representative $E^j$ over $\mathbb{Z}$ indexed by a
rational CM $j$-invariant $j \in \mathcal{J}^{\mathrm{cm}}$ (defaulting to $y^2 = x^3 + 1$ outside
$\mathcal{J}^{\mathrm{cm}}$). -/
def table3Curve (j : ℚ) : WeierstrassCurve ℤ :=
  if j = 54000 then shortCurve (-15) 22
  else if j = -12288000 then shortCurve (-120) 506
  else if j = 1728 then shortCurve 1 0
  else if j = 287496 then shortCurve (-11) 14
  else if j = -3375 then shortCurve (-35) 98
  else if j = 16581375 then shortCurve (-595) 5586
  else if j = 8000 then shortCurve (-30) 56
  else if j = -32768 then shortCurve (-1056) 13552
  else if j = -884736 then shortCurve (-152) 722
  else if j = -884736000 then shortCurve (-3440) 77658
  else if j = -147197952000 then shortCurve (-29480) 1948226
  else if j = -262537412640768000 then shortCurve (-34790720) (-78984748304)
  else shortCurve 0 1

theorem table3Curve_def (j : ℚ) :
    table3Curve j =
      if j = 54000 then shortCurve (-15) 22
      else if j = -12288000 then shortCurve (-120) 506
      else if j = 1728 then shortCurve 1 0
      else if j = 287496 then shortCurve (-11) 14
      else if j = -3375 then shortCurve (-35) 98
      else if j = 16581375 then shortCurve (-595) 5586
      else if j = 8000 then shortCurve (-30) 56
      else if j = -32768 then shortCurve (-1056) 13552
      else if j = -884736 then shortCurve (-152) 722
      else if j = -884736000 then shortCurve (-3440) 77658
      else if j = -147197952000 then shortCurve (-29480) 1948226
      else if j = -262537412640768000 then shortCurve (-34790720) (-78984748304)
      else shortCurve 0 1 := by
  rfl

/-- Agreement of `table3Curve` with all thirteen rows of `table3Entries`. -/
@[simp]
theorem table3Curve_table3Entries (i : Fin 13) :
    table3Curve (table3Entries i).2.2.1 =
      shortCurve (table3Entries i).2.2.2.1 (table3Entries i).2.2.2.2 := by
  fin_cases i <;> norm_num [table3Curve_def, table3Entries_def]

/-- For every $j \in \mathcal{J}^{\mathrm{cm}}$, the curve `table3Curve j` belongs to
`minimalShortCurves`. -/
theorem table3Curve_mem_minimalShortCurves {j : ℚ} (hj : j ∈ cmJInvariants) :
    table3Curve j ∈ minimalShortCurves := by
  rw [← image_j_table3Entries, Finset.mem_image] at hj
  obtain ⟨i, -, rfl⟩ := hj
  rw [table3Curve_table3Entries]
  exact shortCurve_table3Entries_mem_minimalShortCurves i

/-- Every curve returned by `table3Curve` (for any $j \in \mathbb{Q}$) belongs to
`minimalShortCurves`. -/
theorem table3Curve_mem_minimalShortCurves_all (j : ℚ) :
    table3Curve j ∈ minimalShortCurves := by
  by_cases hj : j ∈ cmJInvariants
  · exact table3Curve_mem_minimalShortCurves hj
  · rw [mem_cmJInvariants_iff] at hj
    push Not at hj
    rcases hj with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    rw [table3Curve_def]
    simp only [h1, h2, h3, h4, h5, h6, h7, h9, h10, h11, h12, h13, ↓reduceIte]
    exact shortCurve_zero_one_mem_minimalShortCurves

/-- Every curve returned by `table3Curve` is in short normal form. -/
scoped instance instIsShortNFTable3Curve (j : ℚ) : (table3Curve j).IsShortNF :=
  (mem_minimalShortCurves_iff.mp (table3Curve_mem_minimalShortCurves_all j)).1.isShortNF

/-- The rational base change of `table3Curve j` is an elliptic curve for every $j \in \mathbb{Q}$.
-/
scoped instance instIsEllipticBaseChangeTable3Curve (j : ℚ) :
    ((table3Curve j).baseChange ℚ).IsElliptic :=
  (mem_minimalShortCurves_iff.mp (table3Curve_mem_minimalShortCurves_all j)).2

/-- For every $j \in \mathcal{J}^{\mathrm{cm}}$, the curve `table3Curve j` belongs to the fixed-$j$
minimal-pair family $\mathcal{E}_j$. -/
theorem table3Curve_mem_minimalShortCurvesOfJ {j : ℚ} (hj : j ∈ cmJInvariants) :
    table3Curve j ∈ minimalShortCurvesOfJ j := by
  rw [← image_j_table3Entries, Finset.mem_image] at hj
  obtain ⟨i, -, rfl⟩ := hj
  rw [table3Curve_table3Entries]
  exact shortCurve_table3Entries_mem_minimalShortCurvesOfJ i

/-- For every $j \in \mathcal{J}^{\mathrm{cm}}$, the rational base change of `table3Curve j` has
$j$-invariant $j$. -/
theorem j_baseChange_table3Curve {j : ℚ} (hj : j ∈ cmJInvariants) :
    ((table3Curve j).baseChange ℚ).j = j :=
  (mem_minimalShortCurvesOfJ_iff.mp (table3Curve_mem_minimalShortCurvesOfJ hj)).2

end Papers.arxiv_2411_13526
