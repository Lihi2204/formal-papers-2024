module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dujella, Matija Kazalicki, Vinko
   Petričević, "Rational Diophantine sextuples with strong pair", arXiv:2403.17959v1,
   https://arxiv.org/abs/2403.17959v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17959.Defs
public import Papers.arxiv_2403_17959.InducedCurve
public import Papers.arxiv_2403_17959.Regularity
public import Papers.arxiv_2403_17959.CurveAndFamilies

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems: Infinitely Many Rational Diophantine Sextuples with a Strong Pair

This module proves Theorems 1 and 2, answers the Section 2 question on the infinitude of special
rational Diophantine triples, records counterexamples to printed formulas in Sections 2 and 4, and
verifies the Section 4 factorizations, curve correspondences, and classification claims for regular
quintuples `(a, a, b, b, c)` and regular quadruples `(a, a, b, c)`.

## Main declarations
- `theorem_1_F1`, `theorem_1_F2`, `theorem_1_F3`, `theorem_1`, `theorem_1_nonvacuous`:
  Theorem 1 for the three parametric families $\mathcal{F}_1, \mathcal{F}_2, \mathcal{F}_3$ on
  $C(\mathbb{Q})$ and a concrete non-vacuity witness.
- `theorem_2`, `answer_section2_question`, `theorem_2_infinitely_many_base_triples`:
  Theorem 2 (infinitely many rational Diophantine sextuples containing a strong pair) and the
  affirmative answer to the Section 2 question.
- `counterexample_pointR_printed_xCoord`, `counterexample_r5_aa_bb_c_printed_formula`,
  `counterexample_alphaMap_printed`: concrete counterexamples to printed formulas in Sections 2
  and 4 (standard Lean axioms only).
- `polyQ1`, `polyQ2`, `r5_aa_bb_c_factor_q1_q2`, `r4_aa_bc_eq`, `polyR1`, `polyR2`,
  `r4_aa_bc_factor_r1_r2`, `curvePolyT2`, `curvePolyT3`, `alphaMap`,
  `curveD_alpha_correspondence`, `curveT2_beta_correspondence`: Section 4 algebraic factorizations
  and birational curve correspondences.
- `classification_r5_special_triple`, `classification_r4_special_triple`: Section 4 classification
  of special triples satisfying `r5 a a b b c = 0` or `r4 a a b c = 0`.

## Source correspondence
- Theorem 1 (`thm:1`, `main.tex:153-155`), Theorem 2 (`main.tex:162-164`), Section 2 Question
  (`main.tex:187-190`), Section 2 point $R$ (`main.tex:177`), and Section 4 (`main.tex:241-307`)
  of `arXiv:2403.17959v1`.

## Formalization Notes
- `main.tex:177`: the $x$-coordinate of $R$ with $2R = S$ omits $+1$; witnessed by
  `counterexample_pointR_printed_xCoord`.
- `main.tex:241`: the displayed expansion of $r_5(a, a, b, b, c)$ omits the factor $(ab + 1)^2$;
  witnessed by `counterexample_r5_aa_bb_c_printed_formula`.
- `main.tex:303`: the printed map $\alpha(u, v) = ((-1 + uv) / (u + v), -v)$ does not map
  $C : p(u, v) = 0$ into $D : t_3(u, v) = 0$ (`counterexample_alphaMap_printed`); the corrected
  involution `alphaMap u v = ((-1 - u * v) / (u - v), -v)` maps $C$ to $D$ and recovers
  $\mathcal{F}_3(u, v)$ (and $-\mathcal{F}_2(u, v)$ after swapping $(u, v)$), while
  `((u - v) / (u * v + 1), u)` maps $C$ to $t_2 = 0$ and recovers $\mathcal{F}_2(u, v)$ directly.
-/

public section

namespace Papers.arxiv_2403_17959

/-! ### Theorem 1: Parametric families on $C(\mathbb{Q})$ -/

private lemma theorem_1_of_special_and_r4 {a b c : ℚ} (hsp : IsSpecialTriple a b c)
    (hr4 : r4 a b c 0 ≠ 0) :
    IsRatDiophantineTuple ({a, b, c} : Finset ℚ) 3 ∧
      IsStrongRatDiophantinePair a b ∧
      {T : Finset ℚ | ({a, b, c} : Finset ℚ) ⊆ T ∧ IsRatDiophantineTuple T 6}.Infinite := by
  obtain ⟨htrip, hsa, hsb, hS⟩ := (isSpecialTriple_iff a b c).mp hsp
  obtain ⟨ha, hb, hc, hab, hac, hbc, ⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩⟩ :=
    (isRatDiophantineTriple_iff a b c).mp htrip
  have hr' : a * b + 1 = r ^ 2 := by rw [sq]; exact hr
  have hs' : a * c + 1 = s ^ 2 := by rw [sq]; exact hs
  have ht' : b * c + 1 = t ^ 2 := by rw [sq]; exact ht
  have hP := not_isOfFinAddOrder_pointP_of_r4_ne_zero ha hb hc hab hac hbc hr' hs' ht' hS hr4
  refine ⟨(isRatDiophantineTriple_iff_tuple a b c).mp htrip, ?_,
    infinite_sextuple_extensions_of_infiniteOrder ha hb hc hab hac hbc hr' hs' ht' hS hP⟩
  rw [isStrongRatDiophantinePair_iff]
  exact ⟨ha, hb, hab, ⟨r, hr⟩, hsa, hsb⟩

/-- Theorem 1 for the first parametric family $\mathcal{F}_1(u, v)$ on $C(\mathbb{Q})$. -/
theorem theorem_1_F1 {u v : ℚ} (hC : curvePoly u v = 0)
    (hdef : familyF1Defined u v) (hdist : TripleDistinctNonzero (familyF1 u v)) :
    let (a, b, c) := familyF1 u v
    IsRatDiophantineTuple ({a, b, c} : Finset ℚ) 3 ∧
      IsStrongRatDiophantinePair a b ∧
      {T : Finset ℚ | ({a, b, c} : Finset ℚ) ⊆ T ∧ IsRatDiophantineTuple T 6}.Infinite :=
  theorem_1_of_special_and_r4 (familyF1_isSpecialTriple hC hdef hdist)
    (familyF1_r4_zero_ne_zero hC hdef hdist)

/-- Theorem 1 for the second parametric family $\mathcal{F}_2(u, v)$ on $C(\mathbb{Q})$. -/
theorem theorem_1_F2 {u v : ℚ} (hC : curvePoly u v = 0)
    (hdef : familyF2Defined u v) (hdist : TripleDistinctNonzero (familyF2 u v)) :
    let (a, b, c) := familyF2 u v
    IsRatDiophantineTuple ({a, b, c} : Finset ℚ) 3 ∧
      IsStrongRatDiophantinePair a b ∧
      {T : Finset ℚ | ({a, b, c} : Finset ℚ) ⊆ T ∧ IsRatDiophantineTuple T 6}.Infinite :=
  theorem_1_of_special_and_r4 (familyF2_isSpecialTriple hC hdef hdist)
    (familyF2_r4_zero_ne_zero hC hdef hdist)

/-- Theorem 1 for the third parametric family $\mathcal{F}_3(u, v)$ on $C(\mathbb{Q})$. -/
theorem theorem_1_F3 {u v : ℚ} (hC : curvePoly u v = 0)
    (hdef : familyF3Defined u v) (hdist : TripleDistinctNonzero (familyF3 u v)) :
    let (a, b, c) := familyF3 u v
    IsRatDiophantineTuple ({a, b, c} : Finset ℚ) 3 ∧
      IsStrongRatDiophantinePair a b ∧
      {T : Finset ℚ | ({a, b, c} : Finset ℚ) ⊆ T ∧ IsRatDiophantineTuple T 6}.Infinite :=
  theorem_1_of_special_and_r4 (familyF3_isSpecialTriple hC hdef hdist)
    (familyF3_r4_zero_ne_zero hC hdef hdist)

/-- Unified statement of Theorem 1 for all three parametric families $\mathcal{F}_1, \mathcal{F}_2,
\mathcal{F}_3$ indexed by `i : Fin 3`. -/
theorem theorem_1 (i : Fin 3) {u v : ℚ} (hC : curvePoly u v = 0)
    (hdef : match i with
      | 0 => familyF1Defined u v
      | 1 => familyF2Defined u v
      | 2 => familyF3Defined u v)
    (hdist : TripleDistinctNonzero (match i with
      | 0 => familyF1 u v
      | 1 => familyF2 u v
      | 2 => familyF3 u v)) :
    let (a, b, c) := match i with
      | 0 => familyF1 u v
      | 1 => familyF2 u v
      | 2 => familyF3 u v
    IsRatDiophantineTuple ({a, b, c} : Finset ℚ) 3 ∧
      IsStrongRatDiophantinePair a b ∧
      {T : Finset ℚ | ({a, b, c} : Finset ℚ) ⊆ T ∧ IsRatDiophantineTuple T 6}.Infinite := by
  fin_cases i
  · exact theorem_1_F1 hC hdef hdist
  · exact theorem_1_F2 hC hdef hdist
  · exact theorem_1_F3 hC hdef hdist

/-- Non-vacuity witness for Theorem 1: the concrete rational point `(-128 / 119, 135 / 169)` lies
on $C(\mathbb{Q})$ and yields well-defined, distinct, nonzero triples in all three families. -/
theorem theorem_1_nonvacuous :
    let u : ℚ := -128 / 119
    let v : ℚ := 135 / 169
    curvePoly u v = 0 ∧
      (familyF1Defined u v ∧ TripleDistinctNonzero (familyF1 u v)) ∧
      (familyF2Defined u v ∧ TripleDistinctNonzero (familyF2 u v)) ∧
      (familyF3Defined u v ∧ TripleDistinctNonzero (familyF3 u v)) := by
  simp only [curvePoly_def, familyF1Defined_iff, familyF2Defined_iff, familyF3Defined_iff,
    familyF1_def, familyF2_def, familyF3_def, tripleDistinctNonzero_iff]
  norm_num

/-! ### Theorem 2 and the infinitude of special rational Diophantine triples -/

/-- Theorem 2: there are infinitely many rational Diophantine sextuples containing a strong
Diophantine pair. -/
theorem theorem_2 :
    {T : Finset ℚ | IsRatDiophantineTuple T 6 ∧
      ∃ a ∈ T, ∃ b ∈ T, IsStrongRatDiophantinePair a b}.Infinite := by
  obtain ⟨hC, ⟨hdef, hdist⟩, -, -⟩ := theorem_1_nonvacuous
  have h1 := theorem_1_F1 hC hdef hdist
  dsimp only at h1
  obtain ⟨-, hstrong, hinf⟩ := h1
  refine hinf.mono ?_
  intro T ⟨hsub, htup⟩
  refine ⟨htup, (familyF1 (-128 / 119) (135 / 169)).1, hsub (by simp),
    (familyF1 (-128 / 119) (135 / 169)).2.1, hsub (by simp), hstrong⟩

/-- Affirmative answer to the question on special rational Diophantine triples: there are
infinitely many distinct rational Diophantine triples `{a, b, c}` for which `a ^ 2 + 1` and
`b ^ 2 + 1` are squares and `orderThreePoly a b c = 0`. -/
theorem answer_section2_question :
    {S : Finset ℚ | ∃ a b c : ℚ, S = {a, b, c} ∧ IsSpecialTriple a b c}.Infinite := by
  classical
  let g : ℚ × ℚ × ℚ → Finset ℚ := fun t => {t.1, t.2.1, t.2.2}
  let A : Set (ℚ × ℚ × ℚ) :=
    {T : ℚ × ℚ × ℚ | ∃ u v : ℚ, curvePoly u v = 0 ∧ familyF1Defined u v ∧
      TripleDistinctNonzero T ∧ T = familyF1 u v}
  have hfib : ∀ S : Finset ℚ, (g ⁻¹' {S}).Finite := by
    intro S
    refine (S ×ˢ (S ×ˢ S)).finite_toSet.subset ?_
    rintro ⟨a, b, c⟩ hmem
    have hEq : ({a, b, c} : Finset ℚ) = S := by simpa [g] using hmem
    simp only [Finset.mem_coe, Finset.mem_product, ← hEq, Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true, and_self]
  have himg : (g '' A).Infinite := by
    intro hfin
    exact infinite_familyF1_triples
      ((hfin.biUnion fun S _ => hfib S).subset fun t ht =>
        Set.mem_biUnion ⟨t, ht, rfl⟩ rfl)
  refine himg.mono ?_
  rintro S ⟨⟨a, b, c⟩, ⟨u, v, hC, hdef, hdist, hEq⟩, rfl⟩
  have hsp : IsSpecialTriple a b c := by
    have hF := familyF1_isSpecialTriple hC hdef (hEq ▸ hdist)
    simpa [← hEq] using hF
  exact ⟨a, b, c, rfl, hsp⟩

/-- Stronger combined corollary: there are infinitely many distinct special rational Diophantine
triples `S`, each containing a strong pair and extending to infinitely many rational Diophantine
sextuples. -/
theorem theorem_2_infinitely_many_base_triples :
    {S : Finset ℚ | IsRatDiophantineTuple S 3 ∧
      (∃ a ∈ S, ∃ b ∈ S, IsStrongRatDiophantinePair a b) ∧
      {T : Finset ℚ | S ⊆ T ∧ IsRatDiophantineTuple T 6}.Infinite}.Infinite := by
  classical
  let g : ℚ × ℚ × ℚ → Finset ℚ := fun t => {t.1, t.2.1, t.2.2}
  let A : Set (ℚ × ℚ × ℚ) :=
    {T : ℚ × ℚ × ℚ | ∃ u v : ℚ, curvePoly u v = 0 ∧ familyF1Defined u v ∧
      TripleDistinctNonzero T ∧ T = familyF1 u v}
  have hfib : ∀ S : Finset ℚ, (g ⁻¹' {S}).Finite := by
    intro S
    refine (S ×ˢ (S ×ˢ S)).finite_toSet.subset ?_
    rintro ⟨a, b, c⟩ hmem
    have hEq : ({a, b, c} : Finset ℚ) = S := by simpa [g] using hmem
    simp only [Finset.mem_coe, Finset.mem_product, ← hEq, Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true, and_self]
  have himg : (g '' A).Infinite := by
    intro hfin
    exact infinite_familyF1_triples
      ((hfin.biUnion fun S _ => hfib S).subset fun t ht =>
        Set.mem_biUnion ⟨t, ht, rfl⟩ rfl)
  refine himg.mono ?_
  rintro S ⟨⟨a, b, c⟩, ⟨u, v, hC, hdef, hdist, hEq⟩, rfl⟩
  have h1 := theorem_1_F1 hC hdef (hEq ▸ hdist)
  rw [← hEq] at h1
  obtain ⟨htup, hstrong, hinf⟩ := h1
  exact ⟨htup, ⟨a, by simp [g], b, by simp [g], hstrong⟩, hinf⟩

/-! ### Printed-formula counterexamples -/

/-- Counterexample to the printed $x$-coordinate `rs + rt + st` of the half-point $R$ with
$2R = S$: for `{1, 3, 8}` with `r = 2, s = 3, t = 5`, the printed coordinates do not lie on
`inducedCurve 1 3 8`, whereas adding `1` to the $x$-coordinate does. -/
theorem counterexample_pointR_printed_xCoord :
    IsRatDiophantineTriple 1 3 8 ∧
      (1 : ℚ) * 3 + 1 = 2 ^ 2 ∧ (1 : ℚ) * 8 + 1 = 3 ^ 2 ∧ (3 : ℚ) * 8 + 1 = 5 ^ 2 ∧
      ¬ (inducedCurve 1 3 8).toAffine.Equation
        (2 * 3 + 2 * 5 + 3 * 5) ((2 + 3) * (2 + 5) * (3 + 5)) ∧
      (inducedCurve 1 3 8).toAffine.Equation
        (2 * 3 + 2 * 5 + 3 * 5 + 1) ((2 + 3) * (2 + 5) * (3 + 5)) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [isRatDiophantineTriple_iff]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨5, by norm_num⟩⟩
  · rw [inducedCurve_equation_iff]; norm_num
  · rw [inducedCurve_equation_iff]; norm_num

/-- Counterexample showing the printed expansion of `r5 a a b b c` omits the factor `(a * b + 1)^2`
at `(a, b, c) = (1, 1, 0)`. -/
theorem counterexample_r5_aa_bb_c_printed_formula :
    r5 1 1 1 1 0 ≠
      (1 * 1 * 0) ^ 2 - 2 * 1 * 0 ^ 2 * 1 - 4 * 1 * 0 + 0 ^ 2 - 4 * 0 * 1 - 4 := by
  rw [r5_def]; norm_num

/-! ### Factorizations and birational curve correspondences -/

/-- The first linear factor $q_1(u, v, c)$ of the reduced regularity polynomial
$r_5(a, a, b, b, c) / (ab + 1)^2$ under $a = 2u / (u^2 - 1)$, $b = 2v / (v^2 - 1)$. -/
def polyQ1 (u v c : ℚ) : ℚ :=
  u ^ 2 * v ^ 2 * c + 2 * u * c * v ^ 2 + 2 * c * v * u ^ 2 + c * v ^ 2 - 2 * c * v + c -
    2 * u * c + c * u ^ 2 + 2 - 2 * v ^ 2 - 2 * u ^ 2 + 2 * u ^ 2 * v ^ 2

theorem polyQ1_def (u v c : ℚ) :
    polyQ1 u v c =
      u ^ 2 * v ^ 2 * c + 2 * u * c * v ^ 2 + 2 * c * v * u ^ 2 + c * v ^ 2 - 2 * c * v + c -
        2 * u * c + c * u ^ 2 + 2 - 2 * v ^ 2 - 2 * u ^ 2 + 2 * u ^ 2 * v ^ 2 := by
  rfl

/-- The second linear factor $q_2(u, v, c)$ of the reduced regularity polynomial
$r_5(a, a, b, b, c) / (ab + 1)^2$ under $a = 2u / (u^2 - 1)$, $b = 2v / (v^2 - 1)$. -/
def polyQ2 (u v c : ℚ) : ℚ :=
  c * v ^ 2 - 2 * u * c * v ^ 2 + 2 * c * v + u ^ 2 * v ^ 2 * c - 2 * c * v * u ^ 2 +
    c * u ^ 2 + 2 * u * c + c - 2 + 2 * v ^ 2 - 2 * u ^ 2 * v ^ 2 + 2 * u ^ 2

theorem polyQ2_def (u v c : ℚ) :
    polyQ2 u v c =
      c * v ^ 2 - 2 * u * c * v ^ 2 + 2 * c * v + u ^ 2 * v ^ 2 * c - 2 * c * v * u ^ 2 +
        c * u ^ 2 + 2 * u * c + c - 2 + 2 * v ^ 2 - 2 * u ^ 2 * v ^ 2 + 2 * u ^ 2 := by
  rfl

/-- Exact factorization of the reduced `r5 a a b b c` polynomial into `polyQ1 * polyQ2` under
`a = 2 * u / (u ^ 2 - 1)` and `b = 2 * v / (v ^ 2 - 1)`. -/
theorem r5_aa_bb_c_factor_q1_q2 {u v c : ℚ} (hu : u ^ 2 - 1 ≠ 0) (hv : v ^ 2 - 1 ≠ 0) :
    let a := 2 * u / (u ^ 2 - 1)
    let b := 2 * v / (v ^ 2 - 1)
    ((a * b * c) ^ 2 - 2 * a * c ^ 2 * b - 4 * a * c + c ^ 2 - 4 * c * b - 4) *
        ((u ^ 2 - 1) ^ 2 * (v ^ 2 - 1) ^ 2) =
      polyQ1 u v c * polyQ2 u v c := by
  dsimp only
  rw [polyQ1_def, polyQ2_def]
  field_simp [hu, hv]
  ring

/-- Expanded polynomial identity for `r4 a a b c`. -/
theorem r4_aa_bc_eq (a b c : ℚ) :
    r4 a a b c = -4 - 4 * a * b + b ^ 2 - 4 * a * c - 2 * b * c - 4 * a ^ 2 * b * c + c ^ 2 := by
  rw [r4_def]; ring

/-- The first factor $r_1(u, v, c)$ of `r4 a a b c` under $a = 2u / (u^2 - 1)$,
$b = 2v / (v^2 - 1)$. -/
def polyR1 (u v c : ℚ) : ℚ :=
  -2 - c + 2 * c * u + 2 * u ^ 2 - c * u ^ 2 - 2 * v - 4 * u * v - 2 * u ^ 2 * v + 2 * v ^ 2 +
    c * v ^ 2 - 2 * c * u * v ^ 2 - 2 * u ^ 2 * v ^ 2 + c * u ^ 2 * v ^ 2

theorem polyR1_def (u v c : ℚ) :
    polyR1 u v c =
      -2 - c + 2 * c * u + 2 * u ^ 2 - c * u ^ 2 - 2 * v - 4 * u * v - 2 * u ^ 2 * v +
        2 * v ^ 2 + c * v ^ 2 - 2 * c * u * v ^ 2 - 2 * u ^ 2 * v ^ 2 + c * u ^ 2 * v ^ 2 := by
  rfl

/-- The second factor $r_2(u, v, c)$ of `r4 a a b c` under $a = 2u / (u^2 - 1)$,
$b = 2v / (v^2 - 1)$. -/
def polyR2 (u v c : ℚ) : ℚ :=
  2 - c - 2 * c * u - 2 * u ^ 2 - c * u ^ 2 - 2 * v + 4 * u * v - 2 * u ^ 2 * v - 2 * v ^ 2 +
    c * v ^ 2 + 2 * c * u * v ^ 2 + 2 * u ^ 2 * v ^ 2 + c * u ^ 2 * v ^ 2

theorem polyR2_def (u v c : ℚ) :
    polyR2 u v c =
      2 - c - 2 * c * u - 2 * u ^ 2 - c * u ^ 2 - 2 * v + 4 * u * v - 2 * u ^ 2 * v -
        2 * v ^ 2 + c * v ^ 2 + 2 * c * u * v ^ 2 + 2 * u ^ 2 * v ^ 2 + c * u ^ 2 * v ^ 2 := by
  rfl

/-- Exact factorization of `r4 a a b c` into `polyR1 * polyR2` under `a = 2 * u / (u ^ 2 - 1)`
and `b = 2 * v / (v ^ 2 - 1)`. -/
theorem r4_aa_bc_factor_r1_r2 {u v c : ℚ} (hu : u ^ 2 - 1 ≠ 0) (hv : v ^ 2 - 1 ≠ 0) :
    let a := 2 * u / (u ^ 2 - 1)
    let b := 2 * v / (v ^ 2 - 1)
    r4 a a b c * ((u ^ 2 - 1) ^ 2 * (v ^ 2 - 1) ^ 2) = polyR1 u v c * polyR2 u v c := by
  dsimp only
  rw [r4_def, polyR1_def, polyR2_def]
  field_simp [hu, hv]
  ring

/-- The polynomial $t_2(u, v)$ arising as the second quartic factor of $S(a, b, c)$ when solving
$r_1(u, v, c) = 0$. -/
def curvePolyT2 (u v : ℚ) : ℚ :=
  -3 + 8 * u - 6 * u ^ 2 + u ^ 4 - 16 * v + 4 * u * v + 16 * u ^ 2 * v - 4 * u ^ 3 * v -
    10 * v ^ 2 - 48 * u * v ^ 2 - 4 * u ^ 2 * v ^ 2 - 2 * u ^ 4 * v ^ 2 + 16 * v ^ 3 -
    4 * u * v ^ 3 - 16 * u ^ 2 * v ^ 3 + 4 * u ^ 3 * v ^ 3 - 3 * v ^ 4 + 8 * u * v ^ 4 -
    6 * u ^ 2 * v ^ 4 + u ^ 4 * v ^ 4

theorem curvePolyT2_def (u v : ℚ) :
    curvePolyT2 u v =
      -3 + 8 * u - 6 * u ^ 2 + u ^ 4 - 16 * v + 4 * u * v + 16 * u ^ 2 * v - 4 * u ^ 3 * v -
        10 * v ^ 2 - 48 * u * v ^ 2 - 4 * u ^ 2 * v ^ 2 - 2 * u ^ 4 * v ^ 2 + 16 * v ^ 3 -
        4 * u * v ^ 3 - 16 * u ^ 2 * v ^ 3 + 4 * u ^ 3 * v ^ 3 - 3 * v ^ 4 + 8 * u * v ^ 4 -
        6 * u ^ 2 * v ^ 4 + u ^ 4 * v ^ 4 := by
  rfl

/-- The defining polynomial $t_3(u, v)$ of the curve $\mathcal{D} : t_3(u, v) = 0$. -/
def curvePolyT3 (u v : ℚ) : ℚ :=
  -1 + 6 * u ^ 2 - 8 * u ^ 3 + 3 * u ^ 4 - 4 * u * v + 16 * u ^ 2 * v + 4 * u ^ 3 * v -
    16 * u ^ 4 * v + 2 * v ^ 2 + 4 * u ^ 2 * v ^ 2 + 48 * u ^ 3 * v ^ 2 + 10 * u ^ 4 * v ^ 2 +
    4 * u * v ^ 3 - 16 * u ^ 2 * v ^ 3 - 4 * u ^ 3 * v ^ 3 + 16 * u ^ 4 * v ^ 3 - v ^ 4 +
    6 * u ^ 2 * v ^ 4 - 8 * u ^ 3 * v ^ 4 + 3 * u ^ 4 * v ^ 4

theorem curvePolyT3_def (u v : ℚ) :
    curvePolyT3 u v =
      -1 + 6 * u ^ 2 - 8 * u ^ 3 + 3 * u ^ 4 - 4 * u * v + 16 * u ^ 2 * v + 4 * u ^ 3 * v -
        16 * u ^ 4 * v + 2 * v ^ 2 + 4 * u ^ 2 * v ^ 2 + 48 * u ^ 3 * v ^ 2 + 10 * u ^ 4 * v ^ 2 +
        4 * u * v ^ 3 - 16 * u ^ 2 * v ^ 3 - 4 * u ^ 3 * v ^ 3 + 16 * u ^ 4 * v ^ 3 - v ^ 4 +
        6 * u ^ 2 * v ^ 4 - 8 * u ^ 3 * v ^ 4 + 3 * u ^ 4 * v ^ 4 := by
  rfl

/-- Counterexample showing that the printed map `(u, v) ↦ ((-1 + u * v) / (u + v), -v)` does not
send points on $C : p(u, v) = 0$ to $\mathcal{D} : t_3(u, v) = 0$ (witnessed at `(0, 3)` and at
`(-128 / 119, 135 / 169)`). -/
theorem counterexample_alphaMap_printed :
    (curvePoly 0 3 = 0 ∧ curvePolyT3 ((-1 + 0 * 3) / (0 + 3)) (-3) ≠ 0) ∧
      (curvePoly (-128 / 119) (135 / 169) = 0 ∧
        curvePolyT3 ((-1 + (-128 / 119) * (135 / 169)) / (-128 / 119 + 135 / 169))
          (-(135 / 169)) ≠ 0) := by
  simp only [curvePoly_def, curvePolyT3_def]
  norm_num

/-- The corrected birational involution $\alpha : C \to \mathcal{D}$ mapping `(u, v)` to
`((-1 - u * v) / (u - v), -v)`. -/
def alphaMap (u v : ℚ) : ℚ × ℚ :=
  ((-1 - u * v) / (u - v), -v)

theorem alphaMap_def (u v : ℚ) : alphaMap u v = ((-1 - u * v) / (u - v), -v) := by
  rfl

private lemma polyR1_zero_of_div {u v : ℚ} (hu1 : u - 1 ≠ 0) (hv1 : v - 1 ≠ 0) (hv2 : v + 1 ≠ 0) :
    polyR1 u v (2 * (u + 1) * (u * v ^ 2 + u * v - u - v ^ 2 + v + 1) /
      ((u - 1) ^ 2 * (v - 1) * (v + 1))) = 0 := by
  have hden : (u - 1) ^ 2 * (v - 1) * (v + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu1) hv1) hv2
  rw [polyR1_def]
  have hfac : ∀ c : ℚ,
      -2 - c + 2 * c * u + 2 * u ^ 2 - c * u ^ 2 - 2 * v - 4 * u * v - 2 * u ^ 2 * v +
        2 * v ^ 2 + c * v ^ 2 - 2 * c * u * v ^ 2 - 2 * u ^ 2 * v ^ 2 + c * u ^ 2 * v ^ 2 =
      ((u - 1) ^ 2 * (v - 1) * (v + 1)) * c -
        2 * (u + 1) * (u * v ^ 2 + u * v - u - v ^ 2 + v + 1) := by intro c; ring
  rw [hfac, mul_div_cancel₀ _ hden, sub_self]

/-- Birational correspondence between $C : p(u, v) = 0$ and $\mathcal{D} : t_3(u, v) = 0$ via the
corrected involution `alphaMap`:
1. `alphaMap` maps $C$ onto $\mathcal{D}$ with scaling factor `(v ^ 2 + 1) ^ 2 / (u - v) ^ 4` and is
   its own inverse away from `u = v`.
2. Solving `polyR1 u' v' c = 0` at `(u', v') = alphaMap u v` recovers `familyF3 u v` (with the
   repeated element `a(u', v')` in the second slot), and at `(u', v') = alphaMap v u` recovers
   `-familyF2 u v`. -/
theorem curveD_alpha_correspondence {u v : ℚ} (huv : u - v ≠ 0) :
    let (u', v') := alphaMap u v
    curvePolyT3 u' v' * (u - v) ^ 4 = (v ^ 2 + 1) ^ 2 * curvePoly u v ∧
      alphaMap u' v' = (u, v) ∧
      (familyF3Defined u v →
        let a' := 2 * u' / (u' ^ 2 - 1)
        let b' := 2 * v' / (v' ^ 2 - 1)
        let c' := 2 * (u' + 1) * (u' * v' ^ 2 + u' * v' - u' - v' ^ 2 + v' + 1) /
          ((u' - 1) ^ 2 * (v' - 1) * (v' + 1))
        polyR1 u' v' c' = 0 ∧ (b', a', c') = familyF3 u v) ∧
      (familyF2Defined u v →
        let (u₂, v₂) := alphaMap v u
        let a₂ := 2 * u₂ / (u₂ ^ 2 - 1)
        let b₂ := 2 * v₂ / (v₂ ^ 2 - 1)
        let c₂ := 2 * (u₂ + 1) * (u₂ * v₂ ^ 2 + u₂ * v₂ - u₂ - v₂ ^ 2 + v₂ + 1) /
          ((u₂ - 1) ^ 2 * (v₂ - 1) * (v₂ + 1))
        polyR1 u₂ v₂ c₂ = 0 ∧
          (b₂, a₂, c₂) =
            (-(familyF2 u v).1, -(familyF2 u v).2.1, -(familyF2 u v).2.2)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [alphaMap_def, curvePolyT3_def, curvePoly_def]
    field_simp [huv]; ring
  · simp only [alphaMap_def, Prod.mk.injEq]
    have hden_eq : (-1 - u * v) / (u - v) - -v = -(v ^ 2 + 1) / (u - v) := by
      field_simp [huv]; ring
    have hden : (-1 - u * v) / (u - v) - -v ≠ 0 := by
      rw [hden_eq]; exact div_ne_zero (neg_ne_zero.mpr (by positivity)) huv
    refine ⟨?_, by ring⟩
    rw [div_eq_iff hden, hden_eq]
    field_simp [huv]; ring
  · intro hdef3
    obtain ⟨hv, h1, h2⟩ := (familyF3Defined_iff u v).mp hdef3
    have hv1 : v - 1 ≠ 0 := fun h => hv (by simp [h])
    have hv2 : v + 1 ≠ 0 := fun h => hv (by simp [h])
    have hnv1 : -v - 1 ≠ 0 := fun h => hv2 (by linarith)
    have hnv2 : -v + 1 ≠ 0 := fun h => hv1 (by linarith)
    simp only [alphaMap_def, familyF3_def, Prod.mk.injEq]
    have hu1 : (-1 - u * v) / (u - v) - 1 ≠ 0 := by
      rw [show (-1 - u * v) / (u - v) - 1 = -(u * v - v + u + 1) / (u - v) by
        field_simp [huv]; ring]
      exact div_ne_zero (neg_ne_zero.mpr h2) huv
    have hu2 : (-1 - u * v) / (u - v) + 1 ≠ 0 := by
      rw [show (-1 - u * v) / (u - v) + 1 = -(u * v + v + 1 - u) / (u - v) by
        field_simp [huv]; ring]
      exact div_ne_zero (neg_ne_zero.mpr h1) huv
    have hu_sq : ((-1 - u * v) / (u - v)) ^ 2 - 1 ≠ 0 := by
      rw [show ((-1 - u * v) / (u - v)) ^ 2 - 1 =
          ((-1 - u * v) / (u - v) - 1) * ((-1 - u * v) / (u - v) + 1) by ring]
      exact mul_ne_zero hu1 hu2
    have hv_sq : (-v) ^ 2 - 1 ≠ 0 := by
      rw [show (-v) ^ 2 - 1 = (v - 1) * (v + 1) by ring]; exact hv
    have hc_den_l :
        ((-1 - u * v) / (u - v) - 1) ^ 2 * (-v - 1) * (-v + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu1) hnv1) hnv2
    have hc_den_r : (u * v - v + u + 1) ^ 2 * (v + 1) * (v - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h2) hv2) hv1
    refine ⟨polyR1_zero_of_div hu1 hnv1 hnv2, ?_, ?_, ?_⟩
    · rw [← neg_div, div_eq_div_iff hv_sq hv]; ring
    · field_simp [hu_sq, h1, h2, huv]; ring
    · rw [div_eq_div_iff hc_den_l hc_den_r]; field_simp [huv]; ring
  · intro hdef2
    obtain ⟨hu, h1, h2⟩ := (familyF2Defined_iff u v).mp hdef2
    have hvu : v - u ≠ 0 := fun h => huv (by linarith)
    have hu1' : u - 1 ≠ 0 := fun h => hu (by simp [h])
    have hu2' : u + 1 ≠ 0 := fun h => hu (by simp [h])
    have hnu1 : -u - 1 ≠ 0 := fun h => hu2' (by linarith)
    have hnu2 : -u + 1 ≠ 0 := fun h => hu1' (by linarith)
    simp only [alphaMap_def, familyF2_def, Prod.mk.injEq]
    have hnum1 : (-1 - v * u) / (v - u) - 1 ≠ 0 := by
      rw [show (-1 - v * u) / (v - u) - 1 = -(u * v + v + 1 - u) / (v - u) by
        field_simp [hvu]; ring]
      exact div_ne_zero (neg_ne_zero.mpr h1) hvu
    have hnum2 : (-1 - v * u) / (v - u) + 1 ≠ 0 := by
      rw [show (-1 - v * u) / (v - u) + 1 = -(u * v - v + u + 1) / (v - u) by
        field_simp [hvu]; ring]
      exact div_ne_zero (neg_ne_zero.mpr h2) hvu
    have hu_sq : ((-1 - v * u) / (v - u)) ^ 2 - 1 ≠ 0 := by
      rw [show ((-1 - v * u) / (v - u)) ^ 2 - 1 =
          ((-1 - v * u) / (v - u) - 1) * ((-1 - v * u) / (v - u) + 1) by ring]
      exact mul_ne_zero hnum1 hnum2
    have hv_sq : (-u) ^ 2 - 1 ≠ 0 := by
      rw [show (-u) ^ 2 - 1 = (u - 1) * (u + 1) by ring]; exact hu
    have hc_den_l :
        ((-1 - v * u) / (v - u) - 1) ^ 2 * (-u - 1) * (-u + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hnum1) hnu1) hnu2
    have hc_den_r : (u - 1) * (u + 1) * (u * v + v + 1 - u) ^ 2 ≠ 0 :=
      mul_ne_zero hu (pow_ne_zero 2 h1)
    refine ⟨polyR1_zero_of_div hnum1 hnu1 hnu2, ?_, ?_, ?_⟩
    · rw [← neg_div, div_eq_div_iff hv_sq hu]; ring
    · field_simp [hu_sq, h1, h2, hvu]; ring
    · rw [neg_neg, div_eq_div_iff hc_den_l hc_den_r]; field_simp [hvu]; ring

/-- Companion birational correspondence between $C : p(u, v) = 0$ and the second quartic factor
$t_2(u', v') = 0$ via `(u, v) ↦ ((u - v) / (u * v + 1), u)`, recovering `familyF2 u v` directly
without an overall sign flip. -/
theorem curveT2_beta_correspondence {u v : ℚ} (huv1 : u * v + 1 ≠ 0) :
    let u' := (u - v) / (u * v + 1)
    let v' := u
    curvePolyT2 u' v' * (u * v + 1) ^ 4 = -(u ^ 2 + 1) ^ 2 * curvePoly u v ∧
      (familyF2Defined u v →
        let a' := 2 * u' / (u' ^ 2 - 1)
        let b' := 2 * v' / (v' ^ 2 - 1)
        let c' := 2 * (u' + 1) * (u' * v' ^ 2 + u' * v' - u' - v' ^ 2 + v' + 1) /
          ((u' - 1) ^ 2 * (v' - 1) * (v' + 1))
        polyR1 u' v' c' = 0 ∧ (b', a', c') = familyF2 u v) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · simp only [curvePolyT2_def, curvePoly_def]
    field_simp [huv1]; ring
  · intro hdef2
    obtain ⟨hu, h1, h2⟩ := (familyF2Defined_iff u v).mp hdef2
    have hu1' : u - 1 ≠ 0 := fun h => hu (by simp [h])
    have hu2' : u + 1 ≠ 0 := fun h => hu (by simp [h])
    have hnum1 : (u - v) / (u * v + 1) - 1 ≠ 0 := by
      rw [show (u - v) / (u * v + 1) - 1 = -(u * v + v + 1 - u) / (u * v + 1) by
        field_simp [huv1]; ring]
      exact div_ne_zero (neg_ne_zero.mpr h1) huv1
    have hnum2 : (u - v) / (u * v + 1) + 1 ≠ 0 := by
      rw [show (u - v) / (u * v + 1) + 1 = (u * v - v + u + 1) / (u * v + 1) by
        field_simp [huv1]; ring]
      exact div_ne_zero h2 huv1
    have hu_sq : ((u - v) / (u * v + 1)) ^ 2 - 1 ≠ 0 := by
      rw [show ((u - v) / (u * v + 1)) ^ 2 - 1 =
          ((u - v) / (u * v + 1) - 1) * ((u - v) / (u * v + 1) + 1) by ring]
      exact mul_ne_zero hnum1 hnum2
    have hv_sq : u ^ 2 - 1 ≠ 0 := by
      rw [show u ^ 2 - 1 = (u - 1) * (u + 1) by ring]; exact hu
    have hc_den_l : ((u - v) / (u * v + 1) - 1) ^ 2 * (u - 1) * (u + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hnum1) hu1') hu2'
    have hc_den_r : (u - 1) * (u + 1) * (u * v + v + 1 - u) ^ 2 ≠ 0 :=
      mul_ne_zero hu (pow_ne_zero 2 h1)
    simp only [familyF2_def, Prod.mk.injEq]
    refine ⟨polyR1_zero_of_div hnum1 hu1' hu2', ?_, ?_, ?_⟩
    · rw [div_eq_div_iff hv_sq hu]; ring
    · rw [← neg_div, div_eq_div_iff hu_sq (mul_ne_zero h1 h2)]; field_simp [huv1]; ring
    · rw [← neg_div, div_eq_div_iff hc_den_l hc_den_r]; field_simp [huv1]; ring

/-! ### Section 4 classification of regular special triples -/

private lemma strong_param {a : ℚ} (ha : a ≠ 0) (hsa : IsStrongElement a) :
    ∃ u : ℚ, u ≠ 0 ∧ (u - 1) * (u + 1) ≠ 0 ∧ a = 2 * u / ((u - 1) * (u + 1)) := by
  obtain ⟨r, hr⟩ := (isStrongElement_iff a).mp hsa
  have hr2 : a ^ 2 + 1 = r ^ 2 := by rw [sq r]; exact hr
  have hrp : r + 1 ≠ 0 := by
    intro h
    have hr_eq : r = -1 := by linarith
    have ha2 : a ^ 2 = 0 := by rw [hr_eq] at hr2; linarith
    exact ha (sq_eq_zero_iff.mp ha2)
  refine ⟨(r + 1) / a, div_ne_zero hrp ha, ?_, ?_⟩
  · rw [show ((r + 1) / a - 1) * ((r + 1) / a + 1) = 2 * (r + 1) / a ^ 2 by
      field_simp [ha]; linarith]
    exact div_ne_zero (mul_ne_zero (by norm_num) hrp) (pow_ne_zero 2 ha)
  · rw [show ((r + 1) / a - 1) * ((r + 1) / a + 1) = 2 * (r + 1) / a ^ 2 by
      field_simp [ha]; linarith]
    field_simp [ha, hrp]

private lemma orderThreePoly_f1_fac {u v : ℚ} (hu : (u - 1) * (u + 1) ≠ 0)
    (hv : (v - 1) * (v + 1) ≠ 0) (hden : -v + u * v - u - 1 ≠ 0) :
    let d1 := (u - 1) * (u + 1)
    let d2 := (v - 1) * (v + 1)
    let d3 := -v + u * v - u - 1
    orderThreePoly (2 * u / d1) (2 * v / d2) (2 * d1 * d2 / d3 ^ 2) *
        (d1 ^ 2 * d2 ^ 2 * d3 ^ 8) =
      curvePoly u v * curvePolyS1 u v * (u * v - u + v + 1) ^ 2 * (u * v + u - v + 1) ^ 2 := by
  dsimp only
  rw [orderThreePoly_def, curvePoly_def, curvePolyS1_def]
  have hd1 := hu
  have hd2 := hv
  have hd3 := hden
  generalize he1 : (u - 1) * (u + 1) = d1 at hd1 ⊢
  generalize he2 : (v - 1) * (v + 1) = d2 at hd2 ⊢
  generalize he3 : -v + u * v - u - 1 = d3 at hd3 ⊢
  field_simp [hd1, hd2, hd3]
  rw [← he1, ← he2, ← he3]
  ring

private lemma classification_r5_of_q2 {a b c u v : ℚ}
    (ha_eq : a = 2 * u / ((u - 1) * (u + 1))) (hb_eq : b = 2 * v / ((v - 1) * (v + 1)))
    (hu0 : u ≠ 0) (hu : (u - 1) * (u + 1) ≠ 0) (hv : (v - 1) * (v + 1) ≠ 0)
    (hq2 : polyQ2 u v c = 0) (hS : orderThreePoly a b c = 0)
    (hac1 : a * c + 1 ≠ 0) (hbc1 : b * c + 1 ≠ 0) :
    ∃ u' v' : ℚ, curvePoly u' v' = 0 ∧ familyF1Defined u' v' ∧
      ((a, b, c) = familyF1 u' v' ∨ (-a, -b, -c) = familyF1 u' v') := by
  have hq2_lin : (-v + u * v - u - 1) ^ 2 * c -
      2 * (v - 1) * (v + 1) * (u - 1) * (u + 1) = 0 := by
    rw [polyQ2_def] at hq2; linarith
  have hden : -v + u * v - u - 1 ≠ 0 := by
    intro h0
    rw [h0] at hq2_lin
    have hprod : 2 * ((v - 1) * (v + 1)) * ((u - 1) * (u + 1)) = 0 := by linarith
    exact mul_ne_zero (mul_ne_zero (by norm_num) hv) hu hprod
  have hc_eq : c = 2 * (v - 1) * (v + 1) * (u - 1) * (u + 1) / (-v + u * v - u - 1) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hden)]; linarith
  have hdef : familyF1Defined u v := (familyF1Defined_iff u v).mpr ⟨hu, hv, hden⟩
  have hF1 : (a, b, c) = familyF1 u v := by
    rw [familyF1_def, ha_eq, hb_eq, hc_eq]
  have hfac : curvePoly u v * curvePolyS1 u v * (u * v - u + v + 1) ^ 2 *
      (u * v + u - v + 1) ^ 2 = 0 := by
    have h := orderThreePoly_f1_fac hu hv hden
    dsimp only at h
    have hc' : c = 2 * ((u - 1) * (u + 1)) * ((v - 1) * (v + 1)) / (-v + u * v - u - 1) ^ 2 := by
      rw [hc_eq]; ring
    rw [← ha_eq, ← hb_eq, ← hc', hS, zero_mul] at h
    exact h.symm
  have hne1 : u * v - u + v + 1 ≠ 0 := by
    intro h0
    apply hac1
    have hcalc : 2 * u / ((u - 1) * (u + 1)) *
        (2 * (v - 1) * (v + 1) * (u - 1) * (u + 1) / (-v + u * v - u - 1) ^ 2) + 1 =
        (u * v - u + v + 1) ^ 2 / (-v + u * v - u - 1) ^ 2 := by
      have hu' := hu; have hden' := hden
      generalize he1 : (u - 1) * (u + 1) = d1 at hu' ⊢
      generalize he3 : -v + u * v - u - 1 = d3 at hden' ⊢
      field_simp [hu', hden']
      rw [← he1, ← he3]; ring
    rw [ha_eq, hc_eq, hcalc, h0]
    simp
  have hne2 : u * v + u - v + 1 ≠ 0 := by
    intro h0
    apply hbc1
    have hcalc : 2 * v / ((v - 1) * (v + 1)) *
        (2 * (v - 1) * (v + 1) * (u - 1) * (u + 1) / (-v + u * v - u - 1) ^ 2) + 1 =
        (u * v + u - v + 1) ^ 2 / (-v + u * v - u - 1) ^ 2 := by
      have hv' := hv; have hden' := hden
      generalize he2 : (v - 1) * (v + 1) = d2 at hv' ⊢
      generalize he3 : -v + u * v - u - 1 = d3 at hden' ⊢
      field_simp [hv', hden']
      rw [← he2, ← he3]; ring
    rw [hb_eq, hc_eq, hcalc, h0]
    simp
  have hCS1 : curvePoly u v * curvePolyS1 u v = 0 := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rcases mul_eq_zero.mp h1 with h11 | h12
      · exact h11
      · exact absurd (sq_eq_zero_iff.mp h12) hne1
    · exact absurd (sq_eq_zero_iff.mp h2) hne2
  rcases mul_eq_zero.mp hCS1 with hC | hS1
  · exact ⟨u, v, hC, hdef, Or.inl hF1⟩
  · refine ⟨u⁻¹, -v, ?_, ?_, Or.inr ?_⟩
    · have hsig := curvePoly_sigma_eq_neg_S1 (v := v) hu0
      rw [hS1, neg_zero] at hsig
      exact (mul_eq_zero.mp hsig).resolve_right (pow_ne_zero 4 hu0)
    · rw [familyF1Defined_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [show (u⁻¹ - 1) * (u⁻¹ + 1) = -((u - 1) * (u + 1)) / u ^ 2 by
          field_simp [hu0]; ring]
        exact div_ne_zero (neg_ne_zero.mpr hu) (pow_ne_zero 2 hu0)
      · rw [show (-v - 1) * (-v + 1) = (v - 1) * (v + 1) by ring]; exact hv
      · rw [show -(-v) + u⁻¹ * (-v) - u⁻¹ - 1 = (-v + u * v - u - 1) / u by
          field_simp [hu0]; ring]
        exact div_ne_zero hden hu0
    · simp only [familyF1_def, ha_eq, hb_eq, hc_eq, Prod.mk.injEq]
      have hu' : (u⁻¹ - 1) * (u⁻¹ + 1) ≠ 0 := by
        rw [show (u⁻¹ - 1) * (u⁻¹ + 1) = -((u - 1) * (u + 1)) / u ^ 2 by
          field_simp [hu0]; ring]
        exact div_ne_zero (neg_ne_zero.mpr hu) (pow_ne_zero 2 hu0)
      have hv' : (-v - 1) * (-v + 1) ≠ 0 := by
        rw [show (-v - 1) * (-v + 1) = (v - 1) * (v + 1) by ring]; exact hv
      have hden' : -(-v) + u⁻¹ * (-v) - u⁻¹ - 1 ≠ 0 := by
        rw [show -(-v) + u⁻¹ * (-v) - u⁻¹ - 1 = (-v + u * v - u - 1) / u by
          field_simp [hu0]; ring]
        exact div_ne_zero hden hu0
      refine ⟨?_, ?_, ?_⟩
      · rw [← neg_div, div_eq_div_iff hu hu']; field_simp [hu0]; ring
      · rw [← neg_div, div_eq_div_iff hv hv']; ring
      · rw [← neg_div, div_eq_div_iff (pow_ne_zero 2 hden) (pow_ne_zero 2 hden')]
        field_simp [hu0]; ring

/-- Classification of `r5`-regular special triples: every special rational Diophantine triple
`(a, b, c)` satisfying `r5 a a b b c = 0` belongs (up to overall sign) to the family
$\mathcal{F}_1(u, v)$ for some `(u, v) ∈ C(ℚ)`. -/
theorem classification_r5_special_triple {a b c : ℚ} (hsp : IsSpecialTriple a b c)
    (hr5 : r5 a a b b c = 0) :
    ∃ u v : ℚ, curvePoly u v = 0 ∧ familyF1Defined u v ∧
      ((a, b, c) = familyF1 u v ∨ (-a, -b, -c) = familyF1 u v) := by
  obtain ⟨htrip, hsa, hsb, hS⟩ := (isSpecialTriple_iff a b c).mp hsp
  obtain ⟨ha, hb, hc, hab, hac, hbc, -, -, -⟩ := (isRatDiophantineTriple_iff a b c).mp htrip
  obtain ⟨hab1, hac1, hbc1⟩ := mul_add_one_ne_zero_of_orderThreePoly ha hb hc hab hac hbc hS
  obtain ⟨u₀, hu0, hu, ha_eq⟩ := strong_param ha hsa
  obtain ⟨v₀, _, hv, hb_eq⟩ := strong_param hb hsb
  have hfac_red : (a * b * c) ^ 2 - 2 * a * c ^ 2 * b - 4 * a * c + c ^ 2 - 4 * c * b - 4 = 0 := by
    rw [r5_aa_bb_c_eq] at hr5
    exact (mul_eq_zero.mp hr5).resolve_left (pow_ne_zero 2 hab1)
  have hu_sq : u₀ ^ 2 - 1 ≠ 0 := by rw [show u₀ ^ 2 - 1 = (u₀ - 1) * (u₀ + 1) by ring]; exact hu
  have hv_sq : v₀ ^ 2 - 1 ≠ 0 := by rw [show v₀ ^ 2 - 1 = (v₀ - 1) * (v₀ + 1) by ring]; exact hv
  have hq12 : polyQ1 u₀ v₀ c * polyQ2 u₀ v₀ c = 0 := by
    have h := r5_aa_bb_c_factor_q1_q2 (c := c) hu_sq hv_sq
    dsimp only at h
    have ha' : 2 * u₀ / (u₀ ^ 2 - 1) = a := by
      rw [ha_eq, show u₀ ^ 2 - 1 = (u₀ - 1) * (u₀ + 1) by ring]
    have hb' : 2 * v₀ / (v₀ ^ 2 - 1) = b := by
      rw [hb_eq, show v₀ ^ 2 - 1 = (v₀ - 1) * (v₀ + 1) by ring]
    rw [ha', hb', hfac_red, zero_mul] at h
    exact h.symm
  rcases mul_eq_zero.mp hq12 with hq1 | hq2
  · have hq2_neg : polyQ2 (-u₀) (-v₀) (-c) = 0 := by
      rw [polyQ2_def]; rw [polyQ1_def] at hq1; linarith
    have ha_neg : -a = 2 * (-u₀) / ((-u₀ - 1) * (-u₀ + 1)) := by
      rw [ha_eq]; field_simp [hu]; ring
    have hb_neg : -b = 2 * (-v₀) / ((-v₀ - 1) * (-v₀ + 1)) := by
      rw [hb_eq]; field_simp [hv]; ring
    have hu_neg : (-u₀ - 1) * (-u₀ + 1) ≠ 0 := by
      rw [show (-u₀ - 1) * (-u₀ + 1) = (u₀ - 1) * (u₀ + 1) by ring]; exact hu
    have hv_neg : (-v₀ - 1) * (-v₀ + 1) ≠ 0 := by
      rw [show (-v₀ - 1) * (-v₀ + 1) = (v₀ - 1) * (v₀ + 1) by ring]; exact hv
    obtain ⟨u', v', hC', hdef', hor⟩ :=
      classification_r5_of_q2 ha_neg hb_neg (neg_ne_zero.mpr hu0) hu_neg hv_neg hq2_neg
        (by rw [orderThreePoly_neg]; exact hS) (by simpa [neg_mul_neg] using hac1)
        (by simpa [neg_mul_neg] using hbc1)
    exact ⟨u', v', hC', hdef', by simpa [neg_neg] using hor.symm⟩
  · exact classification_r5_of_q2 ha_eq hb_eq hu0 hu hv hq2 hS hac1 hbc1

private lemma orderThreePoly_r1_fac {u v : ℚ} (hu : (u - 1) * (u + 1) ≠ 0)
    (hv : (v - 1) * (v + 1) ≠ 0) :
    let a := 2 * u / ((u - 1) * (u + 1))
    let b := 2 * v / ((v - 1) * (v + 1))
    let c := 2 * (u + 1) * (u * v ^ 2 + u * v - u - v ^ 2 + v + 1) /
      ((u - 1) ^ 2 * (v - 1) * (v + 1))
    orderThreePoly a b c *
        ((u - 1) ^ 10 * (u + 1) ^ 2 * (v - 1) ^ 6 * (v + 1) ^ 6) =
      (u * v - u + v + 1) ^ 2 * (u * v + u - v + 1) ^ 2 *
        curvePolyT2 u v * curvePolyT3 u v := by
  have hu1 : u - 1 ≠ 0 := fun h => hu (by simp [h])
  have hu2 : u + 1 ≠ 0 := fun h => hu (by simp [h])
  have hv1 : v - 1 ≠ 0 := fun h => hv (by simp [h])
  have hv2 : v + 1 ≠ 0 := fun h => hv (by simp [h])
  dsimp only
  rw [orderThreePoly_def, curvePolyT2_def, curvePolyT3_def]
  field_simp [hu1, hu2, hv1, hv2]
  ring

private lemma classification_r4_of_r1 {a b c u v : ℚ}
    (ha_eq : a = 2 * u / ((u - 1) * (u + 1))) (hb_eq : b = 2 * v / ((v - 1) * (v + 1)))
    (hu : (u - 1) * (u + 1) ≠ 0) (hv : (v - 1) * (v + 1) ≠ 0)
    (hab : a ≠ b) (hbc : b ≠ c) (hr1 : polyR1 u v c = 0) (hS : orderThreePoly a b c = 0) :
    ∃ u' v' : ℚ, curvePoly u' v' = 0 ∧ familyF2Defined u' v' ∧
      ((b, a, c) = familyF2 u' v' ∨ (-b, -a, -c) = familyF2 u' v') := by
  have hu1 : u - 1 ≠ 0 := fun h => hu (by simp [h])
  have hu2 : u + 1 ≠ 0 := fun h => hu (by simp [h])
  have hv1 : v - 1 ≠ 0 := fun h => hv (by simp [h])
  have hv2 : v + 1 ≠ 0 := fun h => hv (by simp [h])
  have hden : (u - 1) ^ 2 * (v - 1) * (v + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu1) hv1) hv2
  have hc_eq : c = 2 * (u + 1) * (u * v ^ 2 + u * v - u - v ^ 2 + v + 1) /
      ((u - 1) ^ 2 * (v - 1) * (v + 1)) := by
    rw [eq_div_iff hden]; rw [polyR1_def] at hr1; linarith
  have hfac : (u * v - u + v + 1) ^ 2 * (u * v + u - v + 1) ^ 2 *
      curvePolyT2 u v * curvePolyT3 u v = 0 := by
    have h := orderThreePoly_r1_fac hu hv
    dsimp only at h
    rw [← ha_eq, ← hb_eq, ← hc_eq, hS, zero_mul] at h
    exact h.symm
  have hbc_diff : b - c =
      -2 * (u * v - u + v + 1) * (u * v + u - v + 1) / ((u - 1) ^ 2 * (v - 1) * (v + 1)) := by
    rw [hb_eq, hc_eq]; field_simp [hu1, hv1, hv2]; ring
  have ht1_ne : (u * v - u + v + 1) * (u * v + u - v + 1) ≠ 0 := by
    intro h0
    apply hbc
    have hsub : b - c = 0 := by
      rw [hbc_diff, show -2 * (u * v - u + v + 1) * (u * v + u - v + 1) =
        -2 * ((u * v - u + v + 1) * (u * v + u - v + 1)) by ring, h0]
      simp
    linarith
  have hT23 : curvePolyT2 u v * curvePolyT3 u v = 0 := by
    have ht1_sq : (u * v - u + v + 1) ^ 2 * (u * v + u - v + 1) ^ 2 ≠ 0 := by
      rw [← mul_pow]; exact pow_ne_zero 2 ht1_ne
    rw [mul_assoc] at hfac
    exact (mul_eq_zero.mp hfac).resolve_left ht1_sq
  have hab_prod : (u - v) * (u * v + 1) ≠ 0 := by
    intro h0; apply hab
    rw [ha_eq, hb_eq, div_eq_div_iff hu hv]
    linear_combination -2 * h0
  have huv : u - v ≠ 0 := (mul_ne_zero_iff.mp hab_prod).1
  have huv1 : u * v + 1 ≠ 0 := (mul_ne_zero_iff.mp hab_prod).2
  rcases mul_eq_zero.mp hT23 with hT2 | hT3
  · have h1uv : 1 + u * v ≠ 0 := fun h => huv1 (by linarith)
    have hd1_eq : v * ((v - u) / (1 + u * v)) + (v - u) / (1 + u * v) + 1 - v =
        -(u - 1) * (v ^ 2 + 1) / (1 + u * v) := by
      have hd := h1uv; generalize he : 1 + u * v = d at hd ⊢
      field_simp [hd]; rw [← he]; ring
    have hd2_eq : v * ((v - u) / (1 + u * v)) - (v - u) / (1 + u * v) + v + 1 =
        (u + 1) * (v ^ 2 + 1) / (1 + u * v) := by
      have hd := h1uv; generalize he : 1 + u * v = d at hd ⊢
      field_simp [hd]; rw [← he]; ring
    have hd1 : v * ((v - u) / (1 + u * v)) + (v - u) / (1 + u * v) + 1 - v ≠ 0 := by
      rw [hd1_eq]; exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hu1) (by positivity)) h1uv
    have hd2 : v * ((v - u) / (1 + u * v)) - (v - u) / (1 + u * v) + v + 1 ≠ 0 := by
      rw [hd2_eq]; exact div_ne_zero (mul_ne_zero hu2 (by positivity)) h1uv
    refine ⟨v, (v - u) / (1 + u * v), ?_, (familyF2Defined_iff _ _).mpr ⟨hv, hd1, hd2⟩, Or.inl ?_⟩
    · have hid : curvePoly v ((v - u) / (1 + u * v)) * (1 + u * v) ^ 4 =
          -(v ^ 2 + 1) ^ 2 * curvePolyT2 u v := by
        rw [curvePoly_def, curvePolyT2_def]
        have hd := h1uv; generalize he : 1 + u * v = d at hd ⊢
        field_simp [hd]; rw [← he]; ring
      rw [hT2, mul_zero] at hid
      exact (mul_eq_zero.mp hid).resolve_right (pow_ne_zero 4 h1uv)
    · simp only [familyF2_def, ha_eq, hb_eq, hc_eq, Prod.mk.injEq]
      refine ⟨trivial, ?_, ?_⟩
      · rw [← neg_div, div_eq_div_iff hu (mul_ne_zero hd1 hd2), hd1_eq, hd2_eq]
        have hd := h1uv; generalize he : 1 + u * v = d at hd ⊢
        field_simp [hd]; rw [← he]; ring
      · rw [← neg_div, div_eq_div_iff hden (mul_ne_zero hv (pow_ne_zero 2 hd1)), hd1_eq]
        have hd := h1uv; generalize he : 1 + u * v = d at hd ⊢
        field_simp [hd]; rw [← he]; ring
  · have hv' : (-v - 1) * (-v + 1) ≠ 0 := by
      rw [show (-v - 1) * (-v + 1) = (v - 1) * (v + 1) by ring]; exact hv
    have hd1_eq : -v * ((-1 - u * v) / (u - v)) + (-1 - u * v) / (u - v) + 1 - -v =
        (u - 1) * (v ^ 2 + 1) / (u - v) := by
      field_simp [huv]; ring
    have hd2_eq : -v * ((-1 - u * v) / (u - v)) - (-1 - u * v) / (u - v) + -v + 1 =
        (u + 1) * (v ^ 2 + 1) / (u - v) := by
      field_simp [huv]; ring
    have hd1 : -v * ((-1 - u * v) / (u - v)) + (-1 - u * v) / (u - v) + 1 - -v ≠ 0 := by
      rw [hd1_eq]; exact div_ne_zero (mul_ne_zero hu1 (by positivity)) huv
    have hd2 : -v * ((-1 - u * v) / (u - v)) - (-1 - u * v) / (u - v) + -v + 1 ≠ 0 := by
      rw [hd2_eq]; exact div_ne_zero (mul_ne_zero hu2 (by positivity)) huv
    refine ⟨-v, (-1 - u * v) / (u - v), ?_, (familyF2Defined_iff _ _).mpr ⟨hv', hd1, hd2⟩,
      Or.inr ?_⟩
    · have hid : curvePoly (-v) ((-1 - u * v) / (u - v)) * (u - v) ^ 4 =
          (v ^ 2 + 1) ^ 2 * curvePolyT3 u v := by
        rw [curvePoly_def, curvePolyT3_def]; field_simp [huv]; ring
      rw [hT3, mul_zero] at hid
      exact (mul_eq_zero.mp hid).resolve_right (pow_ne_zero 4 huv)
    · simp only [familyF2_def, ha_eq, hb_eq, hc_eq, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩
      · rw [← neg_div, div_eq_div_iff hv hv']; ring
      · congr 1
        rw [div_eq_div_iff hu (mul_ne_zero hd1 hd2), hd1_eq, hd2_eq]
        field_simp [huv]; ring
      · congr 1
        rw [div_eq_div_iff hden (mul_ne_zero hv' (pow_ne_zero 2 hd1)), hd1_eq]
        field_simp [huv]; ring

/-- Classification of `r4`-regular special triples: every special rational Diophantine triple
`(a, b, c)` satisfying `r4 a a b c = 0` belongs (up to swapping the strong pair `{a, b}` and
overall sign) to the family $\mathcal{F}_2(u, v)$ for some `(u, v) ∈ C(ℚ)`. -/
theorem classification_r4_special_triple {a b c : ℚ} (hsp : IsSpecialTriple a b c)
    (hr4 : r4 a a b c = 0) :
    ∃ u v : ℚ, curvePoly u v = 0 ∧ familyF2Defined u v ∧
      ((b, a, c) = familyF2 u v ∨ (-b, -a, -c) = familyF2 u v) := by
  obtain ⟨htrip, hsa, hsb, hS⟩ := (isSpecialTriple_iff a b c).mp hsp
  obtain ⟨ha, hb, -, hab, -, hbc, -, -, -⟩ := (isRatDiophantineTriple_iff a b c).mp htrip
  obtain ⟨u₀, -, hu, ha_eq⟩ := strong_param ha hsa
  obtain ⟨v₀, -, hv, hb_eq⟩ := strong_param hb hsb
  have hu_sq : u₀ ^ 2 - 1 ≠ 0 := by rw [show u₀ ^ 2 - 1 = (u₀ - 1) * (u₀ + 1) by ring]; exact hu
  have hv_sq : v₀ ^ 2 - 1 ≠ 0 := by rw [show v₀ ^ 2 - 1 = (v₀ - 1) * (v₀ + 1) by ring]; exact hv
  have hr12 : polyR1 u₀ v₀ c * polyR2 u₀ v₀ c = 0 := by
    have h := r4_aa_bc_factor_r1_r2 (c := c) hu_sq hv_sq
    dsimp only at h
    have ha' : 2 * u₀ / (u₀ ^ 2 - 1) = a := by
      rw [ha_eq, show u₀ ^ 2 - 1 = (u₀ - 1) * (u₀ + 1) by ring]
    have hb' : 2 * v₀ / (v₀ ^ 2 - 1) = b := by
      rw [hb_eq, show v₀ ^ 2 - 1 = (v₀ - 1) * (v₀ + 1) by ring]
    rw [ha', hb', hr4, zero_mul] at h
    exact h.symm
  rcases mul_eq_zero.mp hr12 with hr1 | hr2
  · exact classification_r4_of_r1 ha_eq hb_eq hu hv hab hbc hr1 hS
  · have hr1_neg : polyR1 (-u₀) (-v₀) (-c) = 0 := by
      rw [polyR1_def]; rw [polyR2_def] at hr2; linarith
    have ha_neg : -a = 2 * (-u₀) / ((-u₀ - 1) * (-u₀ + 1)) := by
      rw [ha_eq]; field_simp [hu]; ring
    have hb_neg : -b = 2 * (-v₀) / ((-v₀ - 1) * (-v₀ + 1)) := by
      rw [hb_eq]; field_simp [hv]; ring
    have hu_neg : (-u₀ - 1) * (-u₀ + 1) ≠ 0 := by
      rw [show (-u₀ - 1) * (-u₀ + 1) = (u₀ - 1) * (u₀ + 1) by ring]; exact hu
    have hv_neg : (-v₀ - 1) * (-v₀ + 1) ≠ 0 := by
      rw [show (-v₀ - 1) * (-v₀ + 1) = (v₀ - 1) * (v₀ + 1) by ring]; exact hv
    obtain ⟨u', v', hC', hdef', hor⟩ :=
      classification_r4_of_r1 ha_neg hb_neg hu_neg hv_neg
        (fun h => hab (neg_inj.mp h)) (fun h => hbc (neg_inj.mp h)) hr1_neg
        (by rw [orderThreePoly_neg]; exact hS)
    exact ⟨u', v', hC', hdef', by simpa [neg_neg] using hor.symm⟩

end Papers.arxiv_2403_17959

end
