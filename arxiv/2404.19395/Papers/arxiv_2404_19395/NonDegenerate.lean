module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaul Zemel, "Polynomial Divided Difference
   Operators Satisfying the Braid Relations", arXiv:2404.19395,
   https://arxiv.org/abs/2404.19395, DOI: https://doi.org/10.1007/s10801-026-01552-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19395.CubicAndDegenerateT
public import Papers.arxiv_2404_19395.BivariateCriteria
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Classification of Non-Degenerate Braid Divided Difference Operators (`NonDegenerate`)

This module formalizes Section `\ref{NonDeg}` and the first introductory theorem of
*Polynomial Divided Difference Operators Satisfying the Braid Relations* (`arXiv:2404.19395`),
verified under standard Lean axioms:
1. Form of the invariant polynomial $T$ from Equation `\eqref{relswithT}` (`relswithT_imp_T_form`,
   `sfsigmaf`, Proposition `\ref{sfsigmaf}`).
2. Degree bounds on $R_+$, $\partial P$, and $Q_+$ from Equation `\eqref{RanddQ}` via homogeneous
   top-degree extraction and Lemma `\ref{vanprod}` (`lastcoeff`, Proposition `\ref{lastcoeff}`).
3. Explicit formulas for all canonical presentations in Cases (1) and (2) (`otherforms_case1`,
   `otherforms_case2`, Remark `\ref{otherforms}`), automatic non-degeneracy, and pairwise almost
   equality in Case (2).
4. Main classification of non-degenerate families satisfying the cubic and full braid relations
   (`main`, `main_spec`, `main_braid`, Theorem `\ref{main}`).
5. Involution symmetry and parameter coincidences (`lesselts_symm`, `lesselts_coincidences`,
   Remark `\ref{lesselts}`), and the introductory theorem for uniform operators with $R = S = 0$
   (`intro_thm1`).

## Source correspondence

* `main.tex`:
  - Introduction (unnumbered first theorem): `intro_thm1`.
  - Section `\ref{NonDeg}`: Proposition `\ref{sfsigmaf}`, Proposition `\ref{lastcoeff}`,
    Theorem `\ref{main}`, Remark `\ref{otherforms}`, and Remark `\ref{lesselts}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_19395

open MvPolynomial

/-! ### 1. Form of the Invariant Polynomial `T` (`\ref{sfsigmaf}`) -/

section SfSigmaF

variable {n : ℕ} {R : Type*}

private lemma X_sub_X_fin3_ne_zero' [CommRing R] [Nontrivial R] {a b : Fin 3} (hab : a ≠ b) :
    (X a - X b : MvPolynomial (Fin 3) R) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : MvPolynomial (Fin 3) R ↦ p.coeff (Finsupp.single a 1)) h
  have hne : Finsupp.single b 1 ≠ Finsupp.single a 1 := fun hs ↦
    hab (Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0) hs).symm
  simp [coeff_X, hne] at hc

private lemma degreeOf_rename_at' [CommSemiring R] {f : Fin 2 → Fin 3}
    (hf : Function.Injective f) {a : Fin 2} {b : Fin 3} (hab : f a = b)
    (p : MvPolynomial (Fin 2) R) : (MvPolynomial.rename f p).degreeOf b = p.degreeOf a := by
  subst hab; exact degreeOf_rename_of_injective hf a

private lemma eq_C_of_degreeOf_zero_of_isSymmetric' [CommSemiring R]
    {p : MvPolynomial (Fin 2) R} (hs : p.IsSymmetric) (h0 : p.degreeOf 0 = 0) :
    p = C (p.coeff 0) :=
  totalDegree_eq_zero_iff_eq_C.mp ((MvPolynomial.totalDegree_eq_zero_iff (p := p)).mpr
    fun m hm x ↦ by
      have hle := le_degreeOf_of_mem_support x hm
      fin_cases x <;> [simpa [h0] using hle;
        simpa [degreeOf_one_eq_degreeOf_zero_of_isSymmetric hs, h0] using hle])

private lemma coeff_fin2_add' [CommSemiring R] (p q : MvPolynomial (Fin 2) R) (d : Fin 2 →₀ ℕ) :
    (p + q).coeff d = p.coeff d + q.coeff d := AddMonoidAlgebra.coeff_add p q ▸ rfl

private lemma coeff_fin2_zero' [CommSemiring R] (d : Fin 2 →₀ ℕ) :
    (0 : MvPolynomial (Fin 2) R).coeff d = 0 := rfl

private lemma coeff_fin2_C_mul_X_pow [CommRing R] (c : R) (a b i j : ℕ) :
    (C c * X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) R).coeff
      (Finsupp.single 0 i + Finsupp.single 1 j) = if a = i ∧ b = j then c else 0 := by
  have h : (C c * X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) R) =
      monomial (Finsupp.single 0 a + Finsupp.single 1 b) c := by
    rw [mul_assoc, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
      C_mul_monomial, mul_one]
  have hiff : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b =
      Finsupp.single 0 i + Finsupp.single 1 j ↔ a = i ∧ b = j :=
    ⟨fun heq ↦ ⟨by simpa using DFunLike.congr_fun heq 0,
      by simpa using DFunLike.congr_fun heq 1⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  simp only [h, coeff_monomial, hiff]

private lemma fin2_finsupp_eq (d : Fin 2 →₀ ℕ) :
    d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
  ext i; fin_cases i <;> simp

private lemma symmetric_of_degreeOf_le_one [CommRing R] {V : MvPolynomial (Fin 2) R}
    (hVsym : V.IsSymmetric) (hVdeg : V.degreeOf 0 ≤ 1) :
    ∃ a c d : R, V = C a * X 0 * X 1 + C c * X 0 + C c * X 1 + C d := by
  have hVdeg1 : V.degreeOf 1 ≤ 1 := by rwa [degreeOf_one_eq_degreeOf_zero_of_isSymmetric hVsym]
  let a := V.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  let c := V.coeff (Finsupp.single 0 1)
  let d := V.coeff 0
  have hc1 : V.coeff (Finsupp.single 1 1) = c := by
    have h := congrArg (fun p : MvPolynomial (Fin 2) R ↦ p.coeff (Finsupp.single 1 1))
      ((isSymmetric_finTwo_iff V).mp hVsym)
    have h2 := MvPolynomial.coeff_rename_mapDomain (Equiv.swap (0 : Fin 2) 1)
      (Equiv.swap (0 : Fin 2) 1).injective V (Finsupp.single 0 1)
    rw [Finsupp.mapDomain_single] at h2; rw [swap2_def] at h
    exact h.symm.trans h2
  refine ⟨a, c, d, ?_⟩
  ext m
  have hrew : (C a * X 0 * X 1 + C c * X 0 + C c * X 1 + C d : MvPolynomial (Fin 2) R) =
      C a * X 0 ^ 1 * X 1 ^ 1 + C c * X 0 ^ 1 * X 1 ^ 0 +
        C c * X 0 ^ 0 * X 1 ^ 1 + C d * X 0 ^ 0 * X 1 ^ 0 := by simp
  rw [hrew, fin2_finsupp_eq m]; simp only [coeff_fin2_add', coeff_fin2_C_mul_X_pow]
  by_cases hm0 : m 0 ≤ 1
  · by_cases hm1 : m 1 ≤ 1
    · interval_cases h0 : m 0 <;> interval_cases h1 : m 1 <;> simp [a, c, d, hc1]
    · have hz : V.coeff (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1)) = 0 := by
        rw [← fin2_finsupp_eq m]; by_contra hne
        have := le_degreeOf_of_mem_support (1 : Fin 2) (mem_support_iff.mpr hne); omega
      simp [hz, show 1 ≠ m 1 by omega, show 0 ≠ m 1 by omega]
  · have hz : V.coeff (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1)) = 0 := by
      rw [← fin2_finsupp_eq m]; by_contra hne
      have := le_degreeOf_of_mem_support (0 : Fin 2) (mem_support_iff.mpr hne); omega
    simp [hz, show 1 ≠ m 0 by omega, show 0 ≠ m 0 by omega]

private lemma degreeOf_fin3_X_sub_X_le_one [CommRing R] [Nontrivial R] (v i j : Fin 3) :
    (X i - X j : MvPolynomial (Fin 3) R).degreeOf v ≤ 1 := by
  have hX (k : Fin 3) : (X k : MvPolynomial (Fin 3) R).degreeOf v ≤ 1 := by
    by_cases h : v = k
    · subst h; simp
    · rw [degreeOf_X_of_ne h]; exact Nat.zero_le 1
  rw [sub_eq_add_neg]
  exact (degreeOf_add_le v _ _).trans (max_le (hX i) (by rw [degreeOf_neg]; exact hX j))

/-- **Proposition (`\ref{sfsigmaf}`, pure `\eqref{relswithT}` form)**: Over any integral domain,
any nonzero bivariate polynomial $T$ satisfying Equation `\eqref{relswithT}` has the bilinear form
$T(x, y) = a x y + b x + c y + d$ with $a d = b c$ and $\partial T = b - c$. -/
theorem relswithT_imp_T_form [CommRing R] [IsDomain R] {T : MvPolynomial (Fin 2) R}
    (hT0 : T ≠ 0)
    (hrel1 : embedXZ T * (embedYX T * (X 1 - X 2) + embedYZ T * (X 0 - X 1)) =
      embedXY T * embedYZ T * (X 0 - X 2))
    (hrel2 : embedXY T * embedYZ T * (X 0 - X 2) =
      embedXZ T * (embedZY T * (X 0 - X 1) + embedXY T * (X 1 - X 2))) :
    ∃ a b c d : R, T = C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d ∧
      a * d = b * c ∧ divDiff2 T = C (b - c) := by
  have h01 := X_sub_X_fin3_ne_zero' (R := R) (by decide : (0 : Fin 3) ≠ 1)
  have h12 := X_sub_X_fin3_ne_zero' (R := R) (by decide : (1 : Fin 3) ≠ 2)
  have h02 := X_sub_X_fin3_ne_zero' (R := R) (by decide : (0 : Fin 3) ≠ 2)
  have hext : embedYX T * (X 1 - X 2) + embedYZ T * (X 0 - X 1) =
      embedZY T * (X 0 - X 1) + embedXY T * (X 1 - X 2) :=
    mul_left_cancel₀ (embedXZ_eq_zero_iff.not.mpr hT0) (hrel1.trans hrel2)
  have hdiffXY : embedXY T - embedYX T = (X 0 - X 1) * embedXY (divDiff2 T) := by
    have h := congrArg (embedXY (R := R)) (mul_divDiff2 T)
    simp only [map_mul, map_sub, embedXY_X_zero, embedXY_X_one, embedXY_swap2] at h; exact h.symm
  have hdiffYZ : embedYZ T - embedZY T = (X 1 - X 2) * embedYZ (divDiff2 T) := by
    have h := congrArg (embedYZ (R := R)) (mul_divDiff2 T)
    simp only [map_mul, map_sub, embedYZ_X_zero, embedYZ_X_one, embedYZ_swap2] at h; exact h.symm
  have hdivEq : embedXY (divDiff2 T) = embedYZ (divDiff2 T) :=
    mul_left_cancel₀ (mul_ne_zero h01 h12) <| by
      linear_combination -(X 1 - X 2) * hdiffXY + (X 0 - X 1) * hdiffYZ - hext
  have hd0 : (divDiff2 T).degreeOf 0 = 0 := by
    rw [← degreeOf_rename_at' (f := ![0, 1]) (by decide) (a := 0) (b := 0) rfl (divDiff2 T),
      ← embedXY_def, hdivEq, degreeOf_zero_embedYZ]
  have hdivC : divDiff2 T = C ((divDiff2 T).coeff 0) :=
    eq_C_of_degreeOf_zero_of_isSymmetric' (isSymmetric_divDiff2 T) hd0
  set μ : R := (divDiff2 T).coeff 0
  set V : MvPolynomial (Fin 2) R := T - C μ * X 0
  have hVsym : V.IsSymmetric := (isSymmetric_finTwo_iff V).mpr <|
    (divDiff2_eq_zero_iff V).mp <| by
      simp only [V, map_sub, hdivC, divDiff2_mul, divDiff2_C, zero_mul, zero_add, swap2_C,
        divDiff2_X_zero, mul_one, sub_self]
  have hVdeg : V.degreeOf 0 ≤ 1 := by
    by_contra hgt; push Not at hgt
    set r : ℕ := V.degreeOf 0
    have hV1 : V.degreeOf 1 = r := degreeOf_one_eq_degreeOf_zero_of_isSymmetric hVsym
    have hμ0 : (C μ * X 0 : MvPolynomial (Fin 2) R).degreeOf 0 ≤ 1 :=
      (degreeOf_mul_le 0 _ _).trans (by simp)
    have hμ1 : (C μ * X 0 : MvPolynomial (Fin 2) R).degreeOf 1 = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_mul_le 1 _ _).trans
        (by simp [degreeOf_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]))
    have hTV : T = V + C μ * X 0 := by simp [V]
    have hTdeg0 : T.degreeOf 0 = r := by
      rw [hTV]; exact MvPolynomial.degreeOf_add_eq_of_degreeOf_lt (by omega)
    have hTdeg1 : T.degreeOf 1 = r := by
      rw [hTV, ← hV1]; exact MvPolynomial.degreeOf_add_eq_of_degreeOf_lt (by omega)
    have h02deg : (X 0 - X 2 : MvPolynomial (Fin 3) R).degreeOf 1 = 0 := by
      rw [sub_eq_add_neg]
      refine Nat.eq_zero_of_le_zero ((degreeOf_add_le 1 _ _).trans (max_le ?_ ?_))
      · simp [degreeOf_X_of_ne (by decide : (1 : Fin 3) ≠ 0)]
      · simp [degreeOf_X_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    have hRHS : (embedXY T * embedYZ T * (X 0 - X 2)).degreeOf 1 = 2 * r := by
      rw [degreeOf_mul_eq (mul_ne_zero (embedXY_eq_zero_iff.not.mpr hT0)
          (embedYZ_eq_zero_iff.not.mpr hT0)) h02,
        degreeOf_mul_eq (embedXY_eq_zero_iff.not.mpr hT0) (embedYZ_eq_zero_iff.not.mpr hT0),
        h02deg, add_zero, embedXY_def, embedYZ_def,
        degreeOf_rename_at' (f := ![0, 1]) (by decide) (a := 1) (b := 1) rfl T,
        degreeOf_rename_at' (f := ![1, 2]) (by decide) (a := 0) (b := 1) rfl T,
        hTdeg1, hTdeg0]; omega
    have hLHS : (embedXZ T * (embedYX T * (X 1 - X 2) + embedYZ T * (X 0 - X 1))).degreeOf 1 ≤
        r + 1 := by
      refine (degreeOf_mul_le 1 _ _).trans (by
        rw [degreeOf_one_embedXZ, zero_add]
        refine (degreeOf_add_le 1 _ _).trans (max_le ?_ ?_)
        · refine (degreeOf_mul_le 1 _ _).trans ?_
          rw [embedYX_def, degreeOf_rename_at' (f := ![1, 0]) (by decide) (a := 0) (b := 1) rfl T,
            hTdeg0]
          exact Nat.add_le_add_left (degreeOf_fin3_X_sub_X_le_one 1 1 2) r
        · refine (degreeOf_mul_le 1 _ _).trans ?_
          rw [embedYZ_def, degreeOf_rename_at' (f := ![1, 2]) (by decide) (a := 0) (b := 1) rfl T,
            hTdeg0]
          exact Nat.add_le_add_left (degreeOf_fin3_X_sub_X_le_one 1 0 1) r)
    rw [hrel1, hRHS] at hLHS; omega
  obtain ⟨a, c, d, hVeq⟩ := symmetric_of_degreeOf_le_one hVsym hVdeg
  have hTeq : T = C a * X 0 * X 1 + C (c + μ) * X 0 + C c * X 1 + C d := by
    have hTV : T = V + C μ * X 0 := by simp [V]
    rw [hTV, hVeq, map_add]; ring
  refine ⟨a, c + μ, c, d, hTeq, ?_, by rw [hdivC]; simp [add_sub_cancel_left]⟩
  rw [hTeq, embedXZ_def, embedYX_def, embedYZ_def, embedXY_def] at hrel1
  exact (coeffT_left_iff a (c + μ) c d).mp hrel1

/-- **Proposition (`\ref{sfsigmaf}`)**: If adjacent operators `π` and `ϖ` with `opQ0 hπ ≠ 0`,
`opQ0 hϖ ≠ 0`, and `opT hπ ≠ 0` satisfy the cubic braid relation `π ∘ₗ ϖ ∘ₗ π = ϖ ∘ₗ π ∘ₗ ϖ`,
then `opT hπ = C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d` with `a * d = b * c` and
`divDiff2 (opT hπ) = C (b - c)`. -/
theorem sfsigmaf [CommRing R] [IsDomain R] {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j)
    {π ϖ : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) (hϖ : IsPolDivDiffOp j ϖ)
    (hQ : opQ0 hπ ≠ 0) (hQt : opQ0 hϖ ≠ 0) (hT0 : opT hπ ≠ 0)
    (hbraid : π ∘ₗ ϖ ∘ₗ π = ϖ ∘ₗ π ∘ₗ ϖ) :
    ∃ a b c d : R, opT hπ = C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d ∧
      a * d = b * c ∧ divDiff2 (opT hπ) = C (b - c) := by
  obtain ⟨hrel1, hrel2⟩ := relswithT_of_cubicBraid hij hπ hϖ hQ hQt hbraid
  exact relswithT_imp_T_form hT0 hrel1 hrel2

end SfSigmaF

/-! ### 2. Degree Bounds on `R_+`, `∂P`, and `Q_+` (`\ref{lastcoeff}`) -/

section LastCoeff

variable {n : ℕ} {R : Type*}

private lemma fin2_degree_eq (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 := by
  rw [Finsupp.degree_apply]
  exact (Finset.sum_subset (Finset.subset_univ d.support) fun i _ hi ↦
    Finsupp.notMem_support_iff.mp hi).trans (Fin.sum_univ_two _)

private lemma isPos2_iff_support [CommRing R] {p : MvPolynomial (Fin 2) R} :
    IsPos2 p ↔ ∀ d ∈ p.support, d 1 < d 0 := by
  constructor
  · intro hp d hd
    have hpeq : p = posPart 0 1 p :=
      (unique_pos_add_sym ((isPos2_iff p).mp hp) (isPairPos_posPart 0 1 p)
        (map_zero _) (rename_swap_symPart 0 1 p) (by rw [add_zero, posPart_add_symPart])).1
    have hne : (posPart 0 1 p).coeff d ≠ 0 := hpeq ▸ mem_support_iff.mp hd
    rw [coeff_posPart] at hne
    by_contra hnot; exact hne (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
  · intro h
    have hpeq : p = posFilter 0 1 p := by
      ext d; rw [coeff_posFilter]
      by_cases hlt : d 1 < d 0
      · exact (ite_eq_left_iff.mpr fun h' ↦ absurd hlt h').symm
      · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hlt]
        exact notMem_support_iff.mp fun hd ↦ hlt (h d hd)
    exact hpeq ▸ (isPos2_iff _).mpr (isPairPos_posFilter 0 1 p)

private lemma homogeneousComponent_mul_of_totalDegree_le [CommSemiring R]
    {p q : MvPolynomial (Fin 2) R} {a b : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) :
    homogeneousComponent (a + b) (p * q) =
      homogeneousComponent a p * homogeneousComponent b q := by
  classical
  ext d; rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  by_cases hdeg : d.degree = a + b
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdeg h]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hsum : x.1.degree + x.2.degree = a + b := by
      rw [← hdeg, ← Finset.mem_antidiagonal.mp hx, map_add]
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases h1 : p.coeff x.1 = 0
    · simp [h1]
    · by_cases h2 : q.coeff x.2 = 0
      · simp [h2]
      · have hle1 : x.1.degree ≤ a := (le_totalDegree (mem_support_iff.mpr h1)).trans hp
        have hle2 : x.2.degree ≤ b := (le_totalDegree (mem_support_iff.mpr h2)).trans hq
        simp [show x.1.degree = a by omega, show x.2.degree = b by omega]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]; symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    split_ifs with h1 h2
    · exact absurd (by rw [← Finset.mem_antidiagonal.mp hx, map_add, h1, h2]) hdeg
    · simp
    · simp
    · simp

private lemma homogeneousComponent_totalDegree_ne_zero [CommSemiring R]
    {p : MvPolynomial (Fin 2) R} (hp : p ≠ 0) :
    homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  intro h0
  obtain ⟨d, hd, hdeq⟩ := Finset.exists_mem_eq_sup p.support (support_nonempty.mpr hp)
    (fun m : Fin 2 →₀ ℕ ↦ m.sum fun _ e ↦ e)
  have hdeg : d.degree = p.totalDegree := by
    change d.sum (fun _ e ↦ e) = p.totalDegree; rw [← hdeq, totalDegree]
  have hc := congrArg (fun f : MvPolynomial (Fin 2) R ↦ f.coeff d) h0
  rw [coeff_homogeneousComponent, ite_eq_left_iff.mpr fun h ↦ absurd hdeg h, coeff_fin2_zero'] at hc
  exact mem_support_iff.mp hd hc

private lemma totalDegree_swap2_eq [CommSemiring R] (p : MvPolynomial (Fin 2) R) :
    (swap2 p).totalDegree = p.totalDegree :=
  le_antisymm (by rw [swap2_def]; exact totalDegree_rename_le (Equiv.swap (0 : Fin 2) 1) p)
    (by have h := totalDegree_rename_le (Equiv.swap (0 : Fin 2) 1) (swap2 p)
        rwa [← swap2_def, swap2_swap2] at h)

private lemma swap2_homogeneousComponent [CommSemiring R] (k : ℕ) (p : MvPolynomial (Fin 2) R) :
    swap2 (homogeneousComponent k p) = homogeneousComponent k (swap2 p) := by
  rw [swap2_def]; exact rename_homogeneousComponent k p

private lemma isPos2_totalDegree_le_one_eq [CommRing R] {p : MvPolynomial (Fin 2) R}
    (hp : IsPos2 p) (hdeg : p.totalDegree ≤ 1) : ∃ α : R, p = C α * X 0 := by
  refine ⟨p.coeff (Finsupp.single 0 1), ?_⟩
  ext m
  have hrew : (C (p.coeff (Finsupp.single 0 1)) * X 0 : MvPolynomial (Fin 2) R) =
      C (p.coeff (Finsupp.single 0 1)) * X 0 ^ 1 * X 1 ^ 0 := by simp
  rw [hrew, fin2_finsupp_eq m, coeff_fin2_C_mul_X_pow]
  by_cases h1 : 1 = m 0 ∧ 0 = m 1
  · obtain ⟨h0, h1'⟩ := h1; simp [← h0, ← h1']
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ← fin2_finsupp_eq m]
    by_contra hne
    have hm := mem_support_iff.mpr hne
    have hlt := isPos2_iff_support.mp hp m hm
    have hle : m.degree ≤ 1 := (le_totalDegree hm).trans hdeg
    rw [fin2_degree_eq] at hle; exact h1 ⟨by omega, by omega⟩

private lemma isPos2_totalDegree_le_two_eq [CommRing R] {p : MvPolynomial (Fin 2) R}
    (hp : IsPos2 p) (hdeg : p.totalDegree ≤ 2) :
    ∃ β e : R, p = C β * X 0 ^ 2 + C e * X 0 := by
  refine ⟨p.coeff (Finsupp.single 0 2), p.coeff (Finsupp.single 0 1), ?_⟩
  ext m
  have hrew : (C (p.coeff (Finsupp.single 0 2)) * X 0 ^ 2 +
      C (p.coeff (Finsupp.single 0 1)) * X 0 : MvPolynomial (Fin 2) R) =
      C (p.coeff (Finsupp.single 0 2)) * X 0 ^ 2 * X 1 ^ 0 +
        C (p.coeff (Finsupp.single 0 1)) * X 0 ^ 1 * X 1 ^ 0 := by simp
  rw [hrew, fin2_finsupp_eq m, coeff_fin2_add', coeff_fin2_C_mul_X_pow, coeff_fin2_C_mul_X_pow]
  by_cases h2 : 2 = m 0 ∧ 0 = m 1
  · obtain ⟨h0, h1'⟩ := h2; simp [← h0, ← h1']
  · by_cases h1 : 1 = m 0 ∧ 0 = m 1
    · obtain ⟨h0, h1'⟩ := h1; simp [← h0, ← h1']
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2,
        ite_eq_right_iff.mpr fun h ↦ absurd h h1, add_zero, ← fin2_finsupp_eq m]
      by_contra hne
      have hm := mem_support_iff.mpr hne
      have hlt := isPos2_iff_support.mp hp m hm
      have hle : m.degree ≤ 2 := (le_totalDegree hm).trans hdeg
      rw [fin2_degree_eq] at hle
      exact (show (2 = m 0 ∧ 0 = m 1) ∨ (1 = m 0 ∧ 0 = m 1) by omega).elim h2 h1

private lemma randdQ_expand [CommRing R] (a b c d : R) {RPlus D : MvPolynomial (Fin 2) R}
    (hDsym : D.IsSymmetric) :
    let T : MvPolynomial (Fin 2) R := C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d
    let Tsym : MvPolynomial (Fin 2) R := C a * X 0 * X 1 + C b * X 0 + C b * X 1 + C d
    divDiff2 ((RPlus + D) * swap2 T) + (RPlus + D) * swap2 (RPlus + D) =
      Tsym * divDiff2 RPlus + C (c - b) * (divDiff2 (RPlus * X 0) + D) +
        RPlus * swap2 RPlus + D * (D + (RPlus + swap2 RPlus)) := by
  intro T Tsym
  have hTsym : Tsym.IsSymmetric := (isSymmetric_finTwo_iff Tsym).mpr <| by
    simp only [Tsym, map_add, map_mul, swap2_C, swap2_X_zero, swap2_X_one]; ring
  have hsD : swap2 D = D := (isSymmetric_finTwo_iff D).mp hDsym
  have hswT : swap2 T = Tsym + C (c - b) * X 0 := by
    simp only [T, Tsym, map_add, map_mul, map_sub, swap2_C, swap2_X_zero, swap2_X_one]; ring
  have h1 : divDiff2 ((RPlus + D) * Tsym) = Tsym * divDiff2 RPlus := by
    rw [divDiff2_mul_right_of_isSymmetric _ hTsym, map_add, (divDiff2_eq_zero_iff D).mpr hsD,
      add_zero, mul_comm]
  have h2 : divDiff2 ((RPlus + D) * (C (c - b) * X 0)) =
      C (c - b) * (divDiff2 (RPlus * X 0) + D) := by
    have hCsym : (C (c - b) : MvPolynomial (Fin 2) R).IsSymmetric :=
      (isSymmetric_finTwo_iff _).mpr (swap2_C _)
    rw [show (RPlus + D) * (C (c - b) * X 0) =
        C (c - b) * (RPlus * X 0) + C (c - b) * (D * X 0) by ring, map_add,
      divDiff2_mul_of_isSymmetric hCsym, divDiff2_mul_of_isSymmetric hCsym,
      divDiff2_mul_of_isSymmetric hDsym, divDiff2_X_zero, mul_one, mul_add]
  rw [hswT, mul_add, map_add, h1, h2, map_add, hsD]; ring

private lemma varDeg_isPos2_le_varDeg_add_swap2 [CommRing R] {p : MvPolynomial (Fin 2) R}
    (hp : IsPos2 p) : varDeg p ≤ varDeg (p + swap2 p) := by
  classical
  by_cases hp0 : p = 0
  · simp [hp0, varDeg_def]
  · rw [varDeg_def, varDeg_def]
    obtain ⟨d, hd, hdeq⟩ := Finset.exists_mem_eq_sup p.support (support_nonempty.mpr hp0)
      (fun m : Fin 2 →₀ ℕ ↦ m 0)
    have hsw0 : (swap2 p).coeff d = 0 := by
      rw [swap2_def]
      have hinj := (Equiv.swap (0 : Fin 2) 1).injective
      have hinv : (d.mapDomain (Equiv.swap 0 1)).mapDomain (Equiv.swap 0 1) = d := by
        rw [← Finsupp.mapDomain_comp,
          show (Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 = id from
            funext (Equiv.swap_apply_self 0 1), Finsupp.mapDomain_id]
      conv_lhs => rw [← hinv]
      rw [MvPolynomial.coeff_rename_mapDomain _ hinj]
      by_contra hne
      have hlt := isPos2_iff_support.mp hp _ (mem_support_iff.mpr hne)
      have h0 : (d.mapDomain (Equiv.swap (0 : Fin 2) 1)) 0 = d 1 := by
        have := Finsupp.mapDomain_apply_of_injective hinj d 1; simpa only [Equiv.swap_apply_right]
      have h1 : (d.mapDomain (Equiv.swap (0 : Fin 2) 1)) 1 = d 0 := by
        have := Finsupp.mapDomain_apply_of_injective hinj d 0; simpa only [Equiv.swap_apply_left]
      have hlt0 := isPos2_iff_support.mp hp d hd
      omega
    have hmem : d ∈ (p + swap2 p).support := by
      rw [mem_support_iff, coeff_fin2_add', hsw0, add_zero]; exact mem_support_iff.mp hd
    rw [degreeOf_eq_sup, hdeq]; exact le_degreeOf_of_mem_support 0 hmem

private lemma degreeOf_zero_swap2_lt [CommRing R] {m : ℕ} (hm : 1 < m)
    {p : MvPolynomial (Fin 2) R} (hp : IsPos2 p) (hhom : p.IsHomogeneous m) :
    (swap2 p).degreeOf 0 < (m + 1) / 2 := by
  classical
  rw [degreeOf_eq_sup]
  refine (Finset.sup_lt_iff (by omega : 0 < (m + 1) / 2)).mpr fun e he ↦ ?_
  rw [swap2_def, support_rename_of_injective (Equiv.swap (0 : Fin 2) 1).injective,
    Finset.mem_image] at he
  obtain ⟨d, hd, rfl⟩ := he
  have h0 : (d.mapDomain (Equiv.swap (0 : Fin 2) 1)) 0 = d 1 := by
    have h := Finsupp.mapDomain_apply_of_injective (Equiv.swap (0 : Fin 2) 1).injective d 1
    simpa only [Equiv.swap_apply_right] using h
  have hlt := isPos2_iff_support.mp hp d hd
  have hdeg : d 0 + d 1 = m := by
    have h := hhom.degree_eq_sum_deg_support hd
    rw [← Finsupp.degree_apply, fin2_degree_eq] at h; exact h.symm
  rw [h0]; omega

private lemma randdQ_totalDegree_le_one [CommRing R] [IsDomain R] (a b c d ν : R)
    {RPlus D : MvPolynomial (Fin 2) R} (hRpos : IsPos2 RPlus) (hDsym : D.IsSymmetric)
    (hEq : divDiff2 ((RPlus + D) *
        swap2 (C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d)) +
      (RPlus + D) * swap2 (RPlus + D) = C ν) :
    RPlus.totalDegree ≤ 1 ∧ D.totalDegree ≤ 1 := by
  set Tsym : MvPolynomial (Fin 2) R := C a * X 0 * X 1 + C b * X 0 + C b * X 1 + C d
  have hExp : Tsym * divDiff2 RPlus + C (c - b) * (divDiff2 (RPlus * X 0) + D) +
      RPlus * swap2 RPlus + D * (D + (RPlus + swap2 RPlus)) = C ν := by
    rw [← randdQ_expand a b c d hDsym]; exact hEq
  set m : ℕ := RPlus.totalDegree; set h : ℕ := D.totalDegree
  have hTsym_deg : Tsym.totalDegree ≤ 2 := by
    have hCX (r : R) (i : Fin 2) : (C r * X i : MvPolynomial (Fin 2) R).totalDegree ≤ 1 :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
    have hXY : (C a * X 0 * X 1 : MvPolynomial (Fin 2) R).totalDegree ≤ 2 :=
      (totalDegree_mul _ _).trans (by have := hCX a 0; rw [totalDegree_X]; omega)
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
      ((totalDegree_add _ _).trans (max_le hXY ((hCX b 0).trans (by decide))))
      ((hCX b 1).trans (by decide)))) (by rw [totalDegree_C]; exact Nat.zero_le _))
  have hRsw_deg : (swap2 RPlus).totalDegree = m := totalDegree_swap2_eq RPlus
  have hRadd_deg : (RPlus + swap2 RPlus).totalDegree ≤ m :=
    (totalDegree_add _ _).trans (max_le le_rfl hRsw_deg.le)
  have hterm2_deg : (C (c - b) * (divDiff2 (RPlus * X 0) + D)).totalDegree ≤ max m h := by
    have hRX : (divDiff2 (RPlus * X 0)).totalDegree ≤ m :=
      (totalDegree_divDiff2_le _).trans (Nat.sub_le_of_le_add
        ((totalDegree_mul _ _).trans (Nat.add_le_add_left (totalDegree_X (0 : Fin 2)).le m)))
    exact (totalDegree_mul _ _).trans (by
      rw [totalDegree_C, zero_add]; exact (totalDegree_add _ _).trans (max_le_max hRX le_rfl))
  have hterm1_deg : ∀ k : ℕ, (RPlus = 0 ∨ (0 < m ∧ m + 1 < k)) → 0 < k →
      (Tsym * divDiff2 RPlus).totalDegree < k := fun k hcond hk ↦ by
    rcases hcond with hR0 | ⟨hm0, hlt⟩
    · simp [hR0, hk]
    · have := (totalDegree_mul Tsym (divDiff2 RPlus)).trans
        (Nat.add_le_add hTsym_deg (totalDegree_divDiff2_le RPlus)); omega
  have hle : h ≤ m := by
    by_contra hgt; push Not at hgt
    have hD0 : D ≠ 0 := fun h0 ↦ by simp [h, h0] at hgt
    have hc := congrArg (homogeneousComponent (h + h)) hExp; simp only [map_add] at hc
    have h1 : homogeneousComponent (h + h) (Tsym * divDiff2 RPlus) = 0 :=
      homogeneousComponent_eq_zero _ _ (hterm1_deg (h + h) (by
        by_cases hR0 : RPlus = 0
        · exact Or.inl hR0
        · right
          obtain ⟨d₀, hd₀⟩ := support_nonempty.mpr hR0
          have hlt0 := isPos2_iff_support.mp hRpos d₀ hd₀
          have hle0 : d₀.degree ≤ m := le_totalDegree hd₀
          rw [fin2_degree_eq] at hle0; exact ⟨by omega, by omega⟩) (by omega))
    have h2 : homogeneousComponent (h + h) (C (c - b) * (divDiff2 (RPlus * X 0) + D)) = 0 :=
      homogeneousComponent_eq_zero _ _ (lt_of_le_of_lt hterm2_deg (by omega))
    have h3 : homogeneousComponent (h + h) (RPlus * swap2 RPlus) = 0 :=
      homogeneousComponent_eq_zero _ _ (lt_of_le_of_lt
        ((totalDegree_mul _ _).trans (by rw [hRsw_deg])) (by omega))
    have h4 : homogeneousComponent (h + h) (D * (RPlus + swap2 RPlus)) = 0 :=
      homogeneousComponent_eq_zero _ _ (lt_of_le_of_lt
        ((totalDegree_mul _ _).trans (Nat.add_le_add_left hRadd_deg h)) (by omega))
    have h5 : homogeneousComponent (h + h) (C ν : MvPolynomial (Fin 2) R) = 0 :=
      homogeneousComponent_eq_zero _ _ (by rw [totalDegree_C]; omega)
    have hDsp : homogeneousComponent (h + h) (D * (D + (RPlus + swap2 RPlus))) =
        homogeneousComponent h D * homogeneousComponent h D := by
      rw [mul_add, map_add, h4, add_zero, homogeneousComponent_mul_of_totalDegree_le le_rfl le_rfl]
    rw [h1, h2, h3, hDsp, h5, zero_add, zero_add, zero_add] at hc
    exact homogeneousComponent_totalDegree_ne_zero hD0 (mul_self_eq_zero.mp hc)
  have hm1 : m ≤ 1 := by
    by_contra hmgt; push Not at hmgt
    have hR0 : RPlus ≠ 0 := fun h0 ↦ by simp [m, h0] at hmgt
    have hc := congrArg (homogeneousComponent (m + m)) hExp; simp only [map_add] at hc
    have h1 : homogeneousComponent (m + m) (Tsym * divDiff2 RPlus) = 0 :=
      homogeneousComponent_eq_zero _ _ (hterm1_deg (m + m) (Or.inr ⟨by omega, by omega⟩) (by omega))
    have h2 : homogeneousComponent (m + m) (C (c - b) * (divDiff2 (RPlus * X 0) + D)) = 0 :=
      homogeneousComponent_eq_zero _ _ (lt_of_le_of_lt hterm2_deg (by omega))
    have h5 : homogeneousComponent (m + m) (C ν : MvPolynomial (Fin 2) R) = 0 :=
      homogeneousComponent_eq_zero _ _ (by rw [totalDegree_C]; omega)
    have h3 : homogeneousComponent (m + m) (RPlus * swap2 RPlus) =
        homogeneousComponent m RPlus * swap2 (homogeneousComponent m RPlus) := by
      rw [homogeneousComponent_mul_of_totalDegree_le le_rfl hRsw_deg.le, swap2_homogeneousComponent]
    have h4 : homogeneousComponent (m + m) (D * (D + (RPlus + swap2 RPlus))) =
        homogeneousComponent m D * (homogeneousComponent m D +
          (homogeneousComponent m RPlus + swap2 (homogeneousComponent m RPlus))) := by
      rw [homogeneousComponent_mul_of_totalDegree_le hle
        ((totalDegree_add _ _).trans (max_le hle hRadd_deg)), map_add, map_add,
        swap2_homogeneousComponent]
    rw [h1, h2, h3, h4, h5, zero_add, zero_add] at hc
    set Rm := homogeneousComponent m RPlus; set A := homogeneousComponent m D
    set B := Rm + swap2 Rm; set Cp := Rm * swap2 Rm
    have hRm0 : Rm ≠ 0 := homogeneousComponent_totalDegree_ne_zero hR0
    have hswRm0 : swap2 Rm ≠ 0 := fun h0 ↦ hRm0 (by simpa using congrArg swap2 h0)
    have hRmPos : IsPos2 Rm := isPos2_iff_support.mpr fun d hd ↦ by
      rw [support_homogeneousComponent, Finset.mem_filter] at hd
      exact isPos2_iff_support.mp hRpos d hd.1
    have hRmHom : Rm.IsHomogeneous m := homogeneousComponent_isHomogeneous m RPlus
    have hswRmHom : (swap2 Rm).IsHomogeneous m := by
      rw [swap2_homogeneousComponent]; exact homogeneousComponent_isHomogeneous m (swap2 RPlus)
    have hCdeg : varDeg Cp < varDeg B + (m + 1) / 2 := by
      have hmul : varDeg Cp = varDeg Rm + (swap2 Rm).degreeOf 0 := by
        simp only [varDeg_def, Cp]; exact degreeOf_mul_eq hRm0 hswRm0
      rw [hmul]
      exact Nat.add_lt_add_of_le_of_lt (varDeg_isPos2_le_varDeg_add_swap2 hRmPos)
        (degreeOf_zero_swap2_lt hmgt hRmPos hRmHom)
    exact vanprod_add_ne_zero_of_isHomogeneous_two_mul
      ((isSymmetric_finTwo_iff B).mpr (by simp only [B, map_add, swap2_swap2, add_comm]))
      (hRmHom.add hswRmHom)
      ((isSymmetric_finTwo_iff A).mpr (by
        rw [swap2_homogeneousComponent, (isSymmetric_finTwo_iff D).mp hDsym]))
      (homogeneousComponent_isHomogeneous m D)
      ((isSymmetric_finTwo_iff Cp).mpr (by simp only [Cp, map_mul, swap2_swap2, mul_comm]))
      (by rw [two_mul]; exact hRmHom.mul hswRmHom) (mul_ne_zero hRm0 hswRm0) hCdeg
      (by linear_combination hc)
  exact ⟨hm1, hle.trans hm1⟩

private lemma opR0_eq_opRPlus_add_divDiff2_opPPlus [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π) :
    opR0 hπ = opRPlus hπ + divDiff2 (opPPlus hπ) := by
  have h := opR0_eq hπ (polDivDiffMap_opSecond hπ); rwa [canonR0_def, add_zero] at h

private lemma opR0_eq_opRPlus_add_divDiff2_opPSup [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π) :
    opR0 hπ = opRPlus hπ + divDiff2 (opPSup hπ) := by
  have h := opR0_eq hπ (polDivDiffMap_opThird hπ); rwa [canonR0_def, add_zero] at h

private lemma lastcoeff_single [CommRing R] [IsDomain R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π)
    {a b c d ν : R}
    (hT : opT hπ = C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d)
    (hRand : divDiff2 (opR0 hπ * swap2 (opT hπ)) + opR0 hπ * swap2 (opR0 hπ) = C ν) :
    ((opRPlus hπ).totalDegree ≤ 1 ∧ ∃ α : R, opRPlus hπ = C α * X 0) ∧
    (divDiff2 (opPPlus hπ)).totalDegree ≤ 1 ∧
    (divDiff2 (opPSup hπ)).totalDegree ≤ 1 ∧
    ∃ β e : R, opQSub hπ = C β * X 0 ^ 2 + C e * X 0 := by
  have hR0P := opR0_eq_opRPlus_add_divDiff2_opPPlus hπ
  have hdivEq : divDiff2 (opPSup hπ) = divDiff2 (opPPlus hπ) :=
    add_left_cancel ((opR0_eq_opRPlus_add_divDiff2_opPSup hπ).symm.trans hR0P)
  rw [hR0P, hT] at hRand
  obtain ⟨hRdeg, hDdeg⟩ :=
    randdQ_totalDegree_le_one a b c d ν (opRPlus_isPos2 hπ) (isSymmetric_divDiff2 _) hRand
  obtain ⟨α, hα⟩ := isPos2_totalDegree_le_one_eq (opRPlus_isPos2 hπ) hRdeg
  have hdivT : divDiff2 (opT hπ) = C (b - c) := by
    rw [divDiff2_eq_iff, hT]
    simp only [map_add, map_mul, map_sub, swap2_C, swap2_X_zero, swap2_X_one]; ring
  have hdivXR : divDiff2 ((X 0 - X 1) * opRPlus hπ) = opRPlus hπ + swap2 (opRPlus hπ) := by
    rw [divDiff2_eq_iff]; simp only [map_mul, map_sub, swap2_X_zero, swap2_X_one]; ring
  have hdivQ : divDiff2 (opQSub hπ) =
      C (b - c) - (opRPlus hπ + swap2 (opRPlus hπ)) - divDiff2 (opPSup hπ) := by
    have hT3 := opT_eq hπ (polDivDiffMap_opThird hπ); rw [polyT_def] at hT3
    have h := congrArg divDiff2 hT3; simp only [map_add, hdivT, hdivXR] at h; linear_combination -h
  have hdivQ_deg : (divDiff2 (opQSub hπ)).totalDegree ≤ 1 := by
    rw [hdivQ, sub_eq_add_neg, sub_eq_add_neg]
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le (by rw [totalDegree_C]; exact Nat.zero_le _) (by
        rw [← neg_one_smul R]; exact (totalDegree_smul_le _ _).trans
          ((totalDegree_add _ _).trans (max_le hRdeg (by rwa [totalDegree_swap2_eq]))))))
      (by rw [← neg_one_smul R, hdivEq]; exact (totalDegree_smul_le _ _).trans hDdeg))
  have hQ_deg : (opQSub hπ).totalDegree ≤ 2 := by
    by_cases hQ0 : opQSub hπ = 0
    · simp [hQ0]
    · rw [totalDegree_of_isPos2_eq (opQSub_isPos2 hπ) hQ0]; omega
  obtain ⟨β, e, hQeq⟩ := isPos2_totalDegree_le_two_eq (opQSub_isPos2 hπ) hQ_deg
  exact ⟨⟨hRdeg, α, hα⟩, hDdeg, hdivEq ▸ hDdeg, β, e, hQeq⟩

/-- **Proposition (`\ref{lastcoeff}`)**: Under the non-degenerate cubic braid relation,
`opRPlus hπ` and `opRPlus hϖ` are scalar multiples of `X 0`, `divDiff2 (opPPlus)` and
`divDiff2 (opPSup)` have total degree at most 1, and `opQSub hπ`, `opQSub hϖ` have the form
`C β * X 0 ^ 2 + C e * X 0`. -/
theorem lastcoeff [CommRing R] [IsDomain R] {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j)
    {π ϖ : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) (hϖ : IsPolDivDiffOp j ϖ)
    (hQ : opQ0 hπ ≠ 0) (hQt : opQ0 hϖ ≠ 0) (hT0 : opT hπ ≠ 0)
    (hbraid : π ∘ₗ ϖ ∘ₗ π = ϖ ∘ₗ π ∘ₗ ϖ) :
    ((opRPlus hπ).totalDegree ≤ 1 ∧ ∃ α : R, opRPlus hπ = C α * X 0) ∧
    ((opRPlus hϖ).totalDegree ≤ 1 ∧ ∃ αt : R, opRPlus hϖ = C αt * X 0) ∧
    ((divDiff2 (opPPlus hπ)).totalDegree ≤ 1 ∧ (divDiff2 (opPSup hπ)).totalDegree ≤ 1 ∧
      ∃ β e : R, opQSub hπ = C β * X 0 ^ 2 + C e * X 0) ∧
    ((divDiff2 (opPPlus hϖ)).totalDegree ≤ 1 ∧ (divDiff2 (opPSup hϖ)).totalDegree ≤ 1 ∧
      ∃ βt et : R, opQSub hϖ = C βt * X 0 ^ 2 + C et * X 0) := by
  obtain ⟨a, b, c, d, hT, _, _⟩ := sfsigmaf hij hπ hϖ hQ hQt hT0 hbraid
  have hTeq := opT_eq_of_cubicBraid hij hπ hϖ hQ hQt hbraid
  obtain ⟨ν, hRand1, hRand2⟩ := randdQ_of_cubicBraid hij hπ hϖ hQ hQt hT0 hbraid
  obtain ⟨hR1, hD1, hDS1, hQ1⟩ := lastcoeff_single hπ hT hRand1
  obtain ⟨hR2, hD2, hDS2, hQ2⟩ := lastcoeff_single hϖ (hTeq.symm.trans hT) (hTeq ▸ hRand2)
  exact ⟨hR1, hR2, ⟨hD1, hDS1, hQ1⟩, ⟨hD2, hDS2, hQ2⟩⟩

end LastCoeff

/-! ### 3. Case Specifications, Other Canonical Forms (`\ref{otherforms}`), and Case (2) API -/

section OtherForms

variable {n : ℕ} {R K : Type*}

/-- The four third-canonical-form triples `(P^+, Q_+, R_+)` appearing in Case (2) of
Theorem `\ref{main}`. -/
def IsCase2ThirdForm [CommRing R] (a b c d : R)
    (PSup QSub RPlus : MvPolynomial (Fin 2) R) : Prop :=
  (PSup = C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d ∧ QSub = 0 ∧ RPlus = 0) ∨
  (PSup = C a * X 0 * X 1 + C c * X 0 + C c * X 1 + C d ∧
    QSub = C (b - c) * X 0 ∧ RPlus = 0) ∨
  (PSup = C a * X 0 ^ 2 + C (b + c) * X 0 + C c * X 1 + C d ∧
    QSub = C (-c) * X 0 ∧ RPlus = C (-a) * X 0) ∨
  (PSup = C c * X 1 + C d ∧
    QSub = C a * X 0 ^ 2 + C b * X 0 ∧ RPlus = C (-a) * X 0)

/-- Definitional unfolding of `IsCase2ThirdForm`. -/
lemma isCase2ThirdForm_iff [CommRing R] (a b c d : R)
    (PSup QSub RPlus : MvPolynomial (Fin 2) R) :
    IsCase2ThirdForm a b c d PSup QSub RPlus ↔
      (PSup = C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d ∧ QSub = 0 ∧ RPlus = 0) ∨
      (PSup = C a * X 0 * X 1 + C c * X 0 + C c * X 1 + C d ∧
        QSub = C (b - c) * X 0 ∧ RPlus = 0) ∨
      (PSup = C a * X 0 ^ 2 + C (b + c) * X 0 + C c * X 1 + C d ∧
        QSub = C (-c) * X 0 ∧ RPlus = C (-a) * X 0) ∨
      (PSup = C c * X 1 + C d ∧
        QSub = C a * X 0 ^ 2 + C b * X 0 ∧ RPlus = C (-a) * X 0) := Iff.rfl

/-- Bundled Case (1) / Case (2) characterization from Theorem `\ref{main}`. -/
def NonDegMainSpec [CommRing R]
    {π : Fin (n - 1) → Module.End R (MvPolynomial (Fin n) R)}
    (hπ : ∀ i, IsPolDivDiffOp i (π i)) : Prop :=
  (∃ a b c d e : R, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧ a * d = b * c ∧ e ≠ 0 ∧ e ≠ b - c ∧
    ∀ i, opPSup (hπ i) = C a * X 0 * X 1 + C (b - e) * X 0 + C c * X 1 + C d ∧
      opQSub (hπ i) = C e * X 0 ∧ opRPlus (hπ i) = 0) ∨
  (∃ a b c d : R, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧ a * d = b * c ∧
    ∀ i, IsCase2ThirdForm a b c d (opPSup (hπ i)) (opQSub (hπ i)) (opRPlus (hπ i)))

/-- Definitional unfolding of `NonDegMainSpec`. -/
lemma nonDegMainSpec_iff [CommRing R]
    {π : Fin (n - 1) → Module.End R (MvPolynomial (Fin n) R)}
    (hπ : ∀ i, IsPolDivDiffOp i (π i)) :
    NonDegMainSpec hπ ↔
      (∃ a b c d e : R, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧ a * d = b * c ∧
        e ≠ 0 ∧ e ≠ b - c ∧
        ∀ i, opPSup (hπ i) = C a * X 0 * X 1 + C (b - e) * X 0 + C c * X 1 + C d ∧
          opQSub (hπ i) = C e * X 0 ∧ opRPlus (hπ i) = 0) ∨
      (∃ a b c d : R, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧ a * d = b * c ∧
        ∀ i, IsCase2ThirdForm a b c d (opPSup (hπ i)) (opQSub (hπ i)) (opRPlus (hπ i))) := Iff.rfl

private lemma isPos2_C_mul_X_zero [CommSemiring R] (r : R) :
    IsPos2 (C r * X 0 : MvPolynomial (Fin 2) R) := by
  have h1 : (X 0 : MvPolynomial (Fin 2) R) = X 0 ^ 1 := (pow_one _).symm
  rw [h1, isPos2_iff]
  exact isPairPos_C_mul r ((isPos2_iff _).mp (isPos2_X_zero_pow (k := 1) Nat.one_pos))

private lemma isPos2_quad [CommSemiring R] (r s : R) :
    IsPos2 (C r * X 0 ^ 2 + C s * X 0 : MvPolynomial (Fin 2) R) :=
  (isPos2_iff _).mpr (isPairPos_add
    (isPairPos_C_mul r ((isPos2_iff _).mp (isPos2_X_zero_pow (k := 2) (by decide))))
    ((isPos2_iff _).mp (isPos2_C_mul_X_zero s)))

private lemma secondForm_of_canon_eq [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π)
    (P₂ Q₂ R₂ : MvPolynomial (Fin 2) R) (hP₂ : IsPos2 P₂) (hR₂ : IsPos2 R₂)
    (hQ : opQ0 hπ = canonQ0 P₂ Q₂ 0) (hR : opR0 hπ = canonR0 P₂ R₂ 0) :
    opPPlus hπ = P₂ ∧ opQSup hπ = Q₂ ∧ opRPlus hπ = R₂ :=
  polDivDiffMap_secondForm_inj (opPPlus_isPos2 hπ) hP₂ (opRPlus_isPos2 hπ) hR₂ <| by
    rw [← polDivDiffMap_opSecond hπ, polDivDiffMap_opQ0_opR0 hπ, hQ, hR,
      ← polDivDiffMap_eq_firstForm]

/-- **Remark (`\ref{otherforms}`, Case (1))**: Explicit formulas for `opPPlus`, `opQSup`, `opQ0`,
`opR0`, and `opT` in the Case (1) third-form parametrization (valid for any `e : R`). -/
theorem otherforms_case1 [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π)
    {a b c d e : R}
    (hPS : opPSup hπ = C a * X 0 * X 1 + C (b - e) * X 0 + C c * X 1 + C d)
    (hQS : opQSub hπ = C e * X 0) (hRP : opRPlus hπ = 0) :
    opPPlus hπ = C (b - c - e) * X 0 ∧
    opQSup hπ = C a * X 0 * X 1 + C (c + e) * X 0 + C c * X 1 + C d ∧
    opQ0 hπ = C a * X 0 * X 1 + C (c + e) * X 0 + C (b - e) * X 1 + C d ∧
    opR0 hπ = C (b - c - e) ∧
    opT hπ = C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d := by
  have hQ0 : opQ0 hπ = C a * X 0 * X 1 + C (c + e) * X 0 + C (b - e) * X 1 + C d := by
    rw [opQ0_eq hπ (polDivDiffMap_opThird hπ), canonQ0_def, hPS, hQS]
    simp only [map_add, map_mul, map_sub, swap2_C, swap2_X_zero, swap2_X_one, mul_zero, sub_zero]
    ring
  have hR0 : opR0 hπ = C (b - c - e) := by
    rw [opR0_eq_opRPlus_add_divDiff2_opPSup hπ, hRP, zero_add, divDiff2_eq_iff, hPS]
    simp only [map_add, map_mul, map_sub, swap2_C, swap2_X_zero, swap2_X_one]; ring
  have hT : opT hπ = C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d := by
    rw [opT_def, hR0, hQ0]; simp only [map_add, map_sub]; ring
  have h2 := secondForm_of_canon_eq hπ (C (b - c - e) * X 0)
    (C a * X 0 * X 1 + C (c + e) * X 0 + C c * X 1 + C d) 0
    (isPos2_C_mul_X_zero (b - c - e)) isPos2_zero
    (by rw [hQ0, canonQ0_def]
        simp only [map_add, map_mul, map_sub, swap2_C, swap2_X_zero, mul_zero, sub_zero]; ring)
    (by rw [hR0, canonR0_def, add_zero, zero_add]; symm
        rw [divDiff2_eq_iff]; simp only [map_mul, swap2_C, swap2_X_zero]; ring)
  exact ⟨h2.1, h2.2.1, hQ0, hR0, hT⟩

private lemma otherforms_case2_row3 [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π) {a b c d : R}
    (hPS : opPSup hπ = C a * X 0 ^ 2 + C (b + c) * X 0 + C c * X 1 + C d)
    (hQS : opQSub hπ = C (-c) * X 0) (hRP : opRPlus hπ = C (-a) * X 0) :
    opPPlus hπ = C a * X 0 ^ 2 + C b * X 0 ∧ opQSup hπ = C c * X 1 + C d ∧
    opQ0 hπ = C a * X 1 ^ 2 + C (b + c) * X 1 + C d ∧ opR0 hπ = C a * X 1 + C b ∧
    opT hπ = C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d := by
  have hQ0 : opQ0 hπ = C a * X 1 ^ 2 + C (b + c) * X 1 + C d := by
    rw [opQ0_eq hπ (polDivDiffMap_opThird hπ), canonQ0_def, hPS, hQS]
    simp only [map_add, map_mul, map_pow, map_neg, swap2_C, swap2_X_zero, swap2_X_one,
      mul_zero, sub_zero]; ring
  have hR0 : opR0 hπ = C a * X 1 + C b := by
    have hd : divDiff2 (opPSup hπ) = C a * (X 0 + X 1) + C b := by
      rw [divDiff2_eq_iff, hPS]
      simp only [map_add, map_mul, map_pow, swap2_C, swap2_X_zero, swap2_X_one]; ring
    rw [opR0_eq_opRPlus_add_divDiff2_opPSup hπ, hRP, hd, map_neg]; ring
  have hT : opT hπ = C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d := by
    rw [opT_def, hR0, hQ0]; simp only [map_add]; ring
  have h2 := secondForm_of_canon_eq hπ (C a * X 0 ^ 2 + C b * X 0) (C c * X 1 + C d)
    (C (-a) * X 0) (isPos2_quad a b) (isPos2_C_mul_X_zero (-a))
    (by rw [hQ0, canonQ0_def]
        simp only [map_add, map_mul, map_pow, swap2_C, swap2_X_zero, mul_zero, sub_zero]; ring)
    (by rw [hR0, canonR0_def, add_zero]
        have hd : divDiff2 (C a * X 0 ^ 2 + C b * X 0 : MvPolynomial (Fin 2) R) =
            C a * (X 0 + X 1) + C b := by
          rw [divDiff2_eq_iff]; simp only [map_add, map_mul, map_pow, swap2_C, swap2_X_zero]; ring
        rw [hd, map_neg]; ring)
  exact ⟨h2.1, h2.2.1, hQ0, hR0, hT⟩

private lemma otherforms_case2_row4 [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π) {a b c d : R}
    (hPS : opPSup hπ = C c * X 1 + C d)
    (hQS : opQSub hπ = C a * X 0 ^ 2 + C b * X 0) (hRP : opRPlus hπ = C (-a) * X 0) :
    opPPlus hπ = C (-c) * X 0 ∧ opQSup hπ = C a * X 0 ^ 2 + C (b + c) * X 0 + C c * X 1 + C d ∧
    opQ0 hπ = C a * X 0 ^ 2 + C (b + c) * X 0 + C d ∧ opR0 hπ = C (-a) * X 0 + C (-c) ∧
    opT hπ = C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d := by
  have hQ0 : opQ0 hπ = C a * X 0 ^ 2 + C (b + c) * X 0 + C d := by
    rw [opQ0_eq hπ (polDivDiffMap_opThird hπ), canonQ0_def, hPS, hQS]
    simp only [map_add, map_mul, swap2_C, swap2_X_one, mul_zero, sub_zero]; ring
  have hR0 : opR0 hπ = C (-a) * X 0 + C (-c) := by
    have hd : divDiff2 (opPSup hπ) = C (-c) := by
      rw [divDiff2_eq_iff, hPS]; simp only [map_add, map_mul, map_neg, swap2_C, swap2_X_one]; ring
    rw [opR0_eq_opRPlus_add_divDiff2_opPSup hπ, hRP, hd]
  have hT : opT hπ = C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d := by
    rw [opT_def, hR0, hQ0]; simp only [map_add, map_neg]; ring
  have h2 := secondForm_of_canon_eq hπ (C (-c) * X 0)
    (C a * X 0 ^ 2 + C (b + c) * X 0 + C c * X 1 + C d) (C (-a) * X 0)
    (isPos2_C_mul_X_zero (-c)) (isPos2_C_mul_X_zero (-a))
    (by rw [hQ0, canonQ0_def]
        simp only [map_add, map_mul, map_neg, swap2_C, swap2_X_zero, mul_zero, sub_zero]; ring)
    (by rw [hR0, canonR0_def, add_zero]
        have hd : divDiff2 (C (-c) * X 0 : MvPolynomial (Fin 2) R) = C (-c) := by
          rw [divDiff2_eq_iff]; simp only [map_mul, swap2_C, swap2_X_zero]; ring
        rw [hd])
  exact ⟨h2.1, h2.2.1, hQ0, hR0, hT⟩

/-- **Remark (`\ref{otherforms}`, Case (2))**: Explicit formulas for `opPPlus`, `opQSup`, `opQ0`,
`opR0`, and `opT` in each of the four rows of Case (2). -/
theorem otherforms_case2 [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π)
    {a b c d : R} (hcase : IsCase2ThirdForm a b c d (opPSup hπ) (opQSub hπ) (opRPlus hπ)) :
    (opPPlus hπ = C (b - c) * X 0 ∧ opQSup hπ = C a * X 0 * X 1 + C c * X 0 + C c * X 1 + C d ∧
      opQ0 hπ = C a * X 0 * X 1 + C c * X 0 + C b * X 1 + C d ∧ opR0 hπ = C (b - c) ∧
      opT hπ = C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d) ∨
    (opPPlus hπ = 0 ∧ opQSup hπ = C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d ∧
      opQ0 hπ = C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d ∧ opR0 hπ = 0 ∧
      opT hπ = C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d) ∨
    (opPPlus hπ = C a * X 0 ^ 2 + C b * X 0 ∧ opQSup hπ = C c * X 1 + C d ∧
      opQ0 hπ = C a * X 1 ^ 2 + C (b + c) * X 1 + C d ∧ opR0 hπ = C a * X 1 + C b ∧
      opT hπ = C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d) ∨
    (opPPlus hπ = C (-c) * X 0 ∧ opQSup hπ = C a * X 0 ^ 2 + C (b + c) * X 0 + C c * X 1 + C d ∧
      opQ0 hπ = C a * X 0 ^ 2 + C (b + c) * X 0 + C d ∧ opR0 hπ = C (-a) * X 0 + C (-c) ∧
      opT hπ = C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d) := by
  rcases hcase with ⟨hPS, hQS, hRP⟩ | ⟨hPS, hQS, hRP⟩ | ⟨hPS, hQS, hRP⟩ | ⟨hPS, hQS, hRP⟩
  · left; simpa using otherforms_case1 hπ (e := 0) (by simpa using hPS) (by simpa using hQS) hRP
  · right; left
    have h := otherforms_case1 hπ (e := b - c) (by rw [sub_sub_cancel]; exact hPS) hQS hRP
    rw [sub_self, C_0, zero_mul, add_sub_cancel, sub_sub_cancel] at h
    exact h
  · exact Or.inr (Or.inr (Or.inl (otherforms_case2_row3 hπ hPS hQS hRP)))
  · exact Or.inr (Or.inr (Or.inr (otherforms_case2_row4 hπ hPS hQS hRP)))

private lemma bilinear_ne_zero [CommRing R] {a b c d : R}
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    (C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d : MvPolynomial (Fin 2) R) ≠ 0 := by
  intro h0
  have hrew : (C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d : MvPolynomial (Fin 2) R) =
      C a * X 0 ^ 1 * X 1 ^ 1 + C b * X 0 ^ 1 * X 1 ^ 0 +
        C c * X 0 ^ 0 * X 1 ^ 1 + C d * X 0 ^ 0 * X 1 ^ 0 := by simp
  have hc (i j : ℕ) := congrArg (fun p : MvPolynomial (Fin 2) R ↦
    p.coeff (Finsupp.single 0 i + Finsupp.single 1 j)) (hrew.symm.trans h0)
  simp only [coeff_fin2_add', coeff_fin2_C_mul_X_pow, coeff_fin2_zero'] at hc
  rcases hne with ha | hb | hc0 | hd
  · exact ha (by simpa using hc 1 1)
  · exact hb (by simpa using hc 1 0)
  · exact hc0 (by simpa using hc 0 1)
  · exact hd (by simpa using hc 0 0)

private lemma univar_quad_ne_zero [CommRing R] [IsDomain R] {a b c d : R}
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) (hadbc : a * d = b * c) :
    (C a * X 0 ^ 2 + C (b + c) * X 0 + C d : MvPolynomial (Fin 2) R) ≠ 0 := by
  intro h0
  have hrew : (C a * X 0 ^ 2 + C (b + c) * X 0 + C d : MvPolynomial (Fin 2) R) =
      C a * X 0 ^ 2 * X 1 ^ 0 + C (b + c) * X 0 ^ 1 * X 1 ^ 0 +
        C d * X 0 ^ 0 * X 1 ^ 0 := by simp
  have hc (i : ℕ) := congrArg (fun p : MvPolynomial (Fin 2) R ↦
    p.coeff (Finsupp.single 0 i + Finsupp.single 1 0)) (hrew.symm.trans h0)
  simp only [coeff_fin2_add', coeff_fin2_C_mul_X_pow, coeff_fin2_zero'] at hc
  have ha : a = 0 := by simpa using hc 2
  have hbc : b + c = 0 := by simpa using hc 1
  have hd : d = 0 := by simpa using hc 0
  rcases mul_eq_zero.mp (show b * c = 0 by rw [← hadbc, ha, zero_mul]) with hb | hc'
  · rw [hb, zero_add] at hbc; rcases hne with h | h | h | h <;> contradiction
  · rw [hc', add_zero] at hbc; rcases hne with h | h | h | h <;> contradiction

private lemma Q0_case1_isPureTwoVar [Field K] {a b c d e : K}
    (hadbc : a * d = b * c) (he0 : e ≠ 0) (hebc : e ≠ b - c) :
    IsPureTwoVar (C a * X 0 * X 1 + C (c + e) * X 0 + C (b - e) * X 1 + C d :
      MvPolynomial (Fin 2) K) := by
  obtain ⟨h0, h1⟩ := Q0_case1_vars hadbc he0 hebc
  exact (isPureTwoVar_iff_degreeOf _).mpr
    ⟨mem_vars_iff_degreeOf_ne_zero.mp h0, mem_vars_iff_degreeOf_ne_zero.mp h1⟩

/-- Every operator in Case (1) of Theorem `\ref{main}` is automatically non-degenerate. -/
theorem isNonDegenerateOp_of_case1 [Field K] {i : Fin (n - 1)}
    {π : Module.End K (MvPolynomial (Fin n) K)} (hπ : IsPolDivDiffOp i π)
    {a b c d e : K} (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) (hadbc : a * d = b * c)
    (he0 : e ≠ 0) (hebc : e ≠ b - c)
    (hPS : opPSup hπ = C a * X 0 * X 1 + C (b - e) * X 0 + C c * X 1 + C d)
    (hQS : opQSub hπ = C e * X 0) (hRP : opRPlus hπ = 0) :
    IsNonDegenerateOp hπ := by
  obtain ⟨_, _, hQ0, _, hT⟩ := otherforms_case1 hπ hPS hQS hRP
  rw [isNonDegenerateOp_iff, hQ0, hT]
  exact ⟨isPureTwoVar_ne_zero (Q0_case1_isPureTwoVar hadbc he0 hebc), bilinear_ne_zero hne⟩

/-- Every operator in Case (2) of Theorem `\ref{main}` is automatically non-degenerate. -/
theorem isNonDegenerateOp_of_case2 [CommRing R] [IsDomain R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π)
    {a b c d : R} (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) (hadbc : a * d = b * c)
    (hcase : IsCase2ThirdForm a b c d (opPSup hπ) (opQSub hπ) (opRPlus hπ)) :
    IsNonDegenerateOp hπ := by
  rw [isNonDegenerateOp_iff]
  rcases otherforms_case2 hπ hcase with
    ⟨_, _, hQ0, _, hT⟩ | ⟨_, _, hQ0, _, hT⟩ | ⟨_, _, hQ0, _, hT⟩ | ⟨_, _, hQ0, _, hT⟩
  · exact ⟨hQ0 ▸ bilinear_ne_zero (by tauto), hT ▸ bilinear_ne_zero hne⟩
  · exact ⟨hQ0 ▸ bilinear_ne_zero hne, hT ▸ bilinear_ne_zero hne⟩
  · refine ⟨fun h0 ↦ ?_, hT ▸ bilinear_ne_zero hne⟩
    have hsw := congrArg swap2 (hQ0 ▸ h0)
    simp only [map_add, map_mul, map_pow, swap2_C, swap2_X_one, map_zero] at hsw
    exact univar_quad_ne_zero hne hadbc (by rw [map_add]; exact hsw)
  · exact ⟨hQ0 ▸ univar_quad_ne_zero hne hadbc, hT ▸ bilinear_ne_zero hne⟩

private lemma case2_opQ0_factor [Field K] {i : Fin (n - 1)}
    {π : Module.End K (MvPolynomial (Fin n) K)} (hπ : IsPolDivDiffOp i π)
    {a b c d : K} (hadbc : a * d = b * c)
    (hcase : IsCase2ThirdForm a b c d (opPSup hπ) (opQSub hπ) (opRPlus hπ)) :
    ∃ p q : Polynomial K, opQ0 hπ = univar0 p * univar1 q ∧
      p * q = Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C (b + c) * Polynomial.X +
        Polynomial.C d := by
  have hQ0_cases := otherforms_case2 hπ hcase
  by_cases ha : a = 0
  · rcases mul_eq_zero.mp (show b * c = 0 by rw [← hadbc, ha, zero_mul]) with hb | hc
    · let r : Polynomial K := Polynomial.C c * Polynomial.X + Polynomial.C d
      have hr : Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C (b + c) * Polynomial.X +
          Polynomial.C d = r := by simp [r, ha, hb]
      rcases hQ0_cases with ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩
      · exact ⟨r, 1, by simp [h, r, ha, hb, univar0_C], by rw [mul_one, hr]⟩
      · exact ⟨1, r, by simp [h, r, ha, hb, univar1_C], by rw [one_mul, hr]⟩
      · exact ⟨1, r, by simp [h, r, ha, hb, univar1_C], by rw [one_mul, hr]⟩
      · exact ⟨r, 1, by simp [h, r, ha, hb, univar0_C], by rw [mul_one, hr]⟩
    · let r : Polynomial K := Polynomial.C b * Polynomial.X + Polynomial.C d
      have hr : Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C (b + c) * Polynomial.X +
          Polynomial.C d = r := by simp [r, ha, hc]
      rcases hQ0_cases with ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩
      · exact ⟨1, r, by simp [h, r, ha, hc, univar1_C], by rw [one_mul, hr]⟩
      · exact ⟨r, 1, by simp [h, r, ha, hc, univar0_C], by rw [mul_one, hr]⟩
      · exact ⟨1, r, by simp [h, r, ha, hc, univar1_C], by rw [one_mul, hr]⟩
      · exact ⟨r, 1, by simp [h, r, ha, hc, univar0_C], by rw [mul_one, hr]⟩
  · let p : Polynomial K := Polynomial.C a * Polynomial.X + Polynomial.C b
    let q : Polynomial K := Polynomial.X + Polynomial.C (a⁻¹ * c)
    have hd_eq : a * (a⁻¹ * c) = c := by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    have hbd_eq : b * (a⁻¹ * c) = d := mul_left_cancel₀ ha <| by
      calc a * (b * (a⁻¹ * c)) = b * (a * (a⁻¹ * c)) := by ring
        _ = b * c := by rw [hd_eq]
        _ = a * d := hadbc.symm
    have hpq : p * q = Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C (b + c) * Polynomial.X +
        Polynomial.C d := by
      simp only [p, q, map_add]
      calc (Polynomial.C a * Polynomial.X + Polynomial.C b) *
              (Polynomial.X + Polynomial.C (a⁻¹ * c))
            = Polynomial.C a * Polynomial.X ^ 2 +
              (Polynomial.C b + Polynomial.C (a * (a⁻¹ * c))) * Polynomial.X +
              Polynomial.C (b * (a⁻¹ * c)) := by simp only [map_mul]; ring
        _ = _ := by rw [hd_eq, hbd_eq]
    rcases hQ0_cases with ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩
    · refine ⟨p, q, ?_, hpq⟩
      rw [h]; simp only [p, q, map_add, map_mul, univar0_X, univar1_X, univar0_C, univar1_C]
      rw [← map_mul C a⁻¹ c]
      calc (C a * X 0 * X 1 + C c * X 0 + C b * X 1 + C d : MvPolynomial (Fin 2) K)
            = C a * X 0 * X 1 + C (a * (a⁻¹ * c)) * X 0 + C b * X 1 + C (b * (a⁻¹ * c)) := by
              rw [hd_eq, hbd_eq]
        _ = (C a * X 0 + C b) * (X 1 + C (a⁻¹ * c)) := by simp only [map_mul]; ring
    · refine ⟨q, p, ?_, by rw [mul_comm, hpq]⟩
      rw [h]; simp only [p, q, map_add, map_mul, univar0_X, univar1_X, univar0_C, univar1_C]
      rw [← map_mul C a⁻¹ c]
      calc (C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d : MvPolynomial (Fin 2) K)
            = C a * X 0 * X 1 + C b * X 0 + C (a * (a⁻¹ * c)) * X 1 + C (b * (a⁻¹ * c)) := by
              rw [hd_eq, hbd_eq]
        _ = (X 0 + C (a⁻¹ * c)) * (C a * X 1 + C b) := by simp only [map_mul]; ring
    · exact ⟨1, p * q, by rw [h, hpq]; simp [univar1_C], by rw [one_mul, hpq]⟩
    · exact ⟨p * q, 1, by rw [h, hpq]; simp [univar0_C], by rw [mul_one, hpq]⟩

/-- Any two operators in Case (2) with the same parameters `a, b, c, d` satisfying
`a * d = b * c` and `(a, b, c, d) ≠ 0` have almost equal `opQ0` polynomials. -/
theorem almostEqual_case2_opQ0 [Field K] {i j : Fin (n - 1)}
    {π ϖ : Module.End K (MvPolynomial (Fin n) K)}
    (hπ : IsPolDivDiffOp i π) (hϖ : IsPolDivDiffOp j ϖ)
    {a b c d : K} (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) (hadbc : a * d = b * c)
    (h₁ : IsCase2ThirdForm a b c d (opPSup hπ) (opQSub hπ) (opRPlus hπ))
    (h₂ : IsCase2ThirdForm a b c d (opPSup hϖ) (opQSub hϖ) (opRPlus hϖ)) :
    AlmostEqual (opQ0 hπ) (opQ0 hϖ) := by
  obtain ⟨p₁, q₁, hQ₁, hp₁⟩ := case2_opQ0_factor hπ hadbc h₁
  obtain ⟨p₂, q₂, hQ₂, hp₂⟩ := case2_opQ0_factor hϖ hadbc h₂
  have hne₁ : univar0 p₁ * univar1 q₁ ≠ 0 :=
    hQ₁ ▸ ((isNonDegenerateOp_iff hπ).mp (isNonDegenerateOp_of_case2 hπ hne hadbc h₁)).1
  have hne₂ : univar0 p₂ * univar1 q₂ ≠ 0 :=
    hQ₂ ▸ ((isNonDegenerateOp_iff hϖ).mp (isNonDegenerateOp_of_case2 hϖ hne hadbc h₂)).1
  rw [hQ₁, hQ₂]
  exact almostEqual_univar0_mul_univar1 hne₁ hne₂ (hp₁.trans hp₂.symm)

end OtherForms

/-! ### 4. Main Classification Theorem (`\ref{main}`) -/

section MainTheorem

variable {n : ℕ} {K : Type*}

private lemma opT_eq_forall_of_cubicBraid [Field K]
    {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hπ : ∀ i, IsPolDivDiffOp i (π i)) (hnd : ∀ i, IsNonDegenerateOp (hπ i))
    (hbraid : ∀ i : Fin (n - 2),
      π (leftIdx i) ∘ₗ π (rightIdx i) ∘ₗ π (leftIdx i) =
        π (rightIdx i) ∘ₗ π (leftIdx i) ∘ₗ π (rightIdx i))
    (i j : Fin (n - 1)) : opT (hπ i) = opT (hπ j) := by
  have hadj : ∀ {a b : Fin (n - 1)}, (a : ℕ) + 1 = b → opT (hπ a) = opT (hπ b) := fun hab ↦
    opT_eq_of_cubicBraid hab (hπ _) (hπ _)
      ((isNonDegenerateOp_iff _).mp (hnd _)).1 ((isNonDegenerateOp_iff _).mp (hnd _)).1
      ((forall_adj_cubicBraid_iff π (fun f g ↦ f ∘ₗ g ∘ₗ f = g ∘ₗ f ∘ₗ g)).mpr hbraid hab)
  have hshift : ∀ (d : ℕ) (a b : Fin (n - 1)), (a : ℕ) + d = b → opT (hπ a) = opT (hπ b) := by
    intro d; induction d with
    | zero => intro a b hab; exact congrArg (fun k ↦ opT (hπ k)) (Fin.ext (by omega))
    | succ d ih =>
      intro a b hab
      exact (ih a ⟨(a : ℕ) + d, by have := b.isLt; omega⟩ rfl).trans (hadj hab)
  rcases le_total (i : ℕ) (j : ℕ) with hij | hji
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij; exact hshift d i j hd.symm
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hji; exact (hshift d j i hd.symm).symm

private lemma case1_param_eq_of_almostEqual [Field K] {a b c d e₁ e₂ : K}
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) (hadbc : a * d = b * c)
    (he₁0 : e₁ ≠ 0) (he₁bc : e₁ ≠ b - c)
    (hAE : AlmostEqual
      (C a * X 0 * X 1 + C (c + e₁) * X 0 + C (b - e₁) * X 1 + C d)
      (C a * X 0 * X 1 + C (c + e₂) * X 0 + C (b - e₂) * X 1 + C d)) :
    e₁ = e₂ := by
  obtain ⟨lam, _, hlam⟩ := almostEqual_eq_C_mul_of_irreducible_of_isPureTwoVar hAE
    (Q0_case1_irreducible hadbc he₁0 he₁bc) (Q0_case1_isPureTwoVar hadbc he₁0 he₁bc)
  have hrew : (C a * X 0 * X 1 + C (c + e₂) * X 0 + C (b - e₂) * X 1 + C d :
      MvPolynomial (Fin 2) K) =
      C a * X 0 ^ 1 * X 1 ^ 1 + C (c + e₂) * X 0 ^ 1 * X 1 ^ 0 +
        C (b - e₂) * X 0 ^ 0 * X 1 ^ 1 + C d * X 0 ^ 0 * X 1 ^ 0 := by simp
  have hmul : C lam * (C a * X 0 * X 1 + C (c + e₁) * X 0 + C (b - e₁) * X 1 + C d :
      MvPolynomial (Fin 2) K) =
      C (lam * a) * X 0 ^ 1 * X 1 ^ 1 + C (lam * (c + e₁)) * X 0 ^ 1 * X 1 ^ 0 +
        C (lam * (b - e₁)) * X 0 ^ 0 * X 1 ^ 1 + C (lam * d) * X 0 ^ 0 * X 1 ^ 0 := by
    simp only [map_mul]; ring
  rw [hrew, hmul] at hlam
  have hc (i j : ℕ) := congrArg (fun p : MvPolynomial (Fin 2) K ↦
    p.coeff (Finsupp.single 0 i + Finsupp.single 1 j)) hlam
  simp only [coeff_fin2_add', coeff_fin2_C_mul_X_pow] at hc
  have h11 : a = lam * a := by simpa using hc 1 1
  have h10 : c + e₂ = lam * (c + e₁) := by simpa using hc 1 0
  have h01 : b - e₂ = lam * (b - e₁) := by simpa using hc 0 1
  have h00 : d = lam * d := by simpa using hc 0 0
  have hlam1 : lam = 1 := by
    by_contra hne1
    have h1m : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hne1)
    have ha0 := (mul_eq_zero.mp (show (1 - lam) * a = 0 by linear_combination h11)).resolve_left h1m
    have hd0 := (mul_eq_zero.mp (show (1 - lam) * d = 0 by linear_combination h00)).resolve_left h1m
    have hbc0 := (mul_eq_zero.mp
      (show (1 - lam) * (b + c) = 0 by linear_combination h10 + h01)).resolve_left h1m
    rcases mul_eq_zero.mp (show b * c = 0 by rw [← hadbc, ha0, zero_mul]) with hb0 | hc0
    · rw [hb0, zero_add] at hbc0; rcases hne with h | h | h | h <;> contradiction
    · rw [hc0, add_zero] at hbc0; rcases hne with h | h | h | h <;> contradiction
  rw [hlam1, one_mul] at h10; linear_combination -h10

private lemma randdQ_of_case2 [Field K] {i : Fin (n - 1)}
    {π : Module.End K (MvPolynomial (Fin n) K)} (hπ : IsPolDivDiffOp i π)
    {a b c d : K} (hadbc : a * d = b * c)
    (hcase : IsCase2ThirdForm a b c d (opPSup hπ) (opQSub hπ) (opRPlus hπ)) :
    let T : MvPolynomial (Fin 2) K := C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d
    divDiff2 (opR0 hπ * swap2 T) + opR0 hπ * swap2 (opR0 hπ) = C 0 := by
  intro T
  rw [opR0_eq_opRPlus_add_divDiff2_opPSup hπ, ← RandDEq_def]
  rcases hcase with ⟨hPS, _, hRP⟩ | ⟨hPS, _, hRP⟩ | ⟨hPS, _, hRP⟩ | ⟨hPS, _, hRP⟩
  · rw [show opPSup hπ = T - (C 0 * X 0 ^ 2 + C 0 * X 0) - (X 0 - X 1) * (C 0 * X 0) by
      rw [hPS]; simp [T], hRP, show (0 : MvPolynomial (Fin 2) K) = C 0 * X 0 by simp]
    exact (restonQR_thirdForm a b c d 0 0 0 0).mpr ⟨Or.inl ⟨rfl, rfl⟩, by ring⟩
  · rw [show opPSup hπ = T - (C 0 * X 0 ^ 2 + C (b - c) * X 0) - (X 0 - X 1) * (C 0 * X 0) by
      rw [hPS]; simp only [T, map_zero, zero_mul, zero_add, map_sub]; ring, hRP,
      show (0 : MvPolynomial (Fin 2) K) = C 0 * X 0 by simp]
    exact (restonQR_thirdForm a b c d 0 0 (b - c) 0).mpr ⟨Or.inl ⟨rfl, rfl⟩, by ring⟩
  · rw [show opPSup hπ = T - (C 0 * X 0 ^ 2 + C (-c) * X 0) - (X 0 - X 1) * (C (-a) * X 0) by
      rw [hPS]; simp only [T, map_zero, zero_mul, zero_add, map_neg, map_add]; ring, hRP]
    exact (restonQR_thirdForm a b c d (-a) 0 (-c) 0).mpr
      ⟨Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), by linear_combination hadbc⟩
  · rw [show opPSup hπ = T - (C a * X 0 ^ 2 + C b * X 0) - (X 0 - X 1) * (C (-a) * X 0) by
      rw [hPS]; simp only [T, map_neg]; ring, hRP]
    exact (restonQR_thirdForm a b c d (-a) a b 0).mpr
      ⟨Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), by linear_combination hadbc⟩

private lemma cubicBraid_of_bilinear_AE_randdQ [Field K] (k : Fin (n - 2))
    {π ϖ : Module.End K (MvPolynomial (Fin n) K)}
    (hπ : IsPolDivDiffOp (leftIdx k) π) (hϖ : IsPolDivDiffOp (rightIdx k) ϖ)
    {a b c d ν : K} (hadbc : a * d = b * c)
    (hT1 : opT hπ = C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d)
    (hT2 : opT hϖ = C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d)
    (hAE : AlmostEqual (opQ0 hπ) (opQ0 hϖ))
    (hR1 : divDiff2 (opR0 hπ * swap2 (opT hπ)) + opR0 hπ * swap2 (opR0 hπ) = C ν)
    (hR2 : divDiff2 (opR0 hϖ * swap2 (opT hπ)) + opR0 hϖ * swap2 (opR0 hϖ) = C ν) :
    π ∘ₗ ϖ ∘ₗ π = ϖ ∘ₗ π ∘ₗ ϖ := by
  rw [cubicBraid_finSubTwo_iff_coeffs_eq k hπ hϖ]
  have hTeq : opT hπ = opT hϖ := hT1.trans hT2.symm
  obtain ⟨hrel1, hrel2⟩ := (coeffT a b c d).mpr hadbc
  rw [← embedXZ_def, ← embedYX_def, ← embedYZ_def, ← embedXY_def, ← hT1] at hrel1
  rw [← embedXZ_def, ← embedZY_def, ← embedYZ_def, ← embedXY_def, ← hT1] at hrel2
  have htail := cubicTailCoeffs_eq_zero_of_eq_of_almostEqual hπ hϖ hTeq hAE
  exact ⟨cubicCoeffId_eq_zero_of_relswithT_of_randdQ hπ hϖ hTeq hrel1 hrel2 ⟨ν, hR1, hR2⟩,
    cubicCoeffS_eq_zero_of_relswithT hTeq hrel1,
    cubicCoeffSigma_eq_zero_of_relswithT hTeq hrel2, htail.1, htail.2.1, htail.2.2⟩

/-- **Theorem (`\ref{main}`, bundled `NonDegMainSpec` form)**: Classification of non-degenerate
families of polynomial divided difference operators satisfying the cubic braid relations. -/
theorem main_spec [Field K] (hn : 3 ≤ n)
    {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hπ : ∀ i, IsPolDivDiffOp i (π i)) (hnd : ∀ i, IsNonDegenerateOp (hπ i)) :
    (∀ i : Fin (n - 2),
      π (leftIdx i) ∘ₗ π (rightIdx i) ∘ₗ π (leftIdx i) =
        π (rightIdx i) ∘ₗ π (leftIdx i) ∘ₗ π (rightIdx i)) ↔
    NonDegMainSpec hπ := by
  have hQne : ∀ i, opQ0 (hπ i) ≠ 0 := fun i ↦ ((isNonDegenerateOp_iff _).mp (hnd i)).1
  have hTne : ∀ i, opT (hπ i) ≠ 0 := fun i ↦ ((isNonDegenerateOp_iff _).mp (hnd i)).2
  constructor
  · intro hbraid
    let k₀ : Fin (n - 2) := ⟨0, by omega⟩
    obtain ⟨a, b, c, d, hT0, hadbc, _⟩ := sfsigmaf (leftIdx_add_one_eq_rightIdx k₀)
      (hπ (leftIdx k₀)) (hπ (rightIdx k₀)) (hQne _) (hQne _) (hTne _) (hbraid k₀)
    set T : MvPolynomial (Fin 2) K := C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d
    have hTall : ∀ i : Fin (n - 1), opT (hπ i) = T := fun i ↦
      (opT_eq_forall_of_cubicBraid hπ hnd hbraid i (leftIdx k₀)).trans hT0
    have hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 := by
      by_contra h0; push Not at h0; obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
      exact hTne (leftIdx k₀) (by rw [hT0]; simp [T])
    have hadjν : ∀ k : Fin (n - 2), ∃ ν : K,
        divDiff2 (opR0 (hπ (leftIdx k)) * swap2 T) +
          opR0 (hπ (leftIdx k)) * swap2 (opR0 (hπ (leftIdx k))) = C ν ∧
        divDiff2 (opR0 (hπ (rightIdx k)) * swap2 T) +
          opR0 (hπ (rightIdx k)) * swap2 (opR0 (hπ (rightIdx k))) = C ν := fun k ↦ by
      have h := randdQ_of_cubicBraid (leftIdx_add_one_eq_rightIdx k)
        (hπ (leftIdx k)) (hπ (rightIdx k)) (hQne _) (hQne _) (hTne _) (hbraid k)
      rwa [hTall (leftIdx k)] at h
    obtain ⟨ν, hν0, _⟩ := hadjν k₀
    have hν : ∀ i : Fin (n - 1),
        divDiff2 (opR0 (hπ i) * swap2 T) + opR0 (hπ i) * swap2 (opR0 (hπ i)) = C ν := by
      suffices h : ∀ (m : ℕ) (hm : m < n - 1),
          divDiff2 (opR0 (hπ ⟨m, hm⟩) * swap2 T) +
            opR0 (hπ ⟨m, hm⟩) * swap2 (opR0 (hπ ⟨m, hm⟩)) = C ν from fun i ↦ h i.1 i.2
      intro m; induction m with
      | zero => intro hm; rw [show (⟨0, hm⟩ : Fin (n - 1)) = leftIdx k₀ from Fin.ext (by simp [k₀])]
                exact hν0
      | succ m ih =>
        intro hm; let k : Fin (n - 2) := ⟨m, by omega⟩
        obtain ⟨ν', hl, hr⟩ := hadjν k
        rw [show leftIdx k = ⟨m, by omega⟩ from Fin.ext (by simp [k])] at hl
        rw [show rightIdx k = ⟨m + 1, hm⟩ from Fin.ext (by simp [k])] at hr
        rw [← C_injective _ _ (hl.symm.trans (ih (by omega)))]; exact hr
    have hlocal : ∀ i : Fin (n - 1),
        (∃ e : K, e ≠ 0 ∧ e ≠ b - c ∧ ν = e * (e + c - b) ∧
          opPSup (hπ i) = C a * X 0 * X 1 + C (b - e) * X 0 + C c * X 1 + C d ∧
          opQSub (hπ i) = C e * X 0 ∧ opRPlus (hπ i) = 0) ∨
        (ν = 0 ∧ IsCase2ThirdForm a b c d (opPSup (hπ i)) (opQSub (hπ i)) (opRPlus (hπ i))) := by
      intro i
      obtain ⟨⟨_, α, hα⟩, _, _, β, e, hQeq⟩ :=
        lastcoeff_single (hπ i) (hTall i) ((hTall i).symm ▸ hν i)
      have hPeq : opPSup (hπ i) =
          T - (C β * X 0 ^ 2 + C e * X 0) - (X 0 - X 1) * (C α * X 0) := by
        have hT3 := opT_eq (hπ i) (polDivDiffMap_opThird (hπ i))
        rw [polyT_def, hTall i, hQeq, hα] at hT3; linear_combination -hT3
      have hRand : RandDEq T (opPSup (hπ i)) (C α * X 0) ν := by
        rw [RandDEq_def, ← hα, ← opR0_eq_opRPlus_add_divDiff2_opPSup (hπ i)]; exact hν i
      rw [hPeq] at hRand
      obtain ⟨hcases, hνval⟩ := (restonQR_thirdForm a b c d α β e ν).mp hRand
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · by_cases he0 : e = 0
        · subst he0
          exact Or.inr ⟨by rw [hνval]; ring, Or.inl ⟨by rw [hPeq]; simp [T],
            by simp [hQeq], by simp [hα]⟩⟩
        · by_cases hebc : e = b - c
          · subst hebc
            exact Or.inr ⟨by rw [hνval]; ring, Or.inr (Or.inl ⟨by
              rw [hPeq]; simp only [T, map_zero, zero_mul, zero_add, map_sub]; ring,
              by simp [hQeq], by simp [hα]⟩)⟩
          · exact Or.inl ⟨e, he0, hebc, by rw [hνval]; ring, by
              rw [hPeq]; simp only [T, map_zero, zero_mul, zero_add, map_sub]; ring,
              by simp [hQeq], by simp [hα]⟩
      · exact Or.inr ⟨by rw [hνval]; linear_combination -hadbc, Or.inr (Or.inr (Or.inl ⟨by
          rw [hPeq]; simp only [T, map_zero, zero_mul, zero_add, map_neg, map_add]; ring,
          by simp [hQeq], hα⟩))⟩
      · exact Or.inr ⟨by rw [hνval]; linear_combination -hadbc, Or.inr (Or.inr (Or.inr ⟨by
          rw [hPeq]; simp only [T, map_neg]; ring, hQeq, hα⟩))⟩
    by_cases hν0' : ν = 0
    · right; refine ⟨a, b, c, d, hne, hadbc, fun i ↦ ?_⟩
      rcases hlocal i with ⟨e, he0, hebc, hνe, _⟩ | ⟨_, hcase2⟩
      · rw [hν0'] at hνe
        rcases mul_eq_zero.mp hνe.symm with h | h
        · exact absurd h he0
        · exact absurd (by linear_combination h) hebc
      · exact hcase2
    · left
      have hcase1_all : ∀ i : Fin (n - 1), ∃ e : K, e ≠ 0 ∧ e ≠ b - c ∧
          opPSup (hπ i) = C a * X 0 * X 1 + C (b - e) * X 0 + C c * X 1 + C d ∧
          opQSub (hπ i) = C e * X 0 ∧ opRPlus (hπ i) = 0 := fun i ↦
        (hlocal i).elim (fun ⟨e, h1, h2, _, h3, h4, h5⟩ ↦ ⟨e, h1, h2, h3, h4, h5⟩)
          fun ⟨h0, _⟩ ↦ absurd h0 hν0'
      obtain ⟨e₀, he₀0, he₀bc, hPS₀, hQS₀, hRP₀⟩ := hcase1_all ⟨0, by omega⟩
      refine ⟨a, b, c, d, e₀, hne, hadbc, he₀0, he₀bc, fun i ↦ ?_⟩
      suffices h : ∀ (m : ℕ) (hm : m < n - 1),
          opPSup (hπ ⟨m, hm⟩) = C a * X 0 * X 1 + C (b - e₀) * X 0 + C c * X 1 + C d ∧
          opQSub (hπ ⟨m, hm⟩) = C e₀ * X 0 ∧ opRPlus (hπ ⟨m, hm⟩) = 0 from h i.1 i.2
      intro m; induction m with
      | zero => intro _; exact ⟨hPS₀, hQS₀, hRP₀⟩
      | succ m ih =>
        intro hm
        obtain ⟨hPSm, hQSm, hRPm⟩ := ih (by omega)
        obtain ⟨em, _, _, hPSs, hQSs, hRPs⟩ := hcase1_all ⟨m + 1, hm⟩
        let k : Fin (n - 2) := ⟨m, by omega⟩
        have hAE := (Qneq0 (leftIdx_add_one_eq_rightIdx k) (hπ (leftIdx k)) (hπ (rightIdx k))
          (hQne _) (hQne _) (hbraid k)).2
        rw [show leftIdx k = ⟨m, by omega⟩ from Fin.ext (by simp [k]),
          show rightIdx k = ⟨m + 1, hm⟩ from Fin.ext (by simp [k])] at hAE
        rw [(otherforms_case1 (hπ ⟨m, by omega⟩) hPSm hQSm hRPm).2.2.1,
          (otherforms_case1 (hπ ⟨m + 1, hm⟩) hPSs hQSs hRPs).2.2.1] at hAE
        obtain rfl := case1_param_eq_of_almostEqual hne hadbc he₀0 he₀bc hAE
        exact ⟨hPSs, hQSs, hRPs⟩
  · intro hspec k
    rcases hspec with ⟨a, b, c, d, e, _, hadbc, _, _, hall⟩ | ⟨a, b, c, d, hne, hadbc, hall⟩
    · set T : MvPolynomial (Fin 2) K := C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d
      obtain ⟨_, _, hQ1, _, hT1⟩ := otherforms_case1 (hπ (leftIdx k))
        (hall _).1 (hall _).2.1 (hall _).2.2
      obtain ⟨_, _, hQ2, _, hT2⟩ := otherforms_case1 (hπ (rightIdx k))
        (hall _).1 (hall _).2.1 (hall _).2.2
      have hRand : ∀ j : Fin (n - 1),
          divDiff2 (opR0 (hπ j) * swap2 T) + opR0 (hπ j) * swap2 (opR0 (hπ j)) =
            C (e * (e + c - b)) := fun j ↦ by
        obtain ⟨hPSj, _, hRPj⟩ := hall j
        have h := (restonQR_thirdForm a b c d 0 0 e (e * (e + c - b))).mpr
          ⟨Or.inl ⟨rfl, rfl⟩, by ring⟩
        rw [RandDEq_def, ← show opPSup (hπ j) =
            T - (C 0 * X 0 ^ 2 + C e * X 0) - (X 0 - X 1) * (C 0 * X 0) by
              rw [hPSj]; simp only [T, map_zero, zero_mul, zero_add, map_sub]; ring,
          show (C 0 * X 0 : MvPolynomial (Fin 2) K) = opRPlus (hπ j) by simp [hRPj],
          ← opR0_eq_opRPlus_add_divDiff2_opPSup (hπ j)] at h
        exact h
      have hT1' : opT (hπ (leftIdx k)) = T := hT1
      exact cubicBraid_of_bilinear_AE_randdQ k (hπ _) (hπ _) hadbc hT1 hT2
        (by rw [hQ1, hQ2]; exact almostEqual_refl (hQ1 ▸ hQne (leftIdx k)))
        (hT1'.symm ▸ hRand (leftIdx k)) (hT1'.symm ▸ hRand (rightIdx k))
    · have hT_c2 : ∀ j : Fin (n - 1),
          opT (hπ j) = C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d := fun j ↦ by
        rcases otherforms_case2 (hπ j) (hall j) with
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> exact h
      exact cubicBraid_of_bilinear_AE_randdQ k (hπ _) (hπ _) hadbc (hT_c2 _) (hT_c2 _)
        (almostEqual_case2_opQ0 (hπ _) (hπ _) hne hadbc (hall _) (hall _))
        ((hT_c2 _).symm ▸ randdQ_of_case2 (hπ (leftIdx k)) hadbc (hall _))
        ((hT_c2 _).symm ▸ randdQ_of_case2 (hπ (rightIdx k)) hadbc (hall _))

/-- **Theorem (`\ref{main}`)**: A family of non-degenerate polynomial divided difference operators
over a field `K` (`3 ≤ n`) satisfies the cubic braid relations if and only if it belongs either
to Case (1) (uniform generic parameter `e`) or to Case (2) (independent choice among the four
degenerate-parameter triples at each index `i`). -/
theorem main [Field K] (hn : 3 ≤ n)
    {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hπ : ∀ i, IsPolDivDiffOp i (π i)) (hnd : ∀ i, IsNonDegenerateOp (hπ i)) :
    (∀ i : Fin (n - 2),
      π (leftIdx i) ∘ₗ π (rightIdx i) ∘ₗ π (leftIdx i) =
        π (rightIdx i) ∘ₗ π (leftIdx i) ∘ₗ π (rightIdx i)) ↔
    ((∃ a b c d e : K, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧ a * d = b * c ∧
        e ≠ 0 ∧ e ≠ b - c ∧
        ∀ i, opPSup (hπ i) = C a * X 0 * X 1 + C (b - e) * X 0 + C c * X 1 + C d ∧
          opQSub (hπ i) = C e * X 0 ∧ opRPlus (hπ i) = 0) ∨
      (∃ a b c d : K, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧ a * d = b * c ∧
        ∀ i,
          (opPSup (hπ i) = C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d ∧
            opQSub (hπ i) = 0 ∧ opRPlus (hπ i) = 0) ∨
          (opPSup (hπ i) = C a * X 0 * X 1 + C c * X 0 + C c * X 1 + C d ∧
            opQSub (hπ i) = C (b - c) * X 0 ∧ opRPlus (hπ i) = 0) ∨
          (opPSup (hπ i) = C a * X 0 ^ 2 + C (b + c) * X 0 + C c * X 1 + C d ∧
            opQSub (hπ i) = C (-c) * X 0 ∧ opRPlus (hπ i) = C (-a) * X 0) ∨
          (opPSup (hπ i) = C c * X 1 + C d ∧
            opQSub (hπ i) = C a * X 0 ^ 2 + C b * X 0 ∧
            opRPlus (hπ i) = C (-a) * X 0))) :=
  (main_spec hn hπ hnd).trans (nonDegMainSpec_iff hπ)

/-- **Theorem (`\ref{main}`, full quadratic and cubic braid relations)**: Combining Theorem
`\ref{main}` with Proposition `\ref{quadcom}`, a non-degenerate family of polynomial divided
difference operators satisfies all braid relations iff it satisfies `NonDegMainSpec`. -/
theorem main_braid [Field K] (hn : 3 ≤ n)
    {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hπ : ∀ i, IsPolDivDiffOp i (π i)) (hnd : ∀ i, IsNonDegenerateOp (hπ i)) :
    ((∀ {i k : Fin (n - 1)}, (i : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ i → π i ∘ₗ π k = π k ∘ₗ π i) ∧
      ∀ i : Fin (n - 2),
        π (leftIdx i) ∘ₗ π (rightIdx i) ∘ₗ π (leftIdx i) =
          π (rightIdx i) ∘ₗ π (leftIdx i) ∘ₗ π (rightIdx i)) ↔
    NonDegMainSpec hπ :=
  ⟨fun ⟨_, hcub⟩ ↦ (main_spec hn hπ hnd).mp hcub, fun hspec ↦
    ⟨fun hik ↦ commute_of_isPolDivDiffOp_of_dist_ge_two hik (hπ _) (hπ _),
      (main_spec hn hπ hnd).mpr hspec⟩⟩

end MainTheorem

/-! ### 5. Symmetry, Coincidences (`\ref{lesselts}`), and Introductory Theorem -/

section LessEltsAndIntro

variable {n : ℕ} {R K : Type*}

/-- **Remark (`\ref{lesselts}`, involution symmetry)**: Taking `e ↦ b - c - e` in Case (1)
(and specializing to `e = 0` vs `e = b - c` for Rows 1 and 2 of Case (2)), as well as
interchanging Row 3 and Row 4 of Case (2), swaps `opPPlus` with `opQSub`, swaps `opPSup` with
`opQSup`, and acts by `swap2` on `opQ0`. -/
theorem lesselts_symm [CommRing R] {i j : Fin (n - 1)}
    {π ϖ : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) (hϖ : IsPolDivDiffOp j ϖ) (a b c d : R) :
    (∀ e : R,
      (opPSup hπ = C a * X 0 * X 1 + C (b - e) * X 0 + C c * X 1 + C d ∧
        opQSub hπ = C e * X 0 ∧ opRPlus hπ = 0) →
      (opPSup hϖ = C a * X 0 * X 1 + C (b - (b - c - e)) * X 0 + C c * X 1 + C d ∧
        opQSub hϖ = C (b - c - e) * X 0 ∧ opRPlus hϖ = 0) →
      opPPlus hϖ = opQSub hπ ∧ opQSub hϖ = opPPlus hπ ∧
        opPSup hϖ = opQSup hπ ∧ opQSup hϖ = opPSup hπ ∧ opQ0 hϖ = swap2 (opQ0 hπ)) ∧
    ((opPSup hπ = C a * X 0 ^ 2 + C (b + c) * X 0 + C c * X 1 + C d ∧
        opQSub hπ = C (-c) * X 0 ∧ opRPlus hπ = C (-a) * X 0) →
      (opPSup hϖ = C c * X 1 + C d ∧
        opQSub hϖ = C a * X 0 ^ 2 + C b * X 0 ∧ opRPlus hϖ = C (-a) * X 0) →
      opPPlus hϖ = opQSub hπ ∧ opQSub hϖ = opPPlus hπ ∧
        opPSup hϖ = opQSup hπ ∧ opQSup hϖ = opPSup hπ ∧ opQ0 hϖ = swap2 (opQ0 hπ)) := by
  constructor
  · rintro e ⟨hPS1, hQS1, hRP1⟩ ⟨hPS2, hQS2, hRP2⟩
    obtain ⟨hPP1, hQSup1, hQ01, _, _⟩ := otherforms_case1 hπ hPS1 hQS1 hRP1
    obtain ⟨hPP2, hQSup2, hQ02, _, _⟩ := otherforms_case1 hϖ hPS2 hQS2 hRP2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hPP2, hQS1]; congr 2; ring
    · rw [hQS2, hPP1]
    · rw [hPS2, hQSup1, show b - (b - c - e) = c + e by ring]
    · rw [hQSup2, hPS1, show c + (b - c - e) = b - e by ring]
    · rw [hQ02, hQ01]; simp only [map_add, map_mul, map_sub, swap2_C, swap2_X_zero, swap2_X_one]
      ring
  · rintro ⟨hPS1, hQS1, hRP1⟩ ⟨hPS2, hQS2, hRP2⟩
    obtain ⟨hPP1, hQSup1, hQ01, _, _⟩ := otherforms_case2_row3 hπ hPS1 hQS1 hRP1
    obtain ⟨hPP2, hQSup2, hQ02, _, _⟩ := otherforms_case2_row4 hϖ hPS2 hQS2 hRP2
    refine ⟨hPP2.trans hQS1.symm, hQS2.trans hPP1.symm, hPS2.trans hQSup1.symm,
      hQSup2.trans hPS1.symm, ?_⟩
    rw [hQ02, hQ01]; simp only [map_add, map_mul, map_pow, swap2_C, swap2_X_one]

/-- **Remark (`\ref{lesselts}`, coincidences among Case (2) rows)**: Coincidences among the four
rows of Case (2) when `b = c`, `a = c = 0`, `a = b = 0`, and `a = b = c = 0` (where every operator
is `d • adjDividedDiff R i`). -/
theorem lesselts_coincidences [CommRing R] (a b c d : R) :
    let r1 : MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R :=
      (C a * X 0 * X 1 + C b * X 0 + C c * X 1 + C d, 0, 0)
    let r2 : MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R :=
      (C a * X 0 * X 1 + C c * X 0 + C c * X 1 + C d, C (b - c) * X 0, 0)
    let r3 : MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R :=
      (C a * X 0 ^ 2 + C (b + c) * X 0 + C c * X 1 + C d, C (-c) * X 0, C (-a) * X 0)
    let r4 : MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R :=
      (C c * X 1 + C d, C a * X 0 ^ 2 + C b * X 0, C (-a) * X 0)
    (b = c → r1 = r2) ∧
    (a = 0 ∧ c = 0 → r3 = r1 ∧ r4 = r2) ∧
    (a = 0 ∧ b = 0 → r3 = r2 ∧ r4 = r1) ∧
    (a = 0 ∧ b = 0 ∧ c = 0 →
      r1 = (C d, 0, 0) ∧ r2 = (C d, 0, 0) ∧ r3 = (C d, 0, 0) ∧ r4 = (C d, 0, 0) ∧
      ∀ {π : Fin (n - 1) → Module.End R (MvPolynomial (Fin n) R)}
        (hπ : ∀ i, IsPolDivDiffOp i (π i)),
        (∀ i, IsCase2ThirdForm a b c d (opPSup (hπ i)) (opQSub (hπ i)) (opRPlus (hπ i))) →
        ∀ i f, π i f = d • adjDividedDiff R i f) := by
  intro r1 r2 r3 r4
  refine ⟨fun hbc ↦ by simp [r1, r2, hbc],
    fun ⟨ha, hc⟩ ↦ ⟨by simp [r1, r3, ha, hc], by simp [r2, r4, ha, hc]⟩,
    fun ⟨ha, hb⟩ ↦ ⟨by simp [r2, r3, ha, hb], by simp [r1, r4, ha, hb]⟩,
    fun ⟨ha, hb, hc⟩ ↦ ⟨by simp [r1, ha, hb, hc], by simp [r2, ha, hb, hc],
      by simp [r3, ha, hb, hc], by simp [r4, ha, hb, hc], fun hπ hcase i f ↦ ?_⟩⟩
  subst ha; subst hb; subst hc
  have htriple : opPSup (hπ i) = C d ∧ opQSub (hπ i) = 0 ∧ opRPlus (hπ i) = 0 := by
    rcases hcase i with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      exact ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
  rw [polDivDiffMap_opThird (hπ i), htriple.1, htriple.2.1, htriple.2.2, polDivDiffMap_apply]
  have hC : pairEmbed i (C d : MvPolynomial (Fin 2) R) = C d := by simp [pairEmbed_def]
  simp only [hC, map_zero, zero_mul, add_zero, C_mul', map_smul]

/-- **Introductory Theorem (uniform operators with `R = S = 0`)**: Over a field `K` (`3 ≤ n`), a
uniform family `π i = polDivDiffMap i P Q 0 0` of non-degenerate polynomial divided difference
operators satisfies the braid relations if and only if there exist constants `a, b, c, d, e : K`
with `(a, b, c, d) ≠ 0` and `a * d = b * c` such that
`π i = polDivDiffMap i (C (b - c - e) * X 0) (C a * X 0 * X 1 + C (c + e) * X 0 + C c * X 1 +`
`C d) 0 0` for every `i : Fin (n - 1)`. -/
theorem intro_thm1 [Field K] (hn : 3 ≤ n) (P Q : MvPolynomial (Fin 2) K)
    (hnd : ∀ i : Fin (n - 1), IsNonDegenerateOp (isPolDivDiffOp_polDivDiffMap i P Q 0 0)) :
    ((∀ {i k : Fin (n - 1)}, (i : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ i →
        polDivDiffMap i P Q 0 0 ∘ₗ polDivDiffMap k P Q 0 0 =
          polDivDiffMap k P Q 0 0 ∘ₗ polDivDiffMap i P Q 0 0) ∧
      ∀ i : Fin (n - 2),
        polDivDiffMap (leftIdx i) P Q 0 0 ∘ₗ polDivDiffMap (rightIdx i) P Q 0 0 ∘ₗ
            polDivDiffMap (leftIdx i) P Q 0 0 =
          polDivDiffMap (rightIdx i) P Q 0 0 ∘ₗ polDivDiffMap (leftIdx i) P Q 0 0 ∘ₗ
            polDivDiffMap (rightIdx i) P Q 0 0) ↔
    ∃ a b c d e : K, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧ a * d = b * c ∧
      ∀ i : Fin (n - 1), polDivDiffMap i P Q 0 0 =
        polDivDiffMap i (C (b - c - e) * X 0)
          (C a * X 0 * X 1 + C (c + e) * X 0 + C c * X 1 + C d) 0 0 := by
  let π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K) := fun i ↦ polDivDiffMap i P Q 0 0
  let hπ : ∀ i, IsPolDivDiffOp i (π i) := fun i ↦ isPolDivDiffOp_polDivDiffMap i P Q 0 0
  constructor
  · intro hbr
    have hRPlus0 : ∀ i : Fin (n - 1), opRPlus (hπ i) = 0 := fun i ↦ by
      have hR0 : opR0 (hπ i) = divDiff2 P := by
        simpa [canonR0_def] using opR0_eq (hπ i) (rfl : π i = polDivDiffMap i P Q 0 0)
      have hR0' := opR0_eq_opRPlus_add_divDiff2_opPPlus (hπ i)
      exact (unique_pos_add_sym ((isPos2_iff _).mp (opRPlus_isPos2 (hπ i)))
        ((isPos2_iff _).mp isPos2_zero)
        (by rw [← swap2_def]; exact swap2_divDiff2 (opPPlus (hπ i)))
        (by rw [← swap2_def]; exact swap2_divDiff2 P) (by rw [← hR0', hR0, zero_add])).1
    rcases (main_braid hn hπ hnd).mp hbr with ⟨a, b, c, d, e, hne, hadbc, _, _, hall⟩ |
      ⟨a, b, c, d, hne, hadbc, hall⟩
    · refine ⟨a, b, c, d, e, hne, hadbc, fun i ↦ ?_⟩
      obtain ⟨hPP, hQSup, _, _, _⟩ := otherforms_case1 (hπ i) (hall i).1 (hall i).2.1 (hall i).2.2
      have h2 := polDivDiffMap_opSecond (hπ i); rw [hPP, hQSup, (hall i).2.2] at h2; exact h2
    · let i₀ : Fin (n - 1) := ⟨0, by omega⟩
      have hunif : ∀ P' Q' : MvPolynomial (Fin 2) K, π i₀ = polDivDiffMap i₀ P' Q' 0 0 →
          ∀ i : Fin (n - 1), polDivDiffMap i P Q 0 0 = polDivDiffMap i P' Q' 0 0 := by
        intro P' Q' heq i
        obtain ⟨hQeq, hReq⟩ := canonQ0_canonR0_eq_of_polDivDiffMap_eq heq
        rw [polDivDiffMap_eq_firstForm i P Q 0 0, polDivDiffMap_eq_firstForm i P' Q' 0 0,
          hQeq, hReq]
      have ha0_neg : C (-a) * X 0 = (0 : MvPolynomial (Fin 2) K) → a = 0 := fun h0 ↦ by
        have hc := congrArg (fun p : MvPolynomial (Fin 2) K ↦
          p.coeff (Finsupp.single 0 1 + Finsupp.single 1 0)) h0
        have hrew : (C (-a) * X 0 : MvPolynomial (Fin 2) K) = C (-a) * X 0 ^ 1 * X 1 ^ 0 := by simp
        rw [hrew, coeff_fin2_C_mul_X_pow, coeff_fin2_zero'] at hc
        exact neg_eq_zero.mp (by simpa using hc)
      rcases hall i₀ with ⟨hPS, hQS, hRP⟩ | ⟨hPS, hQS, hRP⟩ | ⟨hPS, hQS, hRP⟩ | ⟨hPS, hQS, hRP⟩
      · refine ⟨a, b, c, d, 0, hne, hadbc, hunif _ _ ?_⟩
        obtain ⟨hPP, hQSup, _, _, _⟩ := otherforms_case1 (hπ i₀) (e := 0)
          (by simpa using hPS) (by simpa using hQS) hRP
        have h2 := polDivDiffMap_opSecond (hπ i₀); rw [hPP, hQSup, hRP] at h2; exact h2
      · refine ⟨a, b, c, d, b - c, hne, hadbc, hunif _ _ ?_⟩
        obtain ⟨hPP, hQSup, _, _, _⟩ := otherforms_case1 (hπ i₀) (e := b - c)
          (by rw [sub_sub_cancel]; exact hPS) hQS hRP
        have h2 := polDivDiffMap_opSecond (hπ i₀); rw [hPP, hQSup, hRP] at h2; exact h2
      · have ha0 : a = 0 := ha0_neg (hRP.symm.trans (hRPlus0 i₀))
        have h2 := polDivDiffMap_opSecond (hπ i₀)
        obtain ⟨hPP, hQSup, _, _, _⟩ := otherforms_case2_row3 (hπ i₀) hPS hQS hRP
        rw [hPP, hQSup, hRP] at h2
        rcases mul_eq_zero.mp (show b * c = 0 by rw [← hadbc, ha0, zero_mul]) with hb0 | hc0
        · exact ⟨a, b, c, d, b - c, hne, hadbc, hunif _ _ (by simpa [ha0, hb0] using h2)⟩
        · exact ⟨a, b, c, d, 0, hne, hadbc, hunif _ _ (by simpa [ha0, hc0] using h2)⟩
      · have ha0 : a = 0 := ha0_neg (hRP.symm.trans (hRPlus0 i₀))
        have h2 := polDivDiffMap_opSecond (hπ i₀)
        obtain ⟨hPP, hQSup, _, _, _⟩ := otherforms_case2_row4 (hπ i₀) hPS hQS hRP
        rw [hPP, hQSup, hRP] at h2
        rcases mul_eq_zero.mp (show b * c = 0 by rw [← hadbc, ha0, zero_mul]) with hb0 | hc0
        · exact ⟨a, b, c, d, 0, hne, hadbc, hunif _ _ (by simpa [ha0, hb0] using h2)⟩
        · exact ⟨a, b, c, d, b - c, hne, hadbc, hunif _ _ (by simpa [ha0, hc0] using h2)⟩
  · rintro ⟨a, b, c, d, e, hne, hadbc, hall⟩
    refine (main_braid hn hπ hnd).mpr ?_
    have hthird : ∀ i : Fin (n - 1),
        opPSup (hπ i) = C a * X 0 * X 1 + C (b - e) * X 0 + C c * X 1 + C d ∧
        opQSub (hπ i) = C e * X 0 ∧ opRPlus (hπ i) = 0 := fun i ↦ by
      refine polDivDiffMap_thirdForm_inj (i := i) (opQSub_isPos2 (hπ i)) (isPos2_C_mul_X_zero e)
        (opRPlus_isPos2 (hπ i)) isPos2_zero ?_
      rw [← polDivDiffMap_opThird (hπ i)]
      change polDivDiffMap i P Q 0 0 = _
      rw [hall i]
      conv_lhs => rw [polDivDiffMap_eq_firstForm]
      conv_rhs => rw [polDivDiffMap_eq_firstForm]
      congr 1
      · simp only [canonQ0_def, map_add, map_mul, map_sub, swap2_C, swap2_X_zero, swap2_X_one,
          mul_zero, sub_zero]; ring
      · simp only [canonR0_def, add_zero, zero_add]
        have h1 : divDiff2 (C (b - c - e) * X 0 : MvPolynomial (Fin 2) K) = C (b - c - e) := by
          rw [divDiff2_eq_iff]; simp only [map_mul, swap2_C, swap2_X_zero]; ring
        have h2 : divDiff2 (C a * X 0 * X 1 + C (b - e) * X 0 + C c * X 1 + C d :
            MvPolynomial (Fin 2) K) = C (b - c - e) := by
          rw [divDiff2_eq_iff]
          simp only [map_add, map_mul, map_sub, swap2_C, swap2_X_zero, swap2_X_one]; ring
        rw [h1, h2]
    by_cases he0 : e = 0
    · right; refine ⟨a, b, c, d, hne, hadbc, fun i ↦ Or.inl ?_⟩
      obtain ⟨h1, h2, h3⟩ := hthird i; simpa [he0] using And.intro h1 (And.intro h2 h3)
    · by_cases hebc : e = b - c
      · right; refine ⟨a, b, c, d, hne, hadbc, fun i ↦ Or.inr (Or.inl ?_)⟩
        obtain ⟨h1, h2, h3⟩ := hthird i
        exact ⟨by rw [h1, hebc, sub_sub_cancel], hebc ▸ h2, h3⟩
      · left; exact ⟨a, b, c, d, e, hne, hadbc, he0, hebc, hthird⟩

end LessEltsAndIntro

end Papers.arxiv_2404_19395
