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

public import PaperLib.AlgebraicGeometry.EllipticCurve.ShortTwist
public import PaperLib.NumberTheory.ArithmeticFunction.PowerFree
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2411_13526.CMRepresentatives

import PaperLib.NumberTheory.ClassNumberOne.RationalCM
import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Twist Families $\mathcal{ET}_j$, $\mathcal{ET}^{\mathrm{cm}}$, Asymptotics, and Enumeration

Formalizes Sections 3–5 of Adrian Barquero-Sanchez and Jimmy Calvo-Monge, *The density and
distribution of CM elliptic curves over $\mathbb{Q}$* (`arXiv:2411.13526`,
`Densities.tex`, lines 940–1284).

## Main declarations
- **Section 3**: `pointedTwistEquivQuotientPow`, `pointedTwistShortEquiv`, `shortTwist_equations`,
  `ellipticIsoQuotientEquivSilvermanTwist`, `existsUnique_isKFree_int_coset`,
  `quotientPowEquivIsKFreeInt`, `quotientPowEquivNonzeroIntPowCosets`,
  `shortEquationHeight_shortTwist_eq`, `cast_shortEquationHeight_shortTwist`.
- **Section 4**: `twistShortCurvesOfJ`, `twistShortCurvesOfJLe`, `cmTwistShortCurves`,
  `cmTwistShortCurvesLe`, `existsUnique_twistShortCurvesOfJ_variableChange`,
  `existsUnique_cmTwistShortCurves_variableChange`, `twistMainConst`, `ncard_twistShortCurvesOfJLe`,
  `isBigO_twistShortCurvesOfJLe_ncard_sub`, `isBigO_cmTwistShortCurvesLe_ncard_sub`,
  `hasNaturalDensityIn_cmTwistShortCurvesLe_zero`.
- **Section 5**: `curveDisc`, `curveNaiveHeight`, `primeCondition`, `getDistributionFamilyE`,
  `getDistributionFamilyE_eq_ncard`, `isKPowerFree`, `getPowerFreeIntegers`,
  `getDistributionFamilyET`, `getDistributionFamilyET_eq_ncard`.

## Source correspondence
Proposition 3.1 (`\label{prop:twist-equations}`), Corollary 3.2 (`\label{cor:corollary_silverman}`),
Lemma 3.3 (`\label{lem:quotient_to_integers_lemma}`, `\label{eqn:n-th-power-quotient-bijection}`),
Lemma 3.4 (`\label{lem:naive_height_twist}`), $\mathcal{ET}_j$ & $\mathcal{ET}^{\mathrm{cm}}$
(`\label{eq:e_dk_f_family_definition}`), Theorem 4.4
(`\label{thm:cm-elliptic-curves-asymptotic-twist-count}`), Theorem 4.7
(`\label{theo:distribution_of_cm_elliptic_curves_with_twists}`), Algorithms 1 & 2
(`\label{algo:get_dist_E}`, `\label{algo:get_dist_ET}`).

## Formalization notes
None.
-/

public section
namespace Papers.arxiv_2411_13526
open WeierstrassCurve
open scoped Asymptotics

/-! ### Twists, coset representatives, and naive height -/

/-- Canonical bijection `PointedTwist E (SeparableClosure K) ≃ Kˣ / (Kˣ)^{n(j(E))}` over a field
`K` with `2 ≠ 0` and `3 ≠ 0`. -/
noncomputable def pointedTwistEquivQuotientPow {K : Type*} [Field K] (E : WeierstrassCurve K)
    [E.IsElliptic] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    PointedTwist E (SeparableClosure K) ≃ (Kˣ ⧸ MonoidHom.range (powMonoidHom (twistDegree E.j))) :=
  WeierstrassCurve.pointedTwistEquivQuotientPow E h2 h3
theorem pointedTwistEquivQuotientPow_def {K : Type*} [Field K] (E : WeierstrassCurve K)
    [E.IsElliptic] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : pointedTwistEquivQuotientPow E h2 h3 =
      WeierstrassCurve.pointedTwistEquivQuotientPow E h2 h3 := by rfl
/-- Explicit pointed-twist parametrization `D ↦ E_D` for an elliptic curve in short normal form. -/
noncomputable def pointedTwistShortEquiv {K : Type*} [Field K] (E : WeierstrassCurve K)
    [E.IsShortNF] [E.IsElliptic] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    (Kˣ ⧸ MonoidHom.range (powMonoidHom (twistDegree E.j))) ≃ PointedTwist E (SeparableClosure K) :=
  WeierstrassCurve.pointedTwistShortEquiv E h2 h3
theorem pointedTwistShortEquiv_def {K : Type*} [Field K] (E : WeierstrassCurve K) [E.IsShortNF]
    [E.IsElliptic] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    pointedTwistShortEquiv E h2 h3 = WeierstrassCurve.pointedTwistShortEquiv E h2 h3 := by rfl
theorem pointedTwistShortEquiv_mk {K : Type*} [Field K] (E : WeierstrassCurve K) [E.IsShortNF]
    [E.IsElliptic] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (D : Kˣ) :
    pointedTwistShortEquiv E h2 h3 (QuotientGroup.mk D) = shortPointedTwist E h2 h3 D :=
  WeierstrassCurve.pointedTwistShortEquiv_mk E h2 h3 D
/-- Explicit short Weierstrass equations of $E_D$ according to whether $j(E) \notin \{0, 1728\}$,
$j(E) = 1728$, or $j(E) = 0$. -/
theorem shortTwist_equations {K : Type*} [Field K] (E : WeierstrassCurve K) [E.IsShortNF]
    [E.IsElliptic] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (D : K) :
    (E.j ≠ 0 → E.j ≠ 1728 → E.shortTwist D = shortCurve (D ^ 2 * E.a₄) (D ^ 3 * E.a₆)) ∧
      (E.j = 1728 → E.shortTwist D = shortCurve (D * E.a₄) 0) ∧
      (E.j = 0 → E.shortTwist D = shortCurve 0 (D * E.a₆)) :=
  ⟨fun hj0 hj1728 ↦ E.shortTwist_of_j_ne h2 h3 hj0 hj1728 D,
    fun hj1728 ↦ E.shortTwist_of_j_eq_1728 h2 h3 hj1728 D,
    fun hj0 ↦ E.shortTwist_of_j_eq_zero h2 h3 hj0 D⟩
/-- Bijection between $K$-isomorphism classes of elliptic Weierstrass curves and
`Quotient (silvermanTwistSetoid K)` over a field `K` with `2 ≠ 0` and `3 ≠ 0`. -/
noncomputable def ellipticIsoQuotientEquivSilvermanTwist {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    Quotient (ellipticIsoSetoid K) ≃ Quotient (silvermanTwistSetoid K) :=
  WeierstrassCurve.ellipticIsoQuotientEquivSilvermanTwistQuotient h2 h3
theorem ellipticIsoQuotientEquivSilvermanTwist_def {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : ellipticIsoQuotientEquivSilvermanTwist h2 h3 =
      WeierstrassCurve.ellipticIsoQuotientEquivSilvermanTwistQuotient h2 h3 := by rfl
/-- Bijection between $\mathbb{Q}$-isomorphism classes of elliptic Weierstrass curves and
`Quotient (silvermanTwistSetoid ℚ)`. -/
noncomputable def ellipticIsoQuotientEquivSilvermanTwistRat :
    Quotient (ellipticIsoSetoid ℚ) ≃ Quotient (silvermanTwistSetoid ℚ) :=
  ellipticIsoQuotientEquivSilvermanTwist (by norm_num) (by norm_num)
theorem ellipticIsoQuotientEquivSilvermanTwistRat_def : ellipticIsoQuotientEquivSilvermanTwistRat =
    ellipticIsoQuotientEquivSilvermanTwist (by norm_num) (by norm_num) := by rfl
/-- Unique $n$-th power-free integer coset representative in
$\mathbb{Q}^\times / (\mathbb{Q}^\times)^n$ for even $n \ge 1$. -/
theorem existsUnique_isKFree_int_coset {n : ℕ} (hn : 1 ≤ n) (heven : Even n) (r : ℚˣ) :
    ∃! z : ℤ, ∃ hz : Int.IsKFree n z, QuotientGroup.mk (s := MonoidHom.range (powMonoidHom n))
      (Units.mk0 (z : ℚ) (Int.cast_ne_zero.mpr hz.ne_zero)) = QuotientGroup.mk r :=
  Rat.existsUnique_isKFree_int_coset hn heven r
/-- Bijection from $\mathbb{Q}^\times / (\mathbb{Q}^\times)^n$ to $n$-free integers for even
$n \ge 1$. -/
noncomputable def quotientPowEquivIsKFreeInt {n : ℕ} (hn : 1 ≤ n) (heven : Even n) :
    (ℚˣ ⧸ MonoidHom.range (powMonoidHom n)) ≃ {z : ℤ // Int.IsKFree n z} :=
  Rat.quotientPowEquivIsKFreeInt hn heven
theorem quotientPowEquivIsKFreeInt_def {n : ℕ} (hn : 1 ≤ n) (heven : Even n) :
    quotientPowEquivIsKFreeInt hn heven = Rat.quotientPowEquivIsKFreeInt hn heven := by rfl
@[simp] theorem quotientPowEquivIsKFreeInt_symm_apply {n : ℕ} (hn : 1 ≤ n) (heven : Even n)
    (z : {z : ℤ // Int.IsKFree n z}) :
    (quotientPowEquivIsKFreeInt hn heven).symm z =
      QuotientGroup.mk (s := MonoidHom.range (powMonoidHom n))
        (Units.mk0 (z.1 : ℚ) (Int.cast_ne_zero.mpr z.2.ne_zero)) := by
  rw [quotientPowEquivIsKFreeInt_def, Rat.quotientPowEquivIsKFreeInt_symm_apply]
/-- The set of cosets in $\mathbb{Q}^\times / (\mathbb{Q}^\times)^n$ represented by nonzero
integers. -/
def nonzeroIntPowCosets (n : ℕ) : Set (ℚˣ ⧸ MonoidHom.range (powMonoidHom n)) :=
  {c | ∃ (z : ℤ) (hz : z ≠ 0), QuotientGroup.mk (Units.mk0 (z : ℚ) (Int.cast_ne_zero.mpr hz)) = c}
theorem nonzeroIntPowCosets_def (n : ℕ) : nonzeroIntPowCosets n = {c | ∃ (z : ℤ) (hz : z ≠ 0),
    QuotientGroup.mk (Units.mk0 (z : ℚ) (Int.cast_ne_zero.mpr hz)) = c} := by rfl
@[simp, grind =] theorem mem_nonzeroIntPowCosets_iff {n : ℕ}
    {c : ℚˣ ⧸ MonoidHom.range (powMonoidHom n)} : c ∈ nonzeroIntPowCosets n ↔
      ∃ (z : ℤ) (hz : z ≠ 0), QuotientGroup.mk (Units.mk0 (z : ℚ) (Int.cast_ne_zero.mpr hz)) = c :=
  by rfl
/-- Every coset in $\mathbb{Q}^\times / (\mathbb{Q}^\times)^n$ ($n \ge 1$) contains $a b^{n-1}$. -/
theorem nonzeroIntPowCosets_eq_univ {n : ℕ} (hn : 1 ≤ n) : nonzeroIntPowCosets n = Set.univ := by
  ext c; simp only [mem_nonzeroIntPowCosets_iff, Set.mem_univ, iff_true]
  induction c using QuotientGroup.induction_on with | H r =>
  have hr0 : (r : ℚ) ≠ 0 := Units.ne_zero r
  have hz : (r : ℚ).num * ((r : ℚ).den : ℤ) ^ (n - 1) ≠ 0 :=
    mul_ne_zero (Rat.num_ne_zero.mpr hr0) (pow_ne_zero _ (Nat.cast_ne_zero.mpr (r : ℚ).den_pos.ne'))
  refine ⟨_, hz, QuotientGroup.eq_iff_div_mem.mpr
    ⟨Units.mk0 ((r : ℚ).den : ℚ) (Nat.cast_ne_zero.mpr (r : ℚ).den_pos.ne'), ?_⟩⟩
  rw [powMonoidHom_apply]; ext
  simp only [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, Units.val_mk0, Int.cast_mul,
    Int.cast_pow, Int.cast_natCast]
  rw [eq_div_iff hr0, mul_comm _ (r : ℚ)]
  conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one, ← mul_assoc, Rat.mul_den_eq_num]
/-- Bijection sending $r \cdot (\mathbb{Q}^\times)^n \mapsto z_r \cdot (\mathbb{Q}^\times)^n$ via
the unique $n$-free integer representative $z_r$. -/
noncomputable def quotientPowEquivNonzeroIntPowCosets {n : ℕ} (hn : 1 ≤ n) (heven : Even n) :
    (ℚˣ ⧸ MonoidHom.range (powMonoidHom n)) ≃ nonzeroIntPowCosets n where
  toFun c := ⟨QuotientGroup.mk (Units.mk0 ((quotientPowEquivIsKFreeInt hn heven c).1 : ℚ)
      (Int.cast_ne_zero.mpr (quotientPowEquivIsKFreeInt hn heven c).2.ne_zero)),
    mem_nonzeroIntPowCosets_iff.mpr ⟨(quotientPowEquivIsKFreeInt hn heven c).1,
      (quotientPowEquivIsKFreeInt hn heven c).2.ne_zero, rfl⟩⟩
  invFun := Subtype.val
  left_inv c := by
    simp only [quotientPowEquivIsKFreeInt_def, ← Rat.quotientPowEquivIsKFreeInt_symm_apply hn heven]
    exact (Rat.quotientPowEquivIsKFreeInt hn heven).symm_apply_apply c
  right_inv x := Subtype.ext <| by
    simp only [quotientPowEquivIsKFreeInt_def, ← Rat.quotientPowEquivIsKFreeInt_symm_apply hn heven]
    exact (Rat.quotientPowEquivIsKFreeInt hn heven).symm_apply_apply x.1
theorem quotientPowEquivNonzeroIntPowCosets_toFun {n : ℕ} (hn : 1 ≤ n) (heven : Even n) :
    (quotientPowEquivNonzeroIntPowCosets hn heven).toFun = fun c ↦
      ⟨QuotientGroup.mk (Units.mk0 ((quotientPowEquivIsKFreeInt hn heven c).1 : ℚ)
          (Int.cast_ne_zero.mpr (quotientPowEquivIsKFreeInt hn heven c).2.ne_zero)),
        mem_nonzeroIntPowCosets_iff.mpr ⟨(quotientPowEquivIsKFreeInt hn heven c).1,
          (quotientPowEquivIsKFreeInt hn heven c).2.ne_zero, rfl⟩⟩ := by rfl
@[simp] theorem quotientPowEquivNonzeroIntPowCosets_apply {n : ℕ} (hn : 1 ≤ n) (heven : Even n)
    (c : ℚˣ ⧸ (powMonoidHom n : ℚˣ →* ℚˣ).range) :
    (quotientPowEquivNonzeroIntPowCosets hn heven c).1 =
      QuotientGroup.mk (s := MonoidHom.range (powMonoidHom n))
        (Units.mk0 ((quotientPowEquivIsKFreeInt hn heven c).1 : ℚ)
          (Int.cast_ne_zero.mpr (quotientPowEquivIsKFreeInt hn heven c).2.ne_zero)) := by
  rfl
@[simp] theorem quotientPowEquivNonzeroIntPowCosets_symm_apply {n : ℕ} (hn : 1 ≤ n) (heven : Even n)
    (x : nonzeroIntPowCosets n) :
    (quotientPowEquivNonzeroIntPowCosets hn heven).symm x = x.1 := by rfl

/-- Naive-height scaling $h^{\mathrm{naive}}(W_D) = |D|^{m(j(W_{\mathbb{Q}}))}
h^{\mathrm{naive}}(W)$ for integral twists. -/
theorem shortEquationHeight_shortTwist_eq (W : WeierstrassCurve ℤ) [W.IsShortNF]
    [(W.baseChange ℚ).IsElliptic] (D : ℤ) : (W.shortTwist D).shortEquationHeight =
      D.natAbs ^ twistHeightExp (W.baseChange ℚ).j * W.shortEquationHeight :=
  WeierstrassCurve.shortEquationHeight_shortTwist W D
private lemma cast_natAbs_eq_abs_real (D : ℤ) : (D.natAbs : ℝ) = |(D : ℝ)| := by
  have hnn : (0 : ℝ) ≤ (D.natAbs : ℝ) := Nat.cast_nonneg D.natAbs
  rcases Int.natAbs_eq D with h | h
  · rw [show (D : ℝ) = (D.natAbs : ℝ) by simpa using congrArg (Int.cast (R := ℝ)) h,
      abs_of_nonneg hnn]
  · rw [show (D : ℝ) = -(D.natAbs : ℝ) by simpa using congrArg (Int.cast (R := ℝ)) h, abs_neg,
      abs_of_nonneg hnn]
/-- Real-cast form of `shortEquationHeight_shortTwist_eq`. -/
theorem cast_shortEquationHeight_shortTwist (W : WeierstrassCurve ℤ) [W.IsShortNF]
    [(W.baseChange ℚ).IsElliptic] (D : ℤ) : ((W.shortTwist D).shortEquationHeight : ℝ) =
      |(D : ℝ)| ^ twistHeightExp (W.baseChange ℚ).j * (W.shortEquationHeight : ℝ) := by
  rw [shortEquationHeight_shortTwist_eq, Nat.cast_mul, Nat.cast_pow, cast_natAbs_eq_abs_real]

/-! ### Twist families $\mathcal{ET}_j$ and $\mathcal{ET}^{\mathrm{cm}}$ -/

/-- The fixed-$j$ twist family $\mathcal{ET}_j = \{W_D \mid D \text{ is } n(j)\text{-free}\}$. -/
def twistShortCurvesOfJ (W : WeierstrassCurve ℤ) (j : ℚ) : Set (WeierstrassCurve ℤ) :=
  {W' | ∃ D : ℤ, Int.IsKFree (twistDegree j) D ∧ W.shortTwist D = W'}
theorem twistShortCurvesOfJ_def (W : WeierstrassCurve ℤ) (j : ℚ) : twistShortCurvesOfJ W j =
    {W' | ∃ D : ℤ, Int.IsKFree (twistDegree j) D ∧ W.shortTwist D = W'} := by rfl
@[simp, grind =] theorem mem_twistShortCurvesOfJ_iff {W W' : WeierstrassCurve ℤ} {j : ℚ} :
    W' ∈ twistShortCurvesOfJ W j ↔
      ∃ D : ℤ, Int.IsKFree (twistDegree j) D ∧ W.shortTwist D = W' := by rfl
/-- The height-bounded fixed-$j$ twist family $\mathcal{ET}_j(X)$. -/
def twistShortCurvesOfJLe (W : WeierstrassCurve ℤ) (j : ℚ) (X : ℝ) : Set (WeierstrassCurve ℤ) :=
  {W' ∈ twistShortCurvesOfJ W j | (W'.shortEquationHeight : ℝ) ≤ X}
theorem twistShortCurvesOfJLe_def (W : WeierstrassCurve ℤ) (j : ℚ) (X : ℝ) :
    twistShortCurvesOfJLe W j X =
      {W' ∈ twistShortCurvesOfJ W j | (W'.shortEquationHeight : ℝ) ≤ X} := by rfl
@[simp, grind =] theorem mem_twistShortCurvesOfJLe_iff {W W' : WeierstrassCurve ℤ} {j : ℚ} {X : ℝ} :
    W' ∈ twistShortCurvesOfJLe W j X ↔
      W' ∈ twistShortCurvesOfJ W j ∧ (W'.shortEquationHeight : ℝ) ≤ X := by rfl
/-- The full CM twist family $\mathcal{ET}^{\mathrm{cm}} = \bigcup_{j \in \mathcal{J}^{\mathrm{cm}}}
\mathcal{ET}_j$. -/
def cmTwistShortCurves (E : ℚ → WeierstrassCurve ℤ) : Set (WeierstrassCurve ℤ) :=
  ⋃ j ∈ cmJInvariants, twistShortCurvesOfJ (E j) j
theorem cmTwistShortCurves_def (E : ℚ → WeierstrassCurve ℤ) :
    cmTwistShortCurves E = ⋃ j ∈ cmJInvariants, twistShortCurvesOfJ (E j) j := by rfl
@[simp, grind =] theorem mem_cmTwistShortCurves_iff {E : ℚ → WeierstrassCurve ℤ}
    {W' : WeierstrassCurve ℤ} :
    W' ∈ cmTwistShortCurves E ↔ ∃ j ∈ cmJInvariants, W' ∈ twistShortCurvesOfJ (E j) j := by
  simp [cmTwistShortCurves_def]
/-- The height-bounded CM twist family $\mathcal{ET}^{\mathrm{cm}}(X)$. -/
def cmTwistShortCurvesLe (E : ℚ → WeierstrassCurve ℤ) (X : ℝ) : Set (WeierstrassCurve ℤ) :=
  {W' ∈ cmTwistShortCurves E | (W'.shortEquationHeight : ℝ) ≤ X}
theorem cmTwistShortCurvesLe_def (E : ℚ → WeierstrassCurve ℤ) (X : ℝ) : cmTwistShortCurvesLe E X =
    {W' ∈ cmTwistShortCurves E | (W'.shortEquationHeight : ℝ) ≤ X} := by rfl
@[simp, grind =] theorem mem_cmTwistShortCurvesLe_iff {E : ℚ → WeierstrassCurve ℤ} {X : ℝ}
    {W' : WeierstrassCurve ℤ} : W' ∈ cmTwistShortCurvesLe E X ↔
      W' ∈ cmTwistShortCurves E ∧ (W'.shortEquationHeight : ℝ) ≤ X := by rfl

private lemma baseChange_rat_shortTwist (W : WeierstrassCurve ℤ) (D : ℤ) :
    (W.shortTwist D).baseChange ℚ = (W.baseChange ℚ).shortTwist (D : ℚ) := by
  rw [WeierstrassCurve.baseChange_shortTwist (FaithfulSMul.algebraMap_injective ℤ ℚ) W D,
    eq_intCast]
/-- Every curve in `twistShortCurvesOfJ W j` is in short Weierstrass normal form. -/
theorem isShortNF_of_mem_twistShortCurvesOfJ {W W' : WeierstrassCurve ℤ} {j : ℚ}
    (hW' : W' ∈ twistShortCurvesOfJ W j) : W'.IsShortNF := by
  obtain ⟨D, -, rfl⟩ := mem_twistShortCurvesOfJ_iff.mp hW'; infer_instance
/-- Decomposition $\mathcal{ET}^{\mathrm{cm}}(X) = \bigcup_{j \in \mathcal{J}^{\mathrm{cm}}}
\mathcal{ET}_j(X)$. -/
theorem cmTwistShortCurvesLe_eq_biUnion (E : ℚ → WeierstrassCurve ℤ) (X : ℝ) :
    cmTwistShortCurvesLe E X = ⋃ j ∈ cmJInvariants, twistShortCurvesOfJLe (E j) j X := by
  ext W'; rw [mem_cmTwistShortCurvesLe_iff, cmTwistShortCurves_def]
  simp only [Set.mem_iUnion, mem_twistShortCurvesOfJLe_iff]
  exact ⟨fun ⟨⟨j, hj, hW⟩, hle⟩ ↦ ⟨j, hj, hW, hle⟩, fun ⟨j, hj, hW, hle⟩ ↦ ⟨⟨j, hj, hW⟩, hle⟩⟩
/-- Every bounded twist family $\mathcal{ET}_j(X)$ is finite. -/
theorem finite_twistShortCurvesOfJLe (W : WeierstrassCurve ℤ) (j : ℚ) (X : ℝ) :
    (twistShortCurvesOfJLe W j X).Finite :=
  (finite_shortEquations_bounded_height ⌊max X 0⌋₊).subset fun W' hW' ↦
    ⟨isShortNF_of_mem_twistShortCurvesOfJ (mem_twistShortCurvesOfJLe_iff.mp hW').1,
      W'.shortEquationHeight_def ▸
        Nat.le_floor ((mem_twistShortCurvesOfJLe_iff.mp hW').2.trans (le_max_left X 0))⟩
/-- Every bounded CM twist family $\mathcal{ET}^{\mathrm{cm}}(X)$ is finite. -/
theorem finite_cmTwistShortCurvesLe (E : ℚ → WeierstrassCurve ℤ) (X : ℝ) :
    (cmTwistShortCurvesLe E X).Finite := by
  rw [cmTwistShortCurvesLe_eq_biUnion]
  exact cmJInvariants.finite_toSet.biUnion fun j _ ↦ finite_twistShortCurvesOfJLe (E j) j X

/-- Leading constant $C(j) := \frac{2}{\zeta(n(j))} (1 / h^{\mathrm{naive}}(E^j))^{1 / m(j)}$. -/
noncomputable def twistMainConst (W : WeierstrassCurve ℤ) (j : ℚ) : ℝ :=
  (2 / (riemannZeta (twistDegree j)).re) *
    (1 / (W.shortEquationHeight : ℝ)) ^ (1 / (twistHeightExp j : ℝ))
theorem twistMainConst_def (W : WeierstrassCurve ℤ) (j : ℚ) : twistMainConst W j =
    (2 / (riemannZeta (twistDegree j)).re) *
      (1 / (W.shortEquationHeight : ℝ)) ^ (1 / (twistHeightExp j : ℝ)) := by rfl

private lemma one_le_riemannZeta_re_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ (riemannZeta (k : ℂ)).re := by
  have h1 : 1 < (k : ℝ) := by exact_mod_cast hk
  have hhas := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re h1
  have hle := hhas.summable.le_tsum 0 fun _ _ ↦ by positivity
  rw [hhas.tsum_eq] at hle; simpa [Complex.ofReal_natCast] using hle
private lemma four_le_shortEquationHeight_of_isShortNF (W : WeierstrassCurve ℤ) [W.IsShortNF]
    [(W.baseChange ℚ).IsElliptic] : 4 ≤ W.shortEquationHeight := by
  have hΔ := (isElliptic_baseChange_rat_iff_of_isShortNF W).mp inferInstance
  have hne : W.a₄ ≠ 0 ∨ W.a₆ ≠ 0 := by
    by_contra h0; push Not at h0; rw [h0.1, h0.2] at hΔ; norm_num at hΔ
  rw [W.shortEquationHeight_def]; rcases hne with ha₄ | ha₆
  · have h1 : 1 ≤ W.a₄.natAbs := Int.natAbs_pos.mpr ha₄; have := one_le_pow₀ (n := 3) h1; omega
  · have h1 : 1 ≤ W.a₆.natAbs := Int.natAbs_pos.mpr ha₆; have := one_le_pow₀ (n := 2) h1; omega

section FixedJ
variable {W : WeierstrassCurve ℤ} {j : ℚ} [W.IsShortNF] [(W.baseChange ℚ).IsElliptic]

/-- Every curve in `twistShortCurvesOfJ W j` has elliptic rational base change. -/
theorem isElliptic_baseChange_of_mem_twistShortCurvesOfJ {W' : WeierstrassCurve ℤ}
    (hW' : W' ∈ twistShortCurvesOfJ W j) : (W'.baseChange ℚ).IsElliptic := by
  obtain ⟨D, hD, rfl⟩ := mem_twistShortCurvesOfJ_iff.mp hW'; rw [baseChange_rat_shortTwist]
  exact (W.baseChange ℚ).isElliptic_shortTwist (Int.cast_ne_zero.mpr hD.ne_zero)
/-- Every curve in `twistShortCurvesOfJ W j` has rational $j$-invariant equal to $j$. -/
theorem j_baseChange_of_mem_twistShortCurvesOfJ {W' : WeierstrassCurve ℤ}
    (hj : (W.baseChange ℚ).j = j) (hW' : W' ∈ twistShortCurvesOfJ W j) :
    @WeierstrassCurve.j ℚ _ (W'.baseChange ℚ)
      (isElliptic_baseChange_of_mem_twistShortCurvesOfJ hW') = j := by
  obtain ⟨D, hD, rfl⟩ := mem_twistShortCurvesOfJ_iff.mp hW'
  have hDQ : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD.ne_zero
  let _ := isElliptic_baseChange_of_mem_twistShortCurvesOfJ hW'
  have h1 : ((W.shortTwist D).baseChange ℚ).j =
      @WeierstrassCurve.j ℚ _ ((W.baseChange ℚ).shortTwist (D : ℚ))
        ((W.baseChange ℚ).isElliptic_shortTwist hDQ) := by
    have := baseChange_rat_shortTwist W D; congr! 1
  exact h1.trans (((W.baseChange ℚ).j_shortTwist_of_ne_zero hDQ).trans hj)

/-- Every elliptic curve $E' / \mathbb{Q}$ with $j(E') = j$ is $\mathbb{Q}$-isomorphic to a unique
curve in $\mathcal{ET}_j$. -/
theorem existsUnique_twistShortCurvesOfJ_variableChange (hj : (W.baseChange ℚ).j = j)
    (E' : WeierstrassCurve ℚ) [E'.IsElliptic] (hj' : E'.j = j) : ∃! W' : WeierstrassCurve ℤ,
      W' ∈ twistShortCurvesOfJ W j ∧ ∃ C : VariableChange ℚ, C • W'.baseChange ℚ = E' := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have h3 : (3 : ℚ) ≠ 0 := by norm_num
  obtain ⟨r, C₀, hC₀⟩ := exists_variableChange_shortTwist_eq_of_j_eq
    (W.baseChange ℚ) E' h2 h3 (hj'.trans hj.symm)
  obtain ⟨D₀, ⟨hD₀, hmk₀⟩, huniq⟩ := existsUnique_isKFree_int_coset
    (one_le_twistDegree j) (even_twistDegree j) r
  let u₀ : ℚˣ := Units.mk0 (D₀ : ℚ) (Int.cast_ne_zero.mpr hD₀.ne_zero)
  obtain ⟨C₁, hC₁⟩ := (exists_variableChange_shortTwist_eq_iff (W.baseChange ℚ) h2 h3 u₀ r).mpr
    (hj.symm ▸ QuotientGroup.eq_iff_div_mem.mp hmk₀)
  refine ⟨W.shortTwist D₀, ⟨mem_twistShortCurvesOfJ_iff.mpr ⟨D₀, hD₀, rfl⟩, C₀ * C₁, ?_⟩, ?_⟩
  · rw [mul_smul, baseChange_rat_shortTwist, show (D₀ : ℚ) = (u₀ : ℚ) from rfl, hC₁, hC₀]
  · rintro W₁ ⟨hW₁, C₂, hC₂⟩; obtain ⟨D₁, hD₁, rfl⟩ := mem_twistShortCurvesOfJ_iff.mp hW₁
    let u₁ : ℚˣ := Units.mk0 (D₁ : ℚ) (Int.cast_ne_zero.mpr hD₁.ne_zero)
    have hiso : (C₀⁻¹ * C₂) • (W.baseChange ℚ).shortTwist (u₁ : ℚ) =
        (W.baseChange ℚ).shortTwist (r : ℚ) := by
      rw [mul_smul, show (u₁ : ℚ) = (D₁ : ℚ) from rfl, ← baseChange_rat_shortTwist, hC₂, ← hC₀,
        inv_smul_smul]
    exact congrArg W.shortTwist <| huniq D₁ ⟨hD₁, QuotientGroup.eq_iff_div_mem.mpr <|
      hj ▸ (exists_variableChange_shortTwist_eq_iff (W.baseChange ℚ) h2 h3 u₁ r).mp
        ⟨C₀⁻¹ * C₂, hiso⟩⟩

/-- Strict positivity of `twistMainConst W j` when $W$ is short and $W_{\mathbb{Q}}$ is elliptic. -/
theorem twistMainConst_pos (j : ℚ) : 0 < twistMainConst W j := by
  rw [twistMainConst_def]; have hzeta := one_le_riemannZeta_re_of_two_le (two_le_twistDegree j)
  have hH : (4 : ℝ) ≤ (W.shortEquationHeight : ℝ) := by
    exact_mod_cast four_le_shortEquationHeight_of_isShortNF W
  have : 0 < (riemannZeta (twistDegree j : ℂ)).re := by linarith
  have : 0 < (W.shortEquationHeight : ℝ) := by linarith
  positivity

/-- Exact twist-family cardinality `#\mathcal{ET}_j(X) =
2 Q_{n(j)}((1 / h^{\mathrm{naive}}(W))^{1/m(j)} X^{1/m(j)})` for $X \ge 0$. -/
theorem ncard_twistShortCurvesOfJLe {X : ℝ} (hj : (W.baseChange ℚ).j = j) (hX : 0 ≤ X) :
    (twistShortCurvesOfJLe W j X).ncard = 2 * Nat.kFreeCount (twistDegree j)
      ((1 / (W.shortEquationHeight : ℝ)) ^ (1 / (twistHeightExp j : ℝ)) *
        X ^ (1 / (twistHeightExp j : ℝ))) := by
  set m : ℕ := twistHeightExp j
  set B : ℝ := (1 / (W.shortEquationHeight : ℝ)) ^ (1 / (m : ℝ)) * X ^ (1 / (m : ℝ))
  have hm2 : 2 ≤ m := two_le_twistHeightExp j
  have hH4 : (4 : ℝ) ≤ (W.shortEquationHeight : ℝ) := by
    exact_mod_cast four_le_shortEquationHeight_of_isShortNF W
  have hH_pos : 0 < (W.shortEquationHeight : ℝ) := by linarith
  have hBm : B ^ m = X / (W.shortEquationHeight : ℝ) := by
    dsimp only [B]; rw [← Real.mul_rpow (by positivity) hX, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)),
      Real.rpow_one, one_div_mul_eq_div]
  have hiff : ∀ D : ℤ, ((W.shortTwist D).shortEquationHeight : ℝ) ≤ X ↔ |(D : ℝ)| ≤ B := fun D ↦ by
    rw [cast_shortEquationHeight_shortTwist W D, hj, show twistHeightExp j = m from rfl,
      ← le_div_iff₀ hH_pos, ← hBm,
      pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity : 0 ≤ B) (by omega : m ≠ 0)]
  have himg : twistShortCurvesOfJLe W j X =
      W.shortTwist '' {D : ℤ | Int.IsKFree (twistDegree j) D ∧ |(D : ℝ)| ≤ B} := by
    ext W'; simp only [mem_twistShortCurvesOfJLe_iff, mem_twistShortCurvesOfJ_iff, Set.mem_image,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨D, hD, hW'⟩, hle⟩ ↦ ⟨D, ⟨hD, (hiff D).mp (hW' ▸ hle)⟩, hW'⟩,
      fun ⟨D, ⟨hD, hle⟩, hW'⟩ ↦ ⟨⟨D, hD, hW'⟩, hW' ▸ (hiff D).mpr hle⟩⟩
  rw [himg, Set.ncard_image_of_injective _
    (shortTwist_injective_of_isElliptic_baseChange (K := ℚ) W),
    Nat.ncard_setOf_int_isKFree_and_abs_le]
/-- Fixed-$j$ twist asymptotic `#\mathcal{ET}_j(X) = C(j) X^{1/m(j)} + O(X^{1/12})` as
$X \to \infty$. -/
theorem isBigO_twistShortCurvesOfJLe_ncard_sub (hj : (W.baseChange ℚ).j = j) :
    (fun X : ℝ ↦ ((twistShortCurvesOfJLe W j X).ncard : ℝ) -
      twistMainConst W j * X ^ (1 / (twistHeightExp j : ℝ)))
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ (1 / 12 : ℝ)) := by
  set m : ℕ := twistHeightExp j; set k : ℕ := twistDegree j
  set c : ℝ := (1 / (W.shortEquationHeight : ℝ)) ^ (1 / (m : ℝ))
  refine Asymptotics.IsBigO.of_bound (6 * c ^ (1 / (k : ℝ))) ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with X hX; set Y : ℝ := c * X ^ (1 / (m : ℝ))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hX _),
    ncard_twistShortCurvesOfJLe hj hX, Nat.cast_mul, Nat.cast_ofNat, twistMainConst_def]
  have hlin : 2 * (Nat.kFreeCount k Y : ℝ) - 2 / (riemannZeta (k : ℂ)).re * c * X ^ (1 / (m : ℝ)) =
      2 * ((Nat.kFreeCount k Y : ℝ) - Y / (riemannZeta (k : ℂ)).re) := by dsimp only [Y]; ring
  rw [hlin, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hgeg := Nat.abs_kFreeCount_sub_le_three_mul (two_le_twistDegree j) (by positivity : 0 ≤ Y)
  have hpow : Y ^ (1 / (k : ℝ)) = c ^ (1 / (k : ℝ)) * X ^ (1 / 12 : ℝ) := by
    dsimp only [Y]; rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hX _), ← Real.rpow_mul hX]
    congr 2; rw [one_div_mul_one_div]
    exact congrArg (1 / ·) (by exact_mod_cast twistHeightExp_mul_twistDegree j)
  linarith [hgeg, hpow]
end FixedJ
private lemma ncard_biUnion_finset {α β : Type*} {s : Finset α} {f : α → Set β}
    (hdisj : (s : Set α).PairwiseDisjoint f) (hfin : ∀ a ∈ s, (f a).Finite) :
    (⋃ a ∈ s, f a).ncard = ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction with | empty => simp | @insert a t ha ih =>
  have ht_fin := fun x hx ↦ hfin x (Finset.mem_insert_of_mem hx)
  have hdisj_at : Disjoint (f a) (⋃ x ∈ t, f x) := Set.disjoint_iUnion₂_right.mpr fun x hx ↦
    hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hx) (fun hax ↦ ha (hax ▸ hx))
  rw [Finset.set_biUnion_insert, Set.ncard_union_eq hdisj_at
    (hfin a (Finset.mem_insert_self a t)) (t.finite_toSet.biUnion ht_fin), Finset.sum_insert ha,
    ih (hdisj.subset fun _ hx ↦ Finset.mem_insert_of_mem hx) ht_fin]
private lemma sum_cmJInvariants_twistMainConst_eq (E : ℚ → WeierstrassCurve ℤ) (X : ℝ) :
    (∑ j ∈ cmJInvariants, twistMainConst (E j) j * X ^ (1 / (twistHeightExp j : ℝ))) =
    twistMainConst (E 0) 0 * X ^ (1 / 2 : ℝ) + twistMainConst (E 1728) 1728 * X ^ (1 / 3 : ℝ) +
      (∑ j ∈ (cmJInvariants.erase 0).erase 1728, twistMainConst (E j) j) * X ^ (1 / 6 : ℝ) := by
  have h1728 : (1728 : ℚ) ∈ cmJInvariants.erase 0 :=
    Finset.mem_erase.mpr ⟨by norm_num, mem_cmJInvariants_1728⟩
  rw [← Finset.add_sum_erase _ _ zero_mem_cmJInvariants, ← Finset.add_sum_erase _ _ h1728,
    twistHeightExp_zero, twistHeightExp_1728 (by norm_num), Nat.cast_ofNat, Nat.cast_ofNat,
    Finset.sum_mul, ← add_assoc]
  congr 1; refine Finset.sum_congr rfl fun j hj_mem ↦ ?_
  rw [twistHeightExp_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hj_mem).2).1
    (Finset.mem_erase.mp hj_mem).1, Nat.cast_ofNat]
private lemma tendsto_div_rpow_half_of_isBigO {f : ℝ → ℝ} {C : ℝ} {e : ℝ} (he : e < 1 / 2)
    (hf : (fun X : ℝ ↦ f X - C * X ^ (1 / 2 : ℝ)) =O[Filter.atTop] (fun X : ℝ ↦ X ^ e)) :
    Filter.Tendsto (fun X : ℝ ↦ f X / X ^ (1 / 2 : ℝ)) Filter.atTop (nhds C) := by
  obtain ⟨M, hM⟩ := hf.bound
  have herr : Filter.Tendsto (fun X : ℝ ↦ (f X - C * X ^ (1 / 2 : ℝ)) / X ^ (1 / 2 : ℝ))
      Filter.atTop (nhds 0) := by
    have hlim : Filter.Tendsto (fun X : ℝ ↦ M * X ^ (-(1 / 2 - e))) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by linarith : 0 < 1 / 2 - e)).const_mul M
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hM, Filter.eventually_gt_atTop (0 : ℝ)] with X hX hXpos
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _)] at hX
    rw [norm_div, Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _),
      div_le_iff₀ (Real.rpow_pos_of_pos hXpos _), mul_assoc, ← Real.rpow_add hXpos]
    convert hX using 3; ring
  have hadd := herr.add (tendsto_const_nhds (x := C))
  rw [zero_add] at hadd; refine hadd.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X hX
  rw [sub_div, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hX _).ne', sub_add_cancel]

/-- Nonemptiness of $\mathcal{ET}^{\mathrm{cm}}(X)$ for $X \ge h^{\mathrm{naive}}(E^0)$. -/
theorem nonempty_cmTwistShortCurvesLe {E : ℚ → WeierstrassCurve ℤ} {X : ℝ}
    (hShort0 : (E 0).IsShortNF) (hX : ((E 0).shortEquationHeight : ℝ) ≤ X) :
    (cmTwistShortCurvesLe E X).Nonempty :=
  ⟨E 0, mem_cmTwistShortCurvesLe_iff.mpr
    ⟨mem_cmTwistShortCurves_iff.mpr ⟨0, zero_mem_cmJInvariants, mem_twistShortCurvesOfJ_iff.mpr
      ⟨1, Int.isKFree_one_right (one_le_twistDegree 0), shortTwist_one (E 0)⟩⟩, hX⟩⟩
/-- Eventual finiteness and nonemptiness of $\mathcal{ET}^{\mathrm{cm}}(X)$. -/
theorem eventually_finite_and_nonempty_cmTwistShortCurvesLe {E : ℚ → WeierstrassCurve ℤ}
    (hShort : ∀ j ∈ cmJInvariants, (E j).IsShortNF) : ∀ᶠ X in Filter.atTop,
      (cmTwistShortCurvesLe E X).Finite ∧ (cmTwistShortCurvesLe E X).Nonempty := by
  filter_upwards [Filter.eventually_ge_atTop ((E 0).shortEquationHeight : ℝ)] with X hX
  exact ⟨finite_cmTwistShortCurvesLe E X,
    nonempty_cmTwistShortCurvesLe (hShort 0 zero_mem_cmJInvariants) hX⟩

section CMFamily
variable {E : ℚ → WeierstrassCurve ℤ} (hShort : ∀ j ∈ cmJInvariants, (E j).IsShortNF)
  (hEll : ∀ j ∈ cmJInvariants, ((E j).baseChange ℚ).IsElliptic)
  (hj : ∀ (j : ℚ) (hmem : j ∈ cmJInvariants),
    @WeierstrassCurve.j ℚ _ ((E j).baseChange ℚ) (hEll j hmem) = j)
include hShort hEll hj

/-- Pairwise disjointness of $(\mathcal{ET}_j)_{j \in \mathcal{J}^{\mathrm{cm}}}$. -/
theorem pairwiseDisjoint_twistShortCurvesOfJ :
    (cmJInvariants : Set ℚ).PairwiseDisjoint (fun j ↦ twistShortCurvesOfJ (E j) j) := by
  intro j₁ hj₁ j₂ hj₂ hne; change Disjoint _ _; rw [Set.disjoint_left]; intro W' hW₁ hW₂
  let _ := hShort j₁ hj₁; let _ := hEll j₁ hj₁; let _ := hShort j₂ hj₂; let _ := hEll j₂ hj₂
  have eq₁ := j_baseChange_of_mem_twistShortCurvesOfJ (hj j₁ hj₁) hW₁
  have eq₂ := j_baseChange_of_mem_twistShortCurvesOfJ (hj j₂ hj₂) hW₂
  have heq : @WeierstrassCurve.j ℚ _ (W'.baseChange ℚ)
      (isElliptic_baseChange_of_mem_twistShortCurvesOfJ hW₁) =
    @WeierstrassCurve.j ℚ _ (W'.baseChange ℚ)
      (isElliptic_baseChange_of_mem_twistShortCurvesOfJ hW₂) := by congr! 1
  exact hne (eq₁.symm.trans (heq.trans eq₂))
/-- Pairwise disjointness of $(\mathcal{ET}_j(X))_{j \in \mathcal{J}^{\mathrm{cm}}}$. -/
theorem pairwiseDisjoint_twistShortCurvesOfJLe (X : ℝ) :
    (cmJInvariants : Set ℚ).PairwiseDisjoint (fun j ↦ twistShortCurvesOfJLe (E j) j X) :=
  fun _ hj₁ _ hj₂ hne ↦ (pairwiseDisjoint_twistShortCurvesOfJ hShort hEll hj hj₁ hj₂ hne).mono
    (fun _ h ↦ (mem_twistShortCurvesOfJLe_iff.mp h).1)
    (fun _ h ↦ (mem_twistShortCurvesOfJLe_iff.mp h).1)
/-- Exact disjoint-union count `#\mathcal{ET}^{\mathrm{cm}}(X) = \sum_j #\mathcal{ET}_j(X)`. -/
theorem ncard_cmTwistShortCurvesLe_eq_sum (X : ℝ) : (cmTwistShortCurvesLe E X).ncard =
    ∑ j ∈ cmJInvariants, (twistShortCurvesOfJLe (E j) j X).ncard := by
  rw [cmTwistShortCurvesLe_eq_biUnion]
  exact ncard_biUnion_finset (pairwiseDisjoint_twistShortCurvesOfJLe hShort hEll hj X)
    (fun j _ ↦ finite_twistShortCurvesOfJLe (E j) j X)
/-- Every CM elliptic curve $E' / \mathbb{Q}$ is $\mathbb{Q}$-isomorphic to a unique curve in
$\mathcal{ET}^{\mathrm{cm}}$. -/
theorem existsUnique_cmTwistShortCurves_variableChange (E' : WeierstrassCurve ℚ) [E'.IsElliptic]
    (hCM : E'.HasGeometricCM) : ∃! W' : WeierstrassCurve ℤ,
      W' ∈ cmTwistShortCurves E ∧ ∃ C : VariableChange ℚ, C • W'.baseChange ℚ = E' := by
  have hj_mem : E'.j ∈ cmJInvariants := cmJInvariants_eq_rationalCMJInvariants.symm ▸
    (WeierstrassCurve.hasGeometricCM_rat_iff E').mp hCM
  let _ := hShort E'.j hj_mem; let _ := hEll E'.j hj_mem
  obtain ⟨W₀, ⟨hW₀_mem, hW₀_iso⟩, hW₀_uniq⟩ :=
    existsUnique_twistShortCurvesOfJ_variableChange (hj E'.j hj_mem) E' rfl
  refine ⟨W₀, ⟨mem_cmTwistShortCurves_iff.mpr ⟨E'.j, hj_mem, hW₀_mem⟩, hW₀_iso⟩, ?_⟩
  rintro W₁ ⟨hW₁_cm, C, hC⟩; obtain ⟨j₁, hj₁_mem, hW₁_j₁⟩ := mem_cmTwistShortCurves_iff.mp hW₁_cm
  let _ := hShort j₁ hj₁_mem; let _ := hEll j₁ hj₁_mem
  let _ := isElliptic_baseChange_of_mem_twistShortCurvesOfJ hW₁_j₁
  have h2 : (C • W₁.baseChange ℚ).j = E'.j := by simp_rw [hC]
  rw [variableChange_j] at h2
  have hj₁_eq := (j_baseChange_of_mem_twistShortCurvesOfJ (hj j₁ hj₁_mem) hW₁_j₁).symm.trans h2
  subst hj₁_eq; exact hW₀_uniq W₁ ⟨hW₁_j₁, C, hC⟩
/-- Asymptotic count `#\mathcal{ET}^{\mathrm{cm}}(X) = C(0) X^{1/2} + C(1728) X^{1/3} +
(\sum_{j \ne 0, 1728} C(j)) X^{1/6} + O(X^{1/12})` as $X \to \infty$. -/
theorem isBigO_cmTwistShortCurvesLe_ncard_sub :
    (fun X : ℝ ↦ ((cmTwistShortCurvesLe E X).ncard : ℝ) -
      (twistMainConst (E 0) 0 * X ^ (1 / 2 : ℝ) + twistMainConst (E 1728) 1728 * X ^ (1 / 3 : ℝ) +
        (∑ j ∈ (cmJInvariants.erase 0).erase 1728, twistMainConst (E j) j) * X ^ (1 / 6 : ℝ)))
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ (1 / 12 : ℝ)) := by
  have hsum := Asymptotics.IsBigO.sum (s := cmJInvariants)
    (A := fun j X ↦ ((twistShortCurvesOfJLe (E j) j X).ncard : ℝ) -
      twistMainConst (E j) j * X ^ (1 / (twistHeightExp j : ℝ)))
    fun j hj_mem ↦ by
      let _ := hShort j hj_mem; let _ := hEll j hj_mem
      exact isBigO_twistShortCurvesOfJLe_ncard_sub (hj j hj_mem)
  refine hsum.congr' (Filter.Eventually.of_forall fun X ↦ ?_) Filter.EventuallyEq.rfl; dsimp only
  rw [Finset.sum_apply, Finset.sum_sub_distrib, ncard_cmTwistShortCurvesLe_eq_sum hShort hEll hj X,
    Nat.cast_sum, sum_cmJInvariants_twistMainConst_eq]
/-- Limit $\lim_{X \to \infty} \#\mathcal{ET}_0(X) / \#\mathcal{ET}^{\mathrm{cm}}(X) = 1$. -/
theorem tendsto_ncard_twistShortCurvesOfJLe_zero_div_cm : Filter.Tendsto (fun X : ℝ ↦
    ((twistShortCurvesOfJLe (E 0) 0 X).ncard : ℝ) / ((cmTwistShortCurvesLe E X).ncard : ℝ))
      Filter.atTop (nhds 1) := by
  let _ := hShort 0 zero_mem_cmJInvariants; let _ := hEll 0 zero_mem_cmJInvariants
  have hC₀_pos : 0 < twistMainConst (E 0) 0 := twistMainConst_pos 0
  have hO₀ := isBigO_twistShortCurvesOfJLe_ncard_sub (hj 0 zero_mem_cmJInvariants)
  rw [twistHeightExp_zero, Nat.cast_ofNat] at hO₀
  have hnum := tendsto_div_rpow_half_of_isBigO (by norm_num) hO₀
  have hrpow_le : ∀ {a : ℝ}, a ≤ 1 / 3 →
      (fun X : ℝ ↦ X ^ a) =O[Filter.atTop] (fun X : ℝ ↦ X ^ (1 / 3 : ℝ)) := fun ha ↦ by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with X hX
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hX ha
  have hO_cm : (fun X : ℝ ↦ ((cmTwistShortCurvesLe E X).ncard : ℝ) -
      twistMainConst (E 0) 0 * X ^ (1 / 2 : ℝ)) =O[Filter.atTop] (fun X : ℝ ↦ X ^ (1 / 3 : ℝ)) := by
    have h1 := (isBigO_cmTwistShortCurvesLe_ncard_sub hShort hEll hj).trans (hrpow_le (by norm_num))
    have h2 := (hrpow_le le_rfl).const_mul_left (twistMainConst (E 1728) 1728)
    have h3 := (hrpow_le (by norm_num : (1 / 6 : ℝ) ≤ 1 / 3)).const_mul_left
      (∑ j ∈ (cmJInvariants.erase 0).erase 1728, twistMainConst (E j) j)
    refine ((h1.add h2).add h3).congr'
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring) Filter.EventuallyEq.rfl
  have hquot := hnum.div (tendsto_div_rpow_half_of_isBigO (by norm_num) hO_cm) hC₀_pos.ne'
  rw [div_self hC₀_pos.ne'] at hquot; refine hquot.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X hX
  exact div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hX _).ne' _ _
/-- Relative natural density $1$ of $\mathcal{ET}_0$ inside $\mathcal{ET}^{\mathrm{cm}}(X)$. -/
theorem hasNaturalDensityIn_cmTwistShortCurvesLe_zero :
    HasNaturalDensityIn (cmTwistShortCurvesLe E) (twistShortCurvesOfJ (E 0) 0) 1 := by
  rw [hasNaturalDensityIn_iff]
  refine ⟨eventually_finite_and_nonempty_cmTwistShortCurvesLe hShort, ?_⟩
  have hinter : ∀ X : ℝ, cmTwistShortCurvesLe E X ∩ twistShortCurvesOfJ (E 0) 0 =
      twistShortCurvesOfJLe (E 0) 0 X := fun X ↦ by
    ext W'; rw [Set.mem_inter_iff, mem_cmTwistShortCurvesLe_iff, cmTwistShortCurves_def]
    simp only [Set.mem_iUnion, mem_twistShortCurvesOfJLe_iff]
    exact ⟨fun ⟨⟨_, hle⟩, h0⟩ ↦ ⟨h0, hle⟩,
      fun ⟨h0, hle⟩ ↦ ⟨⟨⟨0, zero_mem_cmJInvariants, h0⟩, hle⟩, h0⟩⟩
  simp_rw [hinter]; exact tendsto_ncard_twistShortCurvesOfJLe_zero_div_cm hShort hEll hj
end CMFamily

/-- Specialization of `isBigO_cmTwistShortCurvesLe_ncard_sub` to `table3Curve`. -/
theorem isBigO_cmTwistShortCurvesLe_table3Curve_ncard_sub :
    (fun X : ℝ ↦ ((cmTwistShortCurvesLe table3Curve X).ncard : ℝ) -
      (twistMainConst (table3Curve 0) 0 * X ^ (1 / 2 : ℝ) +
        twistMainConst (table3Curve 1728) 1728 * X ^ (1 / 3 : ℝ) +
        (∑ j ∈ (cmJInvariants.erase 0).erase 1728, twistMainConst (table3Curve j) j) *
          X ^ (1 / 6 : ℝ))) =O[Filter.atTop] (fun X : ℝ ↦ X ^ (1 / 12 : ℝ)) :=
  isBigO_cmTwistShortCurvesLe_ncard_sub
    (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance) (fun _ hmem ↦ j_baseChange_table3Curve hmem)
/-- Specialization of `hasNaturalDensityIn_cmTwistShortCurvesLe_zero` to `table3Curve`. -/
theorem hasNaturalDensityIn_cmTwistShortCurvesLe_table3Curve_zero :
    HasNaturalDensityIn (cmTwistShortCurvesLe table3Curve)
      (twistShortCurvesOfJ (table3Curve 0) 0) 1 :=
  hasNaturalDensityIn_cmTwistShortCurvesLe_zero
    (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance) (fun _ hmem ↦ j_baseChange_table3Curve hmem)

/-! ### Computable enumeration functions and counting equivalences -/

/-- Computable discriminant $-16 (4 a^3 + 27 b^2)$ of $E_{a, b}$. -/
def curveDisc (a b : ℤ) : ℤ := -16 * (4 * a ^ 3 + 27 * b ^ 2)
theorem curveDisc_def (a b : ℤ) : curveDisc a b = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by rfl
@[simp, grind =] theorem curveDisc_eq_Δ (a b : ℤ) : curveDisc a b = (shortCurve a b).Δ := by
  rw [curveDisc_def, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]
/-- Computable naive height $\max(4 |a|^3, 27 |b|^2)$ of $E_{a, b}$. -/
def curveNaiveHeight (a b : ℤ) : ℕ := max (4 * a.natAbs ^ 3) (27 * b.natAbs ^ 2)
theorem curveNaiveHeight_def (a b : ℤ) :
    curveNaiveHeight a b = max (4 * a.natAbs ^ 3) (27 * b.natAbs ^ 2) := by rfl
@[simp, grind =] theorem curveNaiveHeight_eq_shortEquationHeight (a b : ℤ) :
    curveNaiveHeight a b = (shortCurve a b).shortEquationHeight := by
  rw [curveNaiveHeight_def, shortEquationHeight_def, shortCurve_a₄, shortCurve_a₆]
/-- Computable Boolean test for whether $(a, b) \in \mathbb{Z}^2$ is a minimal short pair. -/
def primeCondition (a b : ℤ) : Bool := if a = 0 ∧ b = 0 then false
  else decide (∀ p ∈ Finset.Icc 2 (max a.natAbs b.natAbs), p.Prime →
    ¬ ((p : ℤ) ^ 4 ∣ a ∧ (p : ℤ) ^ 6 ∣ b))
theorem primeCondition_def (a b : ℤ) : primeCondition a b = if a = 0 ∧ b = 0 then false
    else decide (∀ p ∈ Finset.Icc 2 (max a.natAbs b.natAbs), p.Prime →
      ¬ ((p : ℤ) ^ 4 ∣ a ∧ (p : ℤ) ^ 6 ∣ b)) := by rfl
@[simp, grind =] theorem primeCondition_eq_true_iff (a b : ℤ) :
    primeCondition a b = true ↔ IsMinimalPairNF (shortCurve a b) := by
  rw [primeCondition_def, isMinimalPairNF_iff, shortCurve_a₄, shortCurve_a₆]
  simp only [instIsShortNFShortCurve, true_and]; split_ifs with hab
  · rcases hab with ⟨rfl, rfl⟩; simp only [false_iff, not_forall, Classical.not_not]
    exact ⟨2, Nat.prime_two, dvd_zero _, dvd_zero _⟩
  · rw [decide_eq_true_iff]
    refine ⟨fun h p hp ⟨h4, h6⟩ ↦ h p (Finset.mem_Icc.mpr ⟨hp.two_le, ?_⟩) hp ⟨h4, h6⟩,
      fun h p _ hp ↦ h p hp⟩
    rcases not_and_or.mp hab with ha | hb
    · exact ((Nat.le_self_pow (by decide : 4 ≠ 0) p).trans
        (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.ofNat_dvd_left.mp (by simpa using h4)))).trans
        (le_max_left _ _)
    · exact ((Nat.le_self_pow (by decide : 6 ≠ 0) p).trans
        (Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.ofNat_dvd_left.mp (by simpa using h6)))).trans
        (le_max_right _ _)
/-- Computable enumeration count of $\mathcal{E}_j(X_{\max})$ by filtering the bounded box of
short Weierstrass pairs $(a, b) \in \mathbb{Z}^2$. -/
def getDistributionFamilyE (Xmax : ℕ) (j : ℚ) : ℕ :=
  ((Finset.Icc (-((Xmax / 4 : ℕ) : ℤ)) ((Xmax / 4 : ℕ) : ℤ) ×ˢ
      Finset.Icc (-((Xmax / 27 : ℕ) : ℤ)) ((Xmax / 27 : ℕ) : ℤ)).filter fun p : ℤ × ℤ ↦
    decide (curveNaiveHeight p.1 p.2 ≤ Xmax) && decide (curveDisc p.1 p.2 ≠ 0) &&
      primeCondition p.1 p.2 &&
      decide (6912 * (p.1 : ℚ) ^ 3 / (4 * (p.1 : ℚ) ^ 3 + 27 * (p.2 : ℚ) ^ 2) = j)).card
theorem getDistributionFamilyE_def (Xmax : ℕ) (j : ℚ) : getDistributionFamilyE Xmax j =
    ((Finset.Icc (-((Xmax / 4 : ℕ) : ℤ)) ((Xmax / 4 : ℕ) : ℤ) ×ˢ
        Finset.Icc (-((Xmax / 27 : ℕ) : ℤ)) ((Xmax / 27 : ℕ) : ℤ)).filter fun p : ℤ × ℤ ↦
      decide (curveNaiveHeight p.1 p.2 ≤ Xmax) && decide (curveDisc p.1 p.2 ≠ 0) &&
        primeCondition p.1 p.2 &&
        decide (6912 * (p.1 : ℚ) ^ 3 / (4 * (p.1 : ℚ) ^ 3 + 27 * (p.2 : ℚ) ^ 2) = j)).card := by
  rfl
private lemma self_le_pow_pos (n k : ℕ) (hk : 1 ≤ k) : n ≤ n ^ k :=
  if hn : n = 0 then hn ▸ Nat.zero_le _ else Nat.le_self_pow (by omega) n
private lemma mem_Icc_of_natAbs_le {z : ℤ} {B : ℕ} (h : z.natAbs ≤ B) :
    z ∈ Finset.Icc (-(B : ℤ)) (B : ℤ) := by
  rw [Finset.mem_Icc]; rcases Int.natAbs_eq z with hz | hz <;> omega
private lemma card_filter_eq_ncard {α β : Type*} {s : Finset α} {p : α → Prop} [DecidablePred p]
    {f : α → β} (hf : Function.Injective f) {T : Set β}
    (hT : ∀ b, b ∈ T ↔ ∃ a ∈ s, p a ∧ f a = b) : (s.filter p).card = T.ncard := by
  have heq : T = (((s.filter p).map ⟨f, hf⟩ : Finset β) : Set β) := by ext b; simp [hT, and_assoc]
  rw [heq, Set.ncard_coe_finset, Finset.card_map]
/-- `getDistributionFamilyE Xmax j` equals `#\mathcal{E}_j(X_{\max})`. -/
theorem getDistributionFamilyE_eq_ncard (Xmax : ℕ) (j : ℚ) :
    getDistributionFamilyE Xmax j = (minimalShortCurvesOfJLe j (Xmax : ℝ)).ncard := by
  rw [getDistributionFamilyE_def]
  refine card_filter_eq_ncard (f := fun p : ℤ × ℤ ↦ shortCurve p.1 p.2)
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (shortCurve_int_inj.mp h).1 (shortCurve_int_inj.mp h).2)
    fun W ↦ ?_
  simp only [mem_minimalShortCurvesOfJLe_iff, Finset.mem_product, Bool.and_eq_true,
    decide_eq_true_iff, primeCondition_eq_true_iff, curveDisc_eq_Δ,
    curveNaiveHeight_eq_shortEquationHeight, Prod.exists]
  constructor
  · rintro ⟨hWj, hle⟩; have hWmin := (mem_minimalShortCurvesOfJ_iff.mp hWj).1
    have _ : W.IsShortNF := (mem_minimalShortCurves_iff.mp hWmin).1.isShortNF
    have hsc : shortCurve W.a₄ W.a₆ = W := W.shortCurve_a₄_a₆; rw [← hsc] at hWj hWmin hle
    obtain ⟨_, hj_eq⟩ := shortCurve_mem_minimalShortCurvesOfJ_iff.mp hWj
    obtain ⟨hminP, hEll⟩ := mem_minimalShortCurves_iff.mp hWmin
    have hle_nat : (shortCurve W.a₄ W.a₆).shortEquationHeight ≤ Xmax := Nat.cast_le.mp hle
    have hle_raw := hle_nat; rw [shortEquationHeight_def, shortCurve_a₄, shortCurve_a₆] at hle_raw
    have ha := (Nat.mul_le_mul_left 4 (self_le_pow_pos W.a₄.natAbs 3 (by decide))).trans
      ((le_max_left _ _).trans hle_raw)
    have hb := (Nat.mul_le_mul_left 27 (self_le_pow_pos W.a₆.natAbs 2 (by decide))).trans
      ((le_max_right _ _).trans hle_raw)
    exact ⟨W.a₄, W.a₆, ⟨mem_Icc_of_natAbs_le (by omega), mem_Icc_of_natAbs_le (by omega)⟩,
      ⟨⟨⟨hle_nat, (isElliptic_baseChange_rat_iff_Δ_ne_zero _).mp hEll⟩, hminP⟩, hj_eq⟩, hsc⟩
  · rintro ⟨a, b, _, ⟨⟨⟨hle_nat, hΔ⟩, hminP⟩, hj_eq⟩, rfl⟩
    exact ⟨shortCurve_mem_minimalShortCurvesOfJ_iff.mpr
      ⟨mem_minimalShortCurves_iff.mpr ⟨hminP, (isElliptic_baseChange_rat_iff_Δ_ne_zero _).mpr hΔ⟩,
        hj_eq⟩, Nat.cast_le.mpr hle_nat⟩
/-- Evaluation `getDistributionFamilyE 10 1728 = 2` at $X_{\max} = 10$ and $j = 1728$. -/
theorem getDistributionFamilyE_ten_1728 : getDistributionFamilyE 10 1728 = 2 := by
  rw [getDistributionFamilyE_eq_ncard, Nat.cast_ofNat, minimalShortCurvesOfJLe_eq_inter]
  have heq : minimalShortCurvesOfJ 1728 ∩ minimalShortCurvesLe 10 = minimalShortCurvesLe 10 := by
    rw [minimalShortCurvesLe_ten, Set.inter_eq_right]
    rintro W (rfl | rfl) <;> rw [shortCurve_mem_minimalShortCurvesOfJ_iff]
    · exact ⟨shortCurve_neg_one_zero_mem_minimalShortCurves, by norm_num⟩
    · exact ⟨shortCurve_one_zero_mem_minimalShortCurves, by norm_num⟩
  rw [heq, ncard_minimalShortCurvesLe_ten]

/-- Computable Boolean test for whether $n \in \mathbb{Z}$ is $k$-power-free. -/
def isKPowerFree (n : ℤ) (k : ℕ) : Bool := decide (Int.IsKFree k n)
theorem isKPowerFree_def (n : ℤ) (k : ℕ) : isKPowerFree n k = decide (Int.IsKFree k n) := by rfl
@[simp, grind =] theorem isKPowerFree_eq_true_iff {n : ℤ} {k : ℕ} :
    isKPowerFree n k = true ↔ Int.IsKFree k n := decide_eq_true_iff
/-- Computable `Finset` of $k$-power-free integers in $[-B, B] \cap \mathbb{Z}$. -/
def getPowerFreeIntegers (B : ℕ) (k : ℕ) : Finset ℤ :=
  (Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun d ↦ isKPowerFree d k
theorem getPowerFreeIntegers_def (B k : ℕ) : getPowerFreeIntegers B k =
    (Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun d ↦ isKPowerFree d k := by rfl
@[simp, grind =] theorem mem_getPowerFreeIntegers_iff {B k : ℕ} {d : ℤ} :
    d ∈ getPowerFreeIntegers B k ↔ -(B : ℤ) ≤ d ∧ d ≤ (B : ℤ) ∧ Int.IsKFree k d := by
  simp only [getPowerFreeIntegers_def, Finset.mem_filter, Finset.mem_Icc, isKPowerFree_eq_true_iff,
    and_assoc]
/-- Computable enumeration count of $\mathcal{ET}_j(X_{\max})$ for $j \in
\mathcal{J}^{\mathrm{cm}}$ by filtering $n(j)$-free twist parameters $d \in [-X_{\max}, X_{\max}]$.
-/
def getDistributionFamilyET (E : ℚ → WeierstrassCurve ℤ) (Xmax : ℕ) (j : ℚ) : ℕ :=
  if j ∈ cmJInvariants then
    let k : ℕ := if j = 0 then 6 else if j = 1728 then 4 else 2
    ((getPowerFreeIntegers Xmax k).filter fun d ↦
      (if (E j).a₄ = 0 then shortCurve 0 (d * (E j).a₆)
        else if (E j).a₆ = 0 then shortCurve (d * (E j).a₄) 0
        else shortCurve (d ^ 2 * (E j).a₄) (d ^ 3 * (E j).a₆)).shortEquationHeight ≤ Xmax).card
  else 0
theorem getDistributionFamilyET_def (E : ℚ → WeierstrassCurve ℤ) (Xmax : ℕ) (j : ℚ) :
    getDistributionFamilyET E Xmax j = if j ∈ cmJInvariants then
      let k : ℕ := if j = 0 then 6 else if j = 1728 then 4 else 2
      ((getPowerFreeIntegers Xmax k).filter fun d ↦
        (if (E j).a₄ = 0 then shortCurve 0 (d * (E j).a₆)
          else if (E j).a₆ = 0 then shortCurve (d * (E j).a₄) 0
          else shortCurve (d ^ 2 * (E j).a₄) (d ^ 3 * (E j).a₆)).shortEquationHeight ≤ Xmax).card
    else 0 := by rfl
private lemma ite_ratTwistDegree_eq (j : ℚ) :
    (if j = 0 then 6 else if j = 1728 then 4 else 2) = twistDegree j := by
  split_ifs with h0 h1728; · rw [h0, twistDegree_zero]
  · rw [h1728, twistDegree_1728 (by norm_num)]
  · rw [twistDegree_of_ne h0 h1728]
private lemma ite_intShortTwist_eq (W : WeierstrassCurve ℤ) (d : ℤ) :
    (if W.a₄ = 0 then shortCurve 0 (d * W.a₆) else if W.a₆ = 0 then shortCurve (d * W.a₄) 0
      else shortCurve (d ^ 2 * W.a₄) (d ^ 3 * W.a₆)) = W.shortTwist d := by
  split_ifs with h4 h6; · exact (shortTwist_of_a₄_eq_zero h4 d).symm
  · exact (shortTwist_of_a₆_eq_zero h6 d).symm
  · exact (shortTwist_of_a₄_ne_zero_of_a₆_ne_zero h4 h6 d).symm
/-- For $j \in \mathcal{J}^{\mathrm{cm}}$, `getDistributionFamilyET E Xmax j` equals
`#\mathcal{ET}_j(X_{\max})`. -/
theorem getDistributionFamilyET_eq_ncard (E : ℚ → WeierstrassCurve ℤ) (Xmax : ℕ) {j : ℚ}
    (hj_cm : j ∈ cmJInvariants) [(E j).IsShortNF] [((E j).baseChange ℚ).IsElliptic]
    (hj : ((E j).baseChange ℚ).j = j) :
    getDistributionFamilyET E Xmax j = (twistShortCurvesOfJLe (E j) j (Xmax : ℝ)).ncard := by
  rw [getDistributionFamilyET_def]
  simp only [hj_cm, ↓reduceIte, ite_ratTwistDegree_eq j, ite_intShortTwist_eq (E j)]
  refine card_filter_eq_ncard (shortTwist_injective_of_isElliptic_baseChange (K := ℚ) (E j))
    fun W' ↦ ?_
  simp only [mem_twistShortCurvesOfJLe_iff, mem_twistShortCurvesOfJ_iff,
    mem_getPowerFreeIntegers_iff]
  have hH4 := four_le_shortEquationHeight_of_isShortNF (E j)
  have hm1 : 1 ≤ twistHeightExp j := le_trans (by decide : 1 ≤ 2) (two_le_twistHeightExp j)
  constructor
  · rintro ⟨⟨d, hd_free, rfl⟩, hle⟩
    have hle_nat : ((E j).shortTwist d).shortEquationHeight ≤ Xmax := Nat.cast_le.mp hle
    have hd_bound : d.natAbs ≤ Xmax := by
      have hsc := shortEquationHeight_shortTwist_eq (E j) d; rw [hj] at hsc; rw [hsc] at hle_nat
      have := Nat.mul_le_mul (self_le_pow_pos d.natAbs _ hm1) hH4; omega
    have hIcc := Finset.mem_Icc.mp (mem_Icc_of_natAbs_le hd_bound)
    exact ⟨d, ⟨hIcc.1, hIcc.2, hd_free⟩, hle_nat, rfl⟩
  · rintro ⟨d, ⟨_, _, hd_free⟩, hle_nat, rfl⟩
    exact ⟨⟨d, hd_free, rfl⟩, Nat.cast_le.mpr hle_nat⟩
/-- Specialization of `getDistributionFamilyET_eq_ncard` to `table3Curve`. -/
theorem getDistributionFamilyET_table3Curve_eq_ncard (Xmax : ℕ) {j : ℚ}
    (hj_cm : j ∈ cmJInvariants) : getDistributionFamilyET table3Curve Xmax j =
      (twistShortCurvesOfJLe (table3Curve j) j (Xmax : ℝ)).ncard :=
  getDistributionFamilyET_eq_ncard table3Curve Xmax hj_cm (j_baseChange_table3Curve hj_cm)
/-- Evaluation `getDistributionFamilyET table3Curve 27 0 = 2` at $X_{\max} = 27$ and $j = 0$. -/
theorem getDistributionFamilyET_table3Curve_27_zero :
    getDistributionFamilyET table3Curve 27 0 = 2 := by
  rw [getDistributionFamilyET_table3Curve_eq_ncard 27 zero_mem_cmJInvariants,
    ncard_twistShortCurvesOfJLe (j_baseChange_table3Curve zero_mem_cmJInvariants) (by positivity),
    twistDegree_zero, twistHeightExp_zero]
  have hH : ((table3Curve 0).shortEquationHeight : ℝ) = 27 := by
    rw [table3Curve_def]; norm_num [shortEquationHeight_def]
  have harg : (1 / ((table3Curve 0).shortEquationHeight : ℝ)) ^ (1 / ((2 : ℕ) : ℝ)) *
      ((27 : ℕ) : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) = 1 := by
    rw [hH, ← Real.mul_rpow (by positivity) (by positivity)]; norm_num
  rw [harg, Nat.kFreeCount_eq_card_filter_Icc, Nat.floor_one]
  have hfilt : (Finset.Icc 1 1).filter (Nat.IsKFree 6) = {1} := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    exact ⟨fun ⟨_, _⟩ ↦ by omega, fun hn ↦ ⟨by omega, hn ▸ Nat.isKFree_one_right (by decide)⟩⟩
  rw [hfilt, Finset.card_singleton]
end Papers.arxiv_2411_13526
