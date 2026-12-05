module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manoj Kumar Yadav, Chirala Satyanarayana, A. Sreedhar, "Comparative study on higher order compact
RBF-FD formulas with Gaussian and Multiquadric radial functions", arXiv:2412.10036 (v1),
https://arxiv.org/abs/2412.10036v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2412_10036.Laplacian2D

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2412_10036.GaussianKernel

/-!
# Section 5 (Order 6 & Benchmarks): Sixth-Order 2D-Laplacian Formulas and Test Functions

This module formalizes the 2D benchmark test functions $u_4$–$u_9$ (Equations 14–19),
Subsection 5.2, Equation (18), and row 3 of
Table 3 of Yadav, Satyanarayana, and Sreedhar (`arXiv:2412.10036v1`):

1. **2D benchmark test functions `u₄`–`u₉`**: `testFunU4`–`testFunU9` and smoothness theorems
   `contDiff_testFunU4`–`contDiff_testFunU9`.
2. **4-weight tied Order-6 formula**: `weightsLap6`, `O(t^4)` expansion (matching Table 3 row 3
   aside from the $t^2$ sign on $\alpha_1$), flat-limit convergence to `(12/23, 9/92, -5/23, -1/46)`
   ($h^2 \alpha_0 \to -105/23$), `O(h^8)` LTE `lteLap6_isBigO`, and Table 3 errata proofs.
3. **5-weight un-tied Order-6 formula**: `weightsLap6Full5`, `O(t^4)` expansion, flat-limit
   convergence to the same Collatz limit `(12/23, 12/23, 9/92, -5/23, -1/46)`, and `O(h^8)` LTE
   `lteLap6Full5_isBigO`.

## Main declarations

* `Papers.arxiv_2412_10036.testFunU4`, `Papers.arxiv_2412_10036.testFunU5`,
  `Papers.arxiv_2412_10036.testFunU6`, `Papers.arxiv_2412_10036.testFunU7`,
  `Papers.arxiv_2412_10036.testFunU8`, `Papers.arxiv_2412_10036.testFunU9`
* `Papers.arxiv_2412_10036.weightsLap6`,
  `Papers.arxiv_2412_10036.weightsLap6_spec`,
  `Papers.arxiv_2412_10036.weightsLap6_isBigO`,
  `Papers.arxiv_2412_10036.weightsLap6_flat_limit`,
  `Papers.arxiv_2412_10036.lteLap6_isBigO`,
  `Papers.arxiv_2412_10036.paper_table3_lap6_alpha1_sign_discrepancy`,
  `Papers.arxiv_2412_10036.paper_table3_lap6_u22_discrepancy`,
  `Papers.arxiv_2412_10036.paper_table3_lap6_rhs_lte_discrepancy`
* `Papers.arxiv_2412_10036.weightsLap6Full5`,
  `Papers.arxiv_2412_10036.weightsLap6Full5_spec`,
  `Papers.arxiv_2412_10036.weightsLap6Full5_isBigO`,
  `Papers.arxiv_2412_10036.weightsLap6Full5_flat_limit`,
  `Papers.arxiv_2412_10036.lteLap6Full5_isBigO`

## Source correspondence

* Section 5 (lines 540–563), Subsection 5.2 (lines 587–649), and Table 3 row 3 (lines 729–770)
  of `main.tex` (`arXiv:2412.10036v1`).

## Formalization Notes

* Table 3, Order 6 (lines 734, 762–765): $\alpha_1$ prints $-3697010966/13288493225\, t^2$ instead
  of $+3697010966/13288493225\, t^2$; $\tau_0$ prints $-13644 \varepsilon^4 u^{(2,2)}$ instead of
  $-1364496 \varepsilon^4 u^{(2,2)}$; right column prints
  $\frac{h^6}{1260}(-23(u^{(8,0)}+u^{(0,8)}) + 42(u^{(2,6)}+u^{(6,2)}))$ instead of
  $\frac{h^6}{38640}(+23(u^{(8,0)}+u^{(0,8)}) - 42(u^{(2,6)}+u^{(6,2)}))$.
-/

@[expose] public section

open Filter Set Topology
open scoped Asymptotics Matrix

namespace Papers.arxiv_2412_10036

/-! ### 1. 2D Benchmark Test Functions `u₄`–`u₉` (Equations 14–19) -/

/-- Test function $u_4(x, y) = e^{-(x-1/4)^2 - (y-1/2)^2} \sin(\pi x) \cos(2\pi y)$. -/
noncomputable def testFunU4 (p : ℝ × ℝ) : ℝ :=
  Real.exp (-((p.1 - 1 / 4) ^ 2) - (p.2 - 1 / 2) ^ 2) *
    Real.sin (Real.pi * p.1) * Real.cos (2 * Real.pi * p.2)

theorem testFunU4_def (p : ℝ × ℝ) :
    testFunU4 p = Real.exp (-((p.1 - 1 / 4) ^ 2) - (p.2 - 1 / 2) ^ 2) *
      Real.sin (Real.pi * p.1) * Real.cos (2 * Real.pi * p.2) := rfl

/-- Test function $u_5(x, y) = \frac{25}{25 + (x - 1/5)^2 + 2 y^2}$. -/
noncomputable def testFunU5 (p : ℝ × ℝ) : ℝ :=
  25 / (25 + (p.1 - 1 / 5) ^ 2 + 2 * p.2 ^ 2)

theorem testFunU5_def (p : ℝ × ℝ) :
    testFunU5 p = 25 / (25 + (p.1 - 1 / 5) ^ 2 + 2 * p.2 ^ 2) := rfl

/-- Test function $u_6(x, y) = e^x \tanh(y / \sqrt{2})$. -/
noncomputable def testFunU6 (p : ℝ × ℝ) : ℝ :=
  Real.exp p.1 * Real.tanh (p.2 / Real.sqrt 2)

theorem testFunU6_def (p : ℝ × ℝ) :
    testFunU6 p = Real.exp p.1 * Real.tanh (p.2 / Real.sqrt 2) := rfl

/-- Test function $u_7(x, y)$ (Franke-type Gaussian sum). -/
noncomputable def testFunU7 (p : ℝ × ℝ) : ℝ :=
  (3 / 4) * Real.exp (-(((9 * p.1 - 2) ^ 2 + (9 * p.2 - 2) ^ 2) / 4)) +
  (3 / 4) * Real.exp (-((9 * p.1 + 1) ^ 2 / 49) - (9 * p.2 + 1) / 10) +
  (1 / 2) * Real.exp (-(((9 * p.1 - 7) ^ 2 + (9 * p.2 - 3) ^ 2) / 4)) -
  (1 / 5) * Real.exp (-((9 * p.1 - 4) ^ 2 + (9 * p.2 - 7) ^ 2))

theorem testFunU7_def (p : ℝ × ℝ) :
    testFunU7 p =
      (3 / 4) * Real.exp (-(((9 * p.1 - 2) ^ 2 + (9 * p.2 - 2) ^ 2) / 4)) +
      (3 / 4) * Real.exp (-((9 * p.1 + 1) ^ 2 / 49) - (9 * p.2 + 1) / 10) +
      (1 / 2) * Real.exp (-(((9 * p.1 - 7) ^ 2 + (9 * p.2 - 3) ^ 2) / 4)) -
      (1 / 5) * Real.exp (-((9 * p.1 - 4) ^ 2 + (9 * p.2 - 7) ^ 2)) := rfl

/-- Test function $u_8(x, y)$ (polynomial benchmark). -/
noncomputable def testFunU8 (p : ℝ × ℝ) : ℝ :=
  (1 - p.1 / 2) ^ 6 * (1 - p.2 / 2) ^ 6 +
  1000 * (1 - p.1) ^ 3 * p.1 ^ 3 * (1 - p.2) ^ 3 * p.2 ^ 3 +
  p.2 ^ 6 * (1 - p.1 / 2) ^ 6 +
  p.1 ^ 6 * (1 - p.2 / 2) ^ 6

theorem testFunU8_def (p : ℝ × ℝ) :
    testFunU8 p =
      (1 - p.1 / 2) ^ 6 * (1 - p.2 / 2) ^ 6 +
      1000 * (1 - p.1) ^ 3 * p.1 ^ 3 * (1 - p.2) ^ 3 * p.2 ^ 3 +
      p.2 ^ 6 * (1 - p.1 / 2) ^ 6 +
      p.1 ^ 6 * (1 - p.2 / 2) ^ 6 := rfl

/-- Test function $u_9(x, y) = \sin(\pi x) \sin(\pi y)$. -/
noncomputable def testFunU9 (p : ℝ × ℝ) : ℝ :=
  Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.2)

theorem testFunU9_def (p : ℝ × ℝ) :
    testFunU9 p = Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.2) := rfl

private theorem contDiff_tanh_real : ContDiff ℝ (⊤ : ℕ∞) Real.tanh := by
  have heq : Real.tanh =
      fun x : ℝ ↦ (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) := by
    ext x
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos : Real.exp x + Real.exp (-x) ≠ 0 :=
      ne_of_gt (add_pos (Real.exp_pos x) (Real.exp_pos (-x)))
    field_simp
  rw [heq]
  exact (Real.contDiff_exp.sub (Real.contDiff_exp.comp contDiff_neg)).div
    (Real.contDiff_exp.add (Real.contDiff_exp.comp contDiff_neg)) fun x ↦
      ne_of_gt (add_pos (Real.exp_pos x) (Real.exp_pos (-x)))

/-- Smoothness of `testFunU4`. -/
theorem contDiff_testFunU4 : ContDiff ℝ (⊤ : ℕ∞) testFunU4 := by
  unfold testFunU4
  exact ((Real.contDiff_exp.comp (((contDiff_fst.sub contDiff_const).pow 2).neg.sub
      ((contDiff_snd.sub contDiff_const).pow 2))).mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))).mul
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd))

/-- Smoothness of `testFunU5`. -/
theorem contDiff_testFunU5 : ContDiff ℝ (⊤ : ℕ∞) testFunU5 := by
  unfold testFunU5
  refine contDiff_const.div
    ((contDiff_const.add ((contDiff_fst.sub contDiff_const).pow 2)).add
      (contDiff_const.mul (contDiff_snd.pow 2))) fun p ↦ ?_
  have h1 : 0 ≤ (p.1 - 1 / 5) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 2 * p.2 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  linarith

/-- Smoothness of `testFunU6`. -/
theorem contDiff_testFunU6 : ContDiff ℝ (⊤ : ℕ∞) testFunU6 := by
  unfold testFunU6
  exact (Real.contDiff_exp.comp contDiff_fst).mul
    (contDiff_tanh_real.comp (contDiff_snd.div_const _))

/-- Smoothness of `testFunU7`. -/
theorem contDiff_testFunU7 : ContDiff ℝ (⊤ : ℕ∞) testFunU7 := by
  unfold testFunU7
  refine (((contDiff_const.mul (Real.contDiff_exp.comp ?_)).add
    (contDiff_const.mul (Real.contDiff_exp.comp ?_))).add
    (contDiff_const.mul (Real.contDiff_exp.comp ?_))).sub
    (contDiff_const.mul (Real.contDiff_exp.comp ?_))
  · exact (((((contDiff_const.mul contDiff_fst).sub contDiff_const).pow 2).add
      (((contDiff_const.mul contDiff_snd).sub contDiff_const).pow 2)).div_const _).neg
  · exact (((((contDiff_const.mul contDiff_fst).add contDiff_const).pow 2).div_const _).neg).sub
      (((contDiff_const.mul contDiff_snd).add contDiff_const).div_const _)
  · exact (((((contDiff_const.mul contDiff_fst).sub contDiff_const).pow 2).add
      (((contDiff_const.mul contDiff_snd).sub contDiff_const).pow 2)).div_const _).neg
  · exact ((((contDiff_const.mul contDiff_fst).sub contDiff_const).pow 2).add
      (((contDiff_const.mul contDiff_snd).sub contDiff_const).pow 2)).neg

/-- Smoothness of `testFunU8`. -/
theorem contDiff_testFunU8 : ContDiff ℝ (⊤ : ℕ∞) testFunU8 := by
  unfold testFunU8
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (1 - p.1 / 2) ^ 6) :=
    (contDiff_const.sub (contDiff_fst.div_const 2)).pow 6
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (1 - p.2 / 2) ^ 6) :=
    (contDiff_const.sub (contDiff_snd.div_const 2)).pow 6
  have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦
      1000 * (1 - p.1) ^ 3 * p.1 ^ 3 * (1 - p.2) ^ 3 * p.2 ^ 3) :=
    (((contDiff_const.mul ((contDiff_const.sub contDiff_fst).pow 3)).mul
      (contDiff_fst.pow 3)).mul ((contDiff_const.sub contDiff_snd).pow 3)).mul
      (contDiff_snd.pow 3)
  exact (((h1.mul h2).add h3).add ((contDiff_snd.pow 6).mul h1)).add
    ((contDiff_fst.pow 6).mul h2)

/-- Smoothness of `testFunU9`. -/
theorem contDiff_testFunU9 : ContDiff ℝ (⊤ : ℕ∞) testFunU9 := by
  unfold testFunU9
  exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)).mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))



/-! ### 2. Order 6 2D-Laplacian RBF-HFD Formulas (Subsection 5.2, Eq. 18, Table 3 Row 3) -/

private def qLap6 : Matrix (Fin 4) (Fin 4) IntPoly :=
  Matrix.of ![
    ![
      [2307275933352173280000, -548692311943574064000, 61067442421847889619200,
       47894658578137759379040, 304979223191741519418448],
      [-144204745834510830000, -3642927749283552786000, -13050989462204631119700,
       -65541728889403218838890, -226715680048749828412768],
      [-865228475007064980000, 2537069674636765359000, -6207811163245116299700,
       21225041297141512795860, 146221805844648553942557],
      [432614237503532490000, 1243031152632680943000, 6010806461670926634600,
       22453557509074807234770, 25331605796566546649649]
    ],
    ![
      [384545988892028880000, -7461913505754482544000, -19409823916794843856800,
       -121313957465478848230160, -517745323318380625770592],
      [-24034124305751805000, -146500575687015868500, 15059913519391935238800,
       96620117100173205885185, 215655844074480051081747],
      [-144204745834510830000, 3186769240934251801500, -1025643524302695219950,
       -53588449977124201391315, -54363790754507522553928],
      [72102372917255415000, -1174790288808615297000, -8845336275610003784650,
       -20800578685164769938580, -30845360308298347430746]
    ],
    ![
      [-25380035266873906080000, 36991567537187639544000, -258410176644356809783200,
       104271799535919673664160, 2616482000985410581532392],
      [1586252204179619130000, 38137458235506060343500, 35639101893207528837450,
       -298456209974771030610435, -252446162167227723174922],
      [9517513225077714780000, -39516248460682540764000, -15404214137626856278800,
       369946391598036203845440, -359400912062502820617372],
      [-4758756612538857390000, -7869101659120429465500, 22160125546993862067150,
       16477444478738726339955, -547097365447968704604]
    ],
    ![
      [1153637966676086640000, 4779686840894878248000, 17108754833074721745600,
       74725199465899406748720, 105481516124818386314264],
      [-72102372917255415000, -2137340936945942973000, -13741299421242986908350,
       -35911601736014984116020, -53036493748322963922524],
      [-432614237503532490000, -626727536506616800500, 5997373987237045216650,
       11885798718402089692605, 4342426513332777515826],
      [216307118751766245000, 1569146763228840211500, 4476169946578837065300,
       7941335294323790351985, 16103562954289201206657]
    ]
  ]

private def dLap6 : Fin 4 → ℕ := ![6, 6, 6, 6]

private def scLap6 : Fin 4 → ℤ :=
  ![251539222254053930985600000, 223590419781381271987200000,
    2012313778032431447884800000, 287473396861775921126400000]

/-- Exact integer numerator polynomials (over `denomLap6 = 5794846125558000`) of
`(h² α₁, h² α₂, β₁, β₂)` for the Order-6 4-weight 2D Laplacian Gaussian RBF-HFD formula up to
`t ^ 3`. -/
def polyLap6 : Fin 4 → IntPoly :=
  ![
    [3023397978552000, -489367829109600, 1612192542053280, 10635150893336],
    [566887120978500, -91756467958050, -679002680565135, 13605130999942563],
    [-1259749157730000, 672880765025700, 1040962522758390, -16868976992521432],
    [-125974915773000, -214098425235450, -1571104248733215, -828029839457483]
  ]

/-- Common integer denominator `5794846125558000` for `polyLap6`. -/
def denomLap6 : ℤ := 5794846125558000

/-- Exact dimensionless 4-weight Order-6 2D-Laplacian Gaussian RBF-HFD weight vector
`![h² α₁, h² α₂, β₁, β₂]` solving the paper's tied-orbit collocation system (`orbEight` with
weight $\alpha_1$, `orbAxis2` with weight $\alpha_2$) as a function of $t = \varepsilon^2 h^2$
(with $\alpha_0 = -8\alpha_1 - 4\alpha_2$). -/
noncomputable def weightsLap6 (t : ℝ) : Fin 4 → ℝ :=
  collocationSol (mkLap2DMatrix ![orbEight, orbAxis2] ![orbAxis1, orbDiag1]
      ![(1, 0), (2, 0)] ![(1, 0), (1, 1)])
    (mkLap2DRhs ![(1, 0), (2, 0)] ![(1, 0), (1, 1)]) polyLap6 denomLap6 t

private theorem preLap6_ok :
    checkPrecondFast
      (mkLap2DMatrix ![orbEight, orbAxis2] ![orbAxis1, orbDiag1]
        ![(1, 0), (2, 0)] ![(1, 0), (1, 1)])
      qLap6 dLap6 scLap6 = true := by decide

private theorem resLap6_ok :
    checkResidualFast
      (mkLap2DMatrix ![orbEight, orbAxis2] ![orbAxis1, orbDiag1]
        ![(1, 0), (2, 0)] ![(1, 0), (1, 1)])
      (mkLap2DRhs ![(1, 0), (2, 0)] ![(1, 0), (1, 1)])
      qLap6 dLap6 polyLap6 denomLap6 4 = true := by decide

/-- `weightsLap6` uniquely solves the Order-6 4-weight 2D-Laplacian collocation system near
$t = 0$. -/
theorem weightsLap6_spec :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      evalMatrix (mkLap2DMatrix ![orbEight, orbAxis2] ![orbAxis1, orbDiag1]
          ![(1, 0), (2, 0)] ![(1, 0), (1, 1)]) t *ᵥ weightsLap6 t =
        evalVec (mkLap2DRhs ![(1, 0), (2, 0)] ![(1, 0), (1, 1)]) t ∧
      ∀ v : Fin 4 → ℝ,
        evalMatrix (mkLap2DMatrix ![orbEight, orbAxis2] ![orbAxis1, orbDiag1]
            ![(1, 0), (2, 0)] ![(1, 0), (1, 1)]) t *ᵥ v =
          evalVec (mkLap2DRhs ![(1, 0), (2, 0)] ![(1, 0), (1, 1)]) t → v = weightsLap6 t :=
  eventually_collocationSol_spec _ _ _ preLap6_ok

/-- **Order-6 2D-Laplacian weight Taylor expansions** (repaired Table 3, row 3):
* $h^2 \alpha_1 = \frac{12}{23} - \frac{17646}{208955} t +
  \frac{3697010966}{13288493225} t^2 + \frac{1329393861667}{724355765694750} t^3 + O(t^4)$,
* $h^2 \alpha_2 = \frac{9}{92} - \frac{26469}{1671640} t -
  \frac{24912958377}{212615891600} t^2 + \frac{4535043666647521}{1931615375186000} t^3 +
  O(t^4)$,
* $\beta_1 = -\frac{5}{23} + \frac{97053}{835820} t +
  \frac{19096725789}{106307945800} t^2 - \frac{2108622124065179}{724355765694750} t^3 +
  O(t^4)$,
* $\beta_2 = -\frac{1}{46} - \frac{61761}{1671640} t -
  \frac{8234946399}{30373698800} t^2 - \frac{828029839457483}{5794846125558000} t^3 +
  O(t^4)$,
with $h^2 \alpha_0 = -8 h^2 \alpha_1 - 4 h^2 \alpha_2$. -/
theorem weightsLap6_isBigO (i : Fin 4) :
    (fun t : ℝ ↦ weightsLap6 t i - IntPoly.eval (polyLap6 i) t / (denomLap6 : ℝ)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 4 :=
  isBigO_collocationSol_sub_nhds preLap6_ok resLap6_ok (by decide) i

/-- **Order-6 2D-Laplacian flat-limit convergence** (Eq. 18):
$(h^2 \alpha_1, h^2 \alpha_2, \beta_1, \beta_2) \to (12/23, 9/92, -5/23, -1/46)$ (with
$h^2 \alpha_0 \to -105/23$), matching Collatz Table 6. -/
theorem weightsLap6_flat_limit :
    Tendsto (fun t : ℝ ↦ weightsLap6 t 0) (𝓝 0) (𝓝 (12 / 23 : ℝ)) ∧
    Tendsto (fun t : ℝ ↦ weightsLap6 t 1) (𝓝 0) (𝓝 (9 / 92 : ℝ)) ∧
    Tendsto (fun t : ℝ ↦ weightsLap6 t 2) (𝓝 0) (𝓝 (-5 / 23 : ℝ)) ∧
    Tendsto (fun t : ℝ ↦ weightsLap6 t 3) (𝓝 0) (𝓝 (-1 / 46 : ℝ)) := by
  have h0 := (continuousAt_collocationSol_zero preLap6_ok resLap6_ok (by decide) 0).tendsto
  have h1 := (continuousAt_collocationSol_zero preLap6_ok resLap6_ok (by decide) 1).tendsto
  have h2 := (continuousAt_collocationSol_zero preLap6_ok resLap6_ok (by decide) 2).tendsto
  have h3 := (continuousAt_collocationSol_zero preLap6_ok resLap6_ok (by decide) 3).tendsto
  have hv0 : collocationSol
      (mkLap2DMatrix ![orbEight, orbAxis2] ![orbAxis1, orbDiag1]
        ![(1, 0), (2, 0)] ![(1, 0), (1, 1)])
      (mkLap2DRhs ![(1, 0), (2, 0)] ![(1, 0), (1, 1)]) polyLap6 denomLap6 0 0 = 12 / 23 := by
    rw [collocationSol_zero]; norm_num [polyLap6, denomLap6]
  have hv1 : collocationSol
      (mkLap2DMatrix ![orbEight, orbAxis2] ![orbAxis1, orbDiag1]
        ![(1, 0), (2, 0)] ![(1, 0), (1, 1)])
      (mkLap2DRhs ![(1, 0), (2, 0)] ![(1, 0), (1, 1)]) polyLap6 denomLap6 0 1 = 9 / 92 := by
    rw [collocationSol_zero]; norm_num [polyLap6, denomLap6]
  have hv2 : collocationSol
      (mkLap2DMatrix ![orbEight, orbAxis2] ![orbAxis1, orbDiag1]
        ![(1, 0), (2, 0)] ![(1, 0), (1, 1)])
      (mkLap2DRhs ![(1, 0), (2, 0)] ![(1, 0), (1, 1)]) polyLap6 denomLap6 0 2 = -5 / 23 := by
    rw [collocationSol_zero]; norm_num [polyLap6, denomLap6]
  have hv3 : collocationSol
      (mkLap2DMatrix ![orbEight, orbAxis2] ![orbAxis1, orbDiag1]
        ![(1, 0), (2, 0)] ![(1, 0), (1, 1)])
      (mkLap2DRhs ![(1, 0), (2, 0)] ![(1, 0), (1, 1)]) polyLap6 denomLap6 0 3 = -1 / 46 := by
    rw [collocationSol_zero]; norm_num [polyLap6, denomLap6]
  rw [hv0] at h0; rw [hv1] at h1; rw [hv2] at h2; rw [hv3] at h3
  exact ⟨h0, h1, h2, h3⟩

/-- **Order-6 2D-Laplacian Local Truncation Error** (repaired Table 3, row 3):
$$\tau_0 = \frac{h^6}{3052560}\bigl(-8605128 \varepsilon^6 (u^{(2,0)} + u^{(0,2)}) -
  1371468 \varepsilon^4 (u^{(4,0)} + u^{(0,4)}) - 1364496 \varepsilon^4 u^{(2,2)} -
  123522 \varepsilon^2 (u^{(2,4)} + u^{(4,2)}) + 1817 (u^{(8,0)} + u^{(0,8)}) -
  3318 (u^{(2,6)} + u^{(6,2)})\bigr) + O(h^8)$$
for every `ContDiff ℝ 10 u`, every $x_0 \in \mathbb{R}^2$, and $\varepsilon \in \mathbb{R}$. -/
theorem lteLap6_isBigO {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ((10 : ℕ) : ℕ∞) u)
    (x₀ : ℝ × ℝ) (ε : ℝ) :
    (fun h : ℝ ↦ lap2DLTE ![orbEight, orbAxis2] ![orbAxis1, orbDiag1]
        (fun i ↦ weightsLap6 (ε ^ 2 * h ^ 2) (Fin.castAdd 2 i))
        (fun k ↦ weightsLap6 (ε ^ 2 * h ^ 2) (Fin.natAdd 2 k)) u x₀ h -
      (h ^ 6 / 3052560) * (
        -8605128 * ε ^ 6 * (partialDeriv2D 2 0 u x₀ + partialDeriv2D 0 2 u x₀) -
        1371468 * ε ^ 4 * (partialDeriv2D 4 0 u x₀ + partialDeriv2D 0 4 u x₀) -
        1364496 * ε ^ 4 * partialDeriv2D 2 2 u x₀ -
        123522 * ε ^ 2 * (partialDeriv2D 2 4 u x₀ + partialDeriv2D 4 2 u x₀) +
        1817 * (partialDeriv2D 8 0 u x₀ + partialDeriv2D 0 8 u x₀) -
        3318 * (partialDeriv2D 2 6 u x₀ + partialDeriv2D 6 2 u x₀))) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 8 := by
  have h1 := lap2DLTE_sub_polyTau_isBigO ![orbEight, orbAxis2] ![orbAxis1, orbDiag1]
    (fun i ↦ by fin_cases i <;> simp [orbEight_def, orbAxis1_def, orbDiag1_def, orbAxis2_def])
    (fun t i ↦ weightsLap6 t (Fin.castAdd 2 i))
    (fun t k ↦ weightsLap6 t (Fin.natAdd 2 k))
    (fun i ↦ polyLap6 (Fin.castAdd 2 i))
    (fun k ↦ polyLap6 (Fin.natAdd 2 k)) denomLap6 3
    (fun i ↦ weightsLap6_isBigO (Fin.castAdd 2 i))
    (fun k ↦ weightsLap6_isBigO (Fin.natAdd 2 k)) hu x₀ ε
  let rem : ℝ → ℝ := fun h ↦
      (-2941 / 30525600 : ℝ) * ε ^ 2 * partialDeriv2D 0 8 u x₀ +
      (-320569 / 100298400 : ℝ) * ε ^ 2 * partialDeriv2D 2 6 u x₀ +
      (-2941 / 436080 : ℝ) * ε ^ 2 * partialDeriv2D 4 4 u x₀ +
      (-320569 / 100298400 : ℝ) * ε ^ 2 * partialDeriv2D 6 2 u x₀ +
      (-2941 / 30525600 : ℝ) * ε ^ 2 * partialDeriv2D 8 0 u x₀ +
      (-2125 / 43608 : ℝ) * ε ^ 4 * partialDeriv2D 0 6 u x₀ +
      (-7713903479 / 27732507600 : ℝ) * ε ^ 4 * partialDeriv2D 2 4 u x₀ +
      (-7713903479 / 27732507600 : ℝ) * ε ^ 4 * partialDeriv2D 4 2 u x₀ +
      (-2125 / 43608 : ℝ) * ε ^ 4 * partialDeriv2D 6 0 u x₀ +
      (-1587805783 / 647091844000 : ℝ) * ε ^ 4 * h ^ 2 * partialDeriv2D 0 8 u x₀ +
      (-873641183171 / 38270860488000 : ℝ) * ε ^ 4 * h ^ 2 * partialDeriv2D 2 6 u x₀ +
      (-7197384889 / 166395045600 : ℝ) * ε ^ 4 * h ^ 2 * partialDeriv2D 4 4 u x₀ +
      (-873641183171 / 38270860488000 : ℝ) * ε ^ 4 * h ^ 2 * partialDeriv2D 6 2 u x₀ +
      (-1587805783 / 647091844000 : ℝ) * ε ^ 4 * h ^ 2 * partialDeriv2D 8 0 u x₀ +
      (-457279339 / 6933126900 : ℝ) * ε ^ 6 * partialDeriv2D 0 4 u x₀ +
      (-44315089603 / 6933126900 : ℝ) * ε ^ 6 * partialDeriv2D 2 2 u x₀ +
      (-457279339 / 6933126900 : ℝ) * ε ^ 6 * partialDeriv2D 4 0 u x₀ +
      (25125759877 / 166395045600 : ℝ) * ε ^ 6 * h ^ 2 * partialDeriv2D 0 6 u x₀ +
      (-206164924594441 / 503899663092000 : ℝ) * ε ^ 6 * h ^ 2 * partialDeriv2D 2 4 u x₀ +
      (-206164924594441 / 503899663092000 : ℝ) * ε ^ 6 * h ^ 2 * partialDeriv2D 4 2 u x₀ +
      (25125759877 / 166395045600 : ℝ) * ε ^ 6 * h ^ 2 * partialDeriv2D 6 0 u x₀ +
      (1898713810432871 / 90701939356560000 : ℝ) * ε ^ 6 * h ^ 4 * partialDeriv2D 0 8 u x₀ +
      (-451617674002787 / 21730672970842500 : ℝ) * ε ^ 6 * h ^ 4 * partialDeriv2D 2 6 u x₀ +
      (-53973046185017 / 2267548483914000 : ℝ) * ε ^ 6 * h ^ 4 * partialDeriv2D 4 4 u x₀ +
      (-451617674002787 / 21730672970842500 : ℝ) * ε ^ 6 * h ^ 4 * partialDeriv2D 6 2 u x₀ +
      (1898713810432871 / 90701939356560000 : ℝ) * ε ^ 6 * h ^ 4 * partialDeriv2D 8 0 u x₀
  have hrem_bdd : rem =O[𝓝[≠] 0] fun _ : ℝ ↦ (1 : ℝ) := by
    have hc : Continuous rem := by unfold rem; fun_prop
    exact ((hc.continuousAt (x := (0 : ℝ))).isBigO_one ℝ).mono nhdsWithin_le_nhds
  have h2 : (fun h : ℝ ↦ lap2DPolyTau ![orbEight, orbAxis2] ![orbAxis1, orbDiag1]
      (fun i ↦ polyLap6 (Fin.castAdd 2 i)) (fun k ↦ polyLap6 (Fin.natAdd 2 k))
      denomLap6 3 u x₀ ε h -
      (h ^ 6 / 3052560) * (
        -8605128 * ε ^ 6 * (partialDeriv2D 2 0 u x₀ + partialDeriv2D 0 2 u x₀) -
        1371468 * ε ^ 4 * (partialDeriv2D 4 0 u x₀ + partialDeriv2D 0 4 u x₀) -
        1364496 * ε ^ 4 * partialDeriv2D 2 2 u x₀ -
        123522 * ε ^ 2 * (partialDeriv2D 2 4 u x₀ + partialDeriv2D 4 2 u x₀) +
        1817 * (partialDeriv2D 8 0 u x₀ + partialDeriv2D 0 8 u x₀) -
        3318 * (partialDeriv2D 2 6 u x₀ + partialDeriv2D 6 2 u x₀))) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 8 := by
    have hm := (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 8) (𝓝[≠] 0)).mul hrem_bdd
    refine hm.congr' (Filter.Eventually.of_forall fun h ↦ ?_)
      (Filter.Eventually.of_forall fun h ↦ mul_one _)
    dsimp only [rem, polyLap6, denomLap6]
    rw [lap2DPolyTau_def, laplacian2D_def, orbEight_def, orbAxis1_def, orbDiag1_def,
      orbAxis2_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Fin.isValue,
      Fin.castAdd, Fin.castLE, Fin.natAdd, Nat.add_zero, Fin.val_zero, Fin.val_one, Fin.mk_zero,
      Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.factorial, Nat.choose,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append, List.nil_append,
      Int.cast_one, Int.cast_neg, Int.cast_zero, IntPoly.eval_cons, IntPoly.eval_nil]
    norm_num
    ring
  exact (h1.add h2).congr' (Filter.Eventually.of_forall fun h ↦ by dsimp only; ring)
    EventuallyEq.rfl

private theorem not_isBigO_const_mul_pow {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ¬ ((fun t : ℝ ↦ c * t ^ k) =O[𝓝 0] fun t : ℝ ↦ t ^ (k + 1)) := by
  intro hO
  rcases hO.bound with ⟨C, hC⟩
  rw [Metric.eventually_nhds_iff] at hC
  rcases hC with ⟨δ, hδ, hball⟩
  set t : ℝ := min (δ / 2) (c / (2 * (|C| + 1)))
  have ht_pos : 0 < t := lt_min (half_pos hδ) (div_pos hc (by positivity))
  have ht_lt : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hle := hball ht_lt
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos hc (pow_pos ht_pos k)),
    abs_of_pos (pow_pos ht_pos (k + 1)), pow_succ'] at hle
  have hC_le : C * (t * t ^ k) ≤ |C| * (t * t ^ k) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have ht_le : t * (2 * (|C| + 1)) ≤ c :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h1 : |C| * t < c := by nlinarith [abs_nonneg C, ht_pos]
  have h2 := mul_lt_mul_of_pos_right h1 (pow_pos ht_pos k)
  have hassoc : |C| * (t * t ^ k) = |C| * t * t ^ k := by ring
  linarith

/-- **Refutation of the Order-6 $\alpha_1$ $t^2$ sign typo in Table 3** (line 734):
from `weightsLap6_isBigO 0`, $h^2 \alpha_1(t) = \frac{12}{23} - \frac{17646}{208955} t +
\frac{3697010966}{13288493225} t^2 + O(t^3)$ (preserving $\alpha_0 + 8\alpha_1 + 4\alpha_2 = 0$),
whereas Table 3 prints $-3697010966/13288493225\, t^2$. -/
theorem paper_table3_lap6_alpha1_sign_discrepancy :
    ((fun t : ℝ ↦ weightsLap6 t 0 -
      (12 / 23 - 17646 / 208955 * t + 3697010966 / 13288493225 * t ^ 2)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 3) ∧
    ¬ ((fun t : ℝ ↦ weightsLap6 t 0 -
      (12 / 23 - 17646 / 208955 * t - 3697010966 / 13288493225 * t ^ 2)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 3) ∧
    ((-2668325501 / 1518684940 + 8 * (3697010966 / 13288493225) +
      4 * (-24912958377 / 212615891600) : ℝ) = 0) ∧
    ((-2668325501 / 1518684940 + 8 * (-3697010966 / 13288493225) +
      4 * (-24912958377 / 212615891600) : ℝ) ≠ 0) := by
  have hpow34 : (fun t : ℝ ↦ t ^ 4) =O[𝓝 0] fun t : ℝ ↦ t ^ 3 := by
    have hc : (fun t : ℝ ↦ t) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) :=
      (continuous_id.continuousAt (x := (0 : ℝ))).isBigO_one ℝ
    exact (hc.mul (Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ 3) (𝓝 0))).congr'
      (Filter.Eventually.of_forall fun t ↦ by dsimp only; ring)
      (Filter.Eventually.of_forall fun t ↦ one_mul _)
  have hcub : (fun t : ℝ ↦ (1329393861667 / 724355765694750 : ℝ) * t ^ 3) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 3 :=
    (Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ 3) (𝓝 0)).const_mul_left _
  have htrue : (fun t : ℝ ↦ weightsLap6 t 0 -
      (12 / 23 - 17646 / 208955 * t + 3697010966 / 13288493225 * t ^ 2)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 3 := by
    refine (((weightsLap6_isBigO 0).trans hpow34).add hcub).congr'
      (Filter.Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    dsimp only [polyLap6, denomLap6]
    simp only [Matrix.cons_val_zero, Fin.isValue, IntPoly.eval_cons, IntPoly.eval_nil,
      Int.cast_ofNat, Int.cast_neg]
    norm_num
    ring
  refine ⟨htrue, ?_, by norm_num, by norm_num⟩
  intro hfalse
  have hdiff : (fun t : ℝ ↦ (7394021932 / 13288493225 : ℝ) * t ^ 2) =O[𝓝 0] fun t : ℝ ↦ t ^ 3 :=
    (hfalse.sub htrue).congr' (Filter.Eventually.of_forall fun t ↦ by dsimp only; ring)
      EventuallyEq.rfl
  exact not_isBigO_const_mul_pow (by norm_num : (0 : ℝ) < 7394021932 / 13288493225) 2 hdiff

private theorem iteratedDeriv_const_mul_sq_zero {m : ℕ} (hm : 3 ≤ m) (c : ℝ) :
    iteratedDeriv m (fun x : ℝ ↦ c * x ^ 2) 0 = 0 := by
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  have hlt : 2 < m := by omega
  simp [Nat.descFactorial_of_lt hlt]

private theorem iteratedDeriv_two_const_mul_sq (c : ℝ) :
    iteratedDeriv 2 (fun x : ℝ ↦ c * x ^ 2) 0 = 2 * c := by
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  norm_num
  ring

/-- **Refutation of the Order-6 $u^{(2,2)}$ LTE coefficient typo in Table 3** (line 765):
evaluating `lteLap6_isBigO` on $u(x, y) = x^2 y^2 / 4$ at $(0, 0)$ yields
$\tau_0 = \frac{h^6}{3052560}(-1364496 \varepsilon^4) + O(h^8)$, establishing the coefficient
$-1364496 / 3052560 = -4061 / 9085 \neq -13644 / 3052560$. -/
theorem paper_table3_lap6_u22_discrepancy (ε : ℝ) :
    ((fun h : ℝ ↦ lap2DLTE ![orbEight, orbAxis2] ![orbAxis1, orbDiag1]
        (fun i ↦ weightsLap6 (ε ^ 2 * h ^ 2) (Fin.castAdd 2 i))
        (fun k ↦ weightsLap6 (ε ^ 2 * h ^ 2) (Fin.natAdd 2 k))
        (fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 ^ 2 / 4) (0, 0) h -
      (h ^ 6 / 3052560) * (-1364496 * ε ^ 4)) =O[𝓝[≠] 0] fun h : ℝ ↦ h ^ 8) ∧
    ((-1364496 / 3052560 : ℝ) = -4061 / 9085) ∧
    ((-1364496 / 3052560 : ℝ) ≠ -13644 / 3052560) := by
  let u22 : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 * p.2 ^ 2 / 4
  have hu22 : ContDiff ℝ ((10 : ℕ) : ℕ∞) u22 :=
    ((contDiff_fst.pow 2).mul (contDiff_snd.pow 2)).div_const 4
  have hy0 : ∀ x : ℝ, (fun y : ℝ ↦ u22 (x, y)) = fun y ↦ (x ^ 2 / 4) * y ^ 2 := by
    intro x; ext y; dsimp only [u22]; ring
  have hy2 : ∀ x : ℝ, iteratedDeriv 2 (fun y : ℝ ↦ u22 (x, y)) 0 = (1 / 2 : ℝ) * x ^ 2 := by
    intro x; rw [hy0 x, iteratedDeriv_two_const_mul_sq]; ring
  have hd22 : partialDeriv2D 2 2 u22 (0, 0) = 1 := by
    rw [partialDeriv2D_def]; simp_rw [hy2]; rw [iteratedDeriv_two_const_mul_sq]; norm_num
  have hd02 : partialDeriv2D 0 2 u22 (0, 0) = 0 := by
    rw [partialDeriv2D_def, iteratedDeriv_zero, hy2]; norm_num
  have hd42 : partialDeriv2D 4 2 u22 (0, 0) = 0 := by
    rw [partialDeriv2D_def]; simp_rw [hy2]; exact iteratedDeriv_const_mul_sq_zero (by omega) _
  have hd62 : partialDeriv2D 6 2 u22 (0, 0) = 0 := by
    rw [partialDeriv2D_def]; simp_rw [hy2]; exact iteratedDeriv_const_mul_sq_zero (by omega) _
  have hd20 : partialDeriv2D 2 0 u22 (0, 0) = 0 := by
    rw [partialDeriv2D_def]; simp [u22]
  have hd40 : partialDeriv2D 4 0 u22 (0, 0) = 0 := by
    rw [partialDeriv2D_def]; simp [u22]
  have hd80 : partialDeriv2D 8 0 u22 (0, 0) = 0 := by
    rw [partialDeriv2D_def]; simp [u22]
  have hd04 : partialDeriv2D 0 4 u22 (0, 0) = 0 := by
    rw [partialDeriv2D_def, iteratedDeriv_zero, hy0, iteratedDeriv_const_mul_sq_zero (by omega)]
  have hd08 : partialDeriv2D 0 8 u22 (0, 0) = 0 := by
    rw [partialDeriv2D_def, iteratedDeriv_zero, hy0, iteratedDeriv_const_mul_sq_zero (by omega)]
  have hd24 : partialDeriv2D 2 4 u22 (0, 0) = 0 := by
    rw [partialDeriv2D_def]
    simp_rw [hy0, iteratedDeriv_const_mul_sq_zero (by omega : 3 ≤ 4)]
    simp
  have hd26 : partialDeriv2D 2 6 u22 (0, 0) = 0 := by
    rw [partialDeriv2D_def]
    simp_rw [hy0, iteratedDeriv_const_mul_sq_zero (by omega : 3 ≤ 6)]
    simp
  have hmain : (fun h : ℝ ↦ lap2DLTE ![orbEight, orbAxis2] ![orbAxis1, orbDiag1]
      (fun i ↦ weightsLap6 (ε ^ 2 * h ^ 2) (Fin.castAdd 2 i))
      (fun k ↦ weightsLap6 (ε ^ 2 * h ^ 2) (Fin.natAdd 2 k))
      u22 (0, 0) h -
      (h ^ 6 / 3052560) * (-1364496 * ε ^ 4)) =O[𝓝[≠] 0] fun h : ℝ ↦ h ^ 8 := by
    refine (lteLap6_isBigO hu22 (0, 0) ε).congr'
      (Filter.Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [hd20, hd02, hd40, hd04, hd22, hd24, hd42, hd80, hd08, hd26, hd62]
    ring
  exact ⟨hmain, by norm_num, by norm_num⟩

/-- **Counterexample to the Order-6 compact-FD LTE printed in Table 3 right column** (lines
762–765): at the limiting weights $(\varepsilon = 0)$ on $u(x, y) = x^8 / 40320$ at $(0, 0), h = 1$,
`lap2DLTE = +1/1680 = +23/38640`, whereas the right column prints $-23/1260$. -/
theorem paper_table3_lap6_rhs_lte_discrepancy :
    lap2DLTE ![orbEight, orbAxis2] ![orbAxis1, orbDiag1]
      ![(12 / 23 : ℝ), (9 / 92 : ℝ)] ![(-5 / 23 : ℝ), (-1 / 46 : ℝ)]
      (fun p ↦ p.1 ^ 8 / 40320) (0, 0) 1 = 1 / 1680 ∧
    ((1 / 1680 : ℝ) ≠ -23 / 1260) := by
  have hlap : ∀ x y : ℝ,
      laplacian2D (fun p : ℝ × ℝ ↦ p.1 ^ 8 / 40320) (x, y) = x ^ 6 / 720 := by
    intro x y
    rw [laplacian2D_def, partialDeriv2D_def, partialDeriv2D_def]
    simp only [iteratedDeriv_zero]
    have hx : iteratedDeriv 2 (fun z : ℝ ↦ z ^ 8 / 40320) x = x ^ 6 / 720 := by
      have hfun : (fun z : ℝ ↦ z ^ 8 / 40320) = fun z ↦ (1 / 40320 : ℝ) * z ^ 8 := by ext z; ring
      rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
      norm_num; ring
    have hy : iteratedDeriv 2 (fun _ : ℝ ↦ x ^ 8 / 40320) y = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_const', deriv_const']
    rw [hx, hy, add_zero]
  refine ⟨?_, by norm_num⟩
  rw [lap2DLTE_def, lap2DApprox_def, orbEight_def, orbAxis1_def, orbDiag1_def,
    orbAxis2_def, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.cons_append, List.nil_append,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  simp only [zero_add, mul_one, add_zero, hlap]
  norm_num

private def qLap6Full5 : Matrix (Fin 5) (Fin 5) IntPoly :=
  Matrix.of ![
    ![
      [1364814555955200, 9985563502387200, 45343999621509120, 103731460612254720,
       148832278297015552],
      [-815097582028800, -5479965328723200, -20973329531441280, -45605359650478320,
       -58833163356966348],
      [-289075305254400, -2539067085576000, -10126923662852640, -24816667969352700,
       -41057762231237539],
      [303292123545600, 2571012001555200, 8123010084120960, 15740745534559920,
       20238866373613836],
      [52128333734400, 211646872785600, 718596011478240, 2096928466245060, 4407783082696509]
    ],
    ![
      [-2484106916659200, -16700846716108800, -63918718572011520, -138987762744314880,
       -179301069278373632],
      [1616204009548800, 8920680641913600, 30818760481850880, 65170085897896560,
       80234467759250788],
      [559307684678400, 4000610459563200, 13742092925715840, 29579040014403420,
       42094053897690729],
      [-684663915801600, -4090376814048000, -11590775581244160, -20283275331063600,
       -22138141507583556],
      [-61719044486400, -195362287444800, -522203475373440, -1586900732295780,
       -3515662891248279]
    ],
    ![
      [-74003278145126400, -650001173907456000, -2592492457690275840, -6353067000154291200,
       -10510787131196809984],
      [46981845512985600, 336051278603308800, 1154335805760130560, 2484639361209887280,
       3535900527406021236],
      [16370666262316800, 148616926537867200, 646631481705310080, 1775073625616159820,
       3368002491017510893],
      [-19230616208563200, -135753753671827200, -468513396556773120, -1036106092825371120,
       -1576633608231585492],
      [-2130153273964800, -18388518690830400, -77952050957047680, -214953234613402740,
       -426128713514610963]
    ],
    ![
      [6470231968972800, 54848256033177600, 173290881794580480, 335802571403944960,
       431762482637095168],
      [-4792647410611200, -28632637698336000, -81135429068709120, -141982927317445200,
       -154966990553084892],
      [-1602551350713600, -11312812805985600, -39042783046397760, -86342174402114260,
       -131386134019298791],
      [2366310422246400, 11407073630803200, 29482774836695040, 51237740430994320,
       60269177988226364],
      [15006641529600, 509994016056000, 2881160447040960, 8536073832398700, 16361654742649561]
    ],
    ![
      [4448284478668800, 18060533144371200, 61320192979476480, 178937895786245120,
       376130823056768768],
      [-1728133245619200, -5470144048454400, -14621697310456320, -44433220504281840,
       -98438560954951812],
      [-710051091321600, -6129506230276800, -25984016985682560, -71651078204467580,
       -142042904504870321],
      [60026566118400, 2039976064224000, 11524641788163840, 34144295329594800,
       65446618970598244],
      [402020028345600, 2309468904187200, 6876158035474560, 14520290725668420,
       24679079008264271]
    ]
  ]

private def dLap6Full5 : Fin 5 → ℕ := ![6, 6, 6, 6, 6]

private def scLap6Full5 : Fin 5 → ℤ :=
  ![4813246000668672000, 14668940192514048000,
    1232190976171180032000, 102682581347598336000, 410730325390393344000]

/-- Exact integer numerator polynomials (over `denomLap6Full5 = 30088504320`) of
`(h² α_{1,axis}, h² α_{1,diag}, h² α₂, β₁, β₂)` for the un-tied 5-weight Order-6 2D Laplacian
Gaussian RBF-HFD collocation system up to `t ^ 3`. -/
def polyLap6Full5 : Fin 5 → IntPoly :=
  ![
    [15698350080, -68594964480, -108754386432, -5882002944],
    [15698350080, 40434982560, 32851020888, -26379461540],
    [2943440640, 14395930920, 29236534134, 23074239079],
    [-6540979200, -14711870880, -13244546136, 3541205772],
    [-654097920, -2752810200, -5228901834, -5005422945]
  ]

/-- Common integer denominator `30088504320` for `polyLap6Full5`. -/
def denomLap6Full5 : ℤ := 30088504320

/-- Exact dimensionless un-tied 5-weight Order-6 2D-Laplacian Gaussian RBF-HFD weight vector
`![h² α_{1,axis}, h² α_{1,diag}, h² α₂, β₁, β₂]` solving the full 5-orbit collocation system
(distinct weights on `orbAxis1` and `orbDiag1` for $t \neq 0$, converging to the common Collatz
flat limit $12/23$). -/
noncomputable def weightsLap6Full5 (t : ℝ) : Fin 5 → ℝ :=
  collocationSol (mkLap2DMatrix ![orbAxis1, orbDiag1, orbAxis2] ![orbAxis1, orbDiag1]
      ![(1, 0), (1, 1), (2, 0)] ![(1, 0), (1, 1)])
    (mkLap2DRhs ![(1, 0), (1, 1), (2, 0)] ![(1, 0), (1, 1)]) polyLap6Full5 denomLap6Full5 t

private theorem preLap6Full5_ok :
    checkPrecondFast
      (mkLap2DMatrix ![orbAxis1, orbDiag1, orbAxis2] ![orbAxis1, orbDiag1]
        ![(1, 0), (1, 1), (2, 0)] ![(1, 0), (1, 1)])
      qLap6Full5 dLap6Full5 scLap6Full5 = true := by decide

private theorem resLap6Full5_ok :
    checkResidualFast
      (mkLap2DMatrix ![orbAxis1, orbDiag1, orbAxis2] ![orbAxis1, orbDiag1]
        ![(1, 0), (1, 1), (2, 0)] ![(1, 0), (1, 1)])
      (mkLap2DRhs ![(1, 0), (1, 1), (2, 0)] ![(1, 0), (1, 1)])
      qLap6Full5 dLap6Full5 polyLap6Full5 denomLap6Full5 4 = true := by decide

/-- `weightsLap6Full5` uniquely solves the un-tied 5-weight Order-6 2D-Laplacian collocation
system near $t = 0$. -/
theorem weightsLap6Full5_spec :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      evalMatrix (mkLap2DMatrix ![orbAxis1, orbDiag1, orbAxis2] ![orbAxis1, orbDiag1]
          ![(1, 0), (1, 1), (2, 0)] ![(1, 0), (1, 1)]) t *ᵥ weightsLap6Full5 t =
        evalVec (mkLap2DRhs ![(1, 0), (1, 1), (2, 0)] ![(1, 0), (1, 1)]) t ∧
      ∀ v : Fin 5 → ℝ,
        evalMatrix (mkLap2DMatrix ![orbAxis1, orbDiag1, orbAxis2] ![orbAxis1, orbDiag1]
            ![(1, 0), (1, 1), (2, 0)] ![(1, 0), (1, 1)]) t *ᵥ v =
          evalVec (mkLap2DRhs ![(1, 0), (1, 1), (2, 0)] ![(1, 0), (1, 1)]) t →
          v = weightsLap6Full5 t :=
  eventually_collocationSol_spec _ _ _ preLap6Full5_ok

/-- Weight Taylor expansions of the 5-weight Order-6 2D-Laplacian collocation system to `O(t^4)`. -/
theorem weightsLap6Full5_isBigO (i : Fin 5) :
    (fun t : ℝ ↦ weightsLap6Full5 t i -
      IntPoly.eval (polyLap6Full5 i) t / (denomLap6Full5 : ℝ)) =O[𝓝 0] fun t : ℝ ↦ t ^ 4 :=
  isBigO_collocationSol_sub_nhds preLap6Full5_ok resLap6Full5_ok (by decide) i

/-- **Flat-limit convergence of the un-tied 5-weight Order-6 formula**:
both `orbAxis1` and `orbDiag1` weights converge to `12/23`, matching Collatz Table 6 and
`weightsLap6_flat_limit`. -/
theorem weightsLap6Full5_flat_limit :
    Tendsto (fun t : ℝ ↦ weightsLap6Full5 t 0) (𝓝 0) (𝓝 (12 / 23 : ℝ)) ∧
    Tendsto (fun t : ℝ ↦ weightsLap6Full5 t 1) (𝓝 0) (𝓝 (12 / 23 : ℝ)) ∧
    Tendsto (fun t : ℝ ↦ weightsLap6Full5 t 2) (𝓝 0) (𝓝 (9 / 92 : ℝ)) ∧
    Tendsto (fun t : ℝ ↦ weightsLap6Full5 t 3) (𝓝 0) (𝓝 (-5 / 23 : ℝ)) ∧
    Tendsto (fun t : ℝ ↦ weightsLap6Full5 t 4) (𝓝 0) (𝓝 (-1 / 46 : ℝ)) := by
  have hc : ∀ i : Fin 5, ContinuousAt (fun t : ℝ ↦ weightsLap6Full5 t i) 0 :=
    fun i ↦ continuousAt_collocationSol_zero preLap6Full5_ok resLap6Full5_ok (by decide) i
  have h0 := (hc 0).tendsto; have h1 := (hc 1).tendsto; have h2 := (hc 2).tendsto
  have h3 := (hc 3).tendsto; have h4 := (hc 4).tendsto
  have hv0 : collocationSol
      (mkLap2DMatrix ![orbAxis1, orbDiag1, orbAxis2] ![orbAxis1, orbDiag1]
        ![(1, 0), (1, 1), (2, 0)] ![(1, 0), (1, 1)])
      (mkLap2DRhs ![(1, 0), (1, 1), (2, 0)] ![(1, 0), (1, 1)])
      polyLap6Full5 denomLap6Full5 0 0 = 12 / 23 := by
    rw [collocationSol_zero]; norm_num [polyLap6Full5, denomLap6Full5]
  have hv1 : collocationSol
      (mkLap2DMatrix ![orbAxis1, orbDiag1, orbAxis2] ![orbAxis1, orbDiag1]
        ![(1, 0), (1, 1), (2, 0)] ![(1, 0), (1, 1)])
      (mkLap2DRhs ![(1, 0), (1, 1), (2, 0)] ![(1, 0), (1, 1)])
      polyLap6Full5 denomLap6Full5 0 1 = 12 / 23 := by
    rw [collocationSol_zero]; norm_num [polyLap6Full5, denomLap6Full5]
  have hv2 : collocationSol
      (mkLap2DMatrix ![orbAxis1, orbDiag1, orbAxis2] ![orbAxis1, orbDiag1]
        ![(1, 0), (1, 1), (2, 0)] ![(1, 0), (1, 1)])
      (mkLap2DRhs ![(1, 0), (1, 1), (2, 0)] ![(1, 0), (1, 1)])
      polyLap6Full5 denomLap6Full5 0 2 = 9 / 92 := by
    rw [collocationSol_zero]; norm_num [polyLap6Full5, denomLap6Full5]
  have hv3 : collocationSol
      (mkLap2DMatrix ![orbAxis1, orbDiag1, orbAxis2] ![orbAxis1, orbDiag1]
        ![(1, 0), (1, 1), (2, 0)] ![(1, 0), (1, 1)])
      (mkLap2DRhs ![(1, 0), (1, 1), (2, 0)] ![(1, 0), (1, 1)])
      polyLap6Full5 denomLap6Full5 0 3 = -5 / 23 := by
    rw [collocationSol_zero]; norm_num [polyLap6Full5, denomLap6Full5]
  have hv4 : collocationSol
      (mkLap2DMatrix ![orbAxis1, orbDiag1, orbAxis2] ![orbAxis1, orbDiag1]
        ![(1, 0), (1, 1), (2, 0)] ![(1, 0), (1, 1)])
      (mkLap2DRhs ![(1, 0), (1, 1), (2, 0)] ![(1, 0), (1, 1)])
      polyLap6Full5 denomLap6Full5 0 4 = -1 / 46 := by
    rw [collocationSol_zero]; norm_num [polyLap6Full5, denomLap6Full5]
  dsimp only [weightsLap6Full5] at h0 h1 h2 h3 h4
  rw [hv0] at h0; rw [hv1] at h1; rw [hv2] at h2; rw [hv3] at h3; rw [hv4] at h4
  exact ⟨h0, h1, h2, h3, h4⟩

/-- **Local Truncation Error of the un-tied 5-weight Order-6 2D-Laplacian formula** (`O(h^8)`):
note that in contrast to the tied 4-weight formula, the 5-weight collocation eliminates the
$O(\varepsilon^2 h^6)$ error on $\Delta u$ symmetrically as well. -/
theorem lteLap6Full5_isBigO {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ((10 : ℕ) : ℕ∞) u)
    (x₀ : ℝ × ℝ) (ε : ℝ) :
    (fun h : ℝ ↦ lap2DLTE ![orbAxis1, orbDiag1, orbAxis2] ![orbAxis1, orbDiag1]
        (fun i ↦ weightsLap6Full5 (ε ^ 2 * h ^ 2) (Fin.castAdd 2 i))
        (fun k ↦ weightsLap6Full5 (ε ^ 2 * h ^ 2) (Fin.natAdd 3 k)) u x₀ h -
      h ^ 6 * (
        (85 / 92) * ε ^ 6 * (partialDeriv2D 2 0 u x₀ + partialDeriv2D 0 2 u x₀) +
        (143 / 368) * ε ^ 4 * (partialDeriv2D 4 0 u x₀ + partialDeriv2D 0 4 u x₀) -
        (89 / 184) * ε ^ 4 * partialDeriv2D 2 2 u x₀ +
        (889 / 29440) * ε ^ 2 * (partialDeriv2D 6 0 u x₀ + partialDeriv2D 0 6 u x₀) -
        (209 / 5888) * ε ^ 2 * (partialDeriv2D 2 4 u x₀ + partialDeriv2D 4 2 u x₀) +
        (1 / 1680) * (partialDeriv2D 8 0 u x₀ + partialDeriv2D 0 8 u x₀) -
        (1 / 920) * (partialDeriv2D 2 6 u x₀ + partialDeriv2D 6 2 u x₀))) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 8 := by
  have h1 := lap2DLTE_sub_polyTau_isBigO ![orbAxis1, orbDiag1, orbAxis2] ![orbAxis1, orbDiag1]
    (fun i ↦ by fin_cases i <;> simp [orbAxis1_def, orbDiag1_def, orbAxis2_def])
    (fun t i ↦ weightsLap6Full5 t (Fin.castAdd 2 i))
    (fun t k ↦ weightsLap6Full5 t (Fin.natAdd 3 k))
    (fun i ↦ polyLap6Full5 (Fin.castAdd 2 i))
    (fun k ↦ polyLap6Full5 (Fin.natAdd 3 k)) denomLap6Full5 3
    (fun i ↦ weightsLap6Full5_isBigO (Fin.castAdd 2 i))
    (fun k ↦ weightsLap6Full5_isBigO (Fin.natAdd 3 k)) hu x₀ ε
  let rem : ℝ → ℝ := fun h ↦
      (10459 / 2472960 : ℝ) * ε ^ 2 * partialDeriv2D 0 8 u x₀ +
      (-731 / 126960 : ℝ) * ε ^ 2 * partialDeriv2D 2 6 u x₀ +
      (-209 / 35328 : ℝ) * ε ^ 2 * partialDeriv2D 4 4 u x₀ +
      (-731 / 126960 : ℝ) * ε ^ 2 * partialDeriv2D 6 2 u x₀ +
      (10459 / 2472960 : ℝ) * ε ^ 2 * partialDeriv2D 8 0 u x₀ +
      (1173089 / 11375616 : ℝ) * ε ^ 4 * partialDeriv2D 0 6 u x₀ +
      (-8443313 / 56878080 : ℝ) * ε ^ 4 * partialDeriv2D 2 4 u x₀ +
      (-8443313 / 56878080 : ℝ) * ε ^ 4 * partialDeriv2D 4 2 u x₀ +
      (1173089 / 11375616 : ℝ) * ε ^ 4 * partialDeriv2D 6 0 u x₀ +
      (240791147 / 23888793600 : ℝ) * ε ^ 4 * h ^ 2 * partialDeriv2D 0 8 u x₀ +
      (-33450721 / 2452867200 : ℝ) * ε ^ 4 * h ^ 2 * partialDeriv2D 2 6 u x₀ +
      (-810777 / 37918720 : ℝ) * ε ^ 4 * h ^ 2 * partialDeriv2D 4 4 u x₀ +
      (-33450721 / 2452867200 : ℝ) * ε ^ 4 * h ^ 2 * partialDeriv2D 6 2 u x₀ +
      (240791147 / 23888793600 : ℝ) * ε ^ 4 * h ^ 2 * partialDeriv2D 8 0 u x₀ +
      (4586311 / 7109760 : ℝ) * ε ^ 6 * partialDeriv2D 0 4 u x₀ +
      (-4645409 / 3554880 : ℝ) * ε ^ 6 * partialDeriv2D 2 2 u x₀ +
      (4586311 / 7109760 : ℝ) * ε ^ 6 * partialDeriv2D 4 0 u x₀ +
      (211183777 / 1868851200 : ℝ) * ε ^ 6 * h ^ 2 * partialDeriv2D 0 6 u x₀ +
      (-2019873413 / 7849175040 : ℝ) * ε ^ 6 * h ^ 2 * partialDeriv2D 2 4 u x₀ +
      (-2019873413 / 7849175040 : ℝ) * ε ^ 6 * h ^ 2 * partialDeriv2D 4 2 u x₀ +
      (211183777 / 1868851200 : ℝ) * ε ^ 6 * h ^ 2 * partialDeriv2D 6 0 u x₀ +
      (9938522521 / 1098884505600 : ℝ) * ε ^ 6 * h ^ 4 * partialDeriv2D 0 8 u x₀ +
      (-22876473751 / 1353982694400 : ℝ) * ε ^ 6 * h ^ 4 * partialDeriv2D 2 6 u x₀ +
      (-318499157 / 9419010048 : ℝ) * ε ^ 6 * h ^ 4 * partialDeriv2D 4 4 u x₀ +
      (-22876473751 / 1353982694400 : ℝ) * ε ^ 6 * h ^ 4 * partialDeriv2D 6 2 u x₀ +
      (9938522521 / 1098884505600 : ℝ) * ε ^ 6 * h ^ 4 * partialDeriv2D 8 0 u x₀
  have hrem_bdd : rem =O[𝓝[≠] 0] fun _ : ℝ ↦ (1 : ℝ) := by
    have hc : Continuous rem := by unfold rem; fun_prop
    exact ((hc.continuousAt (x := (0 : ℝ))).isBigO_one ℝ).mono nhdsWithin_le_nhds
  have h2 : (fun h : ℝ ↦ lap2DPolyTau ![orbAxis1, orbDiag1, orbAxis2] ![orbAxis1, orbDiag1]
      (fun i ↦ polyLap6Full5 (Fin.castAdd 2 i)) (fun k ↦ polyLap6Full5 (Fin.natAdd 3 k))
      denomLap6Full5 3 u x₀ ε h -
      h ^ 6 * (
        (85 / 92) * ε ^ 6 * (partialDeriv2D 2 0 u x₀ + partialDeriv2D 0 2 u x₀) +
        (143 / 368) * ε ^ 4 * (partialDeriv2D 4 0 u x₀ + partialDeriv2D 0 4 u x₀) -
        (89 / 184) * ε ^ 4 * partialDeriv2D 2 2 u x₀ +
        (889 / 29440) * ε ^ 2 * (partialDeriv2D 6 0 u x₀ + partialDeriv2D 0 6 u x₀) -
        (209 / 5888) * ε ^ 2 * (partialDeriv2D 2 4 u x₀ + partialDeriv2D 4 2 u x₀) +
        (1 / 1680) * (partialDeriv2D 8 0 u x₀ + partialDeriv2D 0 8 u x₀) -
        (1 / 920) * (partialDeriv2D 2 6 u x₀ + partialDeriv2D 6 2 u x₀))) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 8 := by
    have hm := (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 8) (𝓝[≠] 0)).mul hrem_bdd
    refine hm.congr' (Filter.Eventually.of_forall fun h ↦ ?_)
      (Filter.Eventually.of_forall fun h ↦ mul_one _)
    dsimp only [rem, polyLap6Full5, denomLap6Full5]
    rw [lap2DPolyTau_def, laplacian2D_def, orbAxis1_def, orbDiag1_def,
      orbAxis2_def, Fin.sum_univ_three, Fin.sum_univ_two]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Fin.isValue,
      Fin.castAdd, Fin.castLE, Fin.natAdd, Nat.add_zero, Fin.val_zero, Fin.val_one, Fin.mk_zero,
      Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.factorial, Nat.choose,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, Int.cast_neg,
      Int.cast_zero, IntPoly.eval_cons, IntPoly.eval_nil]
    norm_num
    ring
  exact (h1.add h2).congr' (Filter.Eventually.of_forall fun h ↦ by dsimp only; ring)
    EventuallyEq.rfl

end Papers.arxiv_2412_10036
