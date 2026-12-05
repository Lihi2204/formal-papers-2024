module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manoj Kumar Yadav, Chirala Satyanarayana, A. Sreedhar, "Comparative study on higher order compact
RBF-FD formulas with Gaussian and Multiquadric radial functions", arXiv:2412.10036 (v1),
https://arxiv.org/abs/2412.10036v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2412_10036.FirstDeriv

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 (Orders 8 and 10): Eighth- and Tenth-Order First-Derivative Formulas

This module formalizes Subsections 3.2–3.3 and rows 3–4 of Table 1 of
Yadav, Satyanarayana, and Sreedhar (`arXiv:2412.10036v1`):

1. **Order 8 formula**:
   exact $4 \times 4$ Gaussian RBF-HFD collocation weights `weightsD1Ord8`, `O(t^5)` Taylor
   expansion (with `d1Ord8_alphaNeg2_t3_discrepancy` proving that the exact $t^3$ coefficient of
   $h \alpha_{-2}$ is $+46/243 = +3542/18711$ rather than $+3532/18711$), flat-limit convergence to
   $(-25/216, -20/27, -1/36, -4/9)$, and exact `O(h^{10})` local truncation error
   `lteD1Ord8_isBigO`.
2. **Order 10 formula**:
   both the exact $5 \times 5$ Gaussian RBF-HFD collocation weights `weightsD1Ord10` and the
   paper's $h^{20}$-truncated Taylor collocation weights `weightsD1Ord10Trunc` (reproducing all
   large rational coefficients in Table 1), flat-limit convergence to
   $(-1/600, -101/600, -17/24, -1/20, -1/2)$, and exact `O(h^{12})` local truncation error
   `lteD1Ord10_isBigO`.

## Main declarations

* `Papers.arxiv_2412_10036.weightsD1Ord8`,
  `Papers.arxiv_2412_10036.weightsD1Ord8_spec`,
  `Papers.arxiv_2412_10036.weightsD1Ord8_isBigO`,
  `Papers.arxiv_2412_10036.d1Ord8_alphaNeg2_t3_discrepancy`,
  `Papers.arxiv_2412_10036.weightsD1Ord8_flat_limit`,
  `Papers.arxiv_2412_10036.lteD1Ord8_isBigO`,
  `Papers.arxiv_2412_10036.paper_table1_ord8_betaNeg1_double_neg_discrepancy`,
  `Papers.arxiv_2412_10036.paper_table1_ord8_rhs_lte_discrepancy`
* `Papers.arxiv_2412_10036.weightsD1Ord10`,
  `Papers.arxiv_2412_10036.weightsD1Ord10_spec`,
  `Papers.arxiv_2412_10036.weightsD1Ord10_isBigO`,
  `Papers.arxiv_2412_10036.weightsD1Ord10Trunc`,
  `Papers.arxiv_2412_10036.weightsD1Ord10Trunc_isBigO`,
  `Papers.arxiv_2412_10036.weightsD1Ord10_flat_limit`,
  `Papers.arxiv_2412_10036.lteD1Ord10_isBigO`,
  `Papers.arxiv_2412_10036.paper_eq8_d1_ord10_sign_discrepancy`,
  `Papers.arxiv_2412_10036.paper_table1_ord10_trunc_t2_divergence`

## Source correspondence

* Subsections 3.2–3.3 (lines 182–251) and Table 1 rows 3–4 (`\label{Table1_RBF_HFD}`,
  lines 314–358) of `main.tex` (`arXiv:2412.10036v1`).

## Formalization Notes

* Equation (8) (`\label{1D_Tenth_Order_Scheme}`, line 194): writes $+$ instead of $-$ in
  $\alpha_{-k}(u_{-k} - u_k)$, whereas Table 1 and stencil (10) use $\alpha_k = -\alpha_{-k}$; see
  `paper_eq8_d1_ord10_sign_discrepancy`.
* Table 1, Order 8 (lines 317–331): reports $+3532 \varepsilon^6 h^5 / 18711$ in $\alpha_{-2}$
  instead of $+46/243 = +3542/18711$ (`d1Ord8_alphaNeg2_t3_discrepancy`); writes the double
  negative $-\frac{4}{9} - \frac{-4}{9}\epsilon^2 h^2$ in $\beta_{-1}$
  (`paper_table1_ord8_betaNeg1_double_neg_discrepancy`); and prints $-\alpha_{-2} = -\alpha_2 =
  -25/(216 h)$ and $\tau_0 \approx -\frac{h^8}{630} u^{(9)}(x_0)$ in the right column instead of
  $-\frac{h^8}{22680} u^{(9)}(x_0)$ (`paper_table1_ord8_rhs_lte_discrepancy`).
* Table 1, Order 10 (lines 336–352): solves the $h^{20}$-truncated system (`weightsD1Ord10Trunc`),
  whose $O(t^2)$ coefficients diverge from the exact Gaussian collocation weights (`weightsD1Ord10`)
  (`paper_table1_ord10_trunc_t2_divergence`), and prints $\beta_{-2} = -\beta_2 = -1/20$ in the
  right column.
-/

@[expose] public section

open Filter Set Topology
open scoped Asymptotics Matrix

namespace Papers.arxiv_2412_10036

private theorem pow_isBigO_pow_of_le {m n : ℕ} (h : m ≤ n) :
    (fun t : ℝ ↦ t ^ n) =O[𝓝 0] fun t : ℝ ↦ t ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => simpa using Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ m) (𝓝 0)
  | succ k ih =>
    have hc : (fun t : ℝ ↦ t) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) :=
      (continuous_id.continuousAt (x := (0 : ℝ))).isBigO_one ℝ
    have hm := hc.mul ih
    refine hm.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
      (Filter.Eventually.of_forall fun t ↦ one_mul _)
    dsimp only; rw [← add_assoc, Nat.add_succ, pow_succ']

private theorem const_mul_pow_eq_zero_of_isBigO {c : ℝ} {k : ℕ}
    (h : (fun t : ℝ ↦ c * t ^ k) =O[𝓝 0] fun t : ℝ ↦ t ^ (k + 1)) : c = 0 := by
  have hw : (fun t : ℝ ↦ c * t ^ k) =O[𝓝[≠] 0] fun t : ℝ ↦ t ^ (k + 1) :=
    h.mono nhdsWithin_le_nhds
  have hdiv : (fun _ : ℝ ↦ c) =O[𝓝[≠] 0] fun t : ℝ ↦ t := by
    have hm := hw.mul (Asymptotics.isBigO_refl (fun t : ℝ ↦ (t ^ k)⁻¹) (𝓝[≠] 0))
    refine hm.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have htk : t ^ k ≠ 0 := pow_ne_zero k ht
      field_simp
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ht
      rw [pow_succ]; field_simp
  have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique tendsto_const_nhds (hdiv.trans_tendsto ht0)

private theorem symFirstDerivApprox_eq {nS nM : ℕ} (sPos : Fin nS → ℝ) (mPos : Fin nM → ℝ)
    (a : Fin nS → ℝ) (b : Fin nM → ℝ) (u : ℝ → ℝ) (x₀ h : ℝ) :
    symFirstDerivApprox sPos mPos a b u x₀ h =
      (∑ i : Fin nS, (a i / h) * (u (x₀ - sPos i * h) - u (x₀ + sPos i * h))) +
      (∑ k : Fin nM, b k * (deriv u (x₀ - mPos k * h) + deriv u (x₀ + mPos k * h))) := rfl

private theorem symFirstDerivLTE_eq {nS nM : ℕ} (sPos : Fin nS → ℝ) (mPos : Fin nM → ℝ)
    (a : Fin nS → ℝ) (b : Fin nM → ℝ) (u : ℝ → ℝ) (x₀ h : ℝ) :
    symFirstDerivLTE sPos mPos a b u x₀ h =
      symFirstDerivApprox sPos mPos a b u x₀ h - deriv u x₀ := rfl

/-! ### 1. Order 8 Formula: Weights, $3542/18711$ vs $3532/18711$ Discrepancy, and LTE -/

private def qD1Ord8 : Matrix (Fin 4) (Fin 4) IntPoly :=
  Matrix.of ![
    ![
      [18440251830, 100936115280, 237024087300, 305266721760, 241732054746,
       171781502256, 193007041988, 196409286112],
      [-7764316560, -75599924400, -195077642760, -261032171400, -252959106582,
       -218147685210, -126752746333, 15837548575],
      [5823237420, 39230231040, 119315556360, 211718707200, 233038597428, 148193031168,
       27359312520, -36538982400],
      [23292949680, 87042075120, 159654975480, 207661413960, 218399157522,
       170498311074, 74344777275, -1255944207]
    ],
    ![
      [-7764316560, -75599924400, -195077642760, -261032171400, -252959106582,
       -218147685210, -126752746333, 15837548575],
      [3269185920, 45768602880, 187329542400, 170412802560, 351946917504, 185864829696,
       221547391232, 249292544512],
      [-2451889440, -26970783840, -94786932240, -181809547920, -227073846636,
       -194835588948, -103931109690, -8252938866],
      [-9807557760, -78460462080, -108038810880, -199264665600, -181193410944,
       -136974329856, -69349228800, 26568499200]
    ],
    ![
      [970539570, 6538371840, 19885926060, 35286451200, 38839766238, 24698838528,
       4559885420, -6089830400],
      [-408648240, -4495130640, -15797822040, -30301591320, -37845641106, -32472598158,
       -17321851615, -1375489811],
      [306486180, 2451889440, 9155666520, 20938357440, 32177727036, 33913283040,
       23180275416, 7501205184],
      [1225944720, 6129723600, 14818363560, 23010787800, 25257227814, 19664624070,
       9698467593, 1512245715]
    ],
    ![
      [7764316560, 29014025040, 53218325160, 69220471320, 72799719174, 56832770358,
       24781592425, -418648069],
      [-3269185920, -26153487360, -36012936960, -66421555200, -60397803648,
       -45658109952, -23116409600, 8856166400],
      [2451889440, 12259447200, 29636727120, 46021575600, 50514455628, 39329248140,
       19396935186, 3024491430],
      [9807557760, 19615115520, 40786986240, 55420485120, 62008232832, 57096748800,
       37546674432, 16012549632]
    ]
  ]

private def dD1Ord8 : Fin 4 → ℕ := ![7, 7, 7, 7]
private def scD1Ord8 : Fin 4 → ℤ :=
  ![2440434212536320, 2440434212536320, 406739035422720, 813478070845440]

/-- Exact integer numerator polynomials (over `denomD1Ord8 = 1347192`) of the
Order-8 1D first-derivative Gaussian RBF-HFD weights up to `t ^ 4`. -/
def polyD1Ord8 : Fin 4 → IntPoly :=
  ![
    [-155925, -474012, -385308, 255024, 489352],
    [-997920, 199584, 587664, -343728, -321404],
    [-37422, -149688, -216216, -66528, 163536],
    [-598752, -598752, 33264, 232848, 44700]
  ]

/-- Common positive integer denominator `1347192` for `polyD1Ord8`. -/
def denomD1Ord8 : ℤ := 1347192

/-- Exact dimensionless Order-8 1D first-derivative Gaussian RBF-HFD weight vector
`(h * α_{-2}, h * α_{-1}, β_{-2}, β_{-1})` as a function of $t = \varepsilon^2 h^2$. -/
noncomputable def weightsD1Ord8 (t : ℝ) : Fin 4 → ℝ :=
  collocationSol (mkD1Matrix ![2, 1] ![2, 1]) (mkD1Rhs ![2, 1] ![2, 1]) polyD1Ord8 denomD1Ord8 t

private theorem preD1Ord8_ok :
    checkPrecondFast (mkD1Matrix ![2, 1] ![2, 1]) qD1Ord8 dD1Ord8 scD1Ord8 = true := by decide

private theorem resD1Ord8_ok :
    checkResidualFast (mkD1Matrix ![2, 1] ![2, 1]) (mkD1Rhs ![2, 1] ![2, 1]) qD1Ord8 dD1Ord8
      polyD1Ord8 denomD1Ord8 5 = true := by decide

/-- `weightsD1Ord8` uniquely solves the Order-8 Gaussian collocation system near $t = 0$. -/
theorem weightsD1Ord8_spec :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      evalMatrix (mkD1Matrix ![2, 1] ![2, 1]) t *ᵥ weightsD1Ord8 t =
        evalVec (mkD1Rhs ![2, 1] ![2, 1]) t ∧
      ∀ v : Fin 4 → ℝ, evalMatrix (mkD1Matrix ![2, 1] ![2, 1]) t *ᵥ v =
        evalVec (mkD1Rhs ![2, 1] ![2, 1]) t → v = weightsD1Ord8 t :=
  eventually_collocationSol_spec _ _ _ preD1Ord8_ok

/-- **Order-8 weight Taylor expansions** (Table 1, row 3, with exact $t^3$ coefficient
$+46/243 = +3542/18711$ in $h \alpha_{-2}$):
* $h \alpha_{-2} = -25/216 - 19 t/54 - 139 t^2/486 + 46 t^3/243 + O(t^4)$,
* $h \alpha_{-1} = -20/27 + 4 t/27 + 106 t^2/243 - 62 t^3/243 + O(t^4)$,
* $\beta_{-2} = -1/36 - t/9 - 13 t^2/81 - 4 t^3/81 + O(t^4)$,
* $\beta_{-1} = -4/9 - 4 t/9 + 2 t^2/81 + 14 t^3/81 + O(t^4)$ (proved up to $O(t^5)$). -/
theorem weightsD1Ord8_isBigO (i : Fin 4) :
    (fun t : ℝ ↦ weightsD1Ord8 t i - IntPoly.eval (polyD1Ord8 i) t / (denomD1Ord8 : ℝ)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 5 :=
  isBigO_collocationSol_sub_nhds preD1Ord8_ok resD1Ord8_ok (by decide) i

/-- Witness for the single-digit transcription discrepancy in Table 1, Order 8 (line 317):
the exact $t^3$ coefficient of $h \alpha_{-2}$ is $255024 / 1347192 = 46 / 243 = 3542 / 18711$,
which differs from the printed $3532 / 18711$ by $10 / 18711$ (so replacing $46/243$ by
$3532/18711$ fails to match `weightsD1Ord8` at order $O(t^4)$). -/
theorem d1Ord8_alphaNeg2_t3_discrepancy :
    (255024 : ℝ) / (denomD1Ord8 : ℝ) = 3542 / 18711 ∧
    ¬ ((fun t : ℝ ↦ weightsD1Ord8 t 0 -
        (-25 / 216 - 19 / 54 * t - 139 / 486 * t ^ 2 + 3532 / 18711 * t ^ 3)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 4) := by
  refine ⟨by norm_num [denomD1Ord8], ?_⟩
  intro hbad
  have hexact : (fun t : ℝ ↦ weightsD1Ord8 t 0 -
      (-25 / 216 - 19 / 54 * t - 139 / 486 * t ^ 2 + 3542 / 18711 * t ^ 3 +
        489352 / 1347192 * t ^ 4)) =O[𝓝 0] fun t : ℝ ↦ t ^ 4 := by
    have hpow45 : (fun t : ℝ ↦ t ^ 5) =O[𝓝 0] fun t : ℝ ↦ t ^ 4 := by
      have hc : (fun t : ℝ ↦ t) =O[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) :=
        (continuous_id.continuousAt (x := (0 : ℝ))).isBigO_one ℝ
      exact (hc.mul (Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ 4) (𝓝 0))).congr'
        (Filter.Eventually.of_forall fun t ↦ by dsimp only; ring)
        (Filter.Eventually.of_forall fun t ↦ one_mul _)
    refine ((weightsD1Ord8_isBigO 0).trans hpow45).congr'
      (Filter.Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    dsimp only [polyD1Ord8, denomD1Ord8, Fin.isValue, Matrix.cons_val_zero]
    rw [IntPoly.eval_cons, IntPoly.eval_cons, IntPoly.eval_cons, IntPoly.eval_cons,
      IntPoly.eval_cons, IntPoly.eval_nil]
    norm_num
    ring
  have ht4 : (fun t : ℝ ↦ (489352 / 1347192 : ℝ) * t ^ 4) =O[𝓝 0] fun t : ℝ ↦ t ^ 4 :=
    (Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ 4) (𝓝 0)).const_mul_left _
  have hexact3 : (fun t : ℝ ↦ weightsD1Ord8 t 0 -
      (-25 / 216 - 19 / 54 * t - 139 / 486 * t ^ 2 + 3542 / 18711 * t ^ 3)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 4 :=
    (hexact.add ht4).congr' (Filter.Eventually.of_forall fun t ↦ by dsimp only; ring)
      EventuallyEq.rfl
  have hdiff : (fun t : ℝ ↦ (10 / 18711 : ℝ) * t ^ 3) =O[𝓝[≠] 0] fun t : ℝ ↦ t ^ 4 := by
    refine ((hbad.sub hexact3).congr' (Filter.Eventually.of_forall fun t ↦ ?_)
      EventuallyEq.rfl).mono nhdsWithin_le_nhds
    dsimp only; ring
  have hdiv : (fun _ : ℝ ↦ (10 / 18711 : ℝ)) =O[𝓝[≠] 0] fun t : ℝ ↦ t := by
    have hm := hdiff.mul (Asymptotics.isBigO_refl (fun t : ℝ ↦ (t ^ 3)⁻¹) (𝓝[≠] 0))
    refine hm.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_ne : t ≠ 0 := ht
      have ht3 : t ^ 3 ≠ 0 := pow_ne_zero 3 ht_ne
      field_simp
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ht
      rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ]
      field_simp
  have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hc0 : Tendsto (fun _ : ℝ ↦ (10 / 18711 : ℝ)) (𝓝[≠] 0) (𝓝 0) := hdiv.trans_tendsto ht0
  have hc1 : Tendsto (fun _ : ℝ ↦ (10 / 18711 : ℝ)) (𝓝[≠] 0) (𝓝 (10 / 18711)) :=
    tendsto_const_nhds
  have heq : (10 / 18711 : ℝ) = 0 := tendsto_nhds_unique hc1 hc0
  norm_num at heq

/-- **Order-8 flat-limit convergence** (Eq. 9):
$(h \alpha_{-2}, h \alpha_{-1}, \beta_{-2}, \beta_{-1}) \to (-25/216, -20/27, -1/36, -4/9)$. -/
theorem weightsD1Ord8_flat_limit :
    Tendsto (fun t : ℝ ↦ weightsD1Ord8 t 0) (𝓝 0) (𝓝 (-25 / 216 : ℝ)) ∧
    Tendsto (fun t : ℝ ↦ weightsD1Ord8 t 1) (𝓝 0) (𝓝 (-20 / 27 : ℝ)) ∧
    Tendsto (fun t : ℝ ↦ weightsD1Ord8 t 2) (𝓝 0) (𝓝 (-1 / 36 : ℝ)) ∧
    Tendsto (fun t : ℝ ↦ weightsD1Ord8 t 3) (𝓝 0) (𝓝 (-4 / 9 : ℝ)) := by
  have h0 := (continuousAt_collocationSol_zero preD1Ord8_ok resD1Ord8_ok (by decide) 0).tendsto
  have h1 := (continuousAt_collocationSol_zero preD1Ord8_ok resD1Ord8_ok (by decide) 1).tendsto
  have h2 := (continuousAt_collocationSol_zero preD1Ord8_ok resD1Ord8_ok (by decide) 2).tendsto
  have h3 := (continuousAt_collocationSol_zero preD1Ord8_ok resD1Ord8_ok (by decide) 3).tendsto
  have hv0 : collocationSol (mkD1Matrix ![2, 1] ![2, 1]) (mkD1Rhs ![2, 1] ![2, 1])
      polyD1Ord8 denomD1Ord8 0 0 = -25 / 216 := by
    rw [collocationSol_zero]; norm_num [polyD1Ord8, denomD1Ord8]
  have hv1 : collocationSol (mkD1Matrix ![2, 1] ![2, 1]) (mkD1Rhs ![2, 1] ![2, 1])
      polyD1Ord8 denomD1Ord8 0 1 = -20 / 27 := by
    rw [collocationSol_zero]; norm_num [polyD1Ord8, denomD1Ord8]
  have hv2 : collocationSol (mkD1Matrix ![2, 1] ![2, 1]) (mkD1Rhs ![2, 1] ![2, 1])
      polyD1Ord8 denomD1Ord8 0 2 = -1 / 36 := by
    rw [collocationSol_zero]; norm_num [polyD1Ord8, denomD1Ord8]
  have hv3 : collocationSol (mkD1Matrix ![2, 1] ![2, 1]) (mkD1Rhs ![2, 1] ![2, 1])
      polyD1Ord8 denomD1Ord8 0 3 = -4 / 9 := by
    rw [collocationSol_zero]; norm_num [polyD1Ord8, denomD1Ord8]
  rw [hv0] at h0; rw [hv1] at h1; rw [hv2] at h2; rw [hv3] at h3
  exact ⟨h0, h1, h2, h3⟩

/-- **Order-8 Local Truncation Error** (Table 1, row 3):
$$\tau_0 = h^8\Bigl(-\frac{2}{3} \varepsilon^8 u'(x_0) - \frac{4}{9} \varepsilon^6 u^{(3)}(x_0) -
  \frac{1}{15} \varepsilon^4 u^{(5)}(x_0) - \frac{1}{315} \varepsilon^2 u^{(7)}(x_0) -
  \frac{1}{22680} u^{(9)}(x_0)\Bigr) + O(h^{10})$$
for every `ContDiff ℝ 11 u`, every $x_0 \in \mathbb{R}$, and every $\varepsilon \in \mathbb{R}$. -/
theorem lteD1Ord8_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ ((11 : ℕ) : ℕ∞) u) (x₀ ε : ℝ) :
    (fun h : ℝ ↦ symFirstDerivLTE ![2, 1] ![2, 1]
        (fun i ↦ weightsD1Ord8 (ε ^ 2 * h ^ 2) (Fin.castAdd 2 i))
        (fun k ↦ weightsD1Ord8 (ε ^ 2 * h ^ 2) (Fin.natAdd 2 k)) u x₀ h -
      h ^ 8 * ((-2 / 3) * ε ^ 8 * deriv u x₀ - (4 / 9) * ε ^ 6 * iteratedDeriv 3 u x₀ -
        (1 / 15) * ε ^ 4 * iteratedDeriv 5 u x₀ - (1 / 315) * ε ^ 2 * iteratedDeriv 7 u x₀ -
        (1 / 22680) * iteratedDeriv 9 u x₀)) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 10 := by
  have h1 := symFirstDerivLTE_sub_polyTau_isBigO ![2, 1] ![2, 1]
    (fun t i ↦ weightsD1Ord8 t (Fin.castAdd 2 i))
    (fun t k ↦ weightsD1Ord8 t (Fin.natAdd 2 k))
    (fun i ↦ polyD1Ord8 (Fin.castAdd 2 i))
    (fun k ↦ polyD1Ord8 (Fin.natAdd 2 k)) denomD1Ord8 4
    (fun i ↦ weightsD1Ord8_isBigO (Fin.castAdd 2 i))
    (fun k ↦ weightsD1Ord8_isBigO (Fin.natAdd 2 k)) hu x₀ ε
  let rem : ℝ → ℝ := fun h ↦
      (-1 / 2268 : ℝ) * ε ^ 2 * iteratedDeriv 9 u x₀ +
      (-8 / 567 : ℝ) * ε ^ 4 * iteratedDeriv 7 u x₀ +
      (-4 / 27 : ℝ) * ε ^ 6 * iteratedDeriv 5 u x₀ +
      (-10 / 27 : ℝ) * ε ^ 8 * iteratedDeriv 3 u x₀ +
      (-503 / 408240 : ℝ) * ε ^ 4 * h ^ 2 * iteratedDeriv 9 u x₀ +
      (-101 / 5670 : ℝ) * ε ^ 6 * h ^ 2 * iteratedDeriv 7 u x₀ +
      (-19 / 756 : ℝ) * ε ^ 8 * h ^ 2 * iteratedDeriv 5 u x₀ +
      (-47 / 40824 : ℝ) * ε ^ 6 * h ^ 4 * iteratedDeriv 9 u x₀ +
      (133 / 40095 : ℝ) * ε ^ 8 * h ^ 4 * iteratedDeriv 7 u x₀ +
      (587789 / 1131641280 : ℝ) * ε ^ 8 * h ^ 6 * iteratedDeriv 9 u x₀
  have hrem_bdd : rem =O[𝓝[≠] 0] fun _ : ℝ ↦ (1 : ℝ) := by
    have hc : Continuous rem := by unfold rem; fun_prop
    exact ((hc.continuousAt (x := (0 : ℝ))).isBigO_one ℝ).mono nhdsWithin_le_nhds
  have h2 : (fun h : ℝ ↦ symFirstDerivPolyTau ![2, 1] ![2, 1]
      (fun i ↦ polyD1Ord8 (Fin.castAdd 2 i)) (fun k ↦ polyD1Ord8 (Fin.natAdd 2 k))
      denomD1Ord8 4 u x₀ ε h -
      h ^ 8 * ((-2 / 3) * ε ^ 8 * deriv u x₀ - (4 / 9) * ε ^ 6 * iteratedDeriv 3 u x₀ -
        (1 / 15) * ε ^ 4 * iteratedDeriv 5 u x₀ - (1 / 315) * ε ^ 2 * iteratedDeriv 7 u x₀ -
        (1 / 22680) * iteratedDeriv 9 u x₀)) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 10 := by
    have hm := (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 10) (𝓝[≠] 0)).mul hrem_bdd
    refine hm.congr' (Filter.Eventually.of_forall fun h ↦ ?_)
      (Filter.Eventually.of_forall fun h ↦ mul_one _)
    dsimp only [rem, polyD1Ord8, denomD1Ord8]
    rw [symFirstDerivPolyTau_def]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, iteratedDeriv_one]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Fin.isValue,
      Fin.castAdd, Fin.castLE, Fin.natAdd, Nat.add_zero, Fin.val_zero, Fin.val_one, Fin.mk_zero,
      Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.factorial,
      IntPoly.eval_cons, IntPoly.eval_nil]
    norm_num
    ring
  exact (h1.add h2).congr' (Filter.Eventually.of_forall fun h ↦ by dsimp only; ring)
    EventuallyEq.rfl

/-- **Counterexample to the double negative in $\beta_{-1}$ in Table 1, Order 8** (line 330):
the printed $-\frac{4}{9} - \frac{-4}{9} t$ evaluates to $-4/9 + 4 t/9$, which fails to match
`weightsD1Ord8 t 3` at order $O(t^2)$, whereas `-4 / 9 - 4 / 9 * t` matches to $O(t^2)$. -/
theorem paper_table1_ord8_betaNeg1_double_neg_discrepancy :
    ¬ ((fun t : ℝ ↦ weightsD1Ord8 t 3 - (-4 / 9 + 4 / 9 * t)) =O[𝓝 0] fun t : ℝ ↦ t ^ 2) ∧
    ((fun t : ℝ ↦ weightsD1Ord8 t 3 - (-4 / 9 - 4 / 9 * t)) =O[𝓝 0] fun t : ℝ ↦ t ^ 2) := by
  have hexact : (fun t : ℝ ↦ weightsD1Ord8 t 3 - (-4 / 9 - 4 / 9 * t)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 2 := by
    have hrem : (fun t : ℝ ↦
        (2 / 81 : ℝ) * t ^ 2 + (14 / 81 : ℝ) * t ^ 3 + (3725 / 112266 : ℝ) * t ^ 4) =O[𝓝 0]
        fun t : ℝ ↦ t ^ 2 :=
      (((Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ 2) (𝓝 0)).const_mul_left _).add
        ((pow_isBigO_pow_of_le (by norm_num : 2 ≤ 3)).const_mul_left _)).add
        ((pow_isBigO_pow_of_le (by norm_num : 2 ≤ 4)).const_mul_left _)
    have hbase := ((weightsD1Ord8_isBigO 3).trans
      (pow_isBigO_pow_of_le (by norm_num : 2 ≤ 5))).add hrem
    refine hbase.congr' (Filter.Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    simp only [polyD1Ord8, denomD1Ord8, Fin.isValue]
    norm_num
    ring
  refine ⟨fun hbad ↦ ?_, hexact⟩
  have hdiff : (fun t : ℝ ↦ (8 / 9 : ℝ) * t ^ 1) =O[𝓝 0] fun t : ℝ ↦ t ^ (1 + 1) :=
    (hexact.sub hbad).congr' (Filter.Eventually.of_forall fun t ↦ by dsimp only; ring)
      EventuallyEq.rfl
  have hc := const_mul_pow_eq_zero_of_isBigO hdiff
  norm_num at hc

/-- **Counterexample to the Order-8 right-column LTE and $\alpha_2$ sign in Table 1** (lines 317,
331): at the limiting weights $(\varepsilon = 0)$ on $u(x) = x^9 / 362880$ at $x_0 = 0, h = 1$,
`symFirstDerivLTE = -1/22680 ≠ -1/630`, and flipping $\alpha_2$ from $+25/216$ to $-25/216$ breaks
exactness on $u(x) = x$ at $x_0 = 0, h = 1$ (giving $79/54 \neq 1$). -/
theorem paper_table1_ord8_rhs_lte_discrepancy :
    symFirstDerivLTE ![2, 1] ![2, 1] ![(-25 / 216 : ℝ), (-20 / 27 : ℝ)]
      ![(-1 / 36 : ℝ), (-4 / 9 : ℝ)] (fun x ↦ x ^ 9 / 362880) 0 1 = -1 / 22680 ∧
    ((-1 / 22680 : ℝ) ≠ -1 / 630) ∧
    symFirstDerivApprox ![2, 1] ![2, 1] ![(-25 / 216 : ℝ), (-20 / 27 : ℝ)]
      ![(-1 / 36 : ℝ), (-4 / 9 : ℝ)] id 0 1 - 2 * (-25 / 216) * id (0 + 2 * 1) = 79 / 54 ∧
    ((79 / 54 : ℝ) ≠ 1) := by
  have hd : ∀ x : ℝ, deriv (fun y : ℝ ↦ y ^ 9 / 362880) x = x ^ 8 / 40320 := by
    intro x
    have hfun : (fun y : ℝ ↦ y ^ 9 / 362880) = fun y ↦ (1 / 362880 : ℝ) * y ^ 9 := by ext y; ring
    rw [← iteratedDeriv_one, hfun, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    norm_num
    ring
  refine ⟨?_, by norm_num, ?_, by norm_num⟩
  · rw [symFirstDerivLTE_eq, symFirstDerivApprox_eq]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hd]
    norm_num
  · rw [symFirstDerivApprox_eq]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      deriv_id, id_eq]
    norm_num

/-! ### 2. Order 10 Formula: Exact & $h^{20}$-Truncated Systems, Flat Limit, and LTE -/

private def qD1Ord10 : Matrix (Fin 5) (Fin 5) IntPoly :=
  Matrix.of ![
    ![
      [4293010301580000, 77274185428440000, 662962209037128000, 3587707736396784000,
       13644173492680816800, 38387907104866862400, 81685680445152463680,
       131383249614626106240, 155177836641936382368, 123222482248602556224],
      [135468325072080000, 1532127676519440000, 7948359691199928000,
       24565495347777384000, 48565610672868946800, 58993412068620572400,
       30244729746706726680, -28755824869841972760, -63845575666500436957,
       -36389859344309579801],
      [-83475200308500000, -1120952689857000000, -6615716784276600000,
       -23127039132397200000, -53501980031788860000, -85403320454457720000,
       -93508251793492536000, -65160177378568272000, -20809142941303093600,
       6414652426714772800],
      [57240137354400000, 744121785607200000, 4562385857069040000,
       17392155552691920000, 45645223430730924000, 85915637769573612000,
       116188043722374452400, 107585318820555061200, 56329564539516243990,
       -1433201274701222130],
      [143100343386000000, 1431003433860000000, 6707503368165600000,
       19374919219656000000, 38057936300944560000, 52749485434245600000,
       51545223933087456000, 34094966557354560000, 13515228374828745600,
       1428191179935456000]
    ],
    ![
      [1219214925648720000, 13789149088674960000, 71535237220799352000,
       221089458129996456000, 437090496055820521200, 530940708617585151600,
       272202567720360540120, -258802423828577754840, -574610180998503932613,
       -327508734098786218209],
      [38473004320470720000, 177734442494568960000, 390987673784259552000,
       621837055225241856000, 884662371325080691200, 1093371131752198041600,
       1134748774140504357120, 1165398488694907484160, 1229406964795756019712,
       961562208163732258816],
      [-23706956887614000000, -159747683333238000000, -374123705935379400000,
       -696704547278539800000, -1072763405594942490000, -1174199750451314730000,
       -1050180772632840849000, -957128098868450223000, -609062020981389660525,
       80807456607903299575],
      [16256199008649600000, 102574326139084800000, 313095225490407360000,
       626813501203169280000, 926800380566476416000, 1037774947583582208000,
       832718538598513881600, 403606454921891020800, 42164821575196508160,
       -73128206631614545920],
      [40640497521624000000, 134514322782840000000, 309362127805130400000,
       583424436358764000000, 837189459526460040000, 982137566461451400000,
       1007765809930598004000, 796097240029660140000, 352471340180102112900,
       10127431337181076500]
    ],
    ![
      [-30051072111060000, -403542968348520000, -2381658042339576000,
       -8325734087662992000, -19260712811443989600, -30745195363604779200,
       -33662970645657312960, -23457663856284577920, -7491291458869113696,
       2309274873617318208],
      [-948278275504560000, -6389907333329520000, -14964948237415176000,
       -27868181891141592000, -42910536223797699600, -46967990018052589200,
       -42007230905313633960, -38285123954738008920, -24362480839255586421,
       3232298264316131983],
      [584326402159500000, 5175462419127000000, 15273143013328200000,
       26760920579593200000, 59139040067155620000, 48513841159160520000,
       77145826678175112000, 37405898714479152000, 40366885803886711200,
       46009216284907835200],
      [-400680961480800000, -3377168103909600000, -11482891918177680000,
       -26120062314506160000, -45171870783867828000, -59301158744944116000,
       -57751647084233902800, -39944602408879911600, -15760854906738373530,
       3275555035357162590],
      [-1001702403702000000, -5437813048668000000, -10318835670343200000,
       -27832583151172800000, -33282085608691920000, -48362734249109280000,
       -40628940361000992000, -27562519680366528000, -11754578925993859200,
       7120580153219347200]
    ],
    ![
      [17172041206320000, 223236535682160000, 1368715757120712000, 5217646665807576000,
       13693567029219277200, 25774691330872083600, 34856413116712335720,
       32275595646166518360, 16898869361854873197, -429960382410366639],
      [541873300288320000, 3419144204636160000, 10436507516346912000,
       20893783373438976000, 30893346018882547200, 34592498252786073600,
       27757284619950462720, 13453548497396367360, 1405494052506550272,
       -2437606887720484864],
      [-333900801234000000, -2814306753258000000, -9569076598481400000,
       -21766718595421800000, -37643225653223190000, -49417632287453430000,
       -48126372570194919000, -33287168674066593000, -13134045755615311275,
       2729629196130968825],
      [228960549417600000, 1831684395340800000, 7183116873092160000,
       18389001217466880000, 34222263173594496000, 48203396823149568000,
       51218085929843289600, 38990931356734156800, 18009198077815848960,
       1413778884321607680],
      [572401373544000000, 2862006867720000000, 8226968832482400000,
       17284786931412000000, 27567496057341240000, 33547684576606200000,
       30953664070310124000, 20627683121665620000, 8224727641341399900,
       187183623468499500]
    ],
    ![
      [4293010301580000, 42930103015800000, 201225101044968000, 581247576589680000,
       1141738089028336800, 1582484563027368000, 1546356717992623680,
       1022848996720636800, 405456851244862368, 42845735398063680],
      [135468325072080000, 448381075942800000, 1031207092683768000,
       1944748121195880000, 2790631531754866800, 3273791888204838000,
       3359219366435326680, 2653657466765533800, 1174904467267007043, 33758104457270255],
      [-83475200308500000, -453151087389000000, -859902972528600000,
       -2319381929264400000, -2773507134057660000, -4030227854092440000,
       -3385745030083416000, -2296876640030544000, -979548243832821600,
       593381679434945600],
      [57240137354400000, 286200686772000000, 822696883248240000, 1728478693141200000,
       2756749605734124000, 3354768457660620000, 3095366407031012400,
       2062768312166562000, 822472764134139990, 18718362346849950],
      [143100343386000000, 286200686772000000, 983489632725600000, 1585378349755200000,
       2617618530486960000, 3223159505485920000, 3354330160992096000,
       2936038587273792000, 1888216574969289600, 808494547052179200]
    ]
  ]

private def dD1Ord10 : Fin 5 → ℕ := ![9, 9, 9, 9, 9]
private def scD1Ord10 : Fin 5 → ℤ :=
  ![101284820324764876800000000, 911563382922883891200000000, 36462535316915355648000000,
    30385446097429463040000000, 3038544609742946304000000]

/-- Exact integer numerator polynomials (over `denomD1Ord10 = 566280000`) of the
Order-10 1D first-derivative Gaussian RBF-HFD weights up to `t ^ 5`. -/
def polyD1Ord10 : Fin 5 → IntPoly :=
  ![
    [-943800, -8494200, -32355180, -61853220, -40447413, 67555863],
    [-95323800, -268039200, -124375680, 317025280, 231522912, -380950912],
    [-401115000, 165165000, 251608500, -289074500, -167046525, 224788175],
    [-28314000, -113256000, -148262400, 10982400, 196436160, 82871040],
    [-283140000, -283140000, 54054000, 148434000, -21779100, -77549100]
  ]

/-- Common positive integer denominator `566280000` for `polyD1Ord10`. -/
def denomD1Ord10 : ℤ := 566280000

/-- Exact dimensionless Order-10 1D first-derivative Gaussian RBF-HFD weight vector
`(h * α_{-3}, h * α_{-2}, h * α_{-1}, β_{-2}, β_{-1})` solving the exact Gaussian collocation
system as a function of $t = \varepsilon^2 h^2$. -/
noncomputable def weightsD1Ord10 (t : ℝ) : Fin 5 → ℝ :=
  collocationSol (mkD1Matrix ![3, 2, 1] ![2, 1]) (mkD1Rhs ![3, 2, 1] ![2, 1])
    polyD1Ord10 denomD1Ord10 t

private theorem preD1Ord10_ok :
    checkPrecondFast (mkD1Matrix ![3, 2, 1] ![2, 1]) qD1Ord10 dD1Ord10 scD1Ord10 = true := by
  decide

private theorem resD1Ord10_ok :
    checkResidualFast (mkD1Matrix ![3, 2, 1] ![2, 1]) (mkD1Rhs ![3, 2, 1] ![2, 1])
      qD1Ord10 dD1Ord10 polyD1Ord10 denomD1Ord10 6 = true := by decide

/-- `weightsD1Ord10` uniquely solves the exact Order-10 Gaussian collocation system near $t = 0$. -/
theorem weightsD1Ord10_spec :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      evalMatrix (mkD1Matrix ![3, 2, 1] ![2, 1]) t *ᵥ weightsD1Ord10 t =
        evalVec (mkD1Rhs ![3, 2, 1] ![2, 1]) t ∧
      ∀ v : Fin 5 → ℝ, evalMatrix (mkD1Matrix ![3, 2, 1] ![2, 1]) t *ᵥ v =
        evalVec (mkD1Rhs ![3, 2, 1] ![2, 1]) t → v = weightsD1Ord10 t :=
  eventually_collocationSol_spec _ _ _ preD1Ord10_ok

/-- **Exact Order-10 Gaussian RBF-HFD weight Taylor expansions**:
* $h \alpha_{-3} = -1/600 - 3 t/200 - 1257 t^2/22000 - 2403 t^3/22000 + O(t^4)$,
* $h \alpha_{-2} = -101/600 - 71 t/150 - 302 t^2/1375 + 6928 t^3/12375 + O(t^4)$,
* $h \alpha_{-1} = -17/24 + 7 t/24 + 391 t^2/880 - 4043 t^3/7920 + O(t^4)$,
* $\beta_{-2} = -1/20 - t/5 - 72 t^2/275 + 16 t^3/825 + O(t^4)$,
* $\beta_{-1} = -1/2 - t/2 + 21 t^2/220 + 173 t^3/660 + O(t^4)$ (proved up to $O(t^6)$). -/
theorem weightsD1Ord10_isBigO (i : Fin 5) :
    (fun t : ℝ ↦ weightsD1Ord10 t i - IntPoly.eval (polyD1Ord10 i) t / (denomD1Ord10 : ℝ)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 6 :=
  isBigO_collocationSol_sub_nhds preD1Ord10_ok resD1Ord10_ok (by decide) i

/-- Replace an `ExpPoly` by its degree-`N` Taylor polynomial scaled by `N!`. -/
def scaledTruncExpPoly (N : ℕ) (L : ExpPoly) : ExpPoly :=
  (List.range (N + 1)).map fun k ↦
    ⟨L.scaledTaylorCoeff k * ((Nat.factorial N / Nat.factorial k : ℕ) : ℤ), k, 0⟩

/-- Paper's $h^{20}$-truncated Order-10 1D first-derivative collocation matrix (Section 3.3,
line 197: replacing each non-constant entry of the unscaled system by its Taylor polynomial up to
$h^{20}$, scaled by $11!$). -/
def matD1Ord10Trunc : Matrix (Fin 5) (Fin 5) ExpPoly :=
  let sPos : Fin 3 → ℤ := ![3, 2, 1]
  let mPos : Fin 2 → ℤ := ![2, 1]
  Matrix.of fun r c ↦
    Fin.addCases
      (fun rS ↦
        let j := sPos rS
        Fin.addCases
          (fun cS ↦ (scaledTruncExpPoly 10
            (ExpPoly.sub (phi1DExp (j - sPos cS)) (phi1DExp (j + sPos cS)))).scale 11)
          (fun cM ↦ (scaledTruncExpPoly 10
            (d1Phi1DExp (j - mPos cM) ++ d1Phi1DExp (j + mPos cM))).scale 11) c)
      (fun rM ↦
        let k := mPos rM
        Fin.addCases
          (fun cS ↦ (scaledTruncExpPoly 10
            (ExpPoly.sub (d1yPhi1DExp (k - sPos cS)) (d1yPhi1DExp (k + sPos cS)))).scale 11)
          (fun cM ↦ scaledTruncExpPoly 11
            (d1xyPhi1DExp (k - mPos cM) ++ d1xyPhi1DExp (k + mPos cM))) c) r

/-- Right-hand side of the paper's $h^{20}$-truncated Order-10 collocation system (scaled by
$11!$). -/
def rhsD1Ord10Trunc : Fin 5 → ExpPoly :=
  let sPos : Fin 3 → ℤ := ![3, 2, 1]
  let mPos : Fin 2 → ℤ := ![2, 1]
  Fin.addCases (motive := fun _ ↦ ExpPoly)
    (fun rS ↦ (scaledTruncExpPoly 10 (d1Phi1DExp (sPos rS))).scale 11)
    (fun rM ↦ scaledTruncExpPoly 11 (d1xyPhi1DExp (mPos rM)))

/-- Exact integer numerator polynomials (over `denomD1Ord10Trunc = 530841600000`) of the
Order-10Trunc 1D first-derivative Gaussian RBF-HFD weights up to `t ^ 3`. -/
def polyD1Ord10Trunc : Fin 5 → IntPoly :=
  ![
    [-884736000, -7962624000, 68756550971373, 1083854991585726],
    [-89358336000, -251265024000, 2170491663185548, 19682098305415276],
    [-376012800000, 154828800000, -1337286829954475, -14961967137244850],
    [-26542080000, -106168320000, 917019433751640, 9866391192651480],
    [-265420800000, -265420800000, 2292946715579100, 17787403255691400]
  ]

/-- Common positive integer denominator `530841600000` for `polyD1Ord10Trunc`. -/
def denomD1Ord10Trunc : ℤ := 530841600000

private def scD1Ord10Trunc : Fin 5 → ℤ :=
  fun i ↦ (Nat.factorial 11 : ℤ) * scD1Ord10 i

/-- Solution of the paper's $h^{20}$-truncated Order-10 collocation system (Section 3.3,
Table 1 row 4). -/
noncomputable def weightsD1Ord10Trunc (t : ℝ) : Fin 5 → ℝ :=
  collocationSol matD1Ord10Trunc rhsD1Ord10Trunc polyD1Ord10Trunc denomD1Ord10Trunc t

private theorem preD1Ord10Trunc_ok :
    checkPrecondFast matD1Ord10Trunc qD1Ord10 dD1Ord10 scD1Ord10Trunc = true := by decide

private theorem resD1Ord10Trunc_ok :
    checkResidualFast matD1Ord10Trunc rhsD1Ord10Trunc qD1Ord10 dD1Ord10
      polyD1Ord10Trunc denomD1Ord10Trunc 4 = true := by decide

/-- **Exact reproduction of Table 1, Order 10** (lines 336–352): solving the $h^{20}$-truncated
collocation system `matD1Ord10Trunc` reproduces every rational coefficient reported in Table 1
(including $+7639616774597 / 58982400000$, $+542622915796387 / 132710400000$, etc.) to $O(t^4)$. -/
theorem weightsD1Ord10Trunc_isBigO (i : Fin 5) :
    (fun t : ℝ ↦ weightsD1Ord10Trunc t i -
      IntPoly.eval (polyD1Ord10Trunc i) t / (denomD1Ord10Trunc : ℝ)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 4 :=
  isBigO_collocationSol_sub_nhds preD1Ord10Trunc_ok resD1Ord10Trunc_ok (by decide) i

/-- **Order-10 flat-limit convergence** (Eq. 10):
$(h \alpha_{-3}, h \alpha_{-2}, h \alpha_{-1}, \beta_{-2}, \beta_{-1}) \to
(-1/600, -101/600, -17/24, -1/20, -1/2)$, matching Lele Table 2. -/
theorem weightsD1Ord10_flat_limit :
    Tendsto (fun t : ℝ ↦ weightsD1Ord10 t 0) (𝓝 0) (𝓝 (-1 / 600 : ℝ)) ∧
    Tendsto (fun t : ℝ ↦ weightsD1Ord10 t 1) (𝓝 0) (𝓝 (-101 / 600 : ℝ)) ∧
    Tendsto (fun t : ℝ ↦ weightsD1Ord10 t 2) (𝓝 0) (𝓝 (-17 / 24 : ℝ)) ∧
    Tendsto (fun t : ℝ ↦ weightsD1Ord10 t 3) (𝓝 0) (𝓝 (-1 / 20 : ℝ)) ∧
    Tendsto (fun t : ℝ ↦ weightsD1Ord10 t 4) (𝓝 0) (𝓝 (-1 / 2 : ℝ)) := by
  have h0 := (continuousAt_collocationSol_zero preD1Ord10_ok resD1Ord10_ok (by decide) 0).tendsto
  have h1 := (continuousAt_collocationSol_zero preD1Ord10_ok resD1Ord10_ok (by decide) 1).tendsto
  have h2 := (continuousAt_collocationSol_zero preD1Ord10_ok resD1Ord10_ok (by decide) 2).tendsto
  have h3 := (continuousAt_collocationSol_zero preD1Ord10_ok resD1Ord10_ok (by decide) 3).tendsto
  have h4 := (continuousAt_collocationSol_zero preD1Ord10_ok resD1Ord10_ok (by decide) 4).tendsto
  have hv0 : collocationSol (mkD1Matrix ![3, 2, 1] ![2, 1]) (mkD1Rhs ![3, 2, 1] ![2, 1])
      polyD1Ord10 denomD1Ord10 0 0 = -1 / 600 := by
    rw [collocationSol_zero]; norm_num [polyD1Ord10, denomD1Ord10]
  have hv1 : collocationSol (mkD1Matrix ![3, 2, 1] ![2, 1]) (mkD1Rhs ![3, 2, 1] ![2, 1])
      polyD1Ord10 denomD1Ord10 0 1 = -101 / 600 := by
    rw [collocationSol_zero]; norm_num [polyD1Ord10, denomD1Ord10]
  have hv2 : collocationSol (mkD1Matrix ![3, 2, 1] ![2, 1]) (mkD1Rhs ![3, 2, 1] ![2, 1])
      polyD1Ord10 denomD1Ord10 0 2 = -17 / 24 := by
    rw [collocationSol_zero]; norm_num [polyD1Ord10, denomD1Ord10]
  have hv3 : collocationSol (mkD1Matrix ![3, 2, 1] ![2, 1]) (mkD1Rhs ![3, 2, 1] ![2, 1])
      polyD1Ord10 denomD1Ord10 0 3 = -1 / 20 := by
    rw [collocationSol_zero]; norm_num [polyD1Ord10, denomD1Ord10]
  have hv4 : collocationSol (mkD1Matrix ![3, 2, 1] ![2, 1]) (mkD1Rhs ![3, 2, 1] ![2, 1])
      polyD1Ord10 denomD1Ord10 0 4 = -1 / 2 := by
    rw [collocationSol_zero]; norm_num [polyD1Ord10, denomD1Ord10]
  rw [hv0] at h0; rw [hv1] at h1; rw [hv2] at h2; rw [hv3] at h3; rw [hv4] at h4
  exact ⟨h0, h1, h2, h3, h4⟩

/-- **Order-10 Local Truncation Error** (Table 1, row 4):
$$\tau_0 = h^{10}\Bigl(\frac{6}{5}\varepsilon^{10} u'(x_0) + \varepsilon^8 u^{(3)}(x_0) +
  \frac{55440}{277200} \varepsilon^6 u^{(5)}(x_0) + \frac{3960}{277200} \varepsilon^4 u^{(7)}(x_0) +
  \frac{110}{277200} \varepsilon^2 u^{(9)}(x_0) + \frac{1}{277200} u^{(11)}(x_0)\Bigr) + O(h^{12})$$
for every `ContDiff ℝ 13 u`, every $x_0 \in \mathbb{R}$, and every $\varepsilon \in \mathbb{R}$. -/
theorem lteD1Ord10_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ ((13 : ℕ) : ℕ∞) u) (x₀ ε : ℝ) :
    (fun h : ℝ ↦ symFirstDerivLTE ![3, 2, 1] ![2, 1]
        (fun i ↦ weightsD1Ord10 (ε ^ 2 * h ^ 2) (Fin.castAdd 2 i))
        (fun k ↦ weightsD1Ord10 (ε ^ 2 * h ^ 2) (Fin.natAdd 3 k)) u x₀ h -
      h ^ 10 * ((6 / 5) * ε ^ 10 * deriv u x₀ + ε ^ 8 * iteratedDeriv 3 u x₀ +
        (55440 / 277200) * ε ^ 6 * iteratedDeriv 5 u x₀ +
        (3960 / 277200) * ε ^ 4 * iteratedDeriv 7 u x₀ +
        (110 / 277200) * ε ^ 2 * iteratedDeriv 9 u x₀ +
        (1 / 277200) * iteratedDeriv 11 u x₀)) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 12 := by
  have h1 := symFirstDerivLTE_sub_polyTau_isBigO ![3, 2, 1] ![2, 1]
    (fun t i ↦ weightsD1Ord10 t (Fin.castAdd 2 i))
    (fun t k ↦ weightsD1Ord10 t (Fin.natAdd 3 k))
    (fun i ↦ polyD1Ord10 (Fin.castAdd 2 i))
    (fun k ↦ polyD1Ord10 (Fin.natAdd 3 k)) denomD1Ord10 5
    (fun i ↦ weightsD1Ord10_isBigO (Fin.castAdd 2 i))
    (fun k ↦ weightsD1Ord10_isBigO (Fin.natAdd 3 k)) hu x₀ ε
  let rem : ℝ → ℝ := fun h ↦
      (19 / 277200 : ℝ) * ε ^ 2 * iteratedDeriv 11 u x₀ +
      (323 / 92400 : ℝ) * ε ^ 4 * iteratedDeriv 9 u x₀ +
      (817 / 11550 : ℝ) * ε ^ 6 * iteratedDeriv 7 u x₀ +
      (589 / 1100 : ℝ) * ε ^ 8 * iteratedDeriv 5 u x₀ +
      (57 / 55 : ℝ) * ε ^ 10 * iteratedDeriv 3 u x₀ +
      (647 / 1694000 : ℝ) * ε ^ 4 * h ^ 2 * iteratedDeriv 11 u x₀ +
      (4379 / 415800 : ℝ) * ε ^ 6 * h ^ 2 * iteratedDeriv 9 u x₀ +
      (2377 / 23100 : ℝ) * ε ^ 8 * h ^ 2 * iteratedDeriv 7 u x₀ +
      (29 / 550 : ℝ) * ε ^ 10 * h ^ 2 * iteratedDeriv 5 u x₀ +
      (42223 / 45738000 : ℝ) * ε ^ 6 * h ^ 4 * iteratedDeriv 11 u x₀ +
      (13080401 / 1189188000 : ℝ) * ε ^ 8 * h ^ 4 * iteratedDeriv 9 u x₀ +
      (-724819 / 16516500 : ℝ) * ε ^ 10 * h ^ 4 * iteratedDeriv 7 u x₀ +
      (206101003 / 261621360000 : ℝ) * ε ^ 8 * h ^ 6 * iteratedDeriv 11 u x₀ +
      (-21866737 / 2378376000 : ℝ) * ε ^ 10 * h ^ 6 * iteratedDeriv 9 u x₀ +
      (-79126153 / 87207120000 : ℝ) * ε ^ 10 * h ^ 8 * iteratedDeriv 11 u x₀
  have hrem_bdd : rem =O[𝓝[≠] 0] fun _ : ℝ ↦ (1 : ℝ) := by
    have hc : Continuous rem := by unfold rem; fun_prop
    exact ((hc.continuousAt (x := (0 : ℝ))).isBigO_one ℝ).mono nhdsWithin_le_nhds
  have h2 : (fun h : ℝ ↦ symFirstDerivPolyTau ![3, 2, 1] ![2, 1]
      (fun i ↦ polyD1Ord10 (Fin.castAdd 2 i)) (fun k ↦ polyD1Ord10 (Fin.natAdd 3 k))
      denomD1Ord10 5 u x₀ ε h -
      h ^ 10 * ((6 / 5) * ε ^ 10 * deriv u x₀ + ε ^ 8 * iteratedDeriv 3 u x₀ +
        (55440 / 277200) * ε ^ 6 * iteratedDeriv 5 u x₀ +
        (3960 / 277200) * ε ^ 4 * iteratedDeriv 7 u x₀ +
        (110 / 277200) * ε ^ 2 * iteratedDeriv 9 u x₀ +
        (1 / 277200) * iteratedDeriv 11 u x₀)) =O[𝓝[≠] 0]
      fun h : ℝ ↦ h ^ 12 := by
    have hm := (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 12) (𝓝[≠] 0)).mul hrem_bdd
    refine hm.congr' (Filter.Eventually.of_forall fun h ↦ ?_)
      (Filter.Eventually.of_forall fun h ↦ mul_one _)
    dsimp only [rem, polyD1Ord10, denomD1Ord10]
    rw [symFirstDerivPolyTau_def]
    rw [Fin.sum_univ_three, Fin.sum_univ_two, iteratedDeriv_one]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Fin.isValue,
      Fin.castAdd, Fin.castLE, Fin.natAdd, Nat.add_zero, Fin.val_zero, Fin.val_one, Fin.mk_zero,
      Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.factorial,
      IntPoly.eval_cons, IntPoly.eval_nil]
    norm_num
    ring
  exact (h1.add h2).congr' (Filter.Eventually.of_forall fun h ↦ by dsimp only; ring)
    EventuallyEq.rfl

/-- **Counterexample to the `+` sign in Equation (8)** (`\label{1D_Tenth_Order_Scheme}`,
line 194): at the Order-10 limiting weights on $u(x) = x$ at $x_0 = 0, h = 1$, the antisymmetric
stencil `symFirstDerivApprox` reproduces $u'(0) = 1$, whereas replacing `u (0 - k) - u (0 + k)` by
`u (0 - k) + u (0 + k)` collapses the function-value sum to $0$ and yields $-11/10 \neq 1$. -/
theorem paper_eq8_d1_ord10_sign_discrepancy :
    let a : Fin 3 → ℝ := ![(-1 / 600 : ℝ), (-101 / 600 : ℝ), (-17 / 24 : ℝ)]
    let b : Fin 2 → ℝ := ![(-1 / 20 : ℝ), (-1 / 2 : ℝ)]
    let s : Fin 3 → ℝ := ![3, 2, 1]
    let m : Fin 2 → ℝ := ![2, 1]
    symFirstDerivApprox s m a b id 0 1 = 1 ∧
    (∑ i : Fin 3, (a i / 1) * (id (0 - s i * 1) + id (0 + s i * 1))) +
      (∑ k : Fin 2, b k * (deriv id (0 - m k * 1) + deriv id (0 + m k * 1))) = -11 / 10 ∧
    (-11 / 10 : ℝ) ≠ 1 := by
  dsimp only
  rw [symFirstDerivApprox_eq]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, deriv_id, id_eq]
  norm_num

/-- **Divergence at $O(t^2)$ between the exact Order-10 weight `weightsD1Ord10 t 0` and the
$h^{20}$-truncated weight `weightsD1Ord10Trunc t 0`** (Section 3.3, Table 1 row 4, line 336):
the exact Gaussian collocation weight has $t^2$ coefficient $-1257/22000$, whereas the
$h^{20}$-truncated system yields $+7639616774597/58982400000$. -/
theorem paper_table1_ord10_trunc_t2_divergence :
    ((fun t : ℝ ↦ weightsD1Ord10 t 0 -
        (-1 / 600 - 3 / 200 * t - 1257 / 22000 * t ^ 2)) =O[𝓝 0] fun t : ℝ ↦ t ^ 3) ∧
    ((fun t : ℝ ↦ weightsD1Ord10Trunc t 0 -
        (-1 / 600 - 3 / 200 * t + 7639616774597 / 58982400000 * t ^ 2)) =O[𝓝 0]
      fun t : ℝ ↦ t ^ 3) ∧
    ((-1257 / 22000 : ℝ) ≠ 7639616774597 / 58982400000) := by
  refine ⟨?_, ?_, by norm_num⟩
  · have hrem : (fun t : ℝ ↦
        (-61853220 / 566280000 : ℝ) * t ^ 3 + (-40447413 / 566280000 : ℝ) * t ^ 4 +
        (67555863 / 566280000 : ℝ) * t ^ 5) =O[𝓝 0] fun t : ℝ ↦ t ^ 3 :=
      (((Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ 3) (𝓝 0)).const_mul_left _).add
        ((pow_isBigO_pow_of_le (by norm_num : 3 ≤ 4)).const_mul_left _)).add
        ((pow_isBigO_pow_of_le (by norm_num : 3 ≤ 5)).const_mul_left _)
    have hbase := ((weightsD1Ord10_isBigO 0).trans
      (pow_isBigO_pow_of_le (by norm_num : 3 ≤ 6))).add hrem
    refine hbase.congr' (Filter.Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    dsimp only [polyD1Ord10, denomD1Ord10, Fin.isValue, Matrix.cons_val_zero]
    rw [IntPoly.eval_cons, IntPoly.eval_cons, IntPoly.eval_cons, IntPoly.eval_cons,
      IntPoly.eval_cons, IntPoly.eval_cons, IntPoly.eval_nil]
    norm_num
    ring
  · have hrem : (fun t : ℝ ↦
        (1083854991585726 / 530841600000 : ℝ) * t ^ 3) =O[𝓝 0] fun t : ℝ ↦ t ^ 3 :=
      (Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ 3) (𝓝 0)).const_mul_left _
    have hbase := ((weightsD1Ord10Trunc_isBigO 0).trans
      (pow_isBigO_pow_of_le (by norm_num : 3 ≤ 4))).add hrem
    refine hbase.congr' (Filter.Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    dsimp only [polyD1Ord10Trunc, denomD1Ord10Trunc, Fin.isValue, Matrix.cons_val_zero]
    rw [IntPoly.eval_cons, IntPoly.eval_cons, IntPoly.eval_cons, IntPoly.eval_cons,
      IntPoly.eval_nil]
    norm_num
    ring

end Papers.arxiv_2412_10036
