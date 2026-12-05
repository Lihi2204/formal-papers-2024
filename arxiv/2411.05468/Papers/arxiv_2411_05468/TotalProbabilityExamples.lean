module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Hofer-Szabó, Szilárd Szalay,
   "Noncommuting common causes revisited", arXiv:2411.05468 (v1),
   https://arxiv.org/abs/2411.05468v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2411_05468.TotalProbability

/-!
# Law of Total Probability: Parametric Two-Qubit Families and Appendix A.2

Formalizes Section 4.2 Examples 2–5 (`\label{eq:CCSclassULTPstate}`–`\label{eq:CCStwitLTPspecpsi}`,
`ccsNtratVec`, `ccs22Ntrat`, and non-LTP of `ccsNtratUVec`/`ccs22NtratU` in `bell0Vec`) and Appendix
A.2 (`\label{appsec:2x2.CCSLTP}`, `\label{eq:quadr}`–`\label{eq:theta}`) of Hofer-Szabó and Szalay,
*Noncommuting common causes revisited* (`arXiv:2411.05468v1`).

## Source correspondence
* `2025_NoncommutingCCS.tex` (`arXiv:2411.05468v1`):
  `\label{eq:CCSclassULTPstate}`–`\label{eq:CCStwitLTPspecpsi}`, `L1482–1497`,
  `\label{appsec:2x2.CCSLTP}` (`\label{eq:quadr}`–`\label{eq:theta}`).

## Formalization notes
* Appendix A.2 `\label{eq:theta}` (`L2305–2312`): rewriting `v / √(u² + v²)` via `√(sin² θ) = sin θ`
  holds on `sin θ > 0` (`ltpParam_eq_gen_of_sin_pos`); for `sin θ < 0`, `cos θ ≠ 0`, the unswapped
  pair `(ltpParamA θ, ltpParamB θ)` violates LTP (`not_obeysLTP_ccsClassUVec_ltpParam_of_sin_neg`).
-/

public section
open scoped ComplexOrder InnerProductSpace TensorProduct
namespace Papers.arxiv_2411_05468

section Examples2And3AppendixA2
private lemma norm_sq_div_sqrt2 (x : ℝ) : ‖((x : ℂ) / Real.sqrt 2)‖ ^ 2 = x ^ 2 / 2 := by
  rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, sq_abs,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
/-- State family `(a|00⟩ + b|01⟩ + b|10⟩ - a|11⟩) / √2`. -/
noncomputable def ccsClassULTPStateVec (a b : ℝ) : TwoQubitSpace :=
  mkTwoQubitVec (a / Real.sqrt 2) (b / Real.sqrt 2) (b / Real.sqrt 2) (-(a / Real.sqrt 2))
lemma ccsClassULTPStateVec_def (a b : ℝ) : ccsClassULTPStateVec a b =
    mkTwoQubitVec (a / Real.sqrt 2) (b / Real.sqrt 2) (b / Real.sqrt 2)
      (-(a / Real.sqrt 2)) := by rfl
/-- State family `(a|00⟩ + b|01⟩ + b|10⟩ + a|11⟩) / √2`. -/
noncomputable def ccsTwistLTPStateVec (a b : ℝ) : TwoQubitSpace :=
  mkTwoQubitVec (a / Real.sqrt 2) (b / Real.sqrt 2) (b / Real.sqrt 2) (a / Real.sqrt 2)
lemma ccsTwistLTPStateVec_def (a b : ℝ) : ccsTwistLTPStateVec a b =
    mkTwoQubitVec (a / Real.sqrt 2) (b / Real.sqrt 2) (b / Real.sqrt 2) (a / Real.sqrt 2) := by rfl
private lemma ccsTwistLTPStateVec_eq_family (a b : ℝ) :
    ccsTwistLTPStateVec a b = cltpStateFamilyVec a b := by
  rw [ccsTwistLTPStateVec_def, cltpStateFamilyVec_def]; congr 1 <;> ring
/-- Unit norm, entanglement (`ampDet = -1/2`), and `corrDelta = (a² - b²) / 4` of
`ccsClassULTPStateVec a b` when `a² + b² = 1` (`L1384–1388`). -/
theorem ccsClassULTPStateVec_properties {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ‖ccsClassULTPStateVec a b‖ = 1 ∧ ¬ IsSeparablePureState (ccsClassULTPStateVec a b) ∧
      corrDelta (pureState (ccsClassULTPStateVec a b)) stdEventA stdEventB =
        (((a ^ 2 - b ^ 2) / 4 : ℝ) : ℂ) := by
  have hn : ‖ccsClassULTPStateVec a b‖ = 1 := by
    have hsq : ‖ccsClassULTPStateVec a b‖ ^ 2 = 1 := by
      rw [ccsClassULTPStateVec_def, mkTwoQubitVec_def, norm_sq_twoQubitVec, norm_neg]
      simp only [norm_sq_div_sqrt2]; linarith
    nlinarith [norm_nonneg (ccsClassULTPStateVec a b)]
  refine ⟨hn, ?_, ?_⟩
  · rw [isSeparablePureState_iff, isDecomposable_iff_ampDet_eq_zero stdQubitBasis stdQubitBasis,
      ccsClassULTPStateVec_def, mkTwoQubitVec_def, ampDet_twoQubitVec]
    have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have habC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
    rw [show (a : ℂ) / Real.sqrt 2 * -((a : ℂ) / Real.sqrt 2) -
        (b : ℂ) / Real.sqrt 2 * ((b : ℂ) / Real.sqrt 2) =
        -(((a : ℂ) ^ 2 + (b : ℂ) ^ 2) / (Real.sqrt 2 : ℂ) ^ 2) by ring, habC, hs]; norm_num
  · rw [stdEventA_def, stdEventB_def, corrDelta_twoQubit_pureState stdQubitBasis stdQubitBasis hn,
      ccsClassULTPStateVec_def, mkTwoQubitVec_def, probDet_twoQubitVec, norm_neg]
    congr 1; simp only [norm_sq_div_sqrt2]; nlinarith
/-- Unit norm, separability `a² = b²`, and `corrDelta` of `ccsTwistLTPStateVec a b` (`L1440`). -/
theorem ccsTwistLTPStateVec_properties {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ‖ccsTwistLTPStateVec a b‖ = 1 ∧
      (IsSeparablePureState (ccsTwistLTPStateVec a b) ↔ a ^ 2 = b ^ 2) ∧
      corrDelta (pureState (ccsTwistLTPStateVec a b)) stdEventA stdEventB =
        (((a ^ 2 - b ^ 2) / 4 : ℝ) : ℂ) := by
  have habC : ‖(a : ℂ)‖ ^ 2 + ‖(b : ℂ)‖ ^ 2 = 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hab
  rcases cltpStateFamilyVec_norm_and_corrDelta habC with ⟨hn, hc⟩
  rw [ccsTwistLTPStateVec_eq_family]
  exact ⟨hn, by rw [isSeparablePureState_cltpStateFamilyVec_iff]; exact_mod_cast Iff.rfl,
    by rw [hc]; simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]⟩
/-- Appendix A.2 coefficient `u(θ) = -(1/2) sin² θ (1 + 2 cos² θ)`. -/
noncomputable def ltpCoeffU (θ : ℝ) : ℝ := -(1 / 2) * Real.sin θ ^ 2 * (1 + 2 * Real.cos θ ^ 2)
lemma ltpCoeffU_def (θ : ℝ) :
    ltpCoeffU θ = -(1 / 2) * Real.sin θ ^ 2 * (1 + 2 * Real.cos θ ^ 2) := by rfl
/-- Appendix A.2 coefficient `v(θ) = cos³ θ sin θ` (`\label{eq:simpluv}`, `L2266`). -/
noncomputable def ltpCoeffV (θ : ℝ) : ℝ := Real.cos θ ^ 3 * Real.sin θ
lemma ltpCoeffV_def (θ : ℝ) : ltpCoeffV θ = Real.cos θ ^ 3 * Real.sin θ := by rfl
/-- Equivalence of `ltpCoeffU`, `ltpCoeffV` with `\label{eq:u}`, `\label{eq:v}` (`L2248–2252`),
plus `u² + v² = (1/4) sin² θ (1 + 3 cos² θ)` (`L2268`). -/
theorem ltpCoeffUV_identities (θ : ℝ) :
    ltpCoeffU θ = Real.cos θ ^ 2 * ((1 + Real.cos θ ^ 2) / 2) + Real.sin θ ^ 4 / 2 - 1 ∧
      ltpCoeffU θ = -Real.sin θ ^ 2 * ((1 + Real.cos θ ^ 2) / 2) -
        Real.cos θ ^ 2 * Real.sin θ ^ 2 / 2 ∧
      ltpCoeffV θ = Real.cos θ * Real.sin θ * ((1 + Real.cos θ ^ 2) / 2 - Real.sin θ ^ 2 / 2) ∧
      ltpCoeffU θ ^ 2 + ltpCoeffV θ ^ 2 = (1 / 4) * Real.sin θ ^ 2 * (1 + 3 * Real.cos θ ^ 2) := by
  have hcs := Real.cos_sq_add_sin_sq θ; rw [ltpCoeffU_def, ltpCoeffV_def]
  exact ⟨by linear_combination -((Real.cos θ ^ 2 + Real.sin θ ^ 2 + 2) / 2) * hcs, by ring,
    by linear_combination (Real.cos θ * Real.sin θ / 2) * hcs,
    by linear_combination ((1 / 4) * Real.sin θ ^ 2 * (1 + 2 * Real.cos θ ^ 2) ^ 2) * hcs⟩
/-- `u(θ)² + v(θ)² > 0` whenever `sin θ ≠ 0` (`θ ∉ πℤ`). -/
theorem ltpCoeffU_sq_add_ltpCoeffV_sq_pos {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    0 < ltpCoeffU θ ^ 2 + ltpCoeffV θ ^ 2 := by
  rw [(ltpCoeffUV_identities θ).2.2.2]; have := sq_pos_of_ne_zero hsin
  have : 0 < 1 + 3 * Real.cos θ ^ 2 := by nlinarith [sq_nonneg (Real.cos θ)]
  positivity
private lemma norm_sq_inner_state_real (a b y0 y1 y2 y3 : ℝ) :
    ‖⟪ccsClassULTPStateVec a b, mkTwoQubitVec (y0 : ℂ) (y1 : ℂ) (y2 : ℂ) (y3 : ℂ)⟫_ℂ‖ ^ 2 =
      (a * (y0 - y3) + b * (y1 + y2)) ^ 2 / 2 := by
  rw [ccsClassULTPStateVec_def, mkTwoQubitVec_def, mkTwoQubitVec_def, inner_twoQubitVec]
  have heq : star ((a : ℂ) / Real.sqrt 2) * y0 + star ((b : ℂ) / Real.sqrt 2) * y1 +
      star ((b : ℂ) / Real.sqrt 2) * y2 + star (-((a : ℂ) / Real.sqrt 2)) * y3 =
      ((a * (y0 - y3) + b * (y1 + y2) : ℝ) : ℂ) / Real.sqrt 2 := by
    simp only [RCLike.star_def, map_neg, map_div₀, Complex.conj_ofReal]; push_cast; ring
  rw [heq, norm_sq_div_sqrt2]
/-- Exact quadratic LTP equivalence (`\label{eq:quadr}`, `L2236–2243`) for `ccsClassUVec θ`. -/
theorem obeysLTP_ccsClassUVec_iff_quadr (θ a b : ℝ) :
    ObeysLTP (pureState (ccsClassULTPStateVec a b)) stdEventA stdEventB
        (fun k ↦ projVec (ccsClassUVec θ k)) ↔
      ltpCoeffU θ * (a ^ 2 - b ^ 2) + 2 * ltpCoeffV θ * a * b = 0 := by
  rw [stdEventA_def, stdEventB_def, obeysLTP_twoQubit_atomic_pureState_iff stdQubitBasis
    stdQubitBasis _ (isAtomicPartition_iff.mp (isAtomicPartition_ccsClassUVec θ)).1]
  have hhalf := Real.cos_sq_add_sin_sq (θ / 2)
  have hcos : Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = Real.cos θ := by
    have h := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h; linarith
  have hsin : 2 * Real.cos (θ / 2) * Real.sin (θ / 2) = Real.sin θ := by
    have h := Real.sin_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h; linarith
  let c := Real.cos (θ / 2); let s := Real.sin (θ / 2)
  let q0 := (a * (c ^ 2 - s ^ 2) + b * (2 * c * s)) ^ 2 / 2
  let q1 := (a * (2 * c * s) - b * (c ^ 2 - s ^ 2)) ^ 2 / 2
  have hq : ‖⟪ccsClassULTPStateVec a b, ccsClassUVec θ 0⟫_ℂ‖ ^ 2 = q0 ∧
      ‖⟪ccsClassULTPStateVec a b, ccsClassUVec θ 1⟫_ℂ‖ ^ 2 = q1 ∧
      ‖⟪ccsClassULTPStateVec a b, ccsClassUVec θ 2⟫_ℂ‖ ^ 2 = q1 ∧
      ‖⟪ccsClassULTPStateVec a b, ccsClassUVec θ 3⟫_ℂ‖ ^ 2 = q0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [q0, q1, c, s, ccsClassUVec_0, ccsClassUVec_1,
      ccsClassUVec_2, ccsClassUVec_3, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
      norm_sq_inner_state_real]; ring)
  rcases hq with ⟨hq0, hq1, hq2, hq3⟩
  let Q := ltpCoeffU θ * (a ^ 2 - b ^ 2) + 2 * ltpCoeffV θ * a * b
  have hQ : Q = (-(1 / 2) * (2 * c * s) ^ 2 * ((c ^ 2 + s ^ 2) ^ 2 + 2 * (c ^ 2 - s ^ 2) ^ 2) *
      (a ^ 2 - b ^ 2) + 2 * ((c ^ 2 - s ^ 2) ^ 3 * (2 * c * s)) * a * b) := by
    dsimp only [Q]; rw [ltpCoeffU_def, ltpCoeffV_def, hhalf, hcos, hsin]; ring
  have hdiag : q0 * (c ^ 4 + s ^ 4) + q1 * (2 * c ^ 2 * s ^ 2) - a ^ 2 / 2 = Q / 2 := by
    rw [hQ]; linear_combination (a ^ 2 / 2) * ((c ^ 2 + s ^ 2) ^ 3 + (c ^ 2 + s ^ 2) ^ 2 +
      (c ^ 2 + s ^ 2) + 1) * hhalf
  have hoff : q0 * (2 * c ^ 2 * s ^ 2) + q1 * (c ^ 4 + s ^ 4) - b ^ 2 / 2 = -(Q / 2) := by
    rw [hQ]; linear_combination (b ^ 2 / 2) * ((c ^ 2 + s ^ 2) ^ 3 + (c ^ 2 + s ^ 2) ^ 2 +
      (c ^ 2 + s ^ 2) + 1) * hhalf
  simp only [Fin.forall_fin_two, Fin.isValue, Fin.sum_univ_four, hq0, hq1, hq2, hq3]
  simp only [ccsClassUVec_0, ccsClassUVec_1, ccsClassUVec_2, ccsClassUVec_3,
    ccsClassULTPStateVec_def, mkTwoQubitVec_def, inner_basis_twoQubitVec_00,
    inner_basis_twoQubitVec_01, inner_basis_twoQubitVec_10, inner_basis_twoQubitVec_11, norm_neg,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_div_sqrt2]
  exact ⟨fun ⟨⟨h00, _⟩, _⟩ ↦ by linear_combination 2 * h00 - 2 * hdiag,
    fun h0 ↦ ⟨⟨by linear_combination hdiag + h0 / 2, by linear_combination hoff - h0 / 2⟩,
      ⟨by linear_combination hoff - h0 / 2, by linear_combination hdiag + h0 / 2⟩⟩⟩
/-- Exact quadratic LTP equivalence (`\label{eq:quadr}`, `L1445–1449`) for `ccsTwistVec θ`. -/
theorem obeysLTP_ccsTwistVec_iff_quadr (θ a b : ℝ) :
    ObeysLTP (pureState (ccsTwistLTPStateVec a b)) stdEventA stdEventB
        (fun k ↦ projVec (ccsTwistVec θ k)) ↔
      ltpCoeffU θ * (a ^ 2 - b ^ 2) + 2 * ltpCoeffV θ * a * b = 0 := by
  let φ : Fin 2 × Fin 2 → ℝ := fun ij ↦ if ij = (1, 1) then Real.pi else 0
  have hpi : Complex.exp (Complex.I * Real.pi) = -1 := by rw [mul_comm, Complex.exp_pi_mul_I]
  have hV (c00 c01 c10 c11 : ℂ) :
      diagPhaseOp stdQubitBasis stdQubitBasis φ (mkTwoQubitVec c00 c01 c10 c11) =
        mkTwoQubitVec c00 c01 c10 (-c11) := by
    rw [eq_twoQubitVec stdQubitBasis stdQubitBasis (diagPhaseOp _ _ _ _), mkTwoQubitVec_def]
    simp only [inner_basis_diagPhaseOp, φ, mkTwoQubitVec_def, inner_basis_twoQubitVec_00,
      inner_basis_twoQubitVec_01, inner_basis_twoQubitVec_10, inner_basis_twoQubitVec_11]
    simp [twoQubitVec_def, hpi]
  have hψ : diagPhaseOp stdQubitBasis stdQubitBasis φ (ccsClassULTPStateVec a b) =
      ccsTwistLTPStateVec a b := by
    rw [ccsClassULTPStateVec_def, hV, neg_neg, ccsTwistLTPStateVec_def]
  have hγ : (fun k ↦ diagPhaseOp stdQubitBasis stdQubitBasis φ (ccsClassUVec θ k)) =
      ccsTwistVec θ := by
    ext k; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ccsClassUVec_0,
      ccsClassUVec_1, ccsClassUVec_2, ccsClassUVec_3, ccsTwistVec_0, ccsTwistVec_1, ccsTwistVec_2,
      ccsTwistVec_3, hV]
  have hpartU := (isAtomicPartition_iff.mp (isAtomicPartition_ccsClassUVec θ)).1
  have hpartT : IsPartition (fun k ↦ projVec (diagPhaseOp stdQubitBasis stdQubitBasis φ
      (ccsClassUVec θ k))) := by
    change IsPartition (fun k ↦ projVec ((fun j ↦ diagPhaseOp _ _ φ (ccsClassUVec θ j)) k))
    rw [hγ]; exact (isAtomicPartition_iff.mp (isAtomicPartition_ccsTwistVec θ)).1
  rw [← hψ, ← hγ, stdEventA_def, stdEventB_def,
    obeysLTP_twoQubit_diagPhaseOp_iff stdQubitBasis stdQubitBasis φ _ hpartU hpartT,
    ← stdEventA_def, ← stdEventB_def, obeysLTP_ccsClassUVec_iff_quadr]
private noncomputable def ltpCosXi (θ : ℝ) : ℝ :=
  2 * Real.cos θ ^ 3 / Real.sqrt (1 + 3 * Real.cos θ ^ 2)
/-- Closed-form continuous parameter `a(θ)` of `\label{eq:theta}` (`L2310`). -/
noncomputable def ltpParamA (θ : ℝ) : ℝ :=
  Real.sqrt ((1 + 2 * Real.cos θ ^ 3 / Real.sqrt (1 + 3 * Real.cos θ ^ 2)) / 2)
lemma ltpParamA_def (θ : ℝ) : ltpParamA θ =
    Real.sqrt ((1 + 2 * Real.cos θ ^ 3 / Real.sqrt (1 + 3 * Real.cos θ ^ 2)) / 2) := by rfl
/-- Closed-form continuous parameter `b(θ)` of `\label{eq:theta}` (`L2311`). -/
noncomputable def ltpParamB (θ : ℝ) : ℝ :=
  Real.sqrt ((1 - 2 * Real.cos θ ^ 3 / Real.sqrt (1 + 3 * Real.cos θ ^ 2)) / 2)
lemma ltpParamB_def (θ : ℝ) : ltpParamB θ =
    Real.sqrt ((1 - 2 * Real.cos θ ^ 3 / Real.sqrt (1 + 3 * Real.cos θ ^ 2)) / 2) := by rfl
/-- State angle `ξ(θ) = arccos(2 cos³ θ / √(1 + 3 cos² θ))` (`L2290–2315`). -/
noncomputable def ltpStateAngle (θ : ℝ) : ℝ :=
  Real.arccos (2 * Real.cos θ ^ 3 / Real.sqrt (1 + 3 * Real.cos θ ^ 2))
lemma ltpStateAngle_def (θ : ℝ) : ltpStateAngle θ =
    Real.arccos (2 * Real.cos θ ^ 3 / Real.sqrt (1 + 3 * Real.cos θ ^ 2)) := by rfl
private lemma ltpParam_eq_ltpCosXi (θ : ℝ) :
    ltpParamA θ = Real.sqrt ((1 + ltpCosXi θ) / 2) ∧ ltpParamB θ = Real.sqrt ((1 - ltpCosXi θ) / 2)
      ∧ ltpStateAngle θ = Real.arccos (ltpCosXi θ) := ⟨rfl, rfl, rfl⟩
private lemma one_sub_ltpCosXi_sq (θ : ℝ) : 1 - ltpCosXi θ ^ 2 =
    (Real.sin θ * (1 + 2 * Real.cos θ ^ 2) / Real.sqrt (1 + 3 * Real.cos θ ^ 2)) ^ 2 := by
  have hd : 0 < 1 + 3 * Real.cos θ ^ 2 := by nlinarith [sq_nonneg (Real.cos θ)]
  rw [ltpCosXi, div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hd.le, sub_div' hd.ne']
  congr 1; linear_combination -(1 + 2 * Real.cos θ ^ 2) ^ 2 * Real.cos_sq_add_sin_sq θ
private lemma abs_ltpCosXi_le_one (θ : ℝ) : |ltpCosXi θ| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]; linarith [one_sub_ltpCosXi_sq θ,
    sq_nonneg (Real.sin θ * (1 + 2 * Real.cos θ ^ 2) / Real.sqrt (1 + 3 * Real.cos θ ^ 2))]
/-- Normalization `ltpParamA θ ^ 2 + ltpParamB θ ^ 2 = 1`, half-angle identities
`cos(ξ/2) = a(θ)`, `sin(ξ/2) = b(θ)`, continuity, and `ξ(0)=0`, `ξ(π)=π`. -/
theorem ltpParam_properties (θ : ℝ) :
    ltpParamA θ ^ 2 + ltpParamB θ ^ 2 = 1 ∧ Real.cos (ltpStateAngle θ / 2) = ltpParamA θ ∧
      Real.sin (ltpStateAngle θ / 2) = ltpParamB θ ∧ Continuous ltpParamA ∧ Continuous ltpParamB ∧
      Continuous ltpStateAngle ∧ ltpStateAngle 0 = 0 ∧ ltpStateAngle Real.pi = Real.pi := by
  have hb := abs_le.mp (abs_ltpCosXi_le_one θ)
  rcases ltpParam_eq_ltpCosXi θ with ⟨hA, hB, hξ⟩
  have hcont_r : Continuous ltpCosXi :=
    (continuous_const.mul (Real.continuous_cos.pow 3)).div (Real.continuous_sqrt.comp
      (continuous_const.add (continuous_const.mul (Real.continuous_cos.pow 2)))) fun x ↦
      (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (Real.cos x)])).ne'
  have hξ0 : 0 ≤ ltpStateAngle θ := Real.arccos_nonneg _
  have hξpi : ltpStateAngle θ ≤ Real.pi := Real.arccos_le_pi _
  have hcosξ : Real.cos (ltpStateAngle θ) = ltpCosXi θ := hξ ▸ Real.cos_arccos hb.1 hb.2
  have h2ξ : Real.cos (ltpStateAngle θ) = 2 * Real.cos (ltpStateAngle θ / 2) ^ 2 - 1 := by
    simpa [show 2 * (ltpStateAngle θ / 2) = ltpStateAngle θ by ring] using
      Real.cos_two_mul (ltpStateAngle θ / 2)
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_, Real.continuous_sqrt.comp ((continuous_const.add hcont_r).div_const 2),
    Real.continuous_sqrt.comp ((continuous_const.sub hcont_r).div_const 2),
    Real.continuous_arccos.comp hcont_r, ?_, ?_⟩
  · rw [hA, hB, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
  · rw [hA, ← hcosξ, show (1 + Real.cos (ltpStateAngle θ)) / 2 =
        Real.cos (ltpStateAngle θ / 2) ^ 2 by linarith,
      Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩)]
  · rw [hB, ← hcosξ, show (1 - Real.cos (ltpStateAngle θ)) / 2 =
        Real.sin (ltpStateAngle θ / 2) ^ 2 by
      linarith [Real.cos_sq_add_sin_sq (ltpStateAngle θ / 2)],
      Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)]
  · rw [ltpStateAngle_def, Real.cos_zero, show (1 + 3 * (1 : ℝ) ^ 2) = 4 by norm_num, h4]
    norm_num [Real.arccos_one]
  · rw [ltpStateAngle_def, Real.cos_pi, show (1 + 3 * (-1 : ℝ) ^ 2) = 4 by norm_num, h4]
    norm_num [Real.arccos_neg_one]
private lemma ltpParam_diff_and_prod (θ : ℝ) :
    ltpParamA θ ^ 2 - ltpParamB θ ^ 2 = ltpCosXi θ ∧ 2 * ltpParamA θ * ltpParamB θ =
      |Real.sin θ| * (1 + 2 * Real.cos θ ^ 2) / Real.sqrt (1 + 3 * Real.cos θ ^ 2) := by
  have hd : 0 < 1 + 3 * Real.cos θ ^ 2 := by nlinarith [sq_nonneg (Real.cos θ)]
  have hb := abs_le.mp (abs_ltpCosXi_le_one θ)
  rcases ltpParam_eq_ltpCosXi θ with ⟨hA, hB, -⟩
  refine ⟨by rw [hA, hB, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring, ?_⟩
  refine (sq_eq_sq₀ (mul_nonneg (mul_nonneg (by norm_num) (by rw [hA]; positivity))
    (by rw [hB]; positivity)) (by positivity)).mp ?_
  rw [mul_pow, mul_pow, hA, hB, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith),
    show 2 ^ 2 * ((1 + ltpCosXi θ) / 2) * ((1 - ltpCosXi θ) / 2) = 1 - ltpCosXi θ ^ 2 by ring,
    one_sub_ltpCosXi_sq, div_pow, div_pow, mul_pow, mul_pow, sq_abs]
/-- On `0 < sin θ` (`θ ∈ (0, π)`), the two formulas of `\label{eq:theta}` (`L2306–2311`) agree. -/
theorem ltpParam_eq_gen_of_sin_pos {θ : ℝ} (hsin : 0 < Real.sin θ) :
    let r := Real.sqrt (ltpCoeffU θ ^ 2 + ltpCoeffV θ ^ 2)
    ltpParamA θ = Real.sqrt ((1 + ltpCoeffV θ / r) / 2) ∧
      ltpParamB θ = Real.sqrt ((1 - ltpCoeffV θ / r) / 2) := by
  dsimp only; have hd : 0 < 1 + 3 * Real.cos θ ^ 2 := by nlinarith [sq_nonneg (Real.cos θ)]
  have hr : Real.sqrt (ltpCoeffU θ ^ 2 + ltpCoeffV θ ^ 2) =
      (Real.sin θ / 2) * Real.sqrt (1 + 3 * Real.cos θ ^ 2) := by
    rw [(ltpCoeffUV_identities θ).2.2.2, show (1 / 4) * Real.sin θ ^ 2 * (1 + 3 * Real.cos θ ^ 2) =
      (Real.sin θ / 2) ^ 2 * (1 + 3 * Real.cos θ ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have hdiv : ltpCoeffV θ / Real.sqrt (ltpCoeffU θ ^ 2 + ltpCoeffV θ ^ 2) = ltpCosXi θ := by
    rw [hr, ltpCoeffV_def, ltpCosXi]; have hsne := hsin.ne'
    have hdne := (Real.sqrt_pos.mpr hd).ne'; field_simp
  exact ⟨by rw [(ltpParam_eq_ltpCosXi θ).1, hdiv], by rw [(ltpParam_eq_ltpCosXi θ).2.1, hdiv]⟩
private lemma quadr_ltpParam (θ : ℝ) :
    let d := Real.sqrt (1 + 3 * Real.cos θ ^ 2)
    let f := Real.cos θ ^ 3 * (1 + 2 * Real.cos θ ^ 2)
    ltpCoeffU θ * (ltpParamA θ ^ 2 - ltpParamB θ ^ 2) +
        2 * ltpCoeffV θ * ltpParamA θ * ltpParamB θ =
        f * (Real.sin θ * |Real.sin θ| - Real.sin θ ^ 2) / d ∧
      ltpCoeffU θ * (ltpParamB θ ^ 2 - ltpParamA θ ^ 2) +
        2 * ltpCoeffV θ * ltpParamB θ * ltpParamA θ =
        f * (Real.sin θ * |Real.sin θ| + Real.sin θ ^ 2) / d := by
  dsimp only; rcases ltpParam_diff_and_prod θ with ⟨hd, hp⟩; refine ⟨?_, ?_⟩
  · rw [show ltpCoeffU θ * (ltpParamA θ ^ 2 - ltpParamB θ ^ 2) + 2 * ltpCoeffV θ * ltpParamA θ *
      ltpParamB θ = ltpCoeffU θ * (ltpParamA θ ^ 2 - ltpParamB θ ^ 2) +
      ltpCoeffV θ * (2 * ltpParamA θ * ltpParamB θ) by ring, hd, hp, ltpCosXi, ltpCoeffU_def,
      ltpCoeffV_def]; ring
  · rw [show ltpCoeffU θ * (ltpParamB θ ^ 2 - ltpParamA θ ^ 2) + 2 * ltpCoeffV θ * ltpParamB θ *
      ltpParamA θ = -ltpCoeffU θ * (ltpParamA θ ^ 2 - ltpParamB θ ^ 2) +
      ltpCoeffV θ * (2 * ltpParamA θ * ltpParamB θ) by ring, hd, hp, ltpCosXi, ltpCoeffU_def,
      ltpCoeffV_def]; ring
/-- On `0 ≤ sin θ` (`θ ∈ [0, π]`), `(ltpParamA θ, ltpParamB θ)` obeys LTP for `ccsClassUVec θ`. -/
theorem obeysLTP_ccsClassUVec_ltpParam {θ : ℝ} (hsin : 0 ≤ Real.sin θ) :
    ObeysLTP (pureState (ccsClassULTPStateVec (ltpParamA θ) (ltpParamB θ)))
      stdEventA stdEventB (fun k ↦ projVec (ccsClassUVec θ k)) := by
  rw [obeysLTP_ccsClassUVec_iff_quadr, (quadr_ltpParam θ).1, abs_of_nonneg hsin]; ring
/-- Twisted companion of `obeysLTP_ccsClassUVec_ltpParam` (`L1445–1449`). -/
theorem obeysLTP_ccsTwistVec_ltpParam {θ : ℝ} (hsin : 0 ≤ Real.sin θ) :
    ObeysLTP (pureState (ccsTwistLTPStateVec (ltpParamA θ) (ltpParamB θ)))
      stdEventA stdEventB (fun k ↦ projVec (ccsTwistVec θ k)) :=
  (obeysLTP_ccsTwistVec_iff_quadr _ _ _).mpr
    ((obeysLTP_ccsClassUVec_iff_quadr _ _ _).mp (obeysLTP_ccsClassUVec_ltpParam hsin))
/-- For `sin θ < 0` and `cos θ ≠ 0`, `(ltpParamA θ, ltpParamB θ)` violates LTP while the swapped
pair `(ltpParamB θ, ltpParamA θ)` (matching `v / √(u² + v²)`) obeys LTP. -/
theorem not_obeysLTP_ccsClassUVec_ltpParam_of_sin_neg {θ : ℝ} (hsin : Real.sin θ < 0)
    (hcos : Real.cos θ ≠ 0) :
    ¬ ObeysLTP (pureState (ccsClassULTPStateVec (ltpParamA θ) (ltpParamB θ)))
        stdEventA stdEventB (fun k ↦ projVec (ccsClassUVec θ k)) ∧
      ObeysLTP (pureState (ccsClassULTPStateVec (ltpParamB θ) (ltpParamA θ)))
        stdEventA stdEventB (fun k ↦ projVec (ccsClassUVec θ k)) := by
  have hden : 0 < Real.sqrt (1 + 3 * Real.cos θ ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (Real.cos θ)])
  refine ⟨?_, by rw [obeysLTP_ccsClassUVec_iff_quadr, (quadr_ltpParam θ).2, abs_of_neg hsin]; ring⟩
  rw [obeysLTP_ccsClassUVec_iff_quadr, (quadr_ltpParam θ).1, abs_of_neg hsin,
    show Real.sin θ * -Real.sin θ - Real.sin θ ^ 2 = -(2 * Real.sin θ ^ 2) by ring]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hcos)
    (by nlinarith [sq_nonneg (Real.cos θ)]))
    (neg_ne_zero.mpr (mul_ne_zero two_ne_zero (pow_ne_zero 2 hsin.ne)))) hden.ne'
/-- Radical specializations `\label{eq:CCSclassUspec}` (`L1395–1403`) and
`\label{eq:CCStwistLTPspec}` (`L1454–1461`, `L2330–2336`) at `θ = π / 4` for all `k : Fin 4`. -/
theorem pi_div_four_ccsVec_specialization (k : Fin 4) :
    let p : ℂ := ((Real.sqrt 2 + 1) / (2 * Real.sqrt 2) : ℝ)
    let m : ℂ := ((Real.sqrt 2 - 1) / (2 * Real.sqrt 2) : ℝ)
    let u : ℂ := (1 / (2 * Real.sqrt 2) : ℝ)
    ccsClassUVec (Real.pi / 4) k = (match k with
      | 0 => mkTwoQubitVec p u u m | 1 => mkTwoQubitVec (-u) p (-m) u
      | 2 => mkTwoQubitVec (-u) (-m) p u | 3 => mkTwoQubitVec m (-u) (-u) p) ∧
    ccsTwistVec (Real.pi / 4) k = (match k with
      | 0 => mkTwoQubitVec p u u (-m) | 1 => mkTwoQubitVec (-u) p (-m) (-u)
      | 2 => mkTwoQubitVec (-u) (-m) p (-u) | 3 => mkTwoQubitVec m (-u) (-u) (-p)) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2ne : (2 * Real.sqrt 2 : ℝ) ≠ 0 := mul_ne_zero (by norm_num) (by positivity)
  have h8 : Real.pi / 4 / 2 = Real.pi / 8 := by ring
  have hcos2 := Real.cos_two_mul (Real.pi / 8)
  rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four] at hcos2
  have hsin2 := Real.sin_two_mul (Real.pi / 8)
  rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.sin_pi_div_four] at hsin2
  have hc8 : Real.cos (Real.pi / 8) * Real.cos (Real.pi / 8) = (Real.sqrt 2 + 1) / (2 * √2) :=
    eq_div_of_mul_eq h2ne (by linear_combination -Real.sqrt 2 * hcos2 + hs2 / 2)
  have hs8 : Real.sin (Real.pi / 8) * Real.sin (Real.pi / 8) = (Real.sqrt 2 - 1) / (2 * √2) :=
    eq_div_of_mul_eq h2ne (by linear_combination 2 * √2 * Real.cos_sq_add_sin_sq (Real.pi / 8) +
      √2 * hcos2 - hs2 / 2)
  have hcs8 : Real.cos (Real.pi / 8) * Real.sin (Real.pi / 8) = 1 / (2 * Real.sqrt 2) :=
    eq_div_of_mul_eq h2ne (by linear_combination -Real.sqrt 2 * hsin2 + hs2 / 2)
  have hsc8 : Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) = 1 / (2 * Real.sqrt 2) := by
    rw [mul_comm, hcs8]
  dsimp only; fin_cases k <;> refine ⟨?_, ?_⟩ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ccsClassUVec_0, ccsClassUVec_1,
      ccsClassUVec_2, ccsClassUVec_3, ccsTwistVec_0, ccsTwistVec_1, ccsTwistVec_2, ccsTwistVec_3,
      h8, ← Complex.ofReal_mul, hc8, hs8, hcs8, hsc8]
/-- At `θ = π / 4` (`\label{eq:CCSclassULTPstatespec}`,
`L1409–1480`, `L2330–2341`), `u = -1/2`, `v = 1/4`, `(a, b) = (√((√5 ± 1) / (2√5)))`, both states
are entangled with `Δ = 1 / (4√5)`, and both `ccsClassUVec (π / 4)` and `ccsTwistVec (π / 4)` obey
LTP. -/
theorem pi_div_four_ltp_specialization :
    let θ₀ := Real.pi / 4
    let ψU := ccsClassULTPStateVec (ltpParamA θ₀) (ltpParamB θ₀)
    let ψT := ccsTwistLTPStateVec (ltpParamA θ₀) (ltpParamB θ₀)
    ltpCoeffU θ₀ = -(1 / 2) ∧ ltpCoeffV θ₀ = 1 / 4 ∧
      ltpParamA θ₀ = Real.sqrt ((√5 + 1) / (2 * √5)) ∧
      ltpParamB θ₀ = Real.sqrt ((√5 - 1) / (2 * √5)) ∧
      ¬ IsSeparablePureState ψU ∧ ¬ IsSeparablePureState ψT ∧
      corrDelta (pureState ψU) stdEventA stdEventB = (1 / (4 * √5) : ℂ) ∧
      corrDelta (pureState ψT) stdEventA stdEventB = (1 / (4 * √5) : ℂ) ∧
      ObeysLTP (pureState ψU) stdEventA stdEventB (fun k ↦ projVec (ccsClassUVec θ₀ k)) ∧
      ObeysLTP (pureState ψT) stdEventA stdEventB (fun k ↦ projVec (ccsTwistVec θ₀ k)) := by
  dsimp only; have hc := Real.cos_pi_div_four; have hs := Real.sin_pi_div_four
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hu : ltpCoeffU (Real.pi / 4) = -(1 / 2) := by
    rw [ltpCoeffU_def, hc, hs, div_pow, hs2]; norm_num
  have hv : ltpCoeffV (Real.pi / 4) = 1 / 4 := by
    rw [ltpCoeffV_def, hc, hs, show (√2 / 2) ^ 3 * (√2 / 2) = (√2 ^ 2) ^ 2 / 16 by ring, hs2]
    norm_num
  have hrhs : ltpCosXi (Real.pi / 4) = 1 / √5 := by
    rw [ltpCosXi, hc, show 2 * (√2 / 2) ^ 3 = √2 / 2 by linear_combination hs2 * √2 / 4,
      show Real.sqrt (1 + 3 * (√2 / 2) ^ 2) = √5 / √2 by
        rw [← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5)]; congr 1; linarith,
      div_div_eq_mul_div, show √2 / 2 * √2 = 1 by linear_combination hs2 / 2]
  have ha : ltpParamA (Real.pi / 4) = Real.sqrt ((√5 + 1) / (2 * √5)) := by
    rw [(ltpParam_eq_ltpCosXi (Real.pi / 4)).1, hrhs]; congr 1; field_simp
  have hb : ltpParamB (Real.pi / 4) = Real.sqrt ((√5 - 1) / (2 * √5)) := by
    rw [(ltpParam_eq_ltpCosXi (Real.pi / 4)).2.1, hrhs]; congr 1; field_simp
  rcases ccsClassULTPStateVec_properties (ltpParam_properties (Real.pi / 4)).1 with ⟨-, hsU, hcU⟩
  rcases ccsTwistLTPStateVec_properties (ltpParam_properties (Real.pi / 4)).1 with ⟨-, hsT, hcT⟩
  have hdel : (ltpParamA (Real.pi / 4) ^ 2 - ltpParamB (Real.pi / 4) ^ 2) / 4 = 1 / (4 * √5) := by
    rw [(ltpParam_diff_and_prod (Real.pi / 4)).1, hrhs]; ring
  have hsin_nn : 0 ≤ Real.sin (Real.pi / 4) := by rw [hs]; positivity
  exact ⟨hu, hv, ha, hb, hsU,
    by rw [hsT]; intro heq; linarith [show (0 : ℝ) < 1 / (4 * √5) by positivity],
    by rw [hcU, hdel]; push_cast; rfl, by rw [hcT, hdel]; push_cast; rfl,
    obeysLTP_ccsClassUVec_ltpParam hsin_nn, obeysLTP_ccsTwistVec_ltpParam hsin_nn⟩
/-- For every `θ : ℝ`, there exists `ξ ∈ [0, π]` whose state amplitudes
`(cos(ξ/2), sin(ξ/2))` obey LTP for both `ccsClassUVec θ` and `ccsTwistVec θ`
(`L2299–2316`, taking `ξ = ltpStateAngle θ` on `0 ≤ sin θ` and `π - ltpStateAngle θ` on
`sin θ < 0`). -/
theorem exists_ltpStateAngle_of_obeysLTP (θ : ℝ) :
    ∃ ξ ∈ Set.Icc 0 Real.pi,
      ObeysLTP (pureState (ccsClassULTPStateVec (Real.cos (ξ / 2)) (Real.sin (ξ / 2))))
        stdEventA stdEventB (fun k ↦ projVec (ccsClassUVec θ k)) ∧
      ObeysLTP (pureState (ccsTwistLTPStateVec (Real.cos (ξ / 2)) (Real.sin (ξ / 2))))
        stdEventA stdEventB (fun k ↦ projVec (ccsTwistVec θ k)) := by
  have hU2T : ∀ a b : ℝ,
      ObeysLTP (pureState (ccsClassULTPStateVec a b)) stdEventA stdEventB
        (fun k ↦ projVec (ccsClassUVec θ k)) →
      ObeysLTP (pureState (ccsTwistLTPStateVec a b)) stdEventA stdEventB
        (fun k ↦ projVec (ccsTwistVec θ k)) :=
    fun a b h ↦ (obeysLTP_ccsTwistVec_iff_quadr _ _ _).mpr
      ((obeysLTP_ccsClassUVec_iff_quadr _ _ _).mp h)
  have hξ0 : 0 ≤ ltpStateAngle θ := Real.arccos_nonneg _
  have hξpi : ltpStateAngle θ ≤ Real.pi := Real.arccos_le_pi _
  by_cases hsin : 0 ≤ Real.sin θ
  · refine ⟨ltpStateAngle θ, ⟨hξ0, hξpi⟩, ?_⟩
    rw [(ltpParam_properties θ).2.1, (ltpParam_properties θ).2.2.1]
    exact ⟨obeysLTP_ccsClassUVec_ltpParam hsin, hU2T _ _ (obeysLTP_ccsClassUVec_ltpParam hsin)⟩
  · have hsin_neg : Real.sin θ < 0 := lt_of_not_ge hsin
    refine ⟨Real.pi - ltpStateAngle θ, ⟨by linarith, by linarith⟩, ?_⟩
    have hc : Real.cos ((Real.pi - ltpStateAngle θ) / 2) = ltpParamB θ := by
      rw [show (Real.pi - ltpStateAngle θ) / 2 = Real.pi / 2 - ltpStateAngle θ / 2 by ring,
        Real.cos_pi_div_two_sub, (ltpParam_properties θ).2.2.1]
    have hs : Real.sin ((Real.pi - ltpStateAngle θ) / 2) = ltpParamA θ := by
      rw [show (Real.pi - ltpStateAngle θ) / 2 = Real.pi / 2 - ltpStateAngle θ / 2 by ring,
        Real.sin_pi_div_two_sub, (ltpParam_properties θ).2.1]
    rw [hc, hs]
    have hU : ObeysLTP (pureState (ccsClassULTPStateVec (ltpParamB θ) (ltpParamA θ)))
        stdEventA stdEventB (fun k ↦ projVec (ccsClassUVec θ k)) := by
      by_cases hcos : Real.cos θ = 0
      · rw [obeysLTP_ccsClassUVec_iff_quadr, (quadr_ltpParam θ).2, hcos]; ring
      · exact (not_obeysLTP_ccsClassUVec_ltpParam_of_sin_neg hsin_neg hcos).2
    exact ⟨hU, hU2T _ _ hU⟩
/-- Surjectivity of `ltpStateAngle : [0, π] → [0, π]` by the intermediate value theorem
(`L2315–2318` and Figure 1 `fig_xitheta.pdf`). -/
theorem ltpStateAngle_surjOn_Icc :
    Set.SurjOn ltpStateAngle (Set.Icc 0 Real.pi) (Set.Icc 0 Real.pi) := by
  have h := intermediate_value_Icc Real.pi_pos.le (ltpParam_properties 0).2.2.2.2.2.1.continuousOn
  rwa [(ltpParam_properties 0).2.2.2.2.2.2.1, (ltpParam_properties 0).2.2.2.2.2.2.2] at h
/-- Converse correspondence (`L2315–2318` `"and vice-versa"` and Figure 1 `fig_xitheta.pdf`):
every `ξ ∈ [0, π]` is realized as `ξ = ltpStateAngle θ` for some `θ ∈ [0, π]`, where the state
with amplitudes `(cos(ξ/2), sin(ξ/2))` obeys LTP for both `ccsClassUVec θ` and
`ccsTwistVec θ`. -/
theorem exists_theta_of_ltpStateAngle {ξ : ℝ} (hξ : ξ ∈ Set.Icc 0 Real.pi) :
    ∃ θ ∈ Set.Icc 0 Real.pi,
      ltpStateAngle θ = ξ ∧
      ObeysLTP (pureState (ccsClassULTPStateVec (Real.cos (ξ / 2)) (Real.sin (ξ / 2))))
        stdEventA stdEventB (fun k ↦ projVec (ccsClassUVec θ k)) ∧
      ObeysLTP (pureState (ccsTwistLTPStateVec (Real.cos (ξ / 2)) (Real.sin (ξ / 2))))
        stdEventA stdEventB (fun k ↦ projVec (ccsTwistVec θ k)) := by
  rcases ltpStateAngle_surjOn_Icc hξ with ⟨θ, hθ, rfl⟩
  refine ⟨θ, hθ, rfl, ?_⟩
  rw [(ltpParam_properties θ).2.1, (ltpParam_properties θ).2.2.1]
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
  exact ⟨obeysLTP_ccsClassUVec_ltpParam hsin, obeysLTP_ccsTwistVec_ltpParam hsin⟩
/-- Boundary values at `θ = 0, π` and midpoint symmetry at `θ = π / 2` (`ξ(π/2) = π/2`,
`a(π/2) = b(π/2) = 1/√2`, and `Δ_ψ(A, B) = 0`, Figure 1 `fig_xitheta.pdf`, `fig_abtheta.pdf`,
and `L2332`). -/
theorem ltpParam_boundary_and_midpoint :
    ltpStateAngle 0 = 0 ∧ ltpParamA 0 = 1 ∧ ltpParamB 0 = 0 ∧
      ltpStateAngle (Real.pi / 2) = Real.pi / 2 ∧
      ltpParamA (Real.pi / 2) = (Real.sqrt 2)⁻¹ ∧
      ltpParamB (Real.pi / 2) = (Real.sqrt 2)⁻¹ ∧
      ltpStateAngle Real.pi = Real.pi ∧ ltpParamA Real.pi = 0 ∧ ltpParamB Real.pi = 1 ∧
      corrDelta (pureState (ccsClassULTPStateVec (ltpParamA (Real.pi / 2))
        (ltpParamB (Real.pi / 2)))) stdEventA stdEventB = 0 := by
  have h0 := (ltpParam_properties 0).2.2.2.2.2.2.1
  have hpi := (ltpParam_properties Real.pi).2.2.2.2.2.2.2
  have ha0 : ltpParamA 0 = 1 := by
    rw [← (ltpParam_properties 0).2.1, h0]; norm_num
  have hb0 : ltpParamB 0 = 0 := by
    rw [← (ltpParam_properties 0).2.2.1, h0]; norm_num
  have hpi2 : ltpStateAngle (Real.pi / 2) = Real.pi / 2 := by
    rw [ltpStateAngle_def, Real.cos_pi_div_two]
    norm_num [Real.arccos_zero]
  have ha2 : ltpParamA (Real.pi / 2) = (Real.sqrt 2)⁻¹ := by
    rw [ltpParamA_def, Real.cos_pi_div_two]
    norm_num [Real.sqrt_div zero_le_one]
  have hb2 : ltpParamB (Real.pi / 2) = (Real.sqrt 2)⁻¹ := by
    rw [ltpParamB_def, Real.cos_pi_div_two]
    norm_num [Real.sqrt_div zero_le_one]
  have hapi : ltpParamA Real.pi = 0 := by
    rw [← (ltpParam_properties Real.pi).2.1, hpi, Real.cos_pi_div_two]
  have hbpi : ltpParamB Real.pi = 1 := by
    rw [← (ltpParam_properties Real.pi).2.2.1, hpi, Real.sin_pi_div_two]
  have hdel : corrDelta (pureState (ccsClassULTPStateVec (ltpParamA (Real.pi / 2))
      (ltpParamB (Real.pi / 2)))) stdEventA stdEventB = 0 := by
    rw [(ccsClassULTPStateVec_properties (ltpParam_properties (Real.pi / 2)).1).2.2, ha2, hb2]
    norm_num
  exact ⟨h0, ha0, hb0, hpi2, ha2, hb2, hpi, hapi, hbpi, hdel⟩
end Examples2And3AppendixA2

section Examples4And5
/-- Example 4 (`L1482–1488`): `ccsNtratVec θ` weakly commutes with `stdEventA` and `stdEventB` in
`pureState bell0Vec` and therefore obeys LTP for every `θ : ℝ` by Proposition 11. -/
theorem obeysLTP_bell0Vec_ccsNtratVec (θ : ℝ) :
    ObeysLTP (pureState bell0Vec) stdEventA stdEventB (fun k ↦ projVec (ccsNtratVec θ k)) := by
  have hpart := (isAtomicPartition_iff.mp (isAtomicPartition_ccsNtratVec θ)).1
  refine obeysLTP_of_isWeaklyCommuting isStarProjection_stdEventA isStarProjection_stdEventB
    commute_stdEvents hpart (isWeaklyCommuting_iff.mpr fun k hne ↦ ?_)
  rw [stdEventA_def, stdEventB_def, commute_twoQubitEvents_projVec_iff]; fin_cases k
  · intro ⟨i, j⟩ ⟨p, q⟩ hij; fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;>
      first | exact absurd rfl hij | simp [ccsNtratVec_0]
  · exfalso; apply hne; simp only [Fin.mk_one, pureState_apply, projVec_apply, inner_smul_right,
      bell0Vec_def, ccsNtratVec_1, mkTwoQubitVec_def, inner_twoQubitVec]; simp
  · exfalso; apply hne; simp only [Fin.reduceFinMk, pureState_apply, projVec_apply,
      inner_smul_right, bell0Vec_def, ccsNtratVec_2, mkTwoQubitVec_def, inner_twoQubitVec]; simp
  · intro ⟨i, j⟩ ⟨p, q⟩ hij; fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;>
      first | exact absurd rfl hij | simp [ccsNtratVec_3]
/-- Example 5 (`L1489–1497`): the rank-two nonatomic CCS `ccs22Ntrat θ` obeys LTP in `bell0Vec` for
every `θ : ℝ`. -/
theorem obeysLTP_bell0Vec_ccs22Ntrat (θ : ℝ) :
    ObeysLTP (pureState bell0Vec) stdEventA stdEventB (ccs22Ntrat θ) := by
  rw [stdEventA_def, stdEventB_def,
    obeysLTP_twoQubit_pureState_iff stdQubitBasis stdQubitBasis _ (isPartition_ccs22Ntrat θ)]
  have h0 : ccs22Ntrat θ 0 bell0Vec = mkTwoQubitVec ((Real.sqrt 2 : ℂ)⁻¹) 0 0 0 := by
    rw [ccs22Ntrat_0, add_apply, projVec_apply, projVec_apply, ccsNtratVec_0, ccsNtratVec_1,
      bell0Vec_def]; simp only [mkTwoQubitVec_def, inner_twoQubitVec]; simp [twoQubitVec_def]
  have h1 : ccs22Ntrat θ 1 bell0Vec = mkTwoQubitVec 0 0 0 ((Real.sqrt 2 : ℂ)⁻¹) := by
    rw [ccs22Ntrat_1, add_apply, projVec_apply, projVec_apply, ccsNtratVec_2, ccsNtratVec_3,
      bell0Vec_def]; simp only [mkTwoQubitVec_def, inner_twoQubitVec]; simp [twoQubitVec_def]
  intro i j; rw [Fin.sum_univ_two, h0, h1]; fin_cases i <;> fin_cases j <;> simp [bell0Vec_def]
private lemma inner_ccsNtratUVec_bell0Vec (θ : ℝ) :
    ⟪ccsNtratUVec θ 0, bell0Vec⟫_ℂ = (Real.sqrt 2 : ℂ)⁻¹ ∧ ⟪ccsNtratUVec θ 1, bell0Vec⟫_ℂ = 0 ∧
      ⟪ccsNtratUVec θ 2, bell0Vec⟫_ℂ = 0 ∧ ⟪ccsNtratUVec θ 3, bell0Vec⟫_ℂ = (Real.sqrt 2 : ℂ)⁻¹ :=
  ⟨by rw [ccsNtratUVec_0, qubitKetPlus_tmul_qubitKetPlus, bell0Vec_def, mkTwoQubitVec_def,
        mkTwoQubitVec_def, inner_twoQubitVec]; simp; ring,
   by rw [ccsNtratUVec_1_eq_mk, bell0Vec_def, mkTwoQubitVec_def, mkTwoQubitVec_def,
        inner_twoQubitVec]; simp only [RCLike.star_def, Complex.conj_ofReal]; push_cast; ring,
   by rw [ccsNtratUVec_2_eq_mk, bell0Vec_def, mkTwoQubitVec_def, mkTwoQubitVec_def,
        inner_twoQubitVec]; simp only [RCLike.star_def, Complex.conj_ofReal]; push_cast; ring,
   by rw [ccsNtratUVec_3, qubitKetMinus_tmul_qubitKetMinus, bell0Vec_def, mkTwoQubitVec_def,
        mkTwoQubitVec_def, inner_twoQubitVec]; simp; ring⟩
/-- `ccsNtratUVec θ` (`\label{eq:CCSntratU}`, Table 1 row 9) violates LTP in `bell0Vec`. -/
theorem not_obeysLTP_bell0Vec_ccsNtratUVec (θ : ℝ) :
    ¬ ObeysLTP (pureState bell0Vec) stdEventA stdEventB (fun k ↦ projVec (ccsNtratUVec θ k)) := by
  rw [stdEventA_def, stdEventB_def, obeysLTP_twoQubit_atomic_pureState_iff stdQubitBasis
    stdQubitBasis _ (isAtomicPartition_iff.mp (isAtomicPartition_ccsNtratUVec θ)).1]
  intro hall; have h00 := hall 0 0; rw [Fin.sum_univ_four] at h00
  rcases inner_ccsNtratUVec_bell0Vec θ with ⟨hi0, hi1, hi2, hi3⟩
  simp_rw [← inner_conj_symm bell0Vec, RCLike.norm_conj] at h00; rw [hi0, hi1, hi2, hi3] at h00
  simp only [ccsNtratUVec_0, ccsNtratUVec_3, qubitKetPlus_tmul_qubitKetPlus,
    qubitKetMinus_tmul_qubitKetMinus, bell0Vec_def, mkTwoQubitVec_def, inner_basis_twoQubitVec_00,
    norm_zero, norm_div, norm_one, Complex.norm_ofNat, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h00
  norm_num at h00
/-- `ccs22NtratU θ` (`\label{eq:CCS22ntratU}`, Table 1 row 11) violates LTP in `bell0Vec`. -/
theorem not_obeysLTP_bell0Vec_ccs22NtratU (θ : ℝ) :
    ¬ ObeysLTP (pureState bell0Vec) stdEventA stdEventB (ccs22NtratU θ) := by
  rw [stdEventA_def, stdEventB_def,
    obeysLTP_twoQubit_pureState_iff stdQubitBasis stdQubitBasis _ (isPartition_ccs22NtratU θ)]
  intro hall; have h00 := hall 0 0
  rcases inner_ccsNtratUVec_bell0Vec θ with ⟨hi0, hi1, hi2, hi3⟩
  have hc0 : ccs22NtratU θ 0 bell0Vec = ((Real.sqrt 2 : ℂ)⁻¹) • ccsNtratUVec θ 0 := by
    rw [ccs22NtratU_0, add_apply, projVec_apply, projVec_apply, hi0, hi1, zero_smul, add_zero]
  have hc1 : ccs22NtratU θ 1 bell0Vec = ((Real.sqrt 2 : ℂ)⁻¹) • ccsNtratUVec θ 3 := by
    rw [ccs22NtratU_1, add_apply, projVec_apply, projVec_apply, hi2, hi3, zero_smul, zero_add]
  rw [Fin.sum_univ_two, hc0, hc1] at h00
  simp only [inner_smul_right, ccsNtratUVec_0, ccsNtratUVec_3, qubitKetPlus_tmul_qubitKetPlus,
    qubitKetMinus_tmul_qubitKetMinus, bell0Vec_def, mkTwoQubitVec_def, inner_basis_twoQubitVec_00,
    norm_mul, norm_div, norm_one, Complex.norm_ofNat, mul_pow, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h00
  norm_num at h00
end Examples4And5
end Papers.arxiv_2411_05468
