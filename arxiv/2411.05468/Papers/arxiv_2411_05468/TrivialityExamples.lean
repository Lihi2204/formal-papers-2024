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

public import Papers.arxiv_2411_05468.TrivialityWitnesses

/-!
# Section 3.2 Nontrivial, Nonatomic, and Section 5.2 Determinism Examples

Formalizes the non-product atomic families (`ccsTwistVec`, `ccsBellVec`, `ccsHyperVec`,
`ccsNtratVec`, `ccsNtratUVec`), the rank-two nonatomic families (`ccs22Ntrat`, `ccs22NtratU`),
the Proposition 2 and Table 1 counterexamples, and Section 5.2 conditional probabilities and
determinism classifications (`L1648–1791`) of Gábor Hofer-Szabó and Szilárd Szalay,
*Noncommuting common causes revisited* (`arXiv:2411.05468v1`).

## Source correspondence
* `2025_NoncommutingCCS.tex` (`arXiv:2411.05468v1`):
  `L975–1175`, `\label{sec:CCSperfcorr.examples}` (`L1648–1791`).

## Formalization notes
* Prop. 2: `ccsNtratVec (π / 2)` weakly commutes wrt
  `pureState bell0Vec`, yet fails screening-off in `pureState (ccsNtratVec (π / 2) 1)`.
* Sec. 3.2, Ex. 6 (`L1113`): `probDet ... (ccsNtratUVec θ 1/2) = ± cos(θ/2) sin(θ/2) / 2`.
* Sec. 3.2, Ex. 8 (`L1170`, Table 1 row 11): `ccs22NtratU θ` is weakly trivial iff `θ ∈ πℤ`.
-/

public section
open scoped ComplexOrder InnerProductSpace TensorProduct
namespace Papers.arxiv_2411_05468
open TensorProduct

private lemma and_of_pair {A B : Prop} (ha : A) (hb : A → B) : A ∧ B := ⟨ha, hb ha⟩
private lemma and3_of_triple {A B C : Prop} (ha : A) (hb : B) (hc : A → B → C) : A ∧ B ∧ C :=
  ⟨ha, hb, hc ha hb⟩

private lemma inv_sqrt2_sq_eq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [← mul_inv, hs, one_div]

private lemma cs_zero_iff_pi {θ : ℝ} :
    Real.cos (θ / 2) * Real.sin (θ / 2) = 0 ↔ ∃ m : ℤ, θ = m * Real.pi := by
  have h2 := Real.sin_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h2
  rw [← (Real.sin_eq_zero_iff.trans (exists_congr fun _ ↦ eq_comm)), h2]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma sq_trig_zero_one_iff {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    ((x ^ 2 : ℂ) = 0 ∨ (x ^ 2 : ℂ) = 1) ↔ x * y = 0 := by
  have h : x ^ 2 * y ^ 2 = x ^ 2 * (1 - x ^ 2) := by linear_combination x ^ 2 * hxy
  rw [← sq_eq_zero_iff (a := x * y), mul_pow, h, mul_eq_zero, sub_eq_zero]; norm_cast
  exact or_congr Iff.rfl eq_comm

/-! ### Section 3.2 Twist, Bell, Hyperbolic, Nontrivial, and Rank-Two Families -/

/-- Diagonal phase map `φ(1, 1) = π`, `φ(i, j) = 0` otherwise (`L976`). -/
noncomputable def twistPhase : Fin 2 × Fin 2 → ℝ | (1, 1) => Real.pi | _ => 0

lemma twistPhase_def (ij : Fin 2 × Fin 2) :
    twistPhase ij = if ij = (1, 1) then Real.pi else 0 := by
  rcases ij with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl

/-- `ccsTwistVec θ`: diagonal-unitary realization, weak triviality,
decomposability, and commutativity (`L981–1001`). -/
theorem ccsTwistVec_properties (θ : ℝ) :
    (∀ k,
        ccsTwistVec θ k = diagPhaseOp stdQubitBasis stdQubitBasis twistPhase (ccsClassUVec θ k)) ∧
      IsWeaklyTrivialCCS stdEventA stdEventB (fun k ↦ projVec (ccsTwistVec θ k)) ∧
      (∀ k, IsDecomposable ℂ (ccsTwistVec θ k) ↔ ∃ m : ℤ, θ = m * Real.pi) ∧
      (IsCommutingPartition stdEventA stdEventB (fun k ↦ projVec (ccsTwistVec θ k)) ↔
        ∃ m : ℤ, θ = m * Real.pi) := by
  have hact (a b c d : ℂ) :
      diagPhaseOp stdQubitBasis stdQubitBasis twistPhase (mkTwoQubitVec a b c d) =
        mkTwoQubitVec a b c (-d) := by
    have hexp : Complex.exp (Complex.I * Real.pi) = -1 := by rw [mul_comm, Complex.exp_pi_mul_I]
    have hcoord (i j : Fin 2) :
        ⟪stdQubitBasis i ⊗ₜ[ℂ] stdQubitBasis j,
          diagPhaseOp stdQubitBasis stdQubitBasis twistPhase (mkTwoQubitVec a b c d)⟫_ℂ =
          Complex.exp (Complex.I * twistPhase (i, j)) *
            ⟪stdQubitBasis i ⊗ₜ[ℂ] stdQubitBasis j, mkTwoQubitVec a b c d⟫_ℂ := by
      rw [diagPhaseOp_def, sum_apply, inner_sum, Finset.sum_eq_single (i, j)]
      · rw [smul_apply, projVec_apply, inner_smul_right, inner_smul_right,
          ← twoQubitBasis_apply stdQubitBasis stdQubitBasis (i, j),
          (twoQubitBasis stdQubitBasis stdQubitBasis).inner_eq_one, mul_one]
      · intro pq _ hpq
        rw [smul_apply, projVec_apply, inner_smul_right, inner_smul_right,
          ← twoQubitBasis_apply stdQubitBasis stdQubitBasis (i, j),
          (twoQubitBasis stdQubitBasis stdQubitBasis).inner_eq_zero hpq.symm, mul_zero, mul_zero]
      · simp
    rw [eq_twoQubitVec stdQubitBasis stdQubitBasis (diagPhaseOp _ _ _ _),
      hcoord, hcoord, hcoord, hcoord]
    simp only [twistPhase_def, mkTwoQubitVec_def, inner_basis_twoQubitVec_00,
      inner_basis_twoQubitVec_01, inner_basis_twoQubitVec_10, inner_basis_twoQubitVec_11]
    simp [twoQubitVec_def, hexp]
  refine ⟨fun k ↦ ?_, (wtriv_proj_iff (orthonormal_ccsTwistVec θ)).mpr fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · fin_cases k
    · change ccsTwistVec θ 0 = diagPhaseOp stdQubitBasis stdQubitBasis twistPhase (ccsClassUVec θ 0)
      rw [ccsTwistVec_0, ccsClassUVec_0, hact]
    · change ccsTwistVec θ 1 = diagPhaseOp stdQubitBasis stdQubitBasis twistPhase (ccsClassUVec θ 1)
      rw [ccsTwistVec_1, ccsClassUVec_1, hact]
    · change ccsTwistVec θ 2 = diagPhaseOp stdQubitBasis stdQubitBasis twistPhase (ccsClassUVec θ 2)
      rw [ccsTwistVec_2, ccsClassUVec_2, hact]
    · change ccsTwistVec θ 3 = diagPhaseOp stdQubitBasis stdQubitBasis twistPhase (ccsClassUVec θ 3)
      rw [ccsTwistVec_3, ccsClassUVec_3, hact]
  · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ccsTwistVec_0,
      ccsTwistVec_1, ccsTwistVec_2, ccsTwistVec_3, mkTwoQubitVec_def, probDet_twoQubitVec,
      norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] <;> ring
  · rw [← cs_zero_iff_pi, isDecomposable_iff_ampDet_eq_zero stdQubitBasis stdQubitBasis]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ccsTwistVec_0,
      ccsTwistVec_1, ccsTwistVec_2, ccsTwistVec_3, mkTwoQubitVec_def, ampDet_twoQubitVec] <;>
      norm_cast <;> exact ⟨fun h ↦ sq_eq_zero_iff.mp (by linarith), fun h ↦ by nlinarith⟩
  · rw [← (ccsClassUVec_properties θ).2.2, isCommutingPartition_iff, isCommutingPartition_iff]
    refine forall_congr' fun k ↦ ?_
    have hn1 := (orthonormal_ccsTwistVec θ).1 k; have hn2 := (orthonormal_ccsClassUVec θ).1 k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ccsTwistVec_0,
      ccsTwistVec_1, ccsTwistVec_2, ccsTwistVec_3, ccsClassUVec_0, ccsClassUVec_1, ccsClassUVec_2,
      ccsClassUVec_3] at hn1 hn2 ⊢ <;>
      rw [commute_stdEvents_mk_iff hn1, commute_stdEvents_mk_iff hn2] <;> simp only [neg_eq_zero]

/-- `ccsTwistVec θ` is bipartite strongly trivial iff `∃ m : ℤ, θ = m * π` (`L997–998`). -/
theorem isBipartiteStronglyTrivialCCS_ccsTwistVec_iff (θ : ℝ) :
    IsBipartiteStronglyTrivialCCS (fun k ↦ projVec (ccsTwistVec θ k)) ↔
      ∃ m : ℤ, θ = m * Real.pi :=
  bstriv_real_iff (orthonormal_ccsTwistVec θ) 0 (fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [ccsTwistVec_0, mkTwoQubitVec_def, -Complex.ofReal_cos, -Complex.ofReal_sin,
        ← Complex.ofReal_mul])
    ((ccsTwistVec_properties θ).2.2.1 0).mp
    (fun hp k ↦ ((ccsTwistVec_properties θ).2.2.1 k).mpr hp)

/-- `ccsBellVec θ`: weakly trivial, noncommuting, decomposable iff `θ ∈ πℤ`.
-/
theorem ccsBellVec_properties (θ : ℝ) :
    IsWeaklyTrivialCCS stdEventA stdEventB (fun k ↦ projVec (ccsBellVec θ k)) ∧
      (∀ k, IsDecomposable ℂ (ccsBellVec θ k) ↔ ∃ m : ℤ, θ = m * Real.pi) ∧
      ¬ IsCommutingPartition stdEventA stdEventB (fun k ↦ projVec (ccsBellVec θ k)) := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨(wtriv_proj_iff (orthonormal_ccsBellVec θ)).mpr fun k ↦ ?_, fun k ↦ ?_, fun hall ↦ ?_⟩
  · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ccsBellVec_0,
      ccsBellVec_1, ccsBellVec_2, ccsBellVec_3, mkTwoQubitVec_def, probDet_twoQubitVec, norm_neg,
      norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs] <;> ring
  · rw [← cs_zero_iff_pi, isDecomposable_iff_ampDet_eq_zero stdQubitBasis stdQubitBasis]
    have hdiv (a b : ℝ) : a / Real.sqrt 2 * (b / Real.sqrt 2) = a * b / 2 := by
      rw [div_mul_div_comm, hs2]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ccsBellVec_0,
      ccsBellVec_1, ccsBellVec_2, ccsBellVec_3, mkTwoQubitVec_def, ampDet_twoQubitVec] <;>
      norm_cast <;> simp only [neg_mul, mul_neg, hdiv] <;>
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · have hcs := Real.cos_sq_add_sin_sq (θ / 2)
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hB0' := (commute_stdEventB_mk_iff (ccsBellVec_0 θ ▸ (orthonormal_ccsBellVec θ).1 0)).mp
      (ccsBellVec_0 θ ▸ (isCommutingPartition_iff.mp hall 0).2)
    simp only [neg_eq_zero, or_self] at hB0'
    have hc' : Real.cos (θ / 2) = 0 := by
      exact_mod_cast (div_eq_zero_iff.mp hB0'.1).resolve_right hne
    have hs' : Real.sin (θ / 2) = 0 := by
      exact_mod_cast (div_eq_zero_iff.mp hB0'.2).resolve_right hne
    rw [hc', hs'] at hcs; norm_num at hcs

/-- `ccsBellVec θ` is bipartite strongly trivial iff `∃ m : ℤ, θ = m * π` (`L1020`). -/
theorem isBipartiteStronglyTrivialCCS_ccsBellVec_iff (θ : ℝ) :
    IsBipartiteStronglyTrivialCCS (fun k ↦ projVec (ccsBellVec θ k)) ↔
      ∃ m : ℤ, θ = m * Real.pi :=
  bstriv_real_iff (orthonormal_ccsBellVec θ) 0 (fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [ccsBellVec_0, mkTwoQubitVec_def, -Complex.ofReal_cos, -Complex.ofReal_sin,
        ← Complex.ofReal_div])
    ((ccsBellVec_properties θ).2.1 0).mp
    (fun hp k ↦ ((ccsBellVec_properties θ).2.1 k).mpr hp)

/-- `ccsHyperVec ξ ζ`: weakly trivial, never decomposable, noncommuting. -/
theorem ccsHyperVec_properties (ξ ζ : ℝ) :
    IsWeaklyTrivialCCS stdEventA stdEventB (fun k ↦ projVec (ccsHyperVec ξ ζ k)) ∧
      (∀ k, ¬ IsDecomposable ℂ (ccsHyperVec ξ ζ k)) ∧
      ¬ IsCommutingPartition stdEventA stdEventB (fun k ↦ projVec (ccsHyperVec ξ ζ k)) := by
  have h1 : Real.exp (ξ / 2) * Real.exp (-ξ / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have h2 : Real.exp (ζ / 2) * Real.exp (-ζ / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hN : ccsHyperNorm ξ ζ ^ 2 > 0 := sq_pos_of_pos (ccsHyperNorm_pos ξ ζ)
  refine ⟨(wtriv_proj_iff (orthonormal_ccsHyperVec ξ ζ)).mpr fun k ↦ ?_, fun k hdec ↦ ?_,
    fun hall ↦ ?_⟩
  · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ccsHyperVec_0,
      ccsHyperVec_1, ccsHyperVec_2, ccsHyperVec_3, mkTwoQubitVec_def, probDet_twoQubitVec,
      norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, neg_div,
      Real.exp_neg] <;> field_simp <;> ring
  · rw [isDecomposable_iff_ampDet_eq_zero stdQubitBasis stdQubitBasis] at hdec
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ccsHyperVec_0,
      ccsHyperVec_1, ccsHyperVec_2, ccsHyperVec_3, mkTwoQubitVec_def, ampDet_twoQubitVec] at hdec
      <;> (norm_cast at hdec; nlinarith [h1, h2, hN])
  · have hNc : (ccsHyperNorm ξ ζ : ℂ) ≠ 0 := by exact_mod_cast (ccsHyperNorm_pos ξ ζ).ne'
    rcases (commute_stdEventA_mk_iff
        (ccsHyperVec_0 ξ ζ ▸ (orthonormal_ccsHyperVec ξ ζ).1 0)).mp
      (ccsHyperVec_0 ξ ζ ▸ (isCommutingPartition_iff.mp hall 0).1) with ⟨he, _⟩ | ⟨he, _⟩
    · exact mul_ne_zero hNc (by exact_mod_cast Real.exp_ne_zero (-ζ / 2)) he
    · exact mul_ne_zero hNc (by exact_mod_cast Real.exp_ne_zero (ξ / 2)) he

/-- `ccsHyperVec ξ ζ` is never bipartite strongly trivial (`L1039`). -/
theorem not_isBipartiteStronglyTrivialCCS_ccsHyperVec (ξ ζ : ℝ) :
    ¬ IsBipartiteStronglyTrivialCCS (fun k ↦ projVec (ccsHyperVec ξ ζ k)) :=
  (bstriv_real_iff (orthonormal_ccsHyperVec ξ ζ) 0 (fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [ccsHyperVec_0, mkTwoQubitVec_def, -Complex.ofReal_exp, ← Complex.ofReal_mul])
    (fun h ↦ False.elim ((ccsHyperVec_properties ξ ζ).2.1 0 h))
    (fun h ↦ False.elim h)).mp

/-- `ccsNtratVec θ` (`\label{eq:CCSntrat}`, `L1071–1083`): probabilities, CCS, and commutativity. -/
theorem ccsNtratVec_properties (θ : ℝ) :
    (∀ k, pureState bell0Vec (projVec (ccsNtratVec θ k)) = ![(1 / 2 : ℂ), 0, 0, 1 / 2] k) ∧
      IsCCS (pureState bell0Vec) stdEventA stdEventB (fun k ↦ projVec (ccsNtratVec θ k)) ∧
      IsWeaklyCommuting (pureState bell0Vec) stdEventA stdEventB
        (fun k ↦ projVec (ccsNtratVec θ k)) ∧
      (IsCommutingPartition stdEventA stdEventB (fun k ↦ projVec (ccsNtratVec θ k)) ↔
        ∃ m : ℤ, θ = m * Real.pi) ∧
      (IsProductAtomicPartition (ccsNtratVec θ) ↔ ∃ m : ℤ, θ = m * Real.pi) := by
  refine and_of_pair (fun k ↦ by
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ccsNtratVec_0,
      ccsNtratVec_1, ccsNtratVec_2, ccsNtratVec_3, pureState_bell0_proj_mkTwoQubitVec,
      RCLike.star_def, map_zero, map_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> ring) fun hp ↦ ?_
  have hwcomm : IsWeaklyCommuting (pureState bell0Vec) stdEventA stdEventB
      (fun k ↦ projVec (ccsNtratVec θ k)) := isWeaklyCommuting_iff.mpr fun k hφk ↦ by
    have hn := (orthonormal_ccsNtratVec θ).1 k; fin_cases k
    · simp only [Fin.zero_eta, ccsNtratVec_0] at hn ⊢
      exact (commute_stdEvents_mk_iff hn).mpr (by simp)
    · exact absurd (hp 1) hφk
    · exact absurd (hp 2) hφk
    · simp only [Fin.reduceFinMk, ccsNtratVec_3] at hn ⊢
      exact (commute_stdEvents_mk_iff hn).mpr (by simp)
  refine ⟨(isCCS_of_weaklyCommuting_isAtomicPartition isStarProjection_stdEventA
    isStarProjection_stdEventB (isAtomicPartition_ccsNtratVec θ) hwcomm).1, hwcomm, ?_, ?_⟩
  · rw [← cs_zero_iff_pi, isCommutingPartition_iff]; refine ⟨fun hall ↦ ?_, fun hcs k ↦ ?_⟩
    · rcases (commute_stdEventA_mk_iff (ccsNtratVec_1 θ ▸ (orthonormal_ccsNtratVec θ).1 1)).mp
        (ccsNtratVec_1 θ ▸ (hall 1).1) with ⟨hs, _⟩ | ⟨_, hc⟩
      · rw [show Real.sin (θ / 2) = 0 by exact_mod_cast hs, mul_zero]
      · rw [show Real.cos (θ / 2) = 0 by exact_mod_cast hc, zero_mul]
    · have hn := (orthonormal_ccsNtratVec θ).1 k
      rcases mul_eq_zero.mp hcs with hc | hs <;> (fin_cases k <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ccsNtratVec_0, ccsNtratVec_1,
          ccsNtratVec_2, ccsNtratVec_3] at hn ⊢ <;>
        rw [commute_stdEvents_mk_iff hn] <;> simp [*])
  · rw [← cs_zero_iff_pi]; refine isProduct_fin4_iff (orthonormal_ccsNtratVec θ)
      (by simp [ccsNtratVec_0, ampDet_twoQubitVec]) ?_ (fun _ ↦ ?_)
      (by simp [ccsNtratVec_3, ampDet_twoQubitVec])
    · rw [ccsNtratVec_1, mkTwoQubitVec_def, ampDet_twoQubitVec]; norm_cast
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · rw [ccsNtratVec_2, mkTwoQubitVec_def, ampDet_twoQubitVec]; norm_cast; linarith

/-- `ccsNtratVec θ` is weakly trivial iff `∃ m : ℤ, θ = m * π` (`L1076–1080`). -/
theorem isWeaklyTrivialCCS_ccsNtratVec_iff (θ : ℝ) :
    IsWeaklyTrivialCCS stdEventA stdEventB (fun k ↦ projVec (ccsNtratVec θ k)) ↔
      ∃ m : ℤ, θ = m * Real.pi := by
  rw [← cs_zero_iff_pi, wtriv_proj_iff (orthonormal_ccsNtratVec θ)]
  refine ⟨fun hall ↦ ?_, fun hcs k ↦ ?_⟩
  · have h1 := hall 1; simp only [ccsNtratVec_1, mkTwoQubitVec_def, probDet_twoQubitVec,
      norm_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
    exact sq_eq_zero_iff.mp (by nlinarith)
  · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ccsNtratVec_0,
      ccsNtratVec_1, ccsNtratVec_2, ccsNtratVec_3, mkTwoQubitVec_def, probDet_twoQubitVec,
      norm_zero, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs] <;> nlinarith

/-- Table 1 row 8 (`L1073`): `ccsNtratVec θ` is bipartite strongly trivial iff `θ ∈ πℤ`. -/
theorem isBipartiteStronglyTrivialCCS_ccsNtratVec_iff (θ : ℝ) :
    IsBipartiteStronglyTrivialCCS (fun k ↦ projVec (ccsNtratVec θ k)) ↔
      ∃ m : ℤ, θ = m * Real.pi :=
  bstriv_real_iff (orthonormal_ccsNtratVec θ) 1 (fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [ccsNtratVec_1, mkTwoQubitVec_def, -Complex.ofReal_cos, -Complex.ofReal_sin])
    (fun h ↦ by
      rw [← cs_zero_iff_pi]
      rw [isDecomposable_iff_ampDet_eq_zero stdQubitBasis stdQubitBasis, ccsNtratVec_1,
        mkTwoQubitVec_def, ampDet_twoQubitVec] at h
      norm_cast at h; linarith)
    (fun h k ↦ by
      rw [← cs_zero_iff_pi] at h
      rw [isDecomposable_iff_ampDet_eq_zero stdQubitBasis stdQubitBasis]
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ccsNtratVec_0,
        ccsNtratVec_1, ccsNtratVec_2, ccsNtratVec_3, mkTwoQubitVec_def, ampDet_twoQubitVec] <;>
        norm_cast <;> linarith)

/-- `ccsNtratVec (π / 2)` is not a weakly trivial CCS. -/
theorem not_isWeaklyTrivialCCS_ccsNtratVec_pi_div_two :
    ¬ IsWeaklyTrivialCCS stdEventA stdEventB (fun k ↦ projVec (ccsNtratVec (Real.pi / 2) k)) := by
  rw [isWeaklyTrivialCCS_ccsNtratVec_iff, ← cs_zero_iff_pi,
    show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four, Real.sin_pi_div_four]
  linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Full Proposition 2 counterexample. -/
theorem prop2_counterexample_ccsNtratVec :
    IsAtomicPartition (fun k ↦ projVec (ccsNtratVec (Real.pi / 2) k)) ∧
      IsWeaklyCommuting (pureState bell0Vec) stdEventA stdEventB
        (fun k ↦ projVec (ccsNtratVec (Real.pi / 2) k)) ∧
      IsCorrelated (pureState (ccsNtratVec (Real.pi / 2) 1)) stdEventA stdEventB ∧
      ¬ IsCCS (pureState (ccsNtratVec (Real.pi / 2) 1)) stdEventA stdEventB
        (fun k ↦ projVec (ccsNtratVec (Real.pi / 2) k)) := by
  have hpdet : probDet stdQubitBasis stdQubitBasis (ccsNtratVec (Real.pi / 2) 1) = -1 / 4 := by
    simp [ccsNtratVec_1, probDet_twoQubitVec, show Real.pi / 2 / 2 = Real.pi / 4 by ring,
      div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hn1 := (orthonormal_ccsNtratVec (Real.pi / 2)).1 1
  refine ⟨isAtomicPartition_ccsNtratVec _, (ccsNtratVec_properties _).2.2.1,
    isCorrelated_iff_corrDelta_ne_zero.mpr (by
      rw [stdEventA_def, stdEventB_def, corrDelta_twoQubit_pureState _ _ hn1, hpdet]; norm_num),
    not_isCCS_self (k := (1 : Fin 4)) hn1
      (by rw [projVec_apply, inner_self_eq_norm_sq_to_K, hn1]; simp) (by linarith)⟩

/-- Complete standing-hypothesis refutation of Proposition 2:
`stdEventA` and `stdEventB` are commuting projections, `pureState bell0Vec` is a quantum state,
`ccsNtratVec (π / 2)` forms an atomic partition that weakly commutes with `(stdEventA, stdEventB)`
in `pureState bell0Vec` without being a weakly trivial CCS, and in the quantum state
`pureState (ccsNtratVec (π / 2) 1)` the events are correlated yet fail screening-off. -/
theorem prop2_refutation_full :
    IsStarProjection stdEventA ∧
      IsStarProjection stdEventB ∧
      Commute stdEventA stdEventB ∧
      IsQuantumState (pureState bell0Vec) ∧
      IsAtomicPartition (fun k ↦ projVec (ccsNtratVec (Real.pi / 2) k)) ∧
      IsWeaklyCommuting (pureState bell0Vec) stdEventA stdEventB
        (fun k ↦ projVec (ccsNtratVec (Real.pi / 2) k)) ∧
      ¬ IsWeaklyTrivialCCS stdEventA stdEventB
        (fun k ↦ projVec (ccsNtratVec (Real.pi / 2) k)) ∧
      IsQuantumState (pureState (ccsNtratVec (Real.pi / 2) 1)) ∧
      IsCorrelated (pureState (ccsNtratVec (Real.pi / 2) 1)) stdEventA stdEventB ∧
      ¬ IsCCS (pureState (ccsNtratVec (Real.pi / 2) 1)) stdEventA stdEventB
        (fun k ↦ projVec (ccsNtratVec (Real.pi / 2) k)) :=
  ⟨isStarProjection_stdEventA, isStarProjection_stdEventB, commute_stdEvents,
    isQuantumState_pureState norm_bell0Vec, prop2_counterexample_ccsNtratVec.1,
    prop2_counterexample_ccsNtratVec.2.1, not_isWeaklyTrivialCCS_ccsNtratVec_pi_div_two,
    isQuantumState_pureState ((orthonormal_ccsNtratVec (Real.pi / 2)).1 1),
    prop2_counterexample_ccsNtratVec.2.2.1, prop2_counterexample_ccsNtratVec.2.2.2⟩

/-- Exact probability determinants `probDet ... (ccsNtratUVec θ 1/2) = ± cos(θ/2) sin(θ/2) / 2`. -/
theorem probDet_ccsNtratUVec_1_and_2 (θ : ℝ) :
    probDet stdQubitBasis stdQubitBasis (ccsNtratUVec θ 1) =
        Real.cos (θ / 2) * Real.sin (θ / 2) / 2 ∧
      probDet stdQubitBasis stdQubitBasis (ccsNtratUVec θ 2) =
        -(Real.cos (θ / 2) * Real.sin (θ / 2) / 2) := by
  have hcs := Real.cos_sq_add_sin_sq (θ / 2)
  refine ⟨?_, ?_⟩ <;> [rw [ccsNtratUVec_1_eq_mk]; rw [ccsNtratUVec_2_eq_mk]] <;>
    simp only [mkTwoQubitVec_def, probDet_twoQubitVec, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    <;> [linear_combination (Real.cos (θ / 2) * Real.sin (θ / 2) / 2) * hcs;
         linear_combination -(Real.cos (θ / 2) * Real.sin (θ / 2) / 2) * hcs]

/-- Properties of `ccsNtratUVec θ`. -/
theorem ccsNtratUVec_properties (θ : ℝ) :
    (∀ k, pureState bell0Vec (projVec (ccsNtratUVec θ k)) = ![(1 / 2 : ℂ), 0, 0, 1 / 2] k) ∧
      IsCCS (pureState bell0Vec) stdEventA stdEventB (fun k ↦ projVec (ccsNtratUVec θ k)) ∧
      ¬ IsWeaklyCommuting (pureState bell0Vec) stdEventA stdEventB
        (fun k ↦ projVec (ccsNtratUVec θ k)) ∧
      ¬ IsCommutingPartition stdEventA stdEventB (fun k ↦ projVec (ccsNtratUVec θ k)) ∧
      (IsProductAtomicPartition (ccsNtratUVec θ) ↔ ∃ m : ℤ, θ = m * Real.pi) := by
  refine and_of_pair (fun k ↦ by
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ccsNtratUVec_0,
      ccsNtratUVec_1_eq_mk, ccsNtratUVec_2_eq_mk, ccsNtratUVec_3, qubitKetPlus_tmul_qubitKetPlus,
      qubitKetMinus_tmul_qubitKetMinus, pureState_bell0_proj_mkTwoQubitVec, RCLike.star_def,
      Complex.conj_ofReal, map_div₀, map_one, map_ofNat, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> norm_num <;> ring) fun hp ↦ ?_
  refine ⟨?_, and_of_pair (fun hw ↦ ?_) fun hnw ↦ ⟨fun h ↦ hnw (h.isWeaklyCommuting _), ?_⟩⟩
  · rw [stdEventA_def, stdEventB_def,
      isCCS_twoQubit_atomic_iff_probDet stdQubitBasis stdQubitBasis (orthonormal_ccsNtratUVec θ).1]
    refine ⟨(isAtomicPartition_iff.mp (isAtomicPartition_ccsNtratUVec θ)).1, fun k hφk ↦ ?_⟩
    fin_cases k <;> [simp [ccsNtratUVec_0, qubitKetPlus_tmul_qubitKetPlus, probDet_twoQubitVec];
      exact absurd (hp 1) hφk; exact absurd (hp 2) hφk;
      simp [ccsNtratUVec_3, qubitKetMinus_tmul_qubitKetMinus, probDet_twoQubitVec]]
  · have hc := (isWeaklyCommuting_iff.mp hw 0 (by simp [hp 0])).1
    rw [ccsNtratUVec_0, qubitKetPlus_tmul_qubitKetPlus, ← ccsGaborVec_0] at hc
    exact ccsGaborVec_properties.2.2.1 0 hc
  · rw [← cs_zero_iff_pi]; refine isProduct_fin4_iff (orthonormal_ccsNtratUVec θ)
      (by simp [ccsNtratUVec_0, qubitKetPlus_tmul_qubitKetPlus, ampDet_twoQubitVec]) ?_
      (fun _ ↦ ?_)
      (by simp [ccsNtratUVec_3, qubitKetMinus_tmul_qubitKetMinus, ampDet_twoQubitVec]; ring)
    · rw [ccsNtratUVec_1_eq_mk, mkTwoQubitVec_def, ampDet_twoQubitVec]; norm_cast
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · rw [ccsNtratUVec_2_eq_mk, mkTwoQubitVec_def, ampDet_twoQubitVec]; norm_cast; linarith

/-- `ccsNtratUVec θ` is weakly trivial iff `∃ m : ℤ, θ = m * π`. -/
theorem isWeaklyTrivialCCS_ccsNtratUVec_iff (θ : ℝ) :
    IsWeaklyTrivialCCS stdEventA stdEventB (fun k ↦ projVec (ccsNtratUVec θ k)) ↔
      ∃ m : ℤ, θ = m * Real.pi := by
  rcases probDet_ccsNtratUVec_1_and_2 θ with ⟨hp1, hp2⟩
  rw [← cs_zero_iff_pi, wtriv_proj_iff (orthonormal_ccsNtratUVec θ)]
  refine ⟨fun hall ↦ by linarith [hall 1, hp1], fun hcs k ↦ ?_⟩; fin_cases k
  · simp [ccsNtratUVec_0, qubitKetPlus_tmul_qubitKetPlus, probDet_twoQubitVec]
  · rw [Fin.mk_one, hp1, hcs]; ring
  · simp only [Fin.reduceFinMk, hp2, hcs]; ring
  · simp [ccsNtratUVec_3, qubitKetMinus_tmul_qubitKetMinus, probDet_twoQubitVec]

/-- Table 1 row 9: `ccsNtratUVec θ` is bipartite strongly trivial iff
`θ ∈ πℤ`. -/
theorem isBipartiteStronglyTrivialCCS_ccsNtratUVec_iff (θ : ℝ) :
    IsBipartiteStronglyTrivialCCS (fun k ↦ projVec (ccsNtratUVec θ k)) ↔
      ∃ m : ℤ, θ = m * Real.pi := by
  refine ⟨fun hstr ↦ (isWeaklyTrivialCCS_ccsNtratUVec_iff θ).mp ?_, fun hm ↦
    isBipartiteStronglyTrivialCCS_of_isProductAtomicPartition
      ((ccsNtratUVec_properties θ).2.2.2.2.mpr hm)⟩
  have hP := isStarProjection_projVec (stdQubitBasis.norm_eq_one 0)
  simpa only [stdEventA_def, stdEventB_def, twoQubitLeftEvent_def, twoQubitRightEvent_def] using
    (isBipartiteStronglyTrivialCCS_iff.mp hstr).2 hP hP

/-- At `θ = 0`, `ccsNtratUVec 0` coincides with `ccsGaborVec`. -/
theorem ccsNtratUVec_zero_eq_ccsGaborVec : ccsNtratUVec 0 = ccsGaborVec := funext fun k ↦ by
  fin_cases k
  · exact (ccsNtratUVec_0 0).trans ccsGaborVec_eq_tmul.1.symm
  · simp [ccsNtratUVec_1, ccsGaborVec_eq_tmul.2.1]
  · simp [ccsNtratUVec_2, ccsGaborVec_eq_tmul.2.2.1]
  · exact (ccsNtratUVec_3 0).trans ccsGaborVec_eq_tmul.2.2.2.symm

/-- At `θ = π / 2`, `ccsClassUVec (π / 2)` coincides with `ccsGaborVec`. -/
theorem ccsClassUVec_pi_div_two : ccsClassUVec (Real.pi / 2) = ccsGaborVec := by
  have hs2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs : (Real.sqrt 2 : ℂ) / 2 * ((Real.sqrt 2 : ℂ) / 2) = 1 / 2 := by
    linear_combination (4 : ℂ)⁻¹ * hs2
  have hpi : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  funext k
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ccsClassUVec_0,
    ccsClassUVec_1, ccsClassUVec_2, ccsClassUVec_3, ccsGaborVec_0, ccsGaborVec_1,
    ccsGaborVec_2, ccsGaborVec_3, hpi, Real.cos_pi_div_four, Real.sin_pi_div_four,
    Complex.ofReal_div, Complex.ofReal_ofNat, hs] <;> congr 1 <;> ring

/-- Explicit `θ = π / 2` counterexample witness (`L1113`): the actual determinant at `k = 1`
is `1/4` whereas the paper's printed formula `-cos²(θ/2) sin²(θ/2) / 4` gives `-1/16`. -/
theorem probDet_ccsNtratUVec_pi_div_two_ne :
    probDet stdQubitBasis stdQubitBasis (ccsNtratUVec (Real.pi / 2) 1) = 1 / 4 ∧
      probDet stdQubitBasis stdQubitBasis (ccsNtratUVec (Real.pi / 2) 1) ≠
        -(Real.cos (Real.pi / 4) ^ 2 * Real.sin (Real.pi / 4) ^ 2 / 4) := by
  have hp := (probDet_ccsNtratUVec_1_and_2 (Real.pi / 2)).1
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four, Real.sin_pi_div_four,
    div_mul_div_comm, Real.mul_self_sqrt (by norm_num)] at hp
  have hval : probDet stdQubitBasis stdQubitBasis (ccsNtratUVec (Real.pi / 2) 1) = 1 / 4 := by
    linarith [hp]
  refine ⟨hval, fun heq ↦ ?_⟩
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hval] at heq
  norm_num at heq

/-! ### Section 3.2 Rank-Two Nonatomic Families (Examples 7–8) -/

/-- Non-atomicity, `bell0Vec` action, CCS, and commutativity of `ccs22Ntrat θ` (`L1130–1144`). -/
theorem ccs22Ntrat_properties (θ : ℝ) : ¬ IsAtomicPartition (ccs22Ntrat θ) ∧
    ccs22Ntrat θ 0 bell0Vec = ((Real.sqrt 2 : ℂ)⁻¹) • ccsNtratVec θ 0 ∧
    ccs22Ntrat θ 1 bell0Vec = ((Real.sqrt 2 : ℂ)⁻¹) • ccsNtratVec θ 3 ∧
    IsCCS (pureState bell0Vec) stdEventA stdEventB (ccs22Ntrat θ) ∧
    (IsCommutingPartition stdEventA stdEventB (ccs22Ntrat θ) ↔ ∃ m : ℤ, θ = m * Real.pi) ∧
    (IsWeaklyCommuting (pureState bell0Vec) stdEventA stdEventB (ccs22Ntrat θ) ↔
      ∃ m : ℤ, θ = m * Real.pi) := by
  refine ⟨fun ha ↦ not_minProj_add ((orthonormal_ccsNtratVec θ).1 0)
    ((orthonormal_ccsNtratVec θ).1 1) ((orthonormal_ccsNtratVec θ).2 (by decide))
    (ccs22Ntrat_0 θ ▸ (isAtomicPartition_iff.mp ha).2 0),
    and3_of_triple (by rw [ccs22Ntrat_0, add_apply, projVec_apply, projVec_apply, ccsNtratVec_0,
      ccsNtratVec_1, inner_mk_bell0Vec, inner_mk_bell0Vec]; simp)
      (by rw [ccs22Ntrat_1, add_apply, projVec_apply, projVec_apply, ccsNtratVec_2, ccsNtratVec_3,
        inner_mk_bell0Vec, inner_mk_bell0Vec]; simp) fun hv0 hv1 ↦ ?_⟩
  have hp0 := (bell0_condProb (isPartition_ccs22Ntrat θ) ((orthonormal_ccsNtratVec θ).1 0) hv0).1
  have hp1 := (bell0_condProb (isPartition_ccs22Ntrat θ) ((orthonormal_ccsNtratVec θ).1 3) hv1).1
  refine ⟨isCCS_bell0_pair (isPartition_ccs22Ntrat θ) ((orthonormal_ccsNtratVec θ).1 0)
    ((orthonormal_ccsNtratVec θ).1 3) hv0 hv1
    (by rw [ccsNtratVec_0, (inner_mkTwoQubitVec_stdEvents 1 0 0 0).1,
      (inner_mkTwoQubitVec_stdEvents 1 0 0 0).2, mul_apply_eq_comp, stdEventA_def, stdEventB_def,
      twoQubitLeftEvent_eq_sum, twoQubitRightEvent_eq_sum]
        simp [projVec_apply, mkTwoQubitVec_def, twoQubitVec_def])
    (by rw [ccsNtratVec_3, (inner_mkTwoQubitVec_stdEvents 0 0 0 1).1,
      (inner_mkTwoQubitVec_stdEvents 0 0 0 1).2, mul_apply_eq_comp, stdEventA_def, stdEventB_def,
      twoQubitLeftEvent_eq_sum, twoQubitRightEvent_eq_sum]
        simp [projVec_apply, mkTwoQubitVec_def, twoQubitVec_def]),
    and_of_pair ?_ fun hcomm_iff ↦ ?_⟩
  · have hc00 := isCommutingPartition_iff.mp ccsClassVec_properties.2.2 0
    have hc33 := isCommutingPartition_iff.mp ccsClassVec_properties.2.2 3
    simp only [ccsClassVec_0, ccsClassVec_3, ← ccsNtratVec_0 θ, ← ccsNtratVec_3 θ] at hc00 hc33
    have hadd {X P Q : TwoQubitSpace →L[ℂ] TwoQubitSpace} (hP : Commute X P) :
        Commute X (P + Q) ↔ Commute X Q := by
      rw [commute_iff_eq, commute_iff_eq, mul_add, add_mul, hP.eq, add_right_inj]
    rw [← (ccsNtratVec_properties θ).2.2.2.1, isCommutingPartition_iff, isCommutingPartition_iff]
    refine ⟨fun hall k ↦ ?_, fun hall k ↦ ?_⟩
    · fin_cases k
      · exact hc00
      · exact ⟨(hadd hc00.1).mp (ccs22Ntrat_0 θ ▸ (hall 0).1),
          (hadd hc00.2).mp (ccs22Ntrat_0 θ ▸ (hall 0).2)⟩
      · change Commute stdEventA (projVec (ccsNtratVec θ 2)) ∧
          Commute stdEventB (projVec (ccsNtratVec θ 2))
        exact ⟨(hadd hc33.1).mp (by rw [add_comm, ← ccs22Ntrat_1 θ]; exact (hall 1).1),
          (hadd hc33.2).mp (by rw [add_comm, ← ccs22Ntrat_1 θ]; exact (hall 1).2)⟩
      · exact hc33
    · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, ccs22Ntrat_0, ccs22Ntrat_1] <;>
        [exact ⟨hc00.1.add_right (hall 1).1, hc00.2.add_right (hall 1).2⟩;
         exact ⟨(hall 2).1.add_right hc33.1, (hall 2).2.add_right hc33.2⟩]
  · rw [← hcomm_iff, isWeaklyCommuting_iff, isCommutingPartition_iff]
    refine ⟨fun h k ↦ ?_, fun h k _ ↦ h k⟩
    fin_cases k <;> [exact h 0 (by rw [hp0]; norm_num); exact h 1 (by rw [hp1]; norm_num)]

/-- `ccs22Ntrat θ` is weakly trivial iff `∃ m : ℤ, θ = m * π` (`L1134–1142`). -/
theorem isWeaklyTrivialCCS_ccs22Ntrat_iff (θ : ℝ) :
    IsWeaklyTrivialCCS stdEventA stdEventB (ccs22Ntrat θ) ↔ ∃ m : ℤ, θ = m * Real.pi := by
  rw [← cs_zero_iff_pi]; refine ⟨fun hw ↦ ?_, fun hcs ↦ ?_⟩
  · by_contra hcs
    refine not_wtriv_of_add (orthonormal_ccsNtratVec θ) (ccs22Ntrat_0 θ) (fun h0 ↦ ?_) hw
    simp only [ccsNtratVec_1, mkTwoQubitVec_def, probDet_twoQubitVec, norm_zero, Complex.norm_real,
      Real.norm_eq_abs, sq_abs] at h0; exact hcs (sq_eq_zero_iff.mp (by nlinarith))
  · rcases ccsClassVec_eq_stdTwoQubitBasis with ⟨h00, h01, h10, _⟩
    have hcs1 := Real.cos_sq_add_sin_sq (θ / 2)
    rcases mul_eq_zero.mp hcs with hc | hs
    · have hp1 : projVec (ccsNtratVec θ 1) = projVec (ccsClassVec 2) :=
        (show ccsNtratVec θ 1 = (Real.sin (θ / 2) : ℂ) • ccsClassVec 2 by
          rw [ccsNtratVec_1, ccsClassVec_2, hc, smul_mkTwoQubitVec]; simp) ▸
          projVec_real_smul_eq (by rw [hc] at hcs1; linarith)
      rw [eq_binaryEventPartition (isPartition_ccs22Ntrat θ) (E := stdEventB) (by
        rw [ccs22Ntrat_0, hp1, stdEventB_def, twoQubitRightEvent_eq_sum, ccsNtratVec_0,
          ← ccsClassVec_0, h00, h10, stdTwoQubitBasis_apply, stdTwoQubitBasis_apply])]
      exact isWeaklyTrivialCCS_binary_right isStarProjection_stdEventB
    · have hp1 : projVec (ccsNtratVec θ 1) = projVec (ccsClassVec 1) :=
        (show ccsNtratVec θ 1 = (Real.cos (θ / 2) : ℂ) • ccsClassVec 1 by
          rw [ccsNtratVec_1, ccsClassVec_1, hs, smul_mkTwoQubitVec]; simp) ▸
          projVec_real_smul_eq (by rw [hs] at hcs1; linarith)
      rw [eq_binaryEventPartition (isPartition_ccs22Ntrat θ) (E := stdEventA) (by
        rw [ccs22Ntrat_0, hp1, stdEventA_def, twoQubitLeftEvent_eq_sum, ccsNtratVec_0,
          ← ccsClassVec_0, h00, h01, stdTwoQubitBasis_apply, stdTwoQubitBasis_apply])]
      exact isWeaklyTrivialCCS_binary_left isStarProjection_stdEventA

/-- Non-atomicity, `bell0Vec` action, CCS, and noncommutativity of `ccs22NtratU θ` (`L1151–1171`).
-/
theorem ccs22NtratU_properties (θ : ℝ) : ¬ IsAtomicPartition (ccs22NtratU θ) ∧
    ccs22NtratU θ 0 bell0Vec = ((Real.sqrt 2 : ℂ)⁻¹) • ccsNtratUVec θ 0 ∧
    ccs22NtratU θ 1 bell0Vec = ((Real.sqrt 2 : ℂ)⁻¹) • ccsNtratUVec θ 3 ∧
    IsCCS (pureState bell0Vec) stdEventA stdEventB (ccs22NtratU θ) ∧
    ¬ IsWeaklyCommuting (pureState bell0Vec) stdEventA stdEventB (ccs22NtratU θ) ∧
    ¬ IsCommutingPartition stdEventA stdEventB (ccs22NtratU θ) := by
  refine ⟨fun ha ↦ not_minProj_add ((orthonormal_ccsNtratUVec θ).1 0)
    ((orthonormal_ccsNtratUVec θ).1 1) ((orthonormal_ccsNtratUVec θ).2 (by decide))
    (ccs22NtratU_0 θ ▸ (isAtomicPartition_iff.mp ha).2 0),
    and3_of_triple
      (by rw [ccs22NtratU_0, add_apply, projVec_apply, projVec_apply,
        show ⟪ccsNtratUVec θ 0, bell0Vec⟫_ℂ = (Real.sqrt 2 : ℂ)⁻¹ by
          rw [ccsNtratUVec_0, qubitKetPlus_tmul_qubitKetPlus, inner_mk_bell0Vec]; simp; ring,
        show ⟪ccsNtratUVec θ 1, bell0Vec⟫_ℂ = 0 by
          simp only [ccsNtratUVec_1_eq_mk, inner_mk_bell0Vec, RCLike.star_def, Complex.conj_ofReal]
          push_cast; ring, zero_smul, add_zero])
      (by rw [ccs22NtratU_1, add_apply, projVec_apply, projVec_apply,
        show ⟪ccsNtratUVec θ 2, bell0Vec⟫_ℂ = 0 by
          simp only [ccsNtratUVec_2_eq_mk, inner_mk_bell0Vec, RCLike.star_def, Complex.conj_ofReal]
          push_cast; ring,
        show ⟪ccsNtratUVec θ 3, bell0Vec⟫_ℂ = (Real.sqrt 2 : ℂ)⁻¹ by
          rw [ccsNtratUVec_3, qubitKetMinus_tmul_qubitKetMinus, inner_mk_bell0Vec]; simp; ring,
        zero_smul, zero_add]) fun hv0 hv1 ↦ ?_⟩
  have hp0 := (bell0_condProb (isPartition_ccs22NtratU θ) ((orthonormal_ccsNtratUVec θ).1 0) hv0).1
  refine ⟨isCCS_bell0_pair (isPartition_ccs22NtratU θ) ((orthonormal_ccsNtratUVec θ).1 0)
    ((orthonormal_ccsNtratUVec θ).1 3) hv0 hv1
    (by
      rw [ccsNtratUVec_0, qubitKetPlus_tmul_qubitKetPlus,
        (inner_mkTwoQubitVec_stdEvents (1 / 2) (1 / 2) (1 / 2) (1 / 2)).1,
        (inner_mkTwoQubitVec_stdEvents (1 / 2) (1 / 2) (1 / 2) (1 / 2)).2,
        mul_apply_eq_comp, stdEventB_mkTwoQubitVec, stdEventA_mkTwoQubitVec]
      simp only [mkTwoQubitVec_def, inner_twoQubitVec]
      norm_num)
    (by
      rw [ccsNtratUVec_3, qubitKetMinus_tmul_qubitKetMinus,
        (inner_mkTwoQubitVec_stdEvents (1 / 2) (-1 / 2) (-1 / 2) (1 / 2)).1,
        (inner_mkTwoQubitVec_stdEvents (1 / 2) (-1 / 2) (-1 / 2) (1 / 2)).2,
        mul_apply_eq_comp, stdEventB_mkTwoQubitVec, stdEventA_mkTwoQubitVec]
      simp only [mkTwoQubitVec_def, inner_twoQubitVec]
      norm_num),
    and_of_pair (fun hw ↦ ?_) fun hnw h ↦ hnw (h.isWeaklyCommuting _)⟩
  rcases isWeaklyCommuting_iff.mp hw 0 (by rw [hp0]; norm_num) with ⟨hA, hB⟩
  have hz {X u} (hXC : Commute X (ccs22NtratU θ 0)) (hu : X u = 0) : X (ccs22NtratU θ 0 u) = 0 :=
    by rw [← mul_apply_eq_comp, hXC.eq, mul_apply_eq_comp, hu, map_zero]
  have hsum : (stdEventA * stdEventB) (ccs22NtratU θ 0 (mkTwoQubitVec 0 1 0 0 +
      mkTwoQubitVec 0 0 1 0)) = 0 := by
    rw [map_add, map_add, mul_apply_eq_comp, hz hB (by
      rw [stdEventB_mkTwoQubitVec, mkTwoQubitVec_zero]), map_zero, commute_stdEvents.eq,
      mul_apply_eq_comp, hz hA (by rw [stdEventA_mkTwoQubitVec, mkTwoQubitVec_zero]),
      map_zero, add_zero]
  have hu12 : ccs22NtratU θ 0 (mkTwoQubitVec 0 1 0 0 + mkTwoQubitVec 0 0 1 0) =
      mkTwoQubitVec (1 / 2) (1 / 2) (1 / 2) (1 / 2) := by
    rw [show mkTwoQubitVec 0 1 0 0 + mkTwoQubitVec 0 0 1 0 = mkTwoQubitVec 0 1 1 0 by
      rw [add_mkTwoQubitVec]; norm_num, ccs22NtratU_0, add_apply, projVec_apply, projVec_apply,
      ccsNtratUVec_0, qubitKetPlus_tmul_qubitKetPlus,
      show ⟪mkTwoQubitVec (1 / 2) (1 / 2) (1 / 2) (1 / 2), mkTwoQubitVec 0 1 1 0⟫_ℂ = 1 by
        simp [inner_twoQubitVec]; norm_num,
      show ⟪ccsNtratUVec θ 1, mkTwoQubitVec 0 1 1 0⟫_ℂ = 0 by
        simp only [ccsNtratUVec_1_eq_mk, mkTwoQubitVec_def, inner_twoQubitVec, RCLike.star_def,
          Complex.conj_ofReal]; push_cast; ring, one_smul, zero_smul, add_zero]
  rw [hu12, mul_apply_eq_comp, stdEventB_mkTwoQubitVec, stdEventA_mkTwoQubitVec,
    ← mkTwoQubitVec_zero, mkTwoQubitVec_eq_iff] at hsum
  norm_num at hsum

/-- Sharp repair of `L1170` and Table 1 row 11: `ccs22NtratU θ` is weakly trivial iff `θ ∈ πℤ`. -/
theorem isWeaklyTrivialCCS_ccs22NtratU_iff (θ : ℝ) :
    IsWeaklyTrivialCCS stdEventA stdEventB (ccs22NtratU θ) ↔ ∃ m : ℤ, θ = m * Real.pi := by
  rw [← cs_zero_iff_pi]; refine ⟨fun hw ↦ ?_, fun hcs ↦ ?_⟩
  · by_contra hcs; refine not_wtriv_of_add (orthonormal_ccsNtratUVec θ) (ccs22NtratU_0 θ) ?_ hw
    rw [(probDet_ccsNtratUVec_1_and_2 θ).1]; exact fun h0 ↦ hcs (by linarith)
  · have hplus : ‖qubitKetPlus‖ = 1 := by
      have h := ccsGaborVec_eq_tmul.1 ▸ orthonormal_ccsGaborVec.1 0
      rw [norm_tmul] at h; nlinarith [norm_nonneg qubitKetPlus]
    have hminus : ‖qubitKetMinus‖ = 1 := by
      have h := ccsGaborVec_eq_tmul.2.2.2 ▸ orthonormal_ccsGaborVec.1 3
      rw [norm_tmul] at h; nlinarith [norm_nonneg qubitKetMinus]
    have hId_pm : projVec qubitKetPlus + projVec qubitKetMinus = ContinuousLinearMap.id ℂ Qubit :=
      ContinuousLinearMap.coe_inj.mp <| stdQubitBasis.toBasis.ext fun i ↦
        stdQubitBasis.repr.injective <| by
          ext j; simp only [OrthonormalBasis.repr_apply_apply, ContinuousLinearMap.coe_coe,
            OrthonormalBasis.coe_toBasis, add_apply, projVec_apply, ContinuousLinearMap.id_apply,
            qubitKetPlus_def, qubitKetMinus_def, qubitKet0_def, qubitKet1_def]
          fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, inner_add_left,
            inner_smul_left, inner_neg_left, inner_add_right, inner_smul_right, inner_neg_right,
            stdQubitBasis.inner_eq_one, stdQubitBasis.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1),
            stdQubitBasis.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0), map_inv₀,
            Complex.conj_ofReal] <;> first | linear_combination 2 * inv_sqrt2_sq_eq | ring
    have hscrL (α : Qubit) (hα : ‖α‖ = 1) (φ) (hφ : φ (bipartiteLeftEvent (projVec α)) ≠ 0) :
        condProb φ (bipartiteLeftEvent (projVec α)) (stdEventA * stdEventB) =
          condProb φ (bipartiteLeftEvent (projVec α)) stdEventA *
            condProb φ (bipartiteLeftEvent (projVec α)) stdEventB := by
      rw [stdEventA_def, stdEventB_def, twoQubitLeftEvent_def, twoQubitRightEvent_def]
      refine condProb_sandwich ⟪α, projVec (stdQubitBasis 0) α⟫_ℂ
        (isStarProjection_bipartiteLeftEvent (isStarProjection_projVec hα)).isIdempotentElem.eq
        (commute_bipartiteEvents _ _) (ContinuousLinearMap.coe_inj.mp <| ext' fun x y ↦ ?_) hφ
      have hm := ContinuousLinearMap.ext_iff.mp
        (projVec_mul_mul_projVec α (projVec (stdQubitBasis 0))) x
      simp only [ContinuousLinearMap.coe_coe, mul_apply_eq_comp, smul_apply,
        bipartiteLeftEvent_tmul] at hm ⊢; rw [hm, smul_tmul']
    have hscrR (β : Qubit) (hβ : ‖β‖ = 1) (φ) (hφ : φ (bipartiteRightEvent (projVec β)) ≠ 0) :
        condProb φ (bipartiteRightEvent (projVec β)) (stdEventA * stdEventB) =
          condProb φ (bipartiteRightEvent (projVec β)) stdEventA *
            condProb φ (bipartiteRightEvent (projVec β)) stdEventB := by
      rw [commute_stdEvents.eq, mul_comm (condProb _ _ stdEventA), stdEventA_def, stdEventB_def,
        twoQubitLeftEvent_def, twoQubitRightEvent_def]
      refine condProb_sandwich ⟪β, projVec (stdQubitBasis 0) β⟫_ℂ
        (isStarProjection_bipartiteRightEvent (isStarProjection_projVec hβ)).isIdempotentElem.eq
        (commute_bipartiteEvents _ _).symm (ContinuousLinearMap.coe_inj.mp <| ext' fun x y ↦ ?_) hφ
      have hm := ContinuousLinearMap.ext_iff.mp
        (projVec_mul_mul_projVec β (projVec (stdQubitBasis 0))) y
      simp only [ContinuousLinearMap.coe_coe, mul_apply_eq_comp, smul_apply,
        bipartiteRightEvent_tmul] at hm ⊢; rw [hm, tmul_smul]
    have hsum := (isPartition_iff.mp (isPartition_ccs22NtratU θ)).2.2
    rw [Fin.sum_univ_two] at hsum
    have hpm : 1 - projVec qubitKetPlus = projVec qubitKetMinus :=
      (eq_sub_of_add_eq' (hId_pm.trans ContinuousLinearMap.one_def.symm)).symm
    have hcs1 := Real.cos_sq_add_sin_sq (θ / 2)
    refine isWeaklyTrivialCCS_iff.mpr ⟨isPartition_ccs22NtratU θ, fun φ _ ↦ isCCS_iff.mpr
      ⟨isPartition_ccs22NtratU θ, fun k hφk ↦ ?_⟩⟩
    rcases mul_eq_zero.mp hcs with hc | hs
    · have h0 : ccs22NtratU θ 0 = bipartiteRightEvent (projVec qubitKetPlus) := by
        rw [ccs22NtratU_0, ccsNtratUVec_0, show ccsNtratUVec θ 1 = (Real.sin (θ / 2) : ℂ) •
          (qubitKetMinus ⊗ₜ[ℂ] qubitKetPlus) by rw [ccsNtratUVec_1, hc]; simp,
          projVec_real_smul_eq (by rw [hc] at hcs1; linarith), bipartiteRightEvent_def,
          ContinuousLinearMap.lTensor_eq_mapL, projVec_tmul, projVec_tmul, ← mapL_add_left, hId_pm]
      have h1 : ccs22NtratU θ 1 = bipartiteRightEvent (projVec qubitKetMinus) := by
        rw [eq_sub_of_add_eq' hsum, h0, bipartiteRightEvent_def, bipartiteRightEvent_def,
          ← ContinuousLinearMap.lTensor_one, ← ContinuousLinearMap.lTensor_sub, hpm]
      fin_cases k <;> [rw [Fin.zero_eta, h0] at hφk ⊢; rw [Fin.mk_one, h1] at hφk ⊢] <;>
        [exact hscrR _ hplus φ hφk; exact hscrR _ hminus φ hφk]
    · have h0 : ccs22NtratU θ 0 = bipartiteLeftEvent (projVec qubitKetPlus) := by
        rw [ccs22NtratU_0, ccsNtratUVec_0, show ccsNtratUVec θ 1 = (Real.cos (θ / 2) : ℂ) •
          (qubitKetPlus ⊗ₜ[ℂ] qubitKetMinus) by rw [ccsNtratUVec_1, hs]; simp,
          projVec_real_smul_eq (by rw [hs] at hcs1; linarith), bipartiteLeftEvent_def,
          ContinuousLinearMap.rTensor_eq_mapL, projVec_tmul, projVec_tmul, ← mapL_add_right, hId_pm]
      have h1 : ccs22NtratU θ 1 = bipartiteLeftEvent (projVec qubitKetMinus) := by
        rw [eq_sub_of_add_eq' hsum, h0, bipartiteLeftEvent_def, bipartiteLeftEvent_def,
          ← ContinuousLinearMap.rTensor_one, ← ContinuousLinearMap.rTensor_sub, hpm]
      fin_cases k <;> [rw [Fin.zero_eta, h0] at hφk ⊢; rw [Fin.mk_one, h1] at hφk ⊢] <;>
        [exact hscrL _ hplus φ hφk; exact hscrL _ hminus φ hφk]

/-- Counterexample witness (`L1170`, Table 1 row 11): `ccs22NtratU 0` is a weakly trivial CCS. -/
theorem isWeaklyTrivialCCS_ccs22NtratU_zero :
    IsWeaklyTrivialCCS stdEventA stdEventB (ccs22NtratU 0) :=
  (isWeaklyTrivialCCS_ccs22NtratU_iff 0).mpr ⟨0, by simp⟩

/-! ### Section 5.2 Conditional Probabilities and Determinism (`L1648–1791`) -/

/-- Section 5.2 (`\eqref{eq:CCSclassU.phiCkAB}`, `\eqref{eq:CCStwist.phiCkAB}`, `L1665–1688`). -/
theorem condProb_and_determinism_ccsClassU_and_Twist (θ : ℝ)
    (φ : (TwoQubitSpace →L[ℂ] TwoQubitSpace) →ₚ[ℂ] ℂ) :
    (∀ k, φ (projVec (ccsClassUVec θ k)) ≠ 0 →
      condProb φ (projVec (ccsClassUVec θ k)) stdEventA = ![(Real.cos (θ / 2) ^ 2 : ℂ),
        Real.cos (θ / 2) ^ 2, Real.sin (θ / 2) ^ 2, Real.sin (θ / 2) ^ 2] k ∧
      condProb φ (projVec (ccsClassUVec θ k)) stdEventB = ![(Real.cos (θ / 2) ^ 2 : ℂ),
        Real.sin (θ / 2) ^ 2, Real.cos (θ / 2) ^ 2, Real.sin (θ / 2) ^ 2] k) ∧
    (∀ k, φ (projVec (ccsTwistVec θ k)) ≠ 0 →
      condProb φ (projVec (ccsTwistVec θ k)) stdEventA = ![(Real.cos (θ / 2) ^ 2 : ℂ),
        Real.cos (θ / 2) ^ 2, Real.sin (θ / 2) ^ 2, Real.sin (θ / 2) ^ 2] k ∧
      condProb φ (projVec (ccsTwistVec θ k)) stdEventB = ![(Real.cos (θ / 2) ^ 2 : ℂ),
        Real.sin (θ / 2) ^ 2, Real.cos (θ / 2) ^ 2, Real.sin (θ / 2) ^ 2] k) ∧
    (IsQuantumState φ →
      (IsDeterministicCCS φ stdEventA stdEventB (fun k ↦ projVec (ccsClassUVec θ k)) ↔
        ∃ m : ℤ, θ = m * Real.pi) ∧
      (IsDeterministicCCS φ stdEventA stdEventB (fun k ↦ projVec (ccsTwistVec θ k)) ↔
        ∃ m : ℤ, θ = m * Real.pi)) := by
  have hcs := Real.cos_sq_add_sin_sq (θ / 2)
  have hc01 := (sq_trig_zero_one_iff hcs).trans cs_zero_iff_pi
  have hs01 := (sq_trig_zero_one_iff (by linarith [hcs] :
      Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1)).trans
    (mul_comm (Real.sin (θ / 2)) (Real.cos (θ / 2)) ▸ cs_zero_iff_pi)
  let vA : Fin 4 → ℂ := ![Real.cos (θ / 2) ^ 2, Real.cos (θ / 2) ^ 2, Real.sin (θ / 2) ^ 2,
    Real.sin (θ / 2) ^ 2]
  let vB : Fin 4 → ℂ := ![Real.cos (θ / 2) ^ 2, Real.sin (θ / 2) ^ 2, Real.cos (θ / 2) ^ 2,
    Real.sin (θ / 2) ^ 2]
  refine and3_of_triple (fun k hφk ↦ ?_) (fun k hφk ↦ ?_) fun hcpU hcpT hφ ↦ ?_
  · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ccsClassUVec_0,
      ccsClassUVec_1, ccsClassUVec_2, ccsClassUVec_3] at hφk ⊢ <;>
      rw [(condProb_mkTwoQubitVec_stdEvents φ hφk).1,
        (condProb_mkTwoQubitVec_stdEvents φ hφk).2] <;>
      simp only [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> norm_cast <;>
      exact ⟨by nlinarith [hcs], by nlinarith [hcs]⟩
  · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ccsTwistVec_0,
      ccsTwistVec_1, ccsTwistVec_2, ccsTwistVec_3] at hφk ⊢ <;>
      rw [(condProb_mkTwoQubitVec_stdEvents φ hφk).1,
        (condProb_mkTwoQubitVec_stdEvents φ hφk).2] <;>
      simp only [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> norm_cast <;>
      exact ⟨by nlinarith [hcs], by nlinarith [hcs]⟩
  · have hdet {γ : Fin 4 → TwoQubitSpace} (hon : Orthonormal ℂ γ)
        (hcp : ∀ k, φ (projVec (γ k)) ≠ 0 →
          condProb φ (projVec (γ k)) stdEventA = vA k ∧
            condProb φ (projVec (γ k)) stdEventB = vB k) :
        IsDeterministicCCS φ stdEventA stdEventB (fun k ↦ projVec (γ k)) ↔
          ∃ m : ℤ, θ = m * Real.pi := by
      rw [isDeterministicCCS_iff]; refine ⟨fun hd ↦ ?_, fun hm k hk ↦ ?_⟩
      · rcases exists_ne_zero_in_state hφ
          (isAtomicPartition_iff.mp (isAtomicPartition_of_orthonormal_fin4 hon)).1 with ⟨k, hk⟩
        have hA := (hcp k hk).1 ▸ (hd k hk).1
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, vA,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hA <;>
          first | exact hc01.mp hA | exact hs01.mp hA
      · rw [(hcp k hk).1, (hcp k hk).2]
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, vA, vB,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> refine ⟨?_, ?_⟩ <;>
          first | exact hc01.mpr hm | exact hs01.mpr hm
    exact ⟨hdet (orthonormal_ccsClassUVec θ) hcpU, hdet (orthonormal_ccsTwistVec θ) hcpT⟩

/-- Determinism of `ccsClassVec` (`L1671`) and indeterminism of `ccsGaborVec` (`L1673`). -/
theorem determinism_ccsClassVec_and_ccsGaborVec
    (φ : (TwoQubitSpace →L[ℂ] TwoQubitSpace) →ₚ[ℂ] ℂ) (hφ : IsQuantumState φ) :
    IsDeterministicCCS φ stdEventA stdEventB (fun k ↦ projVec (ccsClassVec k)) ∧
      ¬ IsDeterministicCCS φ stdEventA stdEventB (fun k ↦ projVec (ccsGaborVec k)) := by
  have heq0 : ccsClassUVec 0 = ccsClassVec := funext fun k ↦ by
    fin_cases k <;> simp [ccsClassUVec_0, ccsClassUVec_1, ccsClassUVec_2, ccsClassUVec_3,
      ccsClassVec_0, ccsClassVec_1, ccsClassVec_2, ccsClassVec_3]
  refine ⟨heq0 ▸ ((condProb_and_determinism_ccsClassU_and_Twist 0 φ).2.2 hφ).1.mpr ⟨0, by simp⟩,
    fun hd ↦ ?_⟩
  rcases exists_ne_zero_in_state hφ
    (isAtomicPartition_iff.mp isAtomicPartition_ccsGaborVec).1 with ⟨k, hk⟩
  have hA := (isDeterministicCCS_iff.mp hd k hk).1
  have hcp : condProb φ (projVec (ccsGaborVec k)) stdEventA = (1 / 2 : ℂ) := by
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ccsGaborVec_0,
      ccsGaborVec_1, ccsGaborVec_2, ccsGaborVec_3] at hk ⊢ <;>
      rw [(condProb_mkTwoQubitVec_stdEvents φ hk).1] <;> norm_num
  rw [hcp] at hA; norm_num at hA

/-- Section 5.2 (`\eqref{eq:CCSBell.phiCkAB}`, `\eqref{eq:CCShyper.phiCkAB}`, `L1705–1726`). -/
theorem condProb_and_indeterminism_ccsBell_and_Hyper (θ ξ ζ : ℝ)
    (φ : (TwoQubitSpace →L[ℂ] TwoQubitSpace) →ₚ[ℂ] ℂ) :
    (∀ k, φ (projVec (ccsBellVec θ k)) ≠ 0 →
      condProb φ (projVec (ccsBellVec θ k)) stdEventA = ![(Real.cos (θ / 2) ^ 2 : ℂ),
        Real.cos (θ / 2) ^ 2, Real.sin (θ / 2) ^ 2, Real.sin (θ / 2) ^ 2] k ∧
      condProb φ (projVec (ccsBellVec θ k)) stdEventB = (1 / 2 : ℂ)) ∧
    (∀ k, φ (projVec (ccsHyperVec ξ ζ k)) ≠ 0 →
      condProb φ (projVec (ccsHyperVec ξ ζ k)) stdEventA =
        ![(↑(ccsHyperNorm ξ ζ ^ 2 * (Real.exp ξ + Real.exp ζ)) : ℂ),
          ↑(ccsHyperNorm ξ ζ ^ 2 * (Real.exp (-ξ) + Real.exp (-ζ))),
          ↑(ccsHyperNorm ξ ζ ^ 2 * (Real.exp ξ + Real.exp ζ)),
          ↑(ccsHyperNorm ξ ζ ^ 2 * (Real.exp (-ξ) + Real.exp (-ζ)))] k ∧
      condProb φ (projVec (ccsHyperVec ξ ζ k)) stdEventB =
        ![(↑(ccsHyperNorm ξ ζ ^ 2 * (Real.exp ξ + Real.exp (-ζ))) : ℂ),
          ↑(ccsHyperNorm ξ ζ ^ 2 * (Real.exp (-ξ) + Real.exp ζ)),
          ↑(ccsHyperNorm ξ ζ ^ 2 * (Real.exp (-ξ) + Real.exp ζ)),
          ↑(ccsHyperNorm ξ ζ ^ 2 * (Real.exp ξ + Real.exp (-ζ)))] k) ∧
    (IsQuantumState φ →
      ¬ IsDeterministicCCS φ stdEventA stdEventB (fun k ↦ projVec (ccsBellVec θ k)) ∧
      ¬ IsDeterministicCCS φ stdEventA stdEventB (fun k ↦ projVec (ccsHyperVec ξ ζ k))) := by
  have hcs := Real.cos_sq_add_sin_sq (θ / 2)
  have he (x : ℝ) : Real.exp (x / 2) ^ 2 = Real.exp x := by rw [sq, ← Real.exp_add]; ring_nf
  refine and3_of_triple (fun k hφk ↦ ?_) (fun k hφk ↦ ?_)
    fun hcpB hcpH hφ ↦ ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
  · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ccsBellVec_0,
      ccsBellVec_1, ccsBellVec_2, ccsBellVec_3] at hφk ⊢ <;>
      rw [(condProb_mkTwoQubitVec_stdEvents φ hφk).1,
        (condProb_mkTwoQubitVec_stdEvents φ hφk).2] <;>
      simp only [norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg 2), div_pow, sq_abs,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;>
      exact ⟨by exact_mod_cast (by ring : _ = _), by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]; norm_cast; linarith [hcs]⟩
  · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ccsHyperVec_0,
      ccsHyperVec_1, ccsHyperVec_2, ccsHyperVec_3] at hφk ⊢ <;>
      rw [(condProb_mkTwoQubitVec_stdEvents φ hφk).1,
        (condProb_mkTwoQubitVec_stdEvents φ hφk).2] <;>
      simp only [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, he,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      exact ⟨by push_cast; ring, by push_cast; ring⟩
  · rcases exists_ne_zero_in_state hφ
      (isAtomicPartition_iff.mp (isAtomicPartition_ccsBellVec θ)).1 with ⟨k, hk⟩
    have hB := (hcpB k hk).2 ▸ (isDeterministicCCS_iff.mp hd k hk).2; norm_num at hB
  · have hpos : 0 < 2 * (Real.cosh ξ + Real.cosh ζ) := by
      linarith [Real.cosh_pos ξ, Real.cosh_pos ζ]
    have hsum : ccsHyperNorm ξ ζ ^ 2 *
        (Real.exp ξ + Real.exp ζ + Real.exp (-ξ) + Real.exp (-ζ)) = 1 := by
      rw [ccsHyperNorm_def, inv_pow, Real.sq_sqrt hpos.le, Real.cosh_eq, Real.cosh_eq]
      field_simp [hpos.ne']; ring
    have hN2 := sq_pos_of_pos (ccsHyperNorm_pos ξ ζ)
    have hp1 := mul_pos hN2 (add_pos (Real.exp_pos ξ) (Real.exp_pos ζ))
    have hp2 := mul_pos hN2 (add_pos (Real.exp_pos (-ξ)) (Real.exp_pos (-ζ)))
    rcases exists_ne_zero_in_state hφ
      (isAtomicPartition_iff.mp (isAtomicPartition_ccsHyperVec ξ ζ)).1 with ⟨k, hk⟩
    have hA := (hcpH k hk).1 ▸ (isDeterministicCCS_iff.mp hd k hk).1
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hA <;> norm_cast at hA <;>
      rcases hA with h0 | h1 <;> linarith [hsum, hp1, hp2]

/-- Section 5.2 (`\eqref{eq:CCSntrat.phiCkAB}`–`\eqref{eq:CCS22ntratU.phiCkAB}`, `L1733–1790`). -/
theorem determinism_stateSpecificExamples_bell0Vec (θ : ℝ) :
    ((∀ k, pureState bell0Vec (projVec (ccsNtratVec θ k)) ≠ 0 →
        condProb (pureState bell0Vec) (projVec (ccsNtratVec θ k)) stdEventA = ![1, 0, 0, 0] k ∧
        condProb (pureState bell0Vec) (projVec (ccsNtratVec θ k)) stdEventB = ![1, 0, 0, 0] k) ∧
      IsDeterministicCCS (pureState bell0Vec) stdEventA stdEventB
        (fun k ↦ projVec (ccsNtratVec θ k))) ∧
    ((∀ k, pureState bell0Vec (projVec (ccsNtratUVec θ k)) ≠ 0 →
        condProb (pureState bell0Vec) (projVec (ccsNtratUVec θ k)) stdEventA = (1 / 2 : ℂ) ∧
        condProb (pureState bell0Vec) (projVec (ccsNtratUVec θ k)) stdEventB = (1 / 2 : ℂ)) ∧
      ¬ IsDeterministicCCS (pureState bell0Vec) stdEventA stdEventB
        (fun k ↦ projVec (ccsNtratUVec θ k))) ∧
    ((∀ k, condProb (pureState bell0Vec) (ccs22Ntrat θ k) stdEventA = ![1, 0] k ∧
        condProb (pureState bell0Vec) (ccs22Ntrat θ k) stdEventB = ![1, 0] k) ∧
      IsDeterministicCCS (pureState bell0Vec) stdEventA stdEventB (ccs22Ntrat θ)) ∧
    ((∀ k, condProb (pureState bell0Vec) (ccs22NtratU θ k) stdEventA = (1 / 2 : ℂ) ∧
        condProb (pureState bell0Vec) (ccs22NtratU θ k) stdEventB = (1 / 2 : ℂ)) ∧
      ¬ IsDeterministicCCS (pureState bell0Vec) stdEventA stdEventB (ccs22NtratU θ)) := by
  have hp5 := (ccsNtratVec_properties θ).1; have hp6 := (ccsNtratUVec_properties θ).1
  rcases bell0_condProb (isPartition_ccs22Ntrat θ) ((orthonormal_ccsNtratVec θ).1 0)
    (ccs22Ntrat_properties θ).2.1 with ⟨_, hc22_0⟩
  rcases bell0_condProb (isPartition_ccs22Ntrat θ) ((orthonormal_ccsNtratVec θ).1 3)
    (ccs22Ntrat_properties θ).2.2.1 with ⟨_, hc22_1⟩
  rcases bell0_condProb (isPartition_ccs22NtratU θ) ((orthonormal_ccsNtratUVec θ).1 0)
    (ccs22NtratU_properties θ).2.1 with ⟨hp22U_0, hc22U_0⟩
  rcases bell0_condProb (isPartition_ccs22NtratU θ) ((orthonormal_ccsNtratUVec θ).1 3)
    (ccs22NtratU_properties θ).2.2.1 with ⟨_, hc22U_1⟩
  have hev0 : ⟪ccsNtratVec θ 0, stdEventA (ccsNtratVec θ 0)⟫_ℂ = 1 ∧
      ⟪ccsNtratVec θ 0, stdEventB (ccsNtratVec θ 0)⟫_ℂ = 1 := by
    rw [ccsNtratVec_0, (inner_mkTwoQubitVec_stdEvents 1 0 0 0).1,
      (inner_mkTwoQubitVec_stdEvents 1 0 0 0).2]; norm_num
  have hev3 : ⟪ccsNtratVec θ 3, stdEventA (ccsNtratVec θ 3)⟫_ℂ = 0 ∧
      ⟪ccsNtratVec θ 3, stdEventB (ccsNtratVec θ 3)⟫_ℂ = 0 := by
    rw [ccsNtratVec_3, (inner_mkTwoQubitVec_stdEvents 0 0 0 1).1,
      (inner_mkTwoQubitVec_stdEvents 0 0 0 1).2]; norm_num
  have heu0 : ⟪ccsNtratUVec θ 0, stdEventA (ccsNtratUVec θ 0)⟫_ℂ = 1 / 2 ∧
      ⟪ccsNtratUVec θ 0, stdEventB (ccsNtratUVec θ 0)⟫_ℂ = 1 / 2 := by
    rw [ccsNtratUVec_0, qubitKetPlus_tmul_qubitKetPlus,
      (inner_mkTwoQubitVec_stdEvents _ _ _ _).1,
      (inner_mkTwoQubitVec_stdEvents _ _ _ _).2]; norm_num
  have heu3 : ⟪ccsNtratUVec θ 3, stdEventA (ccsNtratUVec θ 3)⟫_ℂ = 1 / 2 ∧
      ⟪ccsNtratUVec θ 3, stdEventB (ccsNtratUVec θ 3)⟫_ℂ = 1 / 2 := by
    rw [ccsNtratUVec_3, qubitKetMinus_tmul_qubitKetMinus,
      (inner_mkTwoQubitVec_stdEvents _ _ _ _).1,
      (inner_mkTwoQubitVec_stdEvents _ _ _ _).2]; norm_num
  refine ⟨and_of_pair (fun k hk ↦ ?_) fun h5 ↦ isDeterministicCCS_iff.mpr fun k hk ↦ ?_,
    and_of_pair (fun k hk ↦ ?_) fun h6 hd ↦ ?_,
    and_of_pair (fun k ↦ ?_) fun h7 ↦ isDeterministicCCS_iff.mpr fun k _ ↦ ?_,
    and_of_pair (fun k ↦ ?_) fun h8 hd ↦ ?_⟩
  · fin_cases k <;> [exact ⟨(condProb_projVec _ _ _ hk).trans hev0.1,
      (condProb_projVec _ _ _ hk).trans hev0.2⟩; exact absurd (hp5 1) hk; exact absurd (hp5 2) hk;
      exact ⟨(condProb_projVec _ _ _ hk).trans hev3.1, (condProb_projVec _ _ _ hk).trans hev3.2⟩]
  · rcases h5 k hk with ⟨hA, hB⟩; rw [hA, hB]; fin_cases k <;> simp
  · fin_cases k <;> [exact ⟨(condProb_projVec _ _ _ hk).trans heu0.1,
      (condProb_projVec _ _ _ hk).trans heu0.2⟩; exact absurd (hp6 1) hk; exact absurd (hp6 2) hk;
      exact ⟨(condProb_projVec _ _ _ hk).trans heu3.1, (condProb_projVec _ _ _ hk).trans heu3.2⟩]
  · have h := (h6 0 (by simp [hp6 0])).1 ▸ (isDeterministicCCS_iff.mp hd 0 (by simp [hp6 0])).1
    norm_num at h
  · fin_cases k <;> [exact ⟨(hc22_0 _).trans hev0.1, (hc22_0 _).trans hev0.2⟩;
      exact ⟨(hc22_1 _).trans hev3.1, (hc22_1 _).trans hev3.2⟩]
  · rcases h7 k with ⟨hA, hB⟩; rw [hA, hB]; fin_cases k <;> simp
  · fin_cases k <;> [exact ⟨(hc22U_0 _).trans heu0.1, (hc22U_0 _).trans heu0.2⟩;
      exact ⟨(hc22U_1 _).trans heu3.1, (hc22U_1 _).trans heu3.2⟩]
  · have h := (h8 0).1 ▸ (isDeterministicCCS_iff.mp hd 0 (by rw [hp22U_0]; norm_num)).1
    norm_num at h

end Papers.arxiv_2411_05468
