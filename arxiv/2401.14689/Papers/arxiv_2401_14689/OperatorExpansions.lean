module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Berti, Alberto Maspero, Paolo
   Ventura, "First isola of modulational instability of Stokes waves in deep water",
   arXiv:2401.14689, https://arxiv.org/abs/2401.14689. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Data.Finset.NatAntidiagonal
public import Papers.arxiv_2401_14689.Defs
public import Papers.arxiv_2401_14689.OperatorJets
public import Papers.arxiv_2401_14689.StokesOperators

import Mathlib.Analysis.Analytic.Constructions
import Papers.arxiv_2401_14689.AnalyticBigOExt
import Papers.arxiv_2401_14689.BivariateTaylor
import Papers.arxiv_2401_14689.QuadraticCoeffsAux
import TauCeti.Analysis.Sobolev.Circle.Basic

/-!
# Bivariate Analyticity and Taylor Expansions of `L(1/4 + δ, ε)` and `B(1/4 + δ, ε)`

Section 3 and Section 5 operator expansion infrastructure for Berti–Maspero–Ventura
(`arXiv:2401.14689`, `PD7.tex` `Bsani`): bivariate real-analytic complexifications `LC2` and
`BC2` around `(μ̄₂, 0) = (1/4, 0)`, local agreement with `LOp` and `BOp`, low-degree big-O bounds,
and the degree-4 Taylor jet expansion of `BC2 S` with degree-5 `IsAnalyticBigO` remainder, proved
under standard Lean axioms.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter Metric Set TauCeti Topology
open scoped Topology

/-! ### 1. Bivariate complexifications `LC2` and `BC2` around `(1/4, 0)` -/

/-- Bivariate complexified linearized operator `L(1/4 + δ, ε)` around `(δ, ε) = (0, 0)`. -/
def LC2 (S : StokesWaveFamily) (q : ℝ × ℝ) : YSpace →L[ℂ] XSpace :=
  LOpC_of_notInt S (1 / 4) ((1 / 4 + q.1 : ℝ) : ℂ) (q.2 : ℂ)

theorem LC2_def (S : StokesWaveFamily) (q : ℝ × ℝ) :
    LC2 S q = LOpC_of_notInt S (1 / 4) ((1 / 4 + q.1 : ℝ) : ℂ) (q.2 : ℂ) := by rfl

/-- Bivariate complexified Hamiltonian operator `B(1/4 + δ, ε) = -J L(1/4 + δ, ε)` around
`(δ, ε) = (0, 0)`. -/
def BC2 (S : StokesWaveFamily) (q : ℝ × ℝ) : YSpace →L[ℂ] XSpace :=
  (-cJX).comp (LC2 S q)

theorem BC2_def (S : StokesWaveFamily) (q : ℝ × ℝ) :
    BC2 S q = (-cJX).comp (LC2 S q) := by rfl

theorem LC2_zero (S : StokesWaveFamily) : LC2 S 0 = L0 (1 / 4) := by
  rw [LC2_def, Prod.fst_zero, Prod.snd_zero, add_zero, Complex.ofReal_zero]
  exact LOpC_of_notInt_self S (1 / 4)

theorem BC2_zero (S : StokesWaveFamily) : BC2 S 0 = B0 (1 / 4) := by
  rw [BC2_def, LC2_zero, L0_def, ← ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.neg_comp, cJX_comp_cJX, neg_neg, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_comp]

theorem cJX_comp_BC2 (S : StokesWaveFamily) (q : ℝ × ℝ) :
    cJX.comp (BC2 S q) = LC2 S q := by
  rw [BC2_def, ← ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_neg,
    cJX_comp_cJX, neg_neg, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

theorem LC2_sub_L0_eq (S : StokesWaveFamily) (q : ℝ × ℝ) :
    LC2 S q - L0 (1 / 4) = cJX.comp (BC2 S q - B0 (1 / 4)) := by
  rw [ContinuousLinearMap.comp_sub, cJX_comp_BC2, ← L0_def]

theorem analyticAt_LC2 (S : StokesWaveFamily) : AnalyticAt ℝ (LC2 S) 0 := by
  let emb : ℝ × ℝ →L[ℝ] ℂ × ℂ := Complex.ofRealCLM.prodMap Complex.ofRealCLM
  let g : ℝ × ℝ → ℂ × ℂ := fun q ↦ (((1 / 4 : ℝ) : ℂ), (0 : ℂ)) + emb q
  have hg : AnalyticAt ℝ g 0 := analyticAt_const.add (emb.analyticAt 0)
  have hg0 : g 0 = (((1 / 4 : ℝ) : ℂ), 0) := by simp [g]
  have hcomp := (analyticAt_LOpC_of_notInt S (1 / 4)).restrictScalars.comp_of_eq hg hg0
  refine hcomp.congr (.of_forall fun q ↦ ?_)
  simp [LC2_def, g, emb]

theorem analyticAt_BC2 (S : StokesWaveFamily) : AnalyticAt ℝ (BC2 S) 0 :=
  ((((-cJX).compL ℂ YSpace XSpace XSpace) :
    (YSpace →L[ℂ] XSpace) →L[ℂ] (YSpace →L[ℂ] XSpace)).restrictScalars ℝ).analyticAt _
    |>.comp (analyticAt_LC2 S)

theorem LC2_eventuallyEq_LOp (S : StokesWaveFamily) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, LC2 S q = LOp S (1 / 4 + q.1) q.2 := by
  have hnot : (1 / 4 : ℝ) ∉ Set.range (Int.cast : ℤ → ℝ) := by
    simpa [muBar_two] using muBar_two_not_mem_range_int
  have hc : Continuous fun q : ℝ × ℝ ↦ (1 / 4 + q.1, q.2) :=
    (continuous_const.add continuous_fst).prodMk continuous_snd
  have ht : Tendsto (fun q : ℝ × ℝ ↦ (1 / 4 + q.1, q.2)) (𝓝 0) (𝓝 (1 / 4, 0)) := by
    simpa using (hc.continuousAt (x := (0 : ℝ × ℝ))).tendsto
  exact (ht.eventually (LOpC_of_notInt_eq_LOp S hnot)).mono fun q hq ↦ by simpa [LC2_def] using hq

theorem BC2_eventuallyEq_BOp (S : StokesWaveFamily) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, BC2 S q = BOp S (1 / 4 + q.1) q.2 :=
  (LC2_eventuallyEq_LOp S).mono fun q hq ↦ by
    rw [BC2_def, hq, ← BOp_eq_neg_cJX_comp_LOp]

theorem eventually_norm_LC2_sub_L0_lt (S : StokesWaveFamily) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, ‖LC2 S q - L0 (1 / 4)‖ < δ :=
  ((analyticAt_LC2 S).continuousAt.sub (continuousAt_const (y := L0 (1 / 4)))).norm.eventually_lt
    (continuousAt_const (y := δ)) (by simp [LC2_zero, hδ])

/-! ### 2. Analyticity and big-O bounds for `BJet`, `BDegOp`, and degree-1 remainders -/

private theorem isAnalyticBigO_sub_at_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : AnalyticAt ℝ f 0) :
    IsAnalyticBigO (fun q : ℝ × ℝ ↦ f q - f 0) (Finset.antidiagonal 1).toList := by
  obtain ⟨c, hc⟩ := IsAnalyticBigO.exists_taylor_poly hf 1
  have hsum (q : ℝ × ℝ) :
      (∑ k ∈ Finset.range 1, ∑ ij ∈ Finset.antidiagonal k,
        (q.1 ^ ij.1 * q.2 ^ ij.2) • c ij.1 ij.2) = c 0 0 := by
    have hS : Finset.antidiagonal 0 = {(0, 0)} := by decide
    simp [Finset.range_one, hS]
  have hc' : IsAnalyticBigO (fun q : ℝ × ℝ ↦ f q - c 0 0) (Finset.antidiagonal 1).toList :=
    hc.congr (.of_forall fun q ↦ by dsimp only; rw [hsum])
  have hc0 : f 0 - c 0 0 = 0 := by
    rcases (IsAnalyticBigO_def _ _).1 hc' with ⟨_, C, _, hbd⟩
    have h0 := hbd.self_of_nhds
    have hM : ((Finset.antidiagonal 1).toList.map
        fun mn ↦ |(0 : ℝ)| ^ mn.1 * |(0 : ℝ)| ^ mn.2).sum = 0 := by
      have hS : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
      simp [Finset.toList, hS]
    simp only [Prod.fst_zero, Prod.snd_zero] at h0
    rw [hM, mul_zero, norm_le_zero_iff] at h0
    exact h0
  have hce : c 0 0 = f 0 := (sub_eq_zero.1 hc0).symm
  simpa only [hce] using hc'

theorem BC2_sub_B0_isAnalyticBigO (S : StokesWaveFamily) :
    IsAnalyticBigO (fun q : ℝ × ℝ ↦ BC2 S q - B0 (1 / 4)) (Finset.antidiagonal 1).toList := by
  simpa only [BC2_zero] using isAnalyticBigO_sub_at_zero (analyticAt_BC2 S)

theorem LC2_sub_L0_isAnalyticBigO (S : StokesWaveFamily) :
    IsAnalyticBigO (fun q : ℝ × ℝ ↦ LC2 S q - L0 (1 / 4)) (Finset.antidiagonal 1).toList := by
  simpa only [LC2_zero] using isAnalyticBigO_sub_at_zero (analyticAt_LC2 S)

theorem BJet_isAnalyticBigO (p i n : ℕ) :
    IsAnalyticBigO (fun q : ℝ × ℝ ↦ BJet p i n q.1 q.2) [(i, n)] := by
  refine (IsAnalyticBigO.monomial_smul i n (BJetOp p i n)).congr (.of_forall fun q ↦ ?_)
  dsimp only
  rw [BJet_def, Complex.coe_smul]

theorem analyticAt_BJet (p i n : ℕ) :
    AnalyticAt ℝ (fun q : ℝ × ℝ ↦ BJet p i n q.1 q.2) 0 :=
  (BJet_isAnalyticBigO p i n).analyticAt

theorem BDegOp_isAnalyticBigO (p k : ℕ) :
    IsAnalyticBigO (fun q : ℝ × ℝ ↦ BDegOp p k q.1 q.2) (Finset.antidiagonal k).toList := by
  have hsum : (fun q : ℝ × ℝ ↦ BDegOp p k q.1 q.2) =
      fun q ↦ ∑ ij ∈ Finset.antidiagonal k, BJet p ij.1 ij.2 q.1 q.2 := by
    funext q; exact BDegOp_def p k q.1 q.2
  rw [hsum]
  refine IsAnalyticBigO.sum (Finset.antidiagonal k) fun ij hij ↦ ?_
  refine (BJet_isAnalyticBigO p ij.1 ij.2).mono_deg fun mn hmn ↦ ?_
  rw [List.mem_singleton.1 hmn]
  exact (Finset.mem_antidiagonal.1 hij).ge

theorem analyticAt_BDegOp (p k : ℕ) :
    AnalyticAt ℝ (fun q : ℝ × ℝ ↦ BDegOp p k q.1 q.2) 0 :=
  (BDegOp_isAnalyticBigO p k).analyticAt

/-! ### 3. Degree-4 Taylor expansion of `B(1/4 + δ, ε)` (`Bsani`) -/

theorem sgnAtOp_quarter : sgnAtOp (1 / 4) = sgnPlusOp := by
  ext u : 1; refine CircleSobolev.ext <| funext fun j ↦ ?_
  have hiff : 0 ≤ (j : ℝ) + 1 / 4 ↔ 0 ≤ j := by
    constructor
    · intro h
      by_contra hj
      have hj' : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.1 hj)
      linarith
    · intro hj
      have hj' : (0 : ℝ) ≤ j := by exact_mod_cast hj
      linarith
  simp only [coeff_sgnAtOp, coeff_sgnPlusOp, sgnAt_def, sgnPlus_def, hiff]

private theorem stokes_taylor_rem5 {f : ℝ → CircleSobolev 2 ℂ} (hf : AnalyticAt ℝ f 0)
    (hf0 : f 0 = 0) (c : ℕ → CircleSobolev 2 ℂ)
    (hc : ∀ n ∈ ({1, 2, 3, 4} : Finset ℕ), iteratedDeriv n f 0 = (n.factorial : ℝ) • c n) :
    IsAnalyticBigO (fun q : ℝ × ℝ ↦ f q.2 -
      (q.2 • c 1 + q.2 ^ 2 • c 2 + q.2 ^ 3 • c 3 + q.2 ^ 4 • c 4)) [(0, 5)] := by
  have h1 := IsAnalyticBigO.of_isAnalyticBigO1_snd (IsAnalyticBigO1.of_analyticAt_sub_taylor hf 5)
  refine h1.congr (.of_forall fun q ↦ ?_)
  dsimp only
  have hR5 : Finset.range 5 = {0, 1, 2, 3, 4} := by decide
  have hterm (n : ℕ) (hn : n ∈ ({1, 2, 3, 4} : Finset ℕ)) :
      (q.2 ^ n / (n.factorial : ℝ)) • iteratedDeriv n f 0 = q.2 ^ n • c n := by
    rw [hc n hn, smul_smul]
    congr 1
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    field_simp
  rw [hR5, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [iteratedDeriv_zero, hf0, smul_zero, zero_add]
  rw [hterm 1 (by decide), hterm 2 (by decide), hterm 3 (by decide), hterm 4 (by decide)]
  simp only [pow_one, add_assoc]

private theorem derivMuOp_quarter_add (δ : ℝ) :
    derivMuOp ((1 / 4 + δ : ℝ) : ℂ) = derivMuOp (1 / 4 : ℂ) +
      (δ : ℂ) • (I • CircleSobolev.inclusion (E := ℂ) (by norm_num : (0 : ℝ) ≤ 1)) := by
  ext u : 1; refine CircleSobolev.ext <| funext fun n ↦ ?_
  simp only [add_apply, smul_apply, CircleSobolev.coeff_add, CircleSobolev.coeff_smul,
    Pi.add_apply, Pi.smul_apply, coeff_derivMuOp, CircleSobolev.coeff_inclusion, smul_eq_mul,
    Complex.ofReal_add]
  push_cast
  ring

private theorem incl10_comp_mulOpCLM_eq (g : CircleSobolev 2 ℂ) :
    (CircleSobolev.inclusion (E := ℂ) (by norm_num : (0 : ℝ) ≤ 1)).comp
        (mulOpCLM (s := 1) (by norm_num) g) =
      (mulOpCLM (s := 0) (by norm_num) g).comp
        (CircleSobolev.inclusion (E := ℂ) (by norm_num : (0 : ℝ) ≤ 1)) := by
  ext1 u
  exact incl10_mulOpCLM g u

private def blockMat00 :
    (CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ) →L[ℂ] (YSpace →L[ℂ] XSpace) :=
  ((ContinuousLinearMap.compL ℂ YSpace (CircleSobolev 0 ℂ) XSpace (embedS 0 0)).comp
    ((ContinuousLinearMap.compL ℂ YSpace (CircleSobolev 1 ℂ) (CircleSobolev 0 ℂ)).flip
      (compS 1 0)))

private def blockMat01 :
    (CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ) →L[ℂ] (YSpace →L[ℂ] XSpace) :=
  ((ContinuousLinearMap.compL ℂ YSpace (CircleSobolev 0 ℂ) XSpace (embedS 0 0)).comp
    ((ContinuousLinearMap.compL ℂ YSpace (CircleSobolev 1 ℂ) (CircleSobolev 0 ℂ)).flip
      (compS 1 1)))

private def blockMat10 :
    (CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ) →L[ℂ] (YSpace →L[ℂ] XSpace) :=
  ((ContinuousLinearMap.compL ℂ YSpace (CircleSobolev 0 ℂ) XSpace (embedS 0 1)).comp
    ((ContinuousLinearMap.compL ℂ YSpace (CircleSobolev 1 ℂ) (CircleSobolev 0 ℂ)).flip
      (compS 1 0)))

private def blockMat11 :
    (CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ) →L[ℂ] (YSpace →L[ℂ] XSpace) :=
  ((ContinuousLinearMap.compL ℂ YSpace (CircleSobolev 0 ℂ) XSpace (embedS 0 1)).comp
    ((ContinuousLinearMap.compL ℂ YSpace (CircleSobolev 1 ℂ) (CircleSobolev 0 ℂ)).flip
      (compS 1 1)))

private theorem blockMatOp_eq_sum (A₀₀ A₀₁ A₁₀ A₁₁ : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ) :
    blockMatOp A₀₀ A₀₁ A₁₀ A₁₁ =
      blockMat00 A₀₀ + blockMat01 A₀₁ + blockMat10 A₁₀ + blockMat11 A₁₁ := by
  rw [blockMatOp_def]
  simp only [blockMat00, blockMat01, blockMat10, blockMat11, ContinuousLinearMap.coe_comp,
    Function.comp_def, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_add]
  abel

private theorem BDegOp_two_zero_to_four (q : ℝ × ℝ) :
    ∑ k ∈ Finset.range 5, BDegOp 2 k q.1 q.2 =
      B0 (1 / 4) +
      ((q.2 : ℂ) • BJetOp 2 0 1 + (q.1 : ℂ) • BJetOp 2 1 0) +
      ((q.2 ^ 2 : ℂ) • BJetOp 2 0 2 + ((q.1 * q.2 : ℝ) : ℂ) • BJetOp 2 1 1) +
      ((q.2 ^ 3 : ℂ) • BJetOp 2 0 3 + ((q.1 * q.2 ^ 2 : ℝ) : ℂ) • BJetOp 2 1 2) +
      ((q.2 ^ 4 : ℂ) • BJetOp 2 0 4 + ((q.1 * q.2 ^ 3 : ℝ) : ℂ) • BJetOp 2 1 3) := by
  have hR5 : Finset.range 5 = {0, 1, 2, 3, 4} := by decide
  rw [hR5, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  rw [BDegOp_zero, BDegOp_one, BDegOp_two, BDegOp_three, BDegOp_four, muBar_two]
  simp only [BJet_def, pow_zero, pow_one, one_mul, mul_one]
  push_cast
  abel

theorem BC2_sub_sum_BDegOp_isAnalyticBigO (S : StokesWaveFamily) (hS : HasStokesExpansion S) :
    IsAnalyticBigO (fun q : ℝ × ℝ ↦ BC2 S q - ∑ k ∈ Finset.range 5, BDegOp 2 k q.1 q.2)
      (Finset.antidiagonal 5).toList := by
  let i10 : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    CircleSobolev.inclusion (E := ℂ) (by norm_num : (0 : ℝ) ≤ 1)
  let m0 : CircleSobolev 2 ℂ →L[ℂ] (CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ) :=
    mulOpCLM (s := 0) (by norm_num)
  let m1 : CircleSobolev 2 ℂ →L[ℂ] (CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 1 ℂ) :=
    mulOpCLM (s := 1) (by norm_num)
  let d0 : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ := derivMuOp (1 / 4 : ℂ)
  let d1 : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ := I • i10
  let pRem : ℝ × ℝ → CircleSobolev 2 ℂ := fun q ↦ S.p q.2 -
    (q.2 • stokesP 1 + q.2 ^ 2 • stokesP 2 + q.2 ^ 3 • stokesP 3 + q.2 ^ 4 • stokesP 4)
  let aRem : ℝ × ℝ → CircleSobolev 2 ℂ := fun q ↦ S.a q.2 -
    (q.2 • stokesA 1 + q.2 ^ 2 • stokesA 2 + q.2 ^ 3 • stokesA 3 + q.2 ^ 4 • stokesA 4)
  have hpRem : IsAnalyticBigO pRem [(0, 5)] := stokes_taylor_rem5 S.analytic_p S.p_zero stokesP
    fun n hn ↦ ((hasStokesExpansion_def S).1 hS n hn).1
  have haRem : IsAnalyticBigO aRem [(0, 5)] := stokes_taylor_rem5 S.analytic_a S.a_zero stokesA
    fun n hn ↦ ((hasStokesExpansion_def S).1 hS n hn).2
  let rem : ℝ × ℝ → YSpace →L[ℂ] XSpace := fun q ↦
    blockMat00 ((m0 (aRem q)).comp i10) +
    blockMat01 (-((m0 (pRem q)).comp d0) - (q.1 : ℂ) • ((m0 (pRem q)).comp d1) -
      ((q.1 * q.2 ^ 4 : ℝ) : ℂ) • ((m0 (stokesP 4)).comp d1)) +
    blockMat10 (d0.comp (m1 (pRem q)) + (q.1 : ℂ) • (d1.comp (m1 (pRem q))) +
      ((q.1 * q.2 ^ 4 : ℝ) : ℂ) • (d1.comp (m1 (stokesP 4))))
  have hrem_bigO : IsAnalyticBigO rem (Finset.antidiagonal 5).toList := by
    let compRight : (CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ) →
        (CircleSobolev 2 ℂ →L[ℂ] (CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ)) := fun T ↦
      ((ContinuousLinearMap.compL ℂ (CircleSobolev 1 ℂ) (CircleSobolev 0 ℂ)
        (CircleSobolev 0 ℂ)).flip T).comp m0
    have h00 : IsAnalyticBigO (fun q ↦ (m0 (aRem q)).comp i10)
        (Finset.antidiagonal 5).toList :=
      (haRem.clm_applyC (compRight i10)).mono_deg (by decide)
    have hp_d0 : IsAnalyticBigO (fun q ↦ (m0 (pRem q)).comp d0)
        (Finset.antidiagonal 5).toList :=
      (hpRem.clm_applyC (compRight d0)).mono_deg (by decide)
    have hq1 : IsAnalyticBigO (fun q : ℝ × ℝ ↦ q.1) [(1, 0)] :=
      (IsAnalyticBigO.monomial 1 0).congr (.of_forall fun q ↦ by simp)
    let smulC : ℝ →L[ℝ] (CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ) →L[ℝ]
        (CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ) :=
      ContinuousLinearMap.lsmul ℝ ℝ (E := CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ)
    have hpm : prodMonomials [(1, 0)] [(0, 5)] = [(1, 5)] := by
      simp [prodMonomials_def]
    have hp_d1 : IsAnalyticBigO (fun q ↦ (q.1 : ℂ) • ((m0 (pRem q)).comp d1))
        (Finset.antidiagonal 5).toList := by
      have hb := IsAnalyticBigO.bilinear smulC hq1 (hpRem.clm_applyC (compRight d1))
      refine (hb.congr (.of_forall fun q ↦ ?_)).mono_deg (by rw [hpm]; decide)
      dsimp only [smulC]
      rw [ContinuousLinearMap.lsmul_apply, Complex.coe_smul]
      rfl
    have h14_01 : IsAnalyticBigO (fun q : ℝ × ℝ ↦
        ((q.1 * q.2 ^ 4 : ℝ) : ℂ) • ((m0 (stokesP 4)).comp d1))
        (Finset.antidiagonal 5).toList := by
      refine ((IsAnalyticBigO.monomial_smul 1 4 ((m0 (stokesP 4)).comp d1)).congr
        (.of_forall fun q ↦ ?_)).mono_deg (by decide)
      simp only [pow_one, Complex.coe_smul]
    let compLeft : (CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ) →
        (CircleSobolev 2 ℂ →L[ℂ] (CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ)) := fun T ↦
      (ContinuousLinearMap.compL ℂ (CircleSobolev 1 ℂ) (CircleSobolev 1 ℂ)
        (CircleSobolev 0 ℂ) T).comp m1
    have hd0_p : IsAnalyticBigO (fun q ↦ d0.comp (m1 (pRem q)))
        (Finset.antidiagonal 5).toList :=
      (hpRem.clm_applyC (compLeft d0)).mono_deg (by decide)
    have hd1_p : IsAnalyticBigO (fun q ↦ (q.1 : ℂ) • (d1.comp (m1 (pRem q))))
        (Finset.antidiagonal 5).toList := by
      have hb := IsAnalyticBigO.bilinear smulC hq1 (hpRem.clm_applyC (compLeft d1))
      refine (hb.congr (.of_forall fun q ↦ ?_)).mono_deg (by rw [hpm]; decide)
      dsimp only [smulC]
      rw [ContinuousLinearMap.lsmul_apply, Complex.coe_smul]
      rfl
    have h14_10 : IsAnalyticBigO (fun q : ℝ × ℝ ↦
        ((q.1 * q.2 ^ 4 : ℝ) : ℂ) • (d1.comp (m1 (stokesP 4))))
        (Finset.antidiagonal 5).toList := by
      refine ((IsAnalyticBigO.monomial_smul 1 4 (d1.comp (m1 (stokesP 4)))).congr
        (.of_forall fun q ↦ ?_)).mono_deg (by decide)
      simp only [pow_one, Complex.coe_smul]
    exact (h00.clm_applyC blockMat00).add
      (((hp_d0.neg.sub hp_d1).sub h14_01).clm_applyC blockMat01) |>.add
      (((hd0_p.add hd1_p).add h14_10).clm_applyC blockMat10)
  have hev_abs : ∀ᶠ q : ℝ × ℝ in 𝓝 0,
      absPlusMuOp (1 / 4 + q.1) = absPlusMuOp (1 / 4) + (q.1 : ℂ) • sgnPlusOp := by
    have hnot : (1 / 4 : ℝ) ∉ Set.range (Int.cast : ℤ → ℝ) := by
      simpa [muBar_two] using muBar_two_not_mem_range_int
    obtain ⟨r, hr0, hr⟩ := absPlusMuOp_affine_of_not_int hnot
    filter_upwards [(continuous_fst.continuousAt.eventually
      (Metric.ball_mem_nhds (0 : ℝ) hr0))] with q hq
    have hq' : |(1 / 4 + q.1) - 1 / 4| < r := by simpa [Real.dist_eq] using hq
    have heq := hr (1 / 4 + q.1) hq'
    rw [sgnAtOp_quarter] at heq
    simpa using heq
  refine hrem_bigO.congr ?_
  filter_upwards [BC2_eventuallyEq_BOp S, hev_abs] with q hBC hAbs
  symm
  rw [hBC, BDegOp_two_zero_to_four, BOp_def, B0_def, derivMuOp_quarter_add, hAbs,
    BJetOp_zero_succ, BJetOp_zero_succ, BJetOp_zero_succ, BJetOp_zero_succ,
    BJetOp_one_zero, BJetOp_one_succ, BJetOp_one_succ, BJetOp_one_succ, muBar_two]
  have hp_eq : S.p q.2 = (q.2 : ℂ) • stokesP 1 + (q.2 ^ 2 : ℂ) • stokesP 2 +
      (q.2 ^ 3 : ℂ) • stokesP 3 + (q.2 ^ 4 : ℂ) • stokesP 4 + pRem q := by
    simp only [pRem, ← Complex.ofReal_pow, Complex.coe_smul]; abel
  have ha_eq : S.a q.2 = (q.2 : ℂ) • stokesA 1 + (q.2 ^ 2 : ℂ) • stokesA 2 +
      (q.2 ^ 3 : ℂ) • stokesA 3 + (q.2 ^ 4 : ℂ) • stokesA 4 + aRem q := by
    simp only [aRem, ← Complex.ofReal_pow, Complex.coe_smul]; abel
  simp only [blockMatOp_eq_sum]
  rw [hp_eq, ha_eq]
  simp only [Nat.zero_add, Nat.reduceAdd, d0, d1, m0, m1, i10, rem, map_add, map_sub, map_smul,
    map_neg, map_zero, smul_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_add, smul_neg, smul_smul,
    incl10_comp_mulOpCLM_eq]
  push_cast
  module

theorem BC2_sub_sum_BDegOp_isAnalyticBigO_of_le (S : StokesWaveFamily) (hS : HasStokesExpansion S)
    {N : ℕ} (hN : N ≤ 5) :
    IsAnalyticBigO (fun q : ℝ × ℝ ↦ BC2 S q - ∑ k ∈ Finset.range N, BDegOp 2 k q.1 q.2)
      (Finset.antidiagonal N).toList := by
  have hmain := (BC2_sub_sum_BDegOp_isAnalyticBigO S hS).mono_deg
    (fun mn hmn ↦ hN.trans (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hmn)).ge)
  have htail : IsAnalyticBigO (fun q : ℝ × ℝ ↦ ∑ k ∈ Finset.Ico N 5, BDegOp 2 k q.1 q.2)
      (Finset.antidiagonal N).toList := by
    refine IsAnalyticBigO.sum (Finset.Ico N 5) fun k hk ↦ ?_
    have hkN : N ≤ k := (Finset.mem_Ico.1 hk).1
    exact (BDegOp_isAnalyticBigO 2 k).mono_deg fun mn hmn ↦
      hkN.trans (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hmn)).ge
  refine (hmain.add htail).congr (.of_forall fun q ↦ ?_)
  dsimp only
  have hsplit : Finset.range 5 = Finset.range N ∪ Finset.Ico N 5 := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
      Finset.Ico_union_Ico_eq_Ico (Nat.zero_le N) hN]
  rw [hsplit, Finset.sum_union
    (by simpa [Nat.Ico_zero_eq_range] using Finset.Ico_disjoint_Ico_consecutive 0 N 5)]
  abel

end Papers.arxiv_2401_14689

end
