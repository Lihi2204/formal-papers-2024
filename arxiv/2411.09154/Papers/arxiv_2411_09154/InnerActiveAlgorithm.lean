module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuan Liu, Ruichen Zhang, Ruihong Jiang, Yongdong Zhu, Huimin Hu, Qiang Ni, Zesong Fei, and
Dusit Niyato, "STAR-RIS Enabled ISAC Systems: Joint Rate Splitting and Beamforming
Optimization", arXiv:2411.09154 (v1), https://arxiv.org/abs/2411.09154v1. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_09154.PassiveBeamforming

/-!
# Inner Active Beamforming SROCR Algorithm (`Algorithm 1`)

Formalization of the iterative active beamforming sequential rank-one constraint relaxation
(SROCR) state, $\mathbf{P_{B1-1}}$ convex feasible set, self-feasibility of canonical
initialization, step transitions with backtracking (`Alg1Step`), convergence predicate, and
monotone sensing SINR progression from Section III-A (Algorithm 1) of `arXiv:2411.09154v1`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_09154.Alg1State`,
  `Papers.arxiv_2411_09154.Alg1State.init`,
  `Papers.arxiv_2411_09154.pb1SubproblemSet`,
  `Papers.arxiv_2411_09154.Alg1State.init_mem_pb1SubproblemSet`: inner active beamforming SROCR
  iterate state, canonical initialization, and exact convex feasible set $\mathbf{P_{B1-1}}$.
- `Papers.arxiv_2411_09154.Alg1Step`,
  `Papers.arxiv_2411_09154.alg1Converged`,
  `Papers.arxiv_2411_09154.Alg1Step.feasiblePB1Sdr_next`,
  `Papers.arxiv_2411_09154.Alg1Step.mem_pb1SubproblemSet_next_of_delta_zero`,
  `Papers.arxiv_2411_09154.Alg1Step.sensingSinr_mono`,
  `Papers.arxiv_2411_09154.Alg1Step.chain_sensingSinr_mono`: active beamforming SROCR update
  step, stopping criterion, SDR feasibility preservation, and single-step/chain monotonicity of
  sensing SINR.

## Source correspondence

- Algorithm 1 (`\label{alg:pa1}`, `TCCN-double_column.tex:1047-1082`): `Alg1State`,
  `pb1SubproblemSet`, `Alg1Step`, `alg1Converged`, `Alg1Step.sensingSinr_mono`.

## Source notes

None in this module (backtracking when `pb1SubproblemSet` is empty is modeled explicitly in
`Alg1Step`).
-/

public section

namespace Papers.arxiv_2411_09154

open scoped Matrix ComplexConjugate ComplexOrder

section InnerActiveAlgorithm

variable {N M K I : ℕ}

private lemma srocrConstraint_self_delta_zero [NeZero N] {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W.PosSemidef) :
    let u := srocrMaxEigvec W hW.isHermitian
    let τ := srocrRatioUpdate (srocrMaxEigval W hW.isHermitian) (W.trace).re 0
    srocrConstraint u τ W := by
  by_cases hW0 : W = 0
  · subst hW0
    simp [srocrConstraint_iff]
  · exact srocrConstraint_self_of_delta_zero hW hW0

/-- Inner iterate state of the active beamforming SROCR procedure at fixed STAR-RIS configuration
`Φ`. -/
structure Alg1State (net : IsacNetwork N M K I) (Φ : StarRisElements M) where
  /-- Current SDR active precoders and common-rate allocation. -/
  sdr : SdrPrecoders N K
  /-- Common-stream rate slack variables $a_k^{(l)}$. -/
  a : Fin K → ℝ
  /-- Private-stream rate slack variables $b_k^{(l)}$. -/
  b : Fin K → ℝ
  /-- SROCR rank-one relaxation threshold $\tau_c^{(l)}$ for $\mathbf{W}_c$. -/
  tauC : ℝ
  /-- SROCR rank-one relaxation thresholds $\tau_k^{(l)}$ for $\mathbf{W}_{\mathrm{p},k}$. -/
  tauP : Fin K → ℝ
  /-- SROCR step size $\delta_c^{(l)}$ for $\mathbf{W}_c$. -/
  deltaC : ℝ
  /-- SROCR step sizes $\delta_k^{(l)}$ for $\mathbf{W}_{\mathrm{p},k}$. -/
  deltaP : Fin K → ℝ
  /-- Dedicated sensing covariance $\mathbf{W}_0$ is eliminated ($\mathbf{W}_0 = 0$). -/
  w0_eq_zero : sdr.w0 = 0
  /-- Positive semidefiniteness of active precoder covariances. -/
  isPsd : sdr.IsPsd

/-- Canonical initial active SROCR state (`τ = 0`, `δ = 0`, tight exponential slacks) at a
PSD SDR precoder `sdr` with `sdr.w0 = 0`. -/
noncomputable def Alg1State.init (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr : SdrPrecoders N K) (hw0 : sdr.w0 = 0) (hpsd : sdr.IsPsd) : Alg1State net Φ where
  sdr := sdr
  a k :=
    let Hk := gtChannelOuter net Φ k
    let Tc := ((Hk * sdr.wC).trace).re
    let Tp := ∑ i : Fin K, ((Hk * sdr.wP i).trace).re
    Real.logb 2 ((1 / net.sigmaSq k) * (Tc + Tp) + 1)
  b k :=
    let Hk := gtChannelOuter net Φ k
    let Tpk := ((Hk * sdr.wP k).trace).re
    let TpNotk := ∑ j ∈ Finset.univ.erase k, ((Hk * sdr.wP j).trace).re
    Real.logb 2 ((1 / net.sigmaSq k) * (Tpk + TpNotk) + 1)
  tauC := 0
  tauP := fun _ ↦ 0
  deltaC := 0
  deltaP := fun _ ↦ 0
  w0_eq_zero := hw0
  isPsd := hpsd

@[simp] lemma Alg1State.init_sdr (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr : SdrPrecoders N K) (hw0 : sdr.w0 = 0) (hpsd : sdr.IsPsd) :
    (Alg1State.init net Φ sdr hw0 hpsd).sdr = sdr := by rfl

@[simp] lemma Alg1State.init_a (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr : SdrPrecoders N K) (hw0 : sdr.w0 = 0) (hpsd : sdr.IsPsd) (k : Fin K) :
    (Alg1State.init net Φ sdr hw0 hpsd).a k =
      let Hk := gtChannelOuter net Φ k
      let Tc := ((Hk * sdr.wC).trace).re
      let Tp := ∑ i : Fin K, ((Hk * sdr.wP i).trace).re
      Real.logb 2 ((1 / net.sigmaSq k) * (Tc + Tp) + 1) := by rfl

@[simp] lemma Alg1State.init_b (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr : SdrPrecoders N K) (hw0 : sdr.w0 = 0) (hpsd : sdr.IsPsd) (k : Fin K) :
    (Alg1State.init net Φ sdr hw0 hpsd).b k =
      let Hk := gtChannelOuter net Φ k
      let Tpk := ((Hk * sdr.wP k).trace).re
      let TpNotk := ∑ j ∈ Finset.univ.erase k, ((Hk * sdr.wP j).trace).re
      Real.logb 2 ((1 / net.sigmaSq k) * (Tpk + TpNotk) + 1) := by rfl

@[simp] lemma Alg1State.init_tauC (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr : SdrPrecoders N K) (hw0 : sdr.w0 = 0) (hpsd : sdr.IsPsd) :
    (Alg1State.init net Φ sdr hw0 hpsd).tauC = 0 := by rfl

@[simp] lemma Alg1State.init_tauP (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr : SdrPrecoders N K) (hw0 : sdr.w0 = 0) (hpsd : sdr.IsPsd) (k : Fin K) :
    (Alg1State.init net Φ sdr hw0 hpsd).tauP k = 0 := by rfl

@[simp] lemma Alg1State.init_deltaC (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr : SdrPrecoders N K) (hw0 : sdr.w0 = 0) (hpsd : sdr.IsPsd) :
    (Alg1State.init net Φ sdr hw0 hpsd).deltaC = 0 := by rfl

@[simp] lemma Alg1State.init_deltaP (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr : SdrPrecoders N K) (hw0 : sdr.w0 = 0) (hpsd : sdr.IsPsd) (k : Fin K) :
    (Alg1State.init net Φ sdr hw0 hpsd).deltaP k = 0 := by rfl

/-- Exact convex feasible set of active SDR precoders for subproblem $\mathbf{P_{B1-1}}$
generated at `st : Alg1State net Φ`. -/
noncomputable def pb1SubproblemSet [NeZero N] (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (st : Alg1State net Φ) : Set (SdrPrecoders N K) :=
  let hPsd := SdrPrecoders.isPsd_iff.mp st.isPsd
  let uC := srocrMaxEigvec st.sdr.wC hPsd.1.isHermitian
  let uP := fun k ↦ srocrMaxEigvec (st.sdr.wP k) (hPsd.2.1 k).isHermitian
  { s | ∃ a b : Fin K → ℝ,
    FeasiblePB1Subproblem net Φ st.sdr st.a st.b uC uP st.tauC st.tauP s a b }

lemma pb1SubproblemSet_def [NeZero N] (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (st : Alg1State net Φ) :
    pb1SubproblemSet net Φ st =
      let hPsd := SdrPrecoders.isPsd_iff.mp st.isPsd
      let uC := srocrMaxEigvec st.sdr.wC hPsd.1.isHermitian
      let uP := fun k ↦ srocrMaxEigvec (st.sdr.wP k) (hPsd.2.1 k).isHermitian
      { s | ∃ a b : Fin K → ℝ,
        FeasiblePB1Subproblem net Φ st.sdr st.a st.b uC uP st.tauC st.tauP s a b } := by
  rfl

@[simp] lemma mem_pb1SubproblemSet_iff [NeZero N] (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) (st : Alg1State net Φ) (s : SdrPrecoders N K) :
    s ∈ pb1SubproblemSet net Φ st ↔
      let hPsd := SdrPrecoders.isPsd_iff.mp st.isPsd
      let uC := srocrMaxEigvec st.sdr.wC hPsd.1.isHermitian
      let uP := fun k ↦ srocrMaxEigvec (st.sdr.wP k) (hPsd.2.1 k).isHermitian
      ∃ a b : Fin K → ℝ,
        FeasiblePB1Subproblem net Φ st.sdr st.a st.b uC uP st.tauC st.tauP s a b := by
  rfl

/-- Starting from any `FeasiblePB1Sdr` precoder with `sdr.w0 = 0`, `Alg1State.init` lies inside
its own $\mathbf{P_{B1-1}}$ feasible set whenever `∀ k, 0 < net.sigmaSq k`. -/
theorem Alg1State.init_mem_pb1SubproblemSet [NeZero N] (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) (hσ : ∀ k : Fin K, 0 < net.sigmaSq k)
    {sdr : SdrPrecoders N K} (hsdr : FeasiblePB1Sdr net Φ sdr) (hw0 : sdr.w0 = 0) :
    let st0 := Alg1State.init net Φ sdr hw0 (feasiblePB1Sdr_iff.mp hsdr).2.1
    st0.sdr ∈ pb1SubproblemSet net Φ st0 := by
  intro st0
  have hsdr' := feasiblePB1Sdr_iff.mp hsdr
  rcases hsdr' with ⟨hp, hpsd, hrc, hrp, hc0⟩
  have hpsd' := SdrPrecoders.isPsd_iff.mp hpsd
  rw [mem_pb1SubproblemSet_iff]
  refine ⟨st0.a, st0.b, ?_⟩
  rw [feasiblePB1Subproblem_def]
  refine ⟨hw0, hp, hpsd, hc0, fun k ↦ ?_, ?_, fun k ↦ ?_⟩
  · have hTc := trace_gtChannelOuter_mul_nonneg net Φ k hpsd'.1
    have hTp : 0 ≤ ∑ i : Fin K, ((gtChannelOuter net Φ k * sdr.wP i).trace).re :=
      Finset.sum_nonneg fun i _ ↦ trace_gtChannelOuter_mul_nonneg net Φ k (hpsd'.2.1 i)
    have hTpk := trace_gtChannelOuter_mul_nonneg net Φ k (hpsd'.2.1 k)
    have hTpNotk : 0 ≤ ∑ j ∈ Finset.univ.erase k,
        ((gtChannelOuter net Φ k * sdr.wP j).trace).re :=
      Finset.sum_nonneg fun j _ ↦ trace_gtChannelOuter_mul_nonneg net Φ k (hpsd'.2.1 j)
    have hρ : 0 < 1 / net.sigmaSq k := one_div_pos.mpr (hσ k)
    have hnum_c : 0 < (1 / net.sigmaSq k) *
        (((gtChannelOuter net Φ k * sdr.wC).trace).re +
          ∑ i : Fin K, ((gtChannelOuter net Φ k * sdr.wP i).trace).re) + 1 := by
      nlinarith
    have hnum_p : 0 < (1 / net.sigmaSq k) *
        (((gtChannelOuter net Φ k * sdr.wP k).trace).re +
          ∑ j ∈ Finset.univ.erase k, ((gtChannelOuter net Φ k * sdr.wP j).trace).re) + 1 := by
      nlinarith
    have hden_c : 0 < (1 / net.sigmaSq k) *
        (∑ i : Fin K, ((gtChannelOuter net Φ k * sdr.wP i).trace).re) + 1 := by
      nlinarith
    have hden_p : 0 < (1 / net.sigmaSq k) *
        (∑ j ∈ Finset.univ.erase k, ((gtChannelOuter net Φ k * sdr.wP j).trace).re) + 1 := by
      nlinarith
    have hpow_a : (2 : ℝ) ^ st0.a k = (1 / net.sigmaSq k) *
        (((gtChannelOuter net Φ k * sdr.wC).trace).re +
          ∑ i : Fin K, ((gtChannelOuter net Φ k * sdr.wP i).trace).re) + 1 := by
      exact Real.rpow_logb (by norm_num) (by norm_num) hnum_c
    have hpow_b : (2 : ℝ) ^ st0.b k = (1 / net.sigmaSq k) *
        (((gtChannelOuter net Φ k * sdr.wP k).trace).re +
          ∑ j ∈ Finset.univ.erase k, ((gtChannelOuter net Φ k * sdr.wP j).trace).re) + 1 := by
      exact Real.rpow_logb (by norm_num) (by norm_num) hnum_p
    have hrc_k := hrc k
    rw [sdrCommonRate_def, hw0] at hrc_k
    simp only [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, add_zero] at hrc_k
    have hden0_c : (∑ i : Fin K, ((gtChannelOuter net Φ k * sdr.wP i).trace).re) +
        net.sigmaSq k ≠ 0 := by
      linarith [hσ k]
    have hratio_c : 1 + ((gtChannelOuter net Φ k * sdr.wC).trace).re /
        ((∑ i : Fin K, ((gtChannelOuter net Φ k * sdr.wP i).trace).re) + net.sigmaSq k) =
        ((1 / net.sigmaSq k) *
          (((gtChannelOuter net Φ k * sdr.wC).trace).re +
            ∑ i : Fin K, ((gtChannelOuter net Φ k * sdr.wP i).trace).re) + 1) /
        ((1 / net.sigmaSq k) *
          (∑ i : Fin K, ((gtChannelOuter net Φ k * sdr.wP i).trace).re) + 1) := by
      have hσne : net.sigmaSq k ≠ 0 := (hσ k).ne'
      field_simp [hσne, hden0_c]
      ring
    have hle_sumC : (2 : ℝ) ^ (∑ j : Fin K, sdr.c j) ≤
        ((1 / net.sigmaSq k) *
          (((gtChannelOuter net Φ k * sdr.wC).trace).re +
            ∑ i : Fin K, ((gtChannelOuter net Φ k * sdr.wP i).trace).re) + 1) /
        ((1 / net.sigmaSq k) *
          (∑ i : Fin K, ((gtChannelOuter net Φ k * sdr.wP i).trace).re) + 1) := by
      have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hrc_k
      rwa [hratio_c, Real.rpow_logb (by norm_num) (by norm_num) (div_pos hnum_c hden_c)] at hp
    have hden_cond_c : slackCommonDenCond (1 / net.sigmaSq k)
        (∑ i : Fin K, ((gtChannelOuter net Φ k * sdr.wP i).trace).re)
        (∑ j : Fin K, sdr.c j) (st0.a k) := by
      rw [slackCommonDenCond_iff, Real.rpow_sub (by norm_num), hpow_a]
      have hmul := (le_div_iff₀ hden_c).mp hle_sumC
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (∑ j : Fin K, sdr.c j) :=
        Real.rpow_pos_of_pos (by norm_num) _
      rw [le_div_iff₀ hpos2]
      linarith
    have hrp_k := hrp k
    rw [sdrPrivateRate_def, hw0] at hrp_k
    simp only [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, add_zero] at hrp_k
    have hrp_sub : net.rateTh k - sdr.c k ≤ Real.logb 2 (1 +
        ((gtChannelOuter net Φ k * sdr.wP k).trace).re /
          ((∑ j ∈ Finset.univ.erase k, ((gtChannelOuter net Φ k * sdr.wP j).trace).re) +
            net.sigmaSq k)) := by
      linarith
    have hden0_p : (∑ j ∈ Finset.univ.erase k,
        ((gtChannelOuter net Φ k * sdr.wP j).trace).re) + net.sigmaSq k ≠ 0 := by
      linarith [hσ k]
    have hratio_p : 1 + ((gtChannelOuter net Φ k * sdr.wP k).trace).re /
        ((∑ j ∈ Finset.univ.erase k, ((gtChannelOuter net Φ k * sdr.wP j).trace).re) +
          net.sigmaSq k) =
        ((1 / net.sigmaSq k) *
          (((gtChannelOuter net Φ k * sdr.wP k).trace).re +
            ∑ j ∈ Finset.univ.erase k, ((gtChannelOuter net Φ k * sdr.wP j).trace).re) + 1) /
        ((1 / net.sigmaSq k) *
          (∑ j ∈ Finset.univ.erase k, ((gtChannelOuter net Φ k * sdr.wP j).trace).re) + 1) := by
      have hσne : net.sigmaSq k ≠ 0 := (hσ k).ne'
      field_simp [hσne, hden0_p]
      ring
    have hle_priv : (2 : ℝ) ^ (net.rateTh k - sdr.c k) ≤
        ((1 / net.sigmaSq k) *
          (((gtChannelOuter net Φ k * sdr.wP k).trace).re +
            ∑ j ∈ Finset.univ.erase k, ((gtChannelOuter net Φ k * sdr.wP j).trace).re) + 1) /
        ((1 / net.sigmaSq k) *
          (∑ j ∈ Finset.univ.erase k, ((gtChannelOuter net Φ k * sdr.wP j).trace).re) + 1) := by
      have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hrp_sub
      rwa [hratio_p, Real.rpow_logb (by norm_num) (by norm_num) (div_pos hnum_p hden_p)] at hp
    have hden_cond_p : slackPrivateDenCond (1 / net.sigmaSq k)
        (∑ j ∈ Finset.univ.erase k, ((gtChannelOuter net Φ k * sdr.wP j).trace).re)
        (net.rateTh k) (sdr.c k) (st0.b k) := by
      rw [slackPrivateDenCond_iff,
        show st0.b k + sdr.c k - net.rateTh k = st0.b k - (net.rateTh k - sdr.c k) by ring,
        Real.rpow_sub (by norm_num), hpow_b]
      have hmul := (le_div_iff₀ hden_p).mp hle_priv
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (net.rateTh k - sdr.c k) :=
        Real.rpow_pos_of_pos (by norm_num) _
      rw [le_div_iff₀ hpos2]
      linarith
    simp only [taylorCommonDenCond_self, taylorPrivateDenCond_self]
    refine ⟨?_, hden_cond_c, ?_, hden_cond_p⟩
    · rw [slackCommonNumCond_iff, hpow_a]; rfl
    · rw [slackPrivateNumCond_iff, hpow_b]; rfl
  · rw [srocrConstraint_iff]; dsimp only [st0, Alg1State.init]; rw [zero_mul]
    exact hpsd'.1.re_dotProduct_nonneg _
  · rw [srocrConstraint_iff]; dsimp only [st0, Alg1State.init]; rw [zero_mul]
    exact (hpsd'.2.1 k).re_dotProduct_nonneg _

/-- One inner iteration transition `stPrev → stNext` of the active beamforming SROCR procedure:
either $\mathbf{P_{B1-1}}$ is solvable and `stNext.sdr` globally minimizes the Dinkelbach
objective over the exact convex feasible set `pb1SubproblemSet net Φ stPrev` while keeping
`deltaC, deltaP` unchanged, or `pb1SubproblemSet net Φ stPrev` is empty and `stNext` retains
`stPrev.sdr, stPrev.a, stPrev.b` while halving `deltaC, deltaP`, updating `tauC, tauP` via
`srocrRatioUpdate`. -/
def Alg1Step [NeZero N] (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (stPrev stNext : Alg1State net Φ) : Prop :=
  let ω := sensingSinrCov net Φ stPrev.sdr.transmitCov
  let hPsd := SdrPrecoders.isPsd_iff.mp stPrev.isPsd
  let hPsdNext := SdrPrecoders.isPsd_iff.mp stNext.isPsd
  let uC := srocrMaxEigvec stPrev.sdr.wC hPsd.1.isHermitian
  let uP := fun k ↦ srocrMaxEigvec (stPrev.sdr.wP k) (hPsd.2.1 k).isHermitian
  ((FeasiblePB1Subproblem net Φ stPrev.sdr stPrev.a stPrev.b uC uP stPrev.tauC stPrev.tauP
      stNext.sdr stNext.a stNext.b ∧
    IsMinOn (fun s ↦ dinkelbachObj net Φ ω s.transmitCov)
      (pb1SubproblemSet net Φ stPrev) stNext.sdr ∧
    stNext.deltaC = stPrev.deltaC ∧
    stNext.deltaP = stPrev.deltaP) ∨
   (pb1SubproblemSet net Φ stPrev = ∅ ∧
    stNext.sdr = stPrev.sdr ∧
    stNext.a = stPrev.a ∧
    stNext.b = stPrev.b ∧
    stNext.deltaC = stPrev.deltaC / 2 ∧
    stNext.deltaP = fun k ↦ stPrev.deltaP k / 2)) ∧
  stNext.tauC = srocrRatioUpdate (srocrMaxEigval stNext.sdr.wC hPsdNext.1.isHermitian)
    (stNext.sdr.wC.trace).re stNext.deltaC ∧
  (∀ k : Fin K,
    stNext.tauP k = srocrRatioUpdate
      (srocrMaxEigval (stNext.sdr.wP k) (hPsdNext.2.1 k).isHermitian)
      ((stNext.sdr.wP k).trace).re (stNext.deltaP k))

@[simp] theorem alg1Step_iff [NeZero N] (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (stPrev stNext : Alg1State net Φ) :
    Alg1Step net Φ stPrev stNext ↔
      let ω := sensingSinrCov net Φ stPrev.sdr.transmitCov
      let hPsd := SdrPrecoders.isPsd_iff.mp stPrev.isPsd
      let hPsdNext := SdrPrecoders.isPsd_iff.mp stNext.isPsd
      let uC := srocrMaxEigvec stPrev.sdr.wC hPsd.1.isHermitian
      let uP := fun k ↦ srocrMaxEigvec (stPrev.sdr.wP k) (hPsd.2.1 k).isHermitian
      ((FeasiblePB1Subproblem net Φ stPrev.sdr stPrev.a stPrev.b uC uP stPrev.tauC stPrev.tauP
          stNext.sdr stNext.a stNext.b ∧
        IsMinOn (fun s ↦ dinkelbachObj net Φ ω s.transmitCov)
          (pb1SubproblemSet net Φ stPrev) stNext.sdr ∧
        stNext.deltaC = stPrev.deltaC ∧
        stNext.deltaP = stPrev.deltaP) ∨
       (pb1SubproblemSet net Φ stPrev = ∅ ∧
        stNext.sdr = stPrev.sdr ∧
        stNext.a = stPrev.a ∧
        stNext.b = stPrev.b ∧
        stNext.deltaC = stPrev.deltaC / 2 ∧
        stNext.deltaP = fun k ↦ stPrev.deltaP k / 2)) ∧
      stNext.tauC = srocrRatioUpdate (srocrMaxEigval stNext.sdr.wC hPsdNext.1.isHermitian)
        (stNext.sdr.wC.trace).re stNext.deltaC ∧
      (∀ k : Fin K,
        stNext.tauP k = srocrRatioUpdate
          (srocrMaxEigval (stNext.sdr.wP k) (hPsdNext.2.1 k).isHermitian)
          ((stNext.sdr.wP k).trace).re (stNext.deltaP k)) := by
  rfl

/-- Stopping criterion of the active beamforming SROCR procedure:
$|1 - \tau_c^{(l+1)}| \le \epsilon_1$, $|1 - \tau_k^{(l+1)}| \le \epsilon_1$, and adjacent
Dinkelbach objective difference at most $\epsilon_2$. -/
def alg1Converged (net : IsacNetwork N M K I) (Φ : StarRisElements M) (ε1 ε2 : ℝ)
    (stPrev stNext : Alg1State net Φ) : Prop :=
  let ω := sensingSinrCov net Φ stPrev.sdr.transmitCov
  |1 - stNext.tauC| ≤ ε1 ∧
    (∀ k : Fin K, |1 - stNext.tauP k| ≤ ε1) ∧
    |dinkelbachObj net Φ ω stNext.sdr.transmitCov -
      dinkelbachObj net Φ ω stPrev.sdr.transmitCov| ≤ ε2

@[simp] theorem alg1Converged_iff (net : IsacNetwork N M K I) (Φ : StarRisElements M) (ε1 ε2 : ℝ)
    (stPrev stNext : Alg1State net Φ) :
    alg1Converged net Φ ε1 ε2 stPrev stNext ↔
      let ω := sensingSinrCov net Φ stPrev.sdr.transmitCov
      |1 - stNext.tauC| ≤ ε1 ∧
        (∀ k : Fin K, |1 - stNext.tauP k| ≤ ε1) ∧
        |dinkelbachObj net Φ ω stNext.sdr.transmitCov -
          dinkelbachObj net Φ ω stPrev.sdr.transmitCov| ≤ ε2 := by
  rfl

/-- Active SROCR steps preserve `FeasiblePB1Sdr net Φ` whenever `∀ k, 0 < net.sigmaSq k`. -/
theorem Alg1Step.feasiblePB1Sdr_next [NeZero N] {net : IsacNetwork N M K I}
    {Φ : StarRisElements M} (hσk : ∀ k : Fin K, 0 < net.sigmaSq k)
    {stPrev stNext : Alg1State net Φ} (hPrev : FeasiblePB1Sdr net Φ stPrev.sdr)
    (hstep : Alg1Step net Φ stPrev stNext) :
    FeasiblePB1Sdr net Φ stNext.sdr := by
  rw [alg1Step_iff] at hstep
  rcases hstep.1 with ⟨hsub, _⟩ | ⟨_, hsdr, _⟩
  · exact feasiblePB1Sdr_of_feasiblePB1Subproblem net Φ hσk hsub
  · rwa [hsdr]

/-- When an active SROCR step runs from a self-feasible zero-step-size state (`deltaC = 0`,
`deltaP = 0`), the updated state `stNext` remains self-feasible in `pb1SubproblemSet net Φ stNext`
with `deltaC = 0, deltaP = 0`. -/
theorem Alg1Step.mem_pb1SubproblemSet_next_of_delta_zero [NeZero N] {net : IsacNetwork N M K I}
    {Φ : StarRisElements M} {stPrev stNext : Alg1State net Φ}
    (hself : stPrev.sdr ∈ pb1SubproblemSet net Φ stPrev)
    (hdC : stPrev.deltaC = 0) (hdP : ∀ k : Fin K, stPrev.deltaP k = 0)
    (hstep : Alg1Step net Φ stPrev stNext) :
    stNext.sdr ∈ pb1SubproblemSet net Φ stNext ∧
      stNext.deltaC = 0 ∧ (∀ k : Fin K, stNext.deltaP k = 0) := by
  rw [alg1Step_iff] at hstep
  rcases hstep with ⟨⟨hsub, _, hdC_next, hdP_next⟩ | ⟨hempty, _⟩, hτC, hτP⟩
  · have hdC0 : stNext.deltaC = 0 := hdC_next.trans hdC
    have hdP0 : ∀ k, stNext.deltaP k = 0 := fun k ↦ (congrFun hdP_next k).trans (hdP k)
    refine ⟨?_, hdC0, hdP0⟩
    rw [mem_pb1SubproblemSet_iff]
    refine ⟨stNext.a, stNext.b, ?_⟩
    rw [feasiblePB1Subproblem_def] at hsub ⊢
    rcases hsub with ⟨hw0, hp, hpsd, hc0, hr, _, _⟩
    have hpsd' := SdrPrecoders.isPsd_iff.mp hpsd
    refine ⟨hw0, hp, hpsd, hc0, fun k ↦ ?_, ?_, fun k ↦ ?_⟩
    · rcases hr k with ⟨hcn, hcd_tay, hpn, hpd_tay⟩
      simp only [taylorCommonDenCond_self, taylorPrivateDenCond_self]
      exact ⟨hcn, slackCommonDenCond_of_taylorCommonDenCond hcd_tay,
        hpn, slackPrivateDenCond_of_taylorPrivateDenCond hpd_tay⟩
    · rw [hτC, hdC0]
      exact srocrConstraint_self_delta_zero hpsd'.1
    · rw [hτP k, hdP0 k]
      exact srocrConstraint_self_delta_zero (hpsd'.2.1 k)
  · exact absurd hself (by rw [hempty]; exact Set.notMem_empty _)

/-- Every inner iteration of the active beamforming SROCR procedure starting from a self-feasible
iterate `stPrev.sdr ∈ pb1SubproblemSet net Φ stPrev` is monotone non-decreasing in sensing SINR
$\gamma_{\mathrm{bs}}$. -/
theorem Alg1Step.sensingSinr_mono [NeZero N] {net : IsacNetwork N M K I} {Φ : StarRisElements M}
    (hσ : 0 < net.sigmaSqr) {stPrev stNext : Alg1State net Φ}
    (hself : stPrev.sdr ∈ pb1SubproblemSet net Φ stPrev)
    (hstep : Alg1Step net Φ stPrev stNext) :
    sensingSinrCov net Φ stPrev.sdr.transmitCov ≤ sensingSinrCov net Φ stNext.sdr.transmitCov := by
  have hN : 0 < N := NeZero.pos N
  rw [alg1Step_iff] at hstep
  rcases hstep.1 with ⟨_, hmin, _, _⟩ | ⟨_, hsdr, _⟩
  · exact alg1Step_sensingSinr_mono net Φ hN hσ stPrev.isPsd stNext.isPsd (hmin hself)
  · rw [hsdr]

/-- Finite-chain active SROCR monotonicity: along any finite `Alg1Step` trajectory of self-feasible
states, sensing SINR $\gamma_{\mathrm{bs}}$ is monotone non-decreasing from start to end. -/
theorem Alg1Step.chain_sensingSinr_mono [NeZero N] {net : IsacNetwork N M K I}
    {Φ : StarRisElements M} (hσ : 0 < net.sigmaSqr) {m : ℕ}
    (seq : Fin (m + 2) → Alg1State net Φ)
    (hstep : ∀ i : Fin (m + 1), Alg1Step net Φ (seq i.castSucc) (seq i.succ))
    (hself : ∀ i : Fin (m + 1), (seq i.castSucc).sdr ∈ pb1SubproblemSet net Φ (seq i.castSucc)) :
    sensingSinrCov net Φ (seq 0).sdr.transmitCov ≤
      sensingSinrCov net Φ (seq (Fin.last (m + 1))).sdr.transmitCov := by
  have hwalk : ∀ n : ℕ, (hn : n ≤ m + 1) →
      sensingSinrCov net Φ (seq 0).sdr.transmitCov ≤
        sensingSinrCov net Φ (seq ⟨n, Nat.lt_succ_of_le hn⟩).sdr.transmitCov := by
    intro n hn
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have hn' : n ≤ m + 1 := Nat.le_of_succ_le hn
      have hlt : n < m + 1 := Nat.lt_of_succ_le hn
      exact (ih hn').trans
        ((hstep ⟨n, hlt⟩).sensingSinr_mono hσ (hself ⟨n, hlt⟩))
  simpa [Fin.last] using hwalk (m + 1) le_rfl

end InnerActiveAlgorithm

end Papers.arxiv_2411_09154
