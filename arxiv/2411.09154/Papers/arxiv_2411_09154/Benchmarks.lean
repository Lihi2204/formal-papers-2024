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

public import Papers.arxiv_2411_09154.Complexity
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Benchmark Schemes, Feasibility Embeddings, and Parameter Monotonicity

Formalization of all six benchmark transmission and RIS architectures from Section IV-B (`RSMA`
without dedicated sensing waveforms, channel-gain-ordered `NOMA` successive interference
cancellation, `SDMA`, half-transmission/half-reflection `Traditional RIS`, fixed-element
`Random RIS`, and direct-link `Non-RIS`), feasibility dominance embeddings, and parameter
monotonicity in BS power budget $P_{\max}$ and communication rate thresholds $R_k^{\mathrm{th}}$
for `arXiv:2411.09154v1`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_09154.FeasibleRsmaNoSensing`,
  `Papers.arxiv_2411_09154.IsChannelGainSICOrder`,
  `Papers.arxiv_2411_09154.exists_isChannelGainSICOrder`,
  `Papers.arxiv_2411_09154.nomaDecodeRate`,
  `Papers.arxiv_2411_09154.FeasibleNoma`,
  `Papers.arxiv_2411_09154.FeasibleSdma`,
  `Papers.arxiv_2411_09154.StarRisElements.IsTraditionalRis`,
  `Papers.arxiv_2411_09154.FeasibleRandomRis`,
  `Papers.arxiv_2411_09154.StarRisElements.IsNonRis`: mathematical formulations of all six
  Section IV-B benchmark schemes.
- `Papers.arxiv_2411_09154.feasiblePA_of_feasibleRsmaNoSensing`,
  `Papers.arxiv_2411_09154.feasiblePA_of_feasibleSdma`,
  `Papers.arxiv_2411_09154.feasiblePA_of_feasibleRandomRis`,
  `Papers.arxiv_2411_09154.energyConserving_of_isTraditionalRis`,
  `Papers.arxiv_2411_09154.effectiveChannels_of_isNonRis`,
  `Papers.arxiv_2411_09154.feasiblePA_mono_pMax`,
  `Papers.arxiv_2411_09154.feasiblePA_antitone_rateTh`: feasibility embeddings and parameter
  monotonicity relations.

## Source correspondence

- Section IV-B benchmark schemes (`TCCN-double_column.tex:1574-1648`): `FeasibleRsmaNoSensing`,
  `IsChannelGainSICOrder`, `exists_isChannelGainSICOrder`, `nomaDecodeRate`, `FeasibleNoma`,
  `FeasibleSdma`, `StarRisElements.IsTraditionalRis`, `FeasibleRandomRis`,
  `StarRisElements.IsNonRis`, `feasiblePA_of_feasibleRsmaNoSensing`, `feasiblePA_of_feasibleSdma`,
  `feasiblePA_of_feasibleRandomRis`, `energyConserving_of_isTraditionalRis`,
  `effectiveChannels_of_isNonRis`.
- Section IV-C parameter monotonicity in $P_{\max}$ and $R_k^{\mathrm{th}}$
  (`TCCN-double_column.tex:1692-1796`): `feasiblePA_mono_pMax`, `feasiblePA_antitone_rateTh`.

## Source notes

None in this module (concrete non-degenerate witnesses live in `Witnesses.lean` and
`AlgorithmWitnesses.lean`).
-/

public section

namespace Papers.arxiv_2411_09154

open scoped Matrix ComplexConjugate ComplexOrder

/-! ### 1. Benchmark Formulations, Dominance Embeddings, and Parameter Monotonicity -/

section BenchmarksAndMonotonicity

variable {N M K I : ℕ}

/-- RSMA beamforming benchmark without dedicated radar sensing waveforms ($\bm{\varpi}_0 = 0$). -/
def FeasibleRsmaNoSensing [NeZero K] (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (prec : RsmaPrecoders N K) : Prop :=
  FeasiblePA net Φ prec ∧ prec.w0 = 0

@[simp] theorem feasibleRsmaNoSensing_iff [NeZero K] (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) (prec : RsmaPrecoders N K) :
    FeasibleRsmaNoSensing net Φ prec ↔ FeasiblePA net Φ prec ∧ prec.w0 = 0 := by
  rfl

/-- Channel-gain-ordered successive interference cancellation (SIC) permutation `π : Equiv.Perm
(Fin K)` for the STAR-RIS NOMA benchmark: users are ordered in non-decreasing effective channel
power gain $\|\mathbf{h}_{\pi(i)}\|^2 \le \|\mathbf{h}_{\pi(j)}\|^2$ for $i \le j$. -/
def IsChannelGainSICOrder (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (π : Equiv.Perm (Fin K)) : Prop :=
  ∀ i j : Fin K, i ≤ j →
    (∑ n : Fin N, Complex.normSq (effectiveGtChannel net Φ (π i) n)) ≤
      (∑ n : Fin N, Complex.normSq (effectiveGtChannel net Φ (π j) n))

@[simp] theorem isChannelGainSICOrder_iff (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (π : Equiv.Perm (Fin K)) :
    IsChannelGainSICOrder net Φ π ↔
      ∀ i j : Fin K, i ≤ j →
        (∑ n : Fin N, Complex.normSq (effectiveGtChannel net Φ (π i) n)) ≤
          (∑ n : Fin N, Complex.normSq (effectiveGtChannel net Φ (π j) n)) := by
  rfl

/-- For every ISAC network `net` and STAR-RIS configuration `Φ`, there exists a permutation
`π : Equiv.Perm (Fin K)` ordering the ground terminals by non-decreasing effective channel gain
`IsChannelGainSICOrder net Φ π`. -/
theorem exists_isChannelGainSICOrder (net : IsacNetwork N M K I) (Φ : StarRisElements M) :
    ∃ π : Equiv.Perm (Fin K), IsChannelGainSICOrder net Φ π := by
  let g : Fin K → ℝ := fun k ↦ ∑ n : Fin N, Complex.normSq (effectiveGtChannel net Φ k n)
  exact ⟨Tuple.sort g, fun i j hij ↦ Tuple.monotone_sort g hij⟩

/-- Achievable rate at user `π j` for decoding message `π i` ($i \le j$) under NOMA successive
interference cancellation: stronger user `π j` decodes weaker user `π i`'s signal while treating
stronger users `π m` ($m > i$) and the dedicated sensing waveform `w0` as interference. -/
noncomputable def nomaDecodeRate (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (wP : Fin K → Fin N → ℂ) (w0 : Fin N → ℂ) (π : Equiv.Perm (Fin K)) (i j : Fin K) : ℝ :=
  let hj := effectiveGtChannel net Φ (π j)
  let sig := Complex.normSq (star hj ⬝ᵥ wP (π i))
  let intf :=
    (∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ i < m),
      Complex.normSq (star hj ⬝ᵥ wP (π m))) +
      Complex.normSq (star hj ⬝ᵥ w0) + net.sigmaSq (π j)
  Real.logb 2 (1 + sig / intf)

@[simp] theorem nomaDecodeRate_apply (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (wP : Fin K → Fin N → ℂ) (w0 : Fin N → ℂ) (π : Equiv.Perm (Fin K)) (i j : Fin K) :
    nomaDecodeRate net Φ wP w0 π i j =
      Real.logb 2 (1 +
        Complex.normSq (star (effectiveGtChannel net Φ (π j)) ⬝ᵥ wP (π i)) /
          ((∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ i < m),
              Complex.normSq (star (effectiveGtChannel net Φ (π j)) ⬝ᵥ wP (π m))) +
            Complex.normSq (star (effectiveGtChannel net Φ (π j)) ⬝ᵥ w0) +
            net.sigmaSq (π j))) := by
  rfl

/-- Feasibility predicate for the STAR-RIS NOMA benchmark: channel-gain-ordered SIC permutation `π`,
energy-conserving STAR-RIS configuration `Φ`, total BS transmit power at most `pMax`, and every
stronger user `π j` ($i \le j$) decodes message `π i` at rate at least `net.rateTh (π i)`. -/
def FeasibleNoma (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (wP : Fin K → Fin N → ℂ) (w0 : Fin N → ℂ) (π : Equiv.Perm (Fin K)) : Prop :=
  Φ.EnergyConserving ∧
    IsChannelGainSICOrder net Φ π ∧
    ((∑ k : Fin K, ∑ n : Fin N, Complex.normSq (wP k n)) +
      (∑ n : Fin N, Complex.normSq (w0 n)) ≤ net.pMax) ∧
    (∀ i j : Fin K, i ≤ j → net.rateTh (π i) ≤ nomaDecodeRate net Φ wP w0 π i j)

@[simp] theorem feasibleNoma_iff (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (wP : Fin K → Fin N → ℂ) (w0 : Fin N → ℂ) (π : Equiv.Perm (Fin K)) :
    FeasibleNoma net Φ wP w0 π ↔
      Φ.EnergyConserving ∧
        IsChannelGainSICOrder net Φ π ∧
        ((∑ k : Fin K, ∑ n : Fin N, Complex.normSq (wP k n)) +
          (∑ n : Fin N, Complex.normSq (w0 n)) ≤ net.pMax) ∧
        (∀ i j : Fin K, i ≤ j → net.rateTh (π i) ≤ nomaDecodeRate net Φ wP w0 π i j) := by
  rfl

/-- STAR-RIS SDMA benchmark scheme: each ground terminal directly decodes its private stream while
treating all other streams as interference ($\bm{\varpi}_c = 0$, $c_k = 0$). -/
def FeasibleSdma [NeZero K] (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (prec : RsmaPrecoders N K) : Prop :=
  FeasiblePA net Φ prec ∧ prec.wC = 0 ∧ (∀ k : Fin K, prec.c k = 0)

@[simp] theorem feasibleSdma_iff [NeZero K] (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (prec : RsmaPrecoders N K) :
    FeasibleSdma net Φ prec ↔
      FeasiblePA net Φ prec ∧ prec.wC = 0 ∧ (∀ k : Fin K, prec.c k = 0) := by
  rfl

/-- Collaborative half-transmission / half-reflection traditional RIS configuration: elements with
`2 * m.val < M` operate in pure transmission mode ($\beta_m^{\mathrm{t}} = 1$,
$\beta_m^{\mathrm{r}} = 0$) and the remaining elements operate in pure reflection mode
($\beta_m^{\mathrm{t}} = 0$, $\beta_m^{\mathrm{r}} = 1$). -/
def StarRisElements.IsTraditionalRis (M : ℕ) (Φ : StarRisElements M) : Prop :=
  (∀ m : Fin M,
    if 2 * m.val < M then Φ.betaT m = 1 ∧ Φ.betaR m = 0
    else Φ.betaT m = 0 ∧ Φ.betaR m = 1) ∧
  (∀ m : Fin M,
    0 ≤ Φ.thetaT m ∧ Φ.thetaT m < 2 * Real.pi ∧
    0 ≤ Φ.thetaR m ∧ Φ.thetaR m < 2 * Real.pi)

@[simp] theorem StarRisElements.isTraditionalRis_iff (M : ℕ) (Φ : StarRisElements M) :
    Φ.IsTraditionalRis M ↔
      (∀ m : Fin M,
        if 2 * m.val < M then Φ.betaT m = 1 ∧ Φ.betaR m = 0
        else Φ.betaT m = 0 ∧ Φ.betaR m = 1) ∧
      (∀ m : Fin M,
        0 ≤ Φ.thetaT m ∧ Φ.thetaT m < 2 * Real.pi ∧
        0 ≤ Φ.thetaR m ∧ Φ.thetaR m < 2 * Real.pi) := by
  rfl

/-- Fixed-element Random RIS RSMA benchmark: for a prescribed energy-conserving STAR-RIS
realization `ΦFixed`, only the BS RSMA active precoders `prec` are optimized while holding
`Φ = ΦFixed`. -/
def FeasibleRandomRis [NeZero K] (net : IsacNetwork N M K I) (ΦFixed Φ : StarRisElements M)
    (prec : RsmaPrecoders N K) : Prop :=
  Φ = ΦFixed ∧ FeasiblePA net Φ prec

@[simp] theorem feasibleRandomRis_iff [NeZero K] (net : IsacNetwork N M K I)
    (ΦFixed Φ : StarRisElements M) (prec : RsmaPrecoders N K) :
    FeasibleRandomRis net ΦFixed Φ prec ↔ Φ = ΦFixed ∧ FeasiblePA net Φ prec := by
  rfl

/-- Non-RIS RSMA benchmark configuration: the STAR-RIS is absent ($\beta_m^{\mathrm{t}} =
\beta_m^{\mathrm{r}} = 0$), leaving only direct BS-to-user and BS-to-target links. -/
def StarRisElements.IsNonRis {M : ℕ} (Φ : StarRisElements M) : Prop :=
  ∀ m : Fin M, Φ.betaT m = 0 ∧ Φ.betaR m = 0

@[simp] theorem StarRisElements.isNonRis_iff {M : ℕ} (Φ : StarRisElements M) :
    Φ.IsNonRis ↔ ∀ m : Fin M, Φ.betaT m = 0 ∧ Φ.betaR m = 0 := by
  rfl

/-- Every feasible RSMA-without-sensing design (`FeasibleRsmaNoSensing`) is feasible for the full
joint RSMA-ISAC formulation (`FeasiblePA`) with identical sensing SINR. -/
theorem feasiblePA_of_feasibleRsmaNoSensing [NeZero K] {net : IsacNetwork N M K I}
    {Φ : StarRisElements M} {prec : RsmaPrecoders N K}
    (h : FeasibleRsmaNoSensing net Φ prec) : FeasiblePA net Φ prec :=
  (feasibleRsmaNoSensing_iff net Φ prec).mp h |>.1

/-- Every feasible STAR-RIS SDMA design (`FeasibleSdma`) is feasible for the STAR-RIS RSMA-ISAC
formulation (`FeasiblePA`) with identical transmit covariance and sensing SINR. -/
theorem feasiblePA_of_feasibleSdma [NeZero K] {net : IsacNetwork N M K I}
    {Φ : StarRisElements M} {prec : RsmaPrecoders N K}
    (h : FeasibleSdma net Φ prec) : FeasiblePA net Φ prec :=
  (feasibleSdma_iff net Φ prec).mp h |>.1

/-- Every feasible fixed-element Random RIS RSMA design (`FeasibleRandomRis`) is feasible for the
jointly optimized STAR-RIS RSMA-ISAC formulation (`FeasiblePA`). -/
theorem feasiblePA_of_feasibleRandomRis [NeZero K] {net : IsacNetwork N M K I}
    {ΦFixed Φ : StarRisElements M} {prec : RsmaPrecoders N K}
    (h : FeasibleRandomRis net ΦFixed Φ prec) : FeasiblePA net Φ prec :=
  (feasibleRandomRis_iff net ΦFixed Φ prec).mp h |>.2

/-- Every collaborative traditional RIS configuration (`IsTraditionalRis`) satisfies energy
conservation (`EnergyConserving`), embedding its feasible set into STAR-RIS RSMA-ISAC. -/
theorem energyConserving_of_isTraditionalRis {M : ℕ} {Φ : StarRisElements M}
    (h : Φ.IsTraditionalRis M) : Φ.EnergyConserving := by
  rw [StarRisElements.isTraditionalRis_iff] at h
  rw [StarRisElements.energyConserving_iff]
  intro m
  rcases h.2 m with ⟨ht0, ht2, hr0, hr2⟩
  by_cases hm : 2 * m.val < M
  · have hbr := h.1 m
    simp only [hm, ↓reduceIte] at hbr
    exact ⟨by linarith [hbr.1, hbr.2], by linarith [hbr.1], by linarith [hbr.2],
      ht0, ht2, hr0, hr2⟩
  · have hbr := h.1 m
    simp only [hm, ↓reduceIte] at hbr
    exact ⟨by linarith [hbr.1, hbr.2], by linarith [hbr.1], by linarith [hbr.2],
      ht0, ht2, hr0, hr2⟩

/-- Under `IsNonRis` ($\beta_m^{\mathrm{t}} = \beta_m^{\mathrm{r}} = 0$), both STAR-RIS diagonal
matrices vanish and all effective communication, target, and clutter channels reduce to the direct
BS links. -/
theorem effectiveChannels_of_isNonRis (net : IsacNetwork N M K I) {Φ : StarRisElements M}
    (h : Φ.IsNonRis) :
    Φ.transMatrix = 0 ∧ Φ.reflMatrix = 0 ∧
      (∀ k : Fin K, effectiveGtChannel net Φ k = net.hBk k) ∧
      effectiveTargetChannel net Φ = net.hBt ∧
      (∀ i : Fin I, effectiveScatterChannel net Φ i = net.hBi i) := by
  rw [StarRisElements.isNonRis_iff] at h
  have ht0 : Φ.transMatrix = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [(h i).1]
    · simp [hij]
  have hr0 : Φ.reflMatrix = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [(h i).2]
    · simp [hij]
  refine ⟨ht0, hr0, fun k ↦ ?_, ?_, fun i ↦ ?_⟩
  · ext n
    simp [effectiveGtChannel_apply, hr0]
  · ext n
    simp [effectiveTargetChannel_apply, ht0]
  · ext n
    simp [effectiveScatterChannel_apply, ht0]

/-- Power-budget monotonicity: increasing $P_{\max}$ enlarges `FeasiblePA`, so the achievable
sensing SINR is non-decreasing in $P_{\max}$. -/
theorem feasiblePA_mono_pMax [NeZero K] {net1 net2 : IsacNetwork N M K I}
    (hBk : net1.hBk = net2.hBk) (hRk : net1.hRk = net2.hRk) (hHbr : net1.Hbr = net2.Hbr)
    (hσk : net1.sigmaSq = net2.sigmaSq) (hrTh : net1.rateTh = net2.rateTh)
    (hp : net1.pMax ≤ net2.pMax) {Φ : StarRisElements M} {prec : RsmaPrecoders N K}
    (hfeas : FeasiblePA net1 Φ prec) :
    FeasiblePA net2 Φ prec := by
  have heff : effectiveGtChannel net1 Φ = effectiveGtChannel net2 Φ := by
    ext k n
    simp [effectiveGtChannel_apply, hBk, hRk, hHbr]
  have hcomm : commonRate net1 Φ prec = commonRate net2 Φ prec := by
    ext k
    simp [commonRate_apply, heff, hσk]
  have hpriv : privateRate net1 Φ prec = privateRate net2 Φ prec := by
    ext k
    simp [privateRate_apply, heff, hσk]
  rw [feasiblePA_iff] at hfeas ⊢
  rcases hfeas with ⟨hp1, hrc1, hrp1, hc0, hEc⟩
  refine ⟨hp1.trans hp, ?_, ?_, hc0, hEc⟩
  · simp only [sum_le_minCommonRate_iff] at hrc1 ⊢
    intro k
    simpa [hcomm] using hrc1 k
  · intro k
    simpa [hpriv, hrTh] using hrp1 k

/-- Rate-threshold antitonicity: increasing ground-terminal rate thresholds $R_k^{\mathrm{th}}$
shrinks `FeasiblePA`, so the achievable sensing SINR is non-increasing in $R_k^{\mathrm{th}}$. -/
theorem feasiblePA_antitone_rateTh [NeZero K] {net1 net2 : IsacNetwork N M K I}
    (hBk : net1.hBk = net2.hBk) (hRk : net1.hRk = net2.hRk) (hHbr : net1.Hbr = net2.Hbr)
    (hσk : net1.sigmaSq = net2.sigmaSq) (hp : net1.pMax = net2.pMax)
    (hrTh : ∀ k : Fin K, net1.rateTh k ≤ net2.rateTh k)
    {Φ : StarRisElements M} {prec : RsmaPrecoders N K}
    (hfeas : FeasiblePA net2 Φ prec) :
    FeasiblePA net1 Φ prec := by
  have heff : effectiveGtChannel net1 Φ = effectiveGtChannel net2 Φ := by
    ext k n
    simp [effectiveGtChannel_apply, hBk, hRk, hHbr]
  have hcomm : commonRate net1 Φ prec = commonRate net2 Φ prec := by
    ext k
    simp [commonRate_apply, heff, hσk]
  have hpriv : privateRate net1 Φ prec = privateRate net2 Φ prec := by
    ext k
    simp [privateRate_apply, heff, hσk]
  rw [feasiblePA_iff] at hfeas ⊢
  rcases hfeas with ⟨hp2, hrc2, hrp2, hc0, hEc⟩
  refine ⟨hp ▸ hp2, ?_, ?_, hc0, hEc⟩
  · simp only [sum_le_minCommonRate_iff] at hrc2 ⊢
    intro k
    simpa [hcomm] using hrc2 k
  · intro k
    have hk := hrp2 k
    rw [← hpriv] at hk
    exact (hrTh k).trans hk

end BenchmarksAndMonotonicity

end Papers.arxiv_2411_09154
