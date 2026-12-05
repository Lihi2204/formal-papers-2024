module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Kazemi, Tolga M. Duman, "Capacity
   Bounds for the Poisson-Repeat Channel", arXiv:2410.02342 (v1),
   https://arxiv.org/abs/2410.02342. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Subadditive
public import Papers.arxiv_2410_02342.LowerBounds
public import Papers.arxiv_2410_02342.MultiBlockEntropy

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Fekete Asymptotic Capacity Rate, Eq. `\eqref{LB2}` Limit, and Eq. `\eqref{new3}` Counterexample

Formalizes the remaining asymptotic limit arguments and resolves the missing $1/L$ normalization in
Eq. `\eqref{new3}` of Mohammad Kazemi and Tolga M. Duman, *Capacity Bounds for the Poisson-Repeat
Channel* (`arXiv:2410.02342v1`):

- **Part 1: Fekete limit for PRC capacity (Section V, line 451)**:
  - Subadditivity of `prcAuxBlockCapacity lam` (`subadditive_prcAuxBlockCapacity`),
    identification of its Fekete limit with `prcCapacity lam`
    (`subadditive_lim_prcAuxBlockCapacity`), convergence of the $N$-letter rate
    `prcBlockCapacityRate lam N` (`tendsto_prcBlockCapacityRate`), and convergence along block
    multiples $N = L Q$ (`tendsto_prcAuxCapacity_mul`).
- **Part 2: Multi-block output entropy subadditivity, Fekete entropy rate, and asymptotic Eq.
  `\eqref{LB2}` (Section V, lines 491–499)**:
  - Data-processing inequality for countable Shannon entropy (`countablePMFEntropyBase2_map_le`),
    block-concatenation factorization `prcMultiBlockOutputPMF_add`, subadditivity
    `subadditive_prcMultiBlockOutputEntropy`, the asymptotic per-bit output entropy rate
    `prcOutputEntropyRate` and its Fekete convergence `tendsto_prcMultiBlockOutputEntropyRate`, the
    conditional entropy rate lower bound `prcOutputEntropyRate_ge_condEntropy`, and the asymptotic
    capacity lower bounds `prcCapacity_ge_add_outputEntropyRate_sub_condEntropy`,
    `prcCapacity_ge_add_outputEntropyRate_sub_condEntropy_at_input`, and
    `exists_maximizing_input_prcCapacity_ge_LB2`.
- **Part 3: Counterexample to literal Section IV Eq. `\eqref{new3}` (lines 346–348)**:
  - In `Mohammad_ISIT_2023_v13.tex` lines 346–348, Eq. `\eqref{new3}` literally writes
    $C_V \ge P_s \max_{P(X^L)} I(X^L; Y^{L'} \mid S = 1) - H(S)$, omitting the $1/L$ factor.
    We prove `prcAuxCapacity_le_one`, `one_lt_prcBlockMutualInfo_four_two`, and explicit
    counterexamples `literal_eq_new3_perBit_counterexample` and
    `literal_eq_new3_combined_counterexample` at $(\lambda, L) = (4, 2)$.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Nat Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2410_02342

/-! ### Part 1: Fekete Limit for PRC Capacity (Section V, line 451) -/

section FeketeCapacityLimit

private lemma subadditive_lim_eq_iInf {u : ℕ → ℝ} (hu : Subadditive u)
    (hbdd : BddBelow (Set.range fun n : ℕ ↦ u n / (n : ℝ))) :
    hu.lim = ⨅ Q : ℕ+, u Q.val / (Q.val : ℝ) := by
  have hbdd_pos : BddBelow (Set.range fun Q : ℕ+ ↦ u Q.val / (Q.val : ℝ)) := by
    rcases hbdd with ⟨c, hc⟩
    exact ⟨c, by rintro _ ⟨Q, rfl⟩; exact hc ⟨Q.val, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · exact le_ciInf fun Q : ℕ+ ↦ hu.lim_le_div hbdd Q.ne_zero
  · exact ge_of_tendsto (hu.tendsto_lim hbdd)
      ((eventually_ge_atTop 1).mono fun n hn ↦ ciInf_le hbdd_pos ⟨n, hn⟩)

/-- **Subadditivity of `prcAuxBlockCapacity`**: for every $\lambda \in \mathbb{R}_{\ge 0}$, the
unnormalized $N$-bit block capacity $N \mapsto N C_V(N)$ is subadditive. -/
theorem subadditive_prcAuxBlockCapacity (lam : ℝ≥0) :
    Subadditive (prcAuxBlockCapacity lam) :=
  prcAuxBlockCapacity_add_le lam

private lemma bddBelow_prcAuxCapacity (lam : ℝ≥0) :
    BddBelow (Set.range fun N : ℕ ↦ prcAuxBlockCapacity lam N / (N : ℝ)) :=
  ⟨0, by rintro _ ⟨N, rfl⟩; exact prcAuxCapacity_nonneg lam N⟩

/-- The Fekete subadditive limit `(subadditive_prcAuxBlockCapacity lam).lim` coincides with
`prcCapacity lam = ⨅ L : ℕ+, prcAuxCapacity lam L.val`. -/
theorem subadditive_lim_prcAuxBlockCapacity (lam : ℝ≥0) :
    (subadditive_prcAuxBlockCapacity lam).lim = prcCapacity lam := by
  rw [subadditive_lim_eq_iInf (subadditive_prcAuxBlockCapacity lam) (bddBelow_prcAuxCapacity lam),
    prcCapacity_def]
  simp_rw [prcAuxCapacity_def]

/-- **Fekete limit theorem for PRC capacity (Section V, line 451)**:
$$\lim_{N \to \infty} C_{\lambda, N} =
  \lim_{N \to \infty} \frac{1}{N} \sup_{P(X^N)} I(X^N; Y^{N'}) = C_\lambda.$$ -/
theorem tendsto_prcBlockCapacityRate (lam : ℝ≥0) :
    Tendsto (fun N : ℕ ↦ prcBlockCapacityRate lam N) atTop (𝓝 (prcCapacity lam)) := by
  have hlim := (subadditive_prcAuxBlockCapacity lam).tendsto_lim (bddBelow_prcAuxCapacity lam)
  rw [subadditive_lim_prcAuxBlockCapacity lam] at hlim
  simpa only [prcBlockCapacityRate_def, prcAuxCapacity_def] using hlim

/-- For every positive block length `0 < L`, the auxiliary block capacity rate `prcAuxCapacity lam
(L * Q)` along block multiples $N = L Q$ converges to `prcCapacity lam` as $Q \to \infty$. -/
theorem tendsto_prcAuxCapacity_mul (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) :
    Tendsto (fun Q : ℕ ↦ prcAuxCapacity lam (L * Q)) atTop (𝓝 (prcCapacity lam)) := by
  have hmul : Tendsto (fun Q : ℕ ↦ L * Q) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun Q hQ ↦ le_trans hQ (Nat.le_mul_of_pos_left Q hL)⟩
  simpa only [Function.comp_def, prcBlockCapacityRate_def] using
    (tendsto_prcBlockCapacityRate lam).comp hmul

end FeketeCapacityLimit

/-! ### Part 2: Multi-Block Output Entropy Subadditivity and Asymptotic Eq. `\eqref{LB2}` -/

section MultiBlockOutputEntropyRate

private lemma summable_toReal_pmf {α : Type*} (μ : PMF α) :
    Summable fun a : α ↦ (μ a).toReal :=
  ENNReal.summable_toReal (f := fun a : α ↦ μ a) (by simp [μ.tsum_coe])

private lemma toReal_pmf_le_one {α : Type*} (μ : PMF α) (a : α) :
    (μ a).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one a)

/-- Deterministic post-processing cannot increase countable base-$2$ Shannon entropy: for any
`μ : PMF α` with summable Shannon entropy series and any map `f : α → β`,
$H_2(f_\# \mu) \le H_2(\mu)$. -/
theorem countablePMFEntropyBase2_map_le {α β : Type*} (μ : PMF α) (f : α → β)
    (hμ : Summable fun a : α ↦ Real.negMulLog (μ a).toReal) :
    countablePMFEntropyBase2 (μ.map f) ≤ countablePMFEntropyBase2 μ := by
  let g : α → β × α := fun a ↦ (f a, a)
  have hg_inj : Function.Injective g := fun _ _ h ↦ (Prod.mk.inj h).2
  have hQ_ent : Summable fun z : β × α ↦ Real.negMulLog ((μ.map g) z).toReal :=
    summable_negMulLog_map_of_injective μ hg_inj hμ
  have hfst : (μ.map g).map Prod.fst = μ.map f := by rw [PMF.map_comp]; rfl
  calc countablePMFEntropyBase2 (μ.map f)
      = countablePMFEntropyBase2 ((μ.map g).map Prod.fst) := by rw [hfst]
    _ ≤ countablePMFEntropyBase2 (μ.map g) :=
        countablePMFEntropyBase2_map_fst_le (μ.map g) hQ_ent
    _ = countablePMFEntropyBase2 μ :=
        countablePMFEntropyBase2_map_of_injective μ hg_inj

private lemma pmf_prod_eq_bind {α₁ α₂ : Type*} (p₁ : PMF α₁) (p₂ : PMF α₂) :
    p₁.prod p₂ = p₁.bind fun a₁ ↦ p₂.map fun a₂ ↦ (a₁, a₂) := by
  classical
  ext ⟨a₁, a₂⟩
  rw [PMF.prod_apply, PMF.bind_apply, tsum_eq_single a₁]
  · rw [PMF.map_apply, tsum_eq_single a₂]
    · simp
    · intro a₂' ha₂'; simp [ha₂'.symm]
  · intro a₁' ha₁'
    have h0 : p₂.map (fun a₂' ↦ (a₁', a₂')) (a₁, a₂) = 0 := by
      rw [PMF.map_apply]
      have hne : ∀ a₂' : α₂, (a₁, a₂) ≠ (a₁', a₂') := fun _ h ↦ ha₁' (Prod.mk.inj h).1.symm
      simp [hne]
    rw [h0, mul_zero]

private lemma pmf_prod_map_append (μ₁ μ₂ : PMF (List Bool)) :
    (μ₁.prod μ₂).map (fun y : List Bool × List Bool ↦ y.1 ++ y.2) =
      μ₁.bind fun y₁ ↦ μ₂.map fun y₂ ↦ y₁ ++ y₂ := by
  rw [pmf_prod_eq_bind, PMF.map_bind]
  simp_rw [PMF.map_comp]
  rfl

private lemma pmf_prod_pure_nil_map_append (μ : PMF (List Bool)) :
    (μ.prod (PMF.pure ([] : List Bool))).map (fun y : List Bool × List Bool ↦ y.1 ++ y.2) = μ := by
  rw [pmf_prod_map_append]
  simp_rw [PMF.pure_map, List.append_nil]
  exact PMF.bind_pure μ

private lemma pmf_prod_map_append_assoc (μ₁ μ₂ μ₃ : PMF (List Bool)) :
    (((μ₁.prod μ₂).map (fun y : List Bool × List Bool ↦ y.1 ++ y.2)).prod μ₃).map
        (fun y : List Bool × List Bool ↦ y.1 ++ y.2) =
      (μ₁.prod ((μ₂.prod μ₃).map (fun y : List Bool × List Bool ↦ y.1 ++ y.2))).map
        (fun y : List Bool × List Bool ↦ y.1 ++ y.2) := by
  simp_rw [pmf_prod_map_append, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp,
    Function.comp_def, List.append_assoc]

private lemma prcBlockChannel_eq_pure_nil_of_zero (lam : ℝ≥0) {k : ℕ} (hk : k = 0)
    (x : Fin k → Bool) :
    prcBlockChannel lam k x = PMF.pure [] := by
  subst hk
  rw [prcBlockChannel_apply]
  have hrep : prcRepeatWord 0 x = fun _ ↦ ([] : List Bool) := funext fun r ↦ by
    rw [← List.length_eq_zero_iff, length_prcRepeatWord]; simp
  rw [hrep]
  exact PMF.map_const (prcPatternPMF lam 0) []

private lemma prcMultiBlockOutputPMF_zero (lam : ℝ≥0) (L : ℕ) (p : PMF (Fin L → Bool)) :
    prcMultiBlockOutputPMF lam L p 0 = PMF.pure [] := by
  change channelOutputPMF (prcRepeatedInputPMF L p 0) (prcBlockChannel lam (L * 0)) = PMF.pure []
  rw [channelOutputPMF_def]
  have h1 : prcBlockChannel lam (L * 0) = fun _ ↦ PMF.pure [] :=
    funext fun x ↦ prcBlockChannel_eq_pure_nil_of_zero lam (Nat.mul_zero L) x
  rw [h1, PMF.bind_const]

private lemma prcMultiBlockOutputPMF_succ (lam : ℝ≥0) (L : ℕ) (p : PMF (Fin L → Bool)) (Q : ℕ) :
    prcMultiBlockOutputPMF lam L p (Q + 1) =
      ((prcMultiBlockOutputPMF lam L p Q).prod
        (channelOutputPMF p (prcBlockChannel lam L))).map
          (fun y : List Bool × List Bool ↦ y.1 ++ y.2) := by
  change channelOutputPMF
      (((prcRepeatedInputPMF L p Q).prod p).map (Fin.appendEquiv (α := Bool) (L * Q) L))
      (prcBlockChannel lam (L * (Q + 1))) =
    ((channelOutputPMF (prcRepeatedInputPMF L p Q) (prcBlockChannel lam (L * Q))).prod
      (channelOutputPMF p (prcBlockChannel lam L))).map
        (fun y : List Bool × List Bool ↦ y.1 ++ y.2)
  rw [channelOutputPMF_def, PMF.bind_map]
  have hchan : (prcBlockChannel lam (L * (Q + 1)) ∘
      Fin.appendEquiv (α := Bool) (L * Q) L) =
      fun x : (Fin (L * Q) → Bool) × (Fin L → Bool) ↦
        (channelProd (prcBlockChannel lam (L * Q)) (prcBlockChannel lam L) x).map
          (fun y : List Bool × List Bool ↦ y.1 ++ y.2) :=
    funext fun ⟨x₁, x₂⟩ ↦ prcBlockChannel_fin_append lam (L * Q) L x₁ x₂
  rw [hchan, ← PMF.map_bind, ← channelOutputPMF_def, channelOutputPMF_prod_channelProd_eq]

/-- **Multi-block output concatenation identity**: for any block counts $Q_1, Q_2 \in \mathbb{N}$,
the $(Q_1 + Q_2)$-block output distribution under repeated input `p` is the list-concatenation
pushforward of the independent product of the $Q_1$-block and $Q_2$-block output distributions. -/
theorem prcMultiBlockOutputPMF_add (lam : ℝ≥0) (L : ℕ) (p : PMF (Fin L → Bool)) (Q₁ Q₂ : ℕ) :
    prcMultiBlockOutputPMF lam L p (Q₁ + Q₂) =
      ((prcMultiBlockOutputPMF lam L p Q₁).prod (prcMultiBlockOutputPMF lam L p Q₂)).map
        (fun y : List Bool × List Bool ↦ y.1 ++ y.2) := by
  induction Q₂ with
  | zero =>
    rw [Nat.add_zero, prcMultiBlockOutputPMF_zero, pmf_prod_pure_nil_map_append]
  | succ Q₂ ih =>
    rw [← Nat.add_assoc, prcMultiBlockOutputPMF_succ, ih, prcMultiBlockOutputPMF_succ,
      pmf_prod_map_append_assoc]

/-- **Subadditivity of multi-block output Shannon entropy (Section V)**: for any single-block
input distribution `p : PMF (Fin L → Bool)`, the sequence $Q \mapsto H(Y^{(L Q)'})$ is subadditive.
-/
theorem subadditive_prcMultiBlockOutputEntropy (lam : ℝ≥0) (L : ℕ) (p : PMF (Fin L → Bool)) :
    Subadditive (fun Q : ℕ ↦ countablePMFEntropyBase2 (prcMultiBlockOutputPMF lam L p Q)) := by
  intro Q₁ Q₂
  dsimp only
  rw [prcMultiBlockOutputPMF_add]
  have hprod : Summable fun z : List Bool × List Bool ↦
      Real.negMulLog
        (((prcMultiBlockOutputPMF lam L p Q₁).prod (prcMultiBlockOutputPMF lam L p Q₂)) z).toReal :=
    summable_negMulLog_prod _ _
      (summable_negMulLog_prcMultiBlockOutputPMF lam L p Q₁)
      (summable_negMulLog_prcMultiBlockOutputPMF lam L p Q₂)
  refine (countablePMFEntropyBase2_map_le _ _ hprod).trans_eq ?_
  exact countablePMFEntropyBase2_prod _ _
    (summable_negMulLog_prcMultiBlockOutputPMF lam L p Q₁)
    (summable_negMulLog_prcMultiBlockOutputPMF lam L p Q₂)

/-- The asymptotic per-bit multi-block output entropy rate
$$\lim_{N \to \infty} \frac{1}{N} H(Y^{N'}) =
  \frac{1}{L} \inf_{Q \ge 1} \frac{1}{Q} H(Y^{(L Q)'})$$
under repeated single-block input distribution `p : PMF (Fin L → Bool)` (Section V, Eq.
`\eqref{LB2}`, line 495). -/
def prcOutputEntropyRate (lam : ℝ≥0) (L : ℕ) (p : PMF (Fin L → Bool)) : ℝ :=
  (⨅ Q : ℕ+, countablePMFEntropyBase2 (prcMultiBlockOutputPMF lam L p Q.val) / (Q.val : ℝ)) /
    (L : ℝ)

/-- Definitional unfolding of `prcOutputEntropyRate`. -/
lemma prcOutputEntropyRate_def (lam : ℝ≥0) (L : ℕ) (p : PMF (Fin L → Bool)) :
    prcOutputEntropyRate lam L p =
      (⨅ Q : ℕ+, countablePMFEntropyBase2 (prcMultiBlockOutputPMF lam L p Q.val) / (Q.val : ℝ)) /
        (L : ℝ) := rfl

/-- **Fekete convergence of the multi-block output entropy rate (Section V, Eq. `\eqref{LB2}`,
line 495)**: for every positive block length `0 < L`,
$$\lim_{Q \to \infty} \frac{1}{L Q} H(Y^{(L Q)'}) = \mathrm{prcOutputEntropyRate}(\lambda, L, p).$$
-/
theorem tendsto_prcMultiBlockOutputEntropyRate (lam : ℝ≥0) {L : ℕ} (_hL : 0 < L)
    (p : PMF (Fin L → Bool)) :
    Tendsto
      (fun Q : ℕ ↦ countablePMFEntropyBase2 (prcMultiBlockOutputPMF lam L p Q) / ((L * Q : ℕ) : ℝ))
      atTop (𝓝 (prcOutputEntropyRate lam L p)) := by
  let u : ℕ → ℝ := fun Q ↦ countablePMFEntropyBase2 (prcMultiBlockOutputPMF lam L p Q)
  have hu : Subadditive u := subadditive_prcMultiBlockOutputEntropy lam L p
  have hbdd : BddBelow (Set.range fun Q : ℕ ↦ u Q / (Q : ℝ)) :=
    ⟨0, by rintro _ ⟨Q, rfl⟩
           exact div_nonneg (countablePMFEntropyBase2_nonneg _) (Nat.cast_nonneg Q)⟩
  have hlim : Tendsto (fun Q : ℕ ↦ u Q / (Q : ℝ)) atTop
      (𝓝 (⨅ Q : ℕ+, u Q.val / (Q.val : ℝ))) := by
    simpa only [subadditive_lim_eq_iInf hu hbdd] using hu.tendsto_lim hbdd
  have hdiv := hlim.div_const (L : ℝ)
  rw [← prcOutputEntropyRate_def] at hdiv
  refine hdiv.congr fun Q ↦ ?_
  dsimp [u]
  rw [div_div, mul_comm (Q : ℝ) (L : ℝ), ← Nat.cast_mul]

/-- **Section V, line 501 asymptotic rate inequality**: for every positive block length `0 < L`
and single-block input distribution `p : PMF (Fin L → Bool)`,
$$\frac{1}{L} H(Y_i \mid V_i) \le \mathrm{prcOutputEntropyRate}(\lambda, L, p).$$ -/
theorem prcOutputEntropyRate_ge_condEntropy (lam : ℝ≥0) {L : ℕ} (hL : 0 < L)
    (p : PMF (Fin L → Bool)) :
    prcSingleBlockCondEntropyGivenLength lam L p / (L : ℝ) ≤
      prcOutputEntropyRate lam L p := by
  rw [prcOutputEntropyRate_def]
  refine div_le_div_of_nonneg_right (le_ciInf fun Q : ℕ+ ↦ ?_) (Nat.cast_pos.mpr hL).le
  rw [le_div_iff₀ (Nat.cast_pos.mpr Q.pos), mul_comm]
  exact prcMultiBlockOutputEntropy_ge_mul_condEntropy lam L p Q.val

/-- **Asymptotic Section V Eq. `\eqref{LB2}` for an arbitrary repeated input distribution `p`**:
for any positive block length `0 < L` and `p : PMF (Fin L → Bool)`,
$$\frac{1}{L} I(p, \mathrm{PRC}_L) + \mathrm{prcOutputEntropyRate}(\lambda, L, p) -
  \frac{1}{L}\left(H(V_i) + \sum_{v=0}^\infty P(V_i = v) H(Y_i \mid V_i = v)\right) \le
  C_\lambda.$$ -/
theorem prcCapacity_ge_add_outputEntropyRate_sub_condEntropy (lam : ℝ≥0) {L : ℕ} (hL : 0 < L)
    (p : PMF (Fin L → Bool)) :
    countableChannelMutualInfo p (prcBlockChannel lam L) / (L : ℝ) +
        prcOutputEntropyRate lam L p -
        (poissonEntropyBase2 ((L : ℝ≥0) * lam) +
          prcSingleBlockCondEntropyGivenLength lam L p) / (L : ℝ) ≤
      prcCapacity lam := by
  have hlhs : Tendsto (fun Q : ℕ ↦
      countableChannelMutualInfo p (prcBlockChannel lam L) / (L : ℝ) +
        countablePMFEntropyBase2 (prcMultiBlockOutputPMF lam L p Q) / ((L * Q : ℕ) : ℝ) -
        (poissonEntropyBase2 ((L : ℝ≥0) * lam) +
          prcSingleBlockCondEntropyGivenLength lam L p) / (L : ℝ))
      atTop
      (𝓝 (countableChannelMutualInfo p (prcBlockChannel lam L) / (L : ℝ) +
        prcOutputEntropyRate lam L p -
        (poissonEntropyBase2 ((L : ℝ≥0) * lam) +
          prcSingleBlockCondEntropyGivenLength lam L p) / (L : ℝ))) :=
    (tendsto_const_nhds.add (tendsto_prcMultiBlockOutputEntropyRate lam hL p)).sub
      tendsto_const_nhds
  refine le_of_tendsto_of_tendsto' hlhs (tendsto_prcAuxCapacity_mul lam hL) fun Q ↦ ?_
  rcases eq_or_ne Q 0 with rfl | hQ0
  · simp only [Nat.mul_zero, Nat.cast_zero, div_zero, add_zero]
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hmi_le : countableChannelMutualInfo p (prcBlockChannel lam L) ≤
        poissonEntropyBase2 ((L : ℝ≥0) * lam) +
          prcSingleBlockCondEntropyGivenLength lam L p := by
      rw [← prcSingleBlockCondEntropyGivenLength_eq_sub lam L p,
        countableChannelMutualInfo_eq_entropy_sub p (prcBlockChannel lam L)
          (summable_negMulLog_prcOutputPMF lam L p)
          (fun x ↦ by
            simpa only [channelOutputPMF_pure] using
              summable_negMulLog_prcOutputPMF lam L (PMF.pure x))]
      have hcond_nn : 0 ≤ ∑ x : Fin L → Bool, (p x).toReal *
          ((∑' y : List Bool, Real.negMulLog (prcBlockChannel lam L x y).toReal) / Real.log 2) :=
        Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (div_nonneg (tsum_nonneg fun y ↦ Real.negMulLog_nonneg ENNReal.toReal_nonneg
            (toReal_pmf_le_one (prcBlockChannel lam L x) y)) hlog2.le)
      rw [countablePMFEntropyBase2_def]
      simp_rw [tsum_div_const]
      linarith
    have hsub_nonpos : (countableChannelMutualInfo p (prcBlockChannel lam L) -
        (poissonEntropyBase2 ((L : ℝ≥0) * lam) +
          prcSingleBlockCondEntropyGivenLength lam L p)) / (L : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmi_le) (Nat.cast_pos.mpr hL).le
    rw [sub_div] at hsub_nonpos
    exact hsub_nonpos.trans (prcAuxCapacity_nonneg lam 0)
  · exact prcAuxCapacity_mul_ge_add_outputEntropy_sub_condEntropy lam hL (Nat.pos_of_ne_zero hQ0) p

/-- **Asymptotic Section V Eq. `\eqref{LB2}` at a capacity-achieving input distribution
$P_1^*(X^L)$**: for any positive block length `0 < L` and any input distribution
`p' : PMF (Fin L → Bool)` achieving `prcAuxBlockCapacity lam L`,
$$C_V(L) + \mathrm{prcOutputEntropyRate}(\lambda, L, p') -
  \frac{1}{L}\left(H(V_i) + \sum_{v=0}^\infty P(V_i = v) H(Y_i \mid V_i = v)\right) \le
  C_\lambda.$$ -/
theorem prcCapacity_ge_add_outputEntropyRate_sub_condEntropy_at_input (lam : ℝ≥0) {L : ℕ}
    (hL : 0 < L) (p' : PMF (Fin L → Bool))
    (hp' : prcAuxBlockCapacity lam L ≤ countableChannelMutualInfo p' (prcBlockChannel lam L)) :
    prcAuxCapacity lam L + prcOutputEntropyRate lam L p' -
        (poissonEntropyBase2 ((L : ℝ≥0) * lam) +
          prcSingleBlockCondEntropyGivenLength lam L p') / (L : ℝ) ≤
      prcCapacity lam := by
  have h1 := prcCapacity_ge_add_outputEntropyRate_sub_condEntropy lam hL p'
  have h2 : prcAuxCapacity lam L ≤
      countableChannelMutualInfo p' (prcBlockChannel lam L) / (L : ℝ) := by
    rw [prcAuxCapacity_def]
    exact div_le_div_of_nonneg_right hp' (Nat.cast_pos.mpr hL).le
  linarith

/-- **Existence of a capacity-achieving single-block input distribution $P_1^*(X^L)$ satisfying
the asymptotic Section V lower bound Eq. `\eqref{LB2}` (lines 491–499)**. -/
theorem exists_maximizing_input_prcCapacity_ge_LB2 (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) :
    ∃ p' : PMF (Fin L → Bool),
      countableChannelMutualInfo p' (prcBlockChannel lam L) = prcAuxBlockCapacity lam L ∧
        prcAuxCapacity lam L + prcOutputEntropyRate lam L p' -
          (poissonEntropyBase2 ((L : ℝ≥0) * lam) +
            prcSingleBlockCondEntropyGivenLength lam L p') / (L : ℝ) ≤
          prcCapacity lam := by
  obtain ⟨p', hp'⟩ := exists_isMaxOn_prcBlockMutualInfo lam L
  exact ⟨p', hp', prcCapacity_ge_add_outputEntropyRate_sub_condEntropy_at_input lam hL p' hp'.ge⟩

end MultiBlockOutputEntropyRate

/-! ### Part 3: Concrete Counterexample Disproving Literal Section IV Eq. `\eqref{new3}` -/

section LiteralEqNew3Counterexample

/-- For every positive block length `0 < L`, the per-bit auxiliary capacity satisfies
$C_V \le 1$. -/
theorem prcAuxCapacity_le_one (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) :
    prcAuxCapacity lam L ≤ 1 := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hblock : prcAuxBlockCapacity lam L ≤ (L : ℝ) := by
    rw [prcAuxBlockCapacity_def]
    refine csSup_le ⟨countableChannelMutualInfo (PMF.uniformFintype (Fin L → Bool))
      (prcBlockChannel lam L), ⟨PMF.uniformFintype (Fin L → Bool), rfl⟩⟩ ?_
    rintro _ ⟨p, rfl⟩
    exact prcBlockMutualInfo_le L p (prcBlockChannel lam L)
  rw [prcAuxCapacity_def]
  exact (div_le_div_of_nonneg_right hblock hL_pos.le).trans_eq (div_self hL_pos.ne')

private def fin2BoolEquiv : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun x := (x 0, x 1)
  invFun p := ![p.1, p.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

private def fin2NatEquiv : (Fin 2 → ℕ) ≃ ℕ × ℕ where
  toFun r := (r 0, r 1)
  invFun p := ![p.1, p.2]
  left_inv r := by funext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

private def prcClassify : List Bool → Fin 5
  | [] => 4
  | false :: xs => if true ∈ xs then 2 else 0
  | true :: xs => if false ∈ xs then 3 else 1

private lemma prcRepeatWord_two (x : Fin 2 → Bool) (r : Fin 2 → ℕ) :
    prcRepeatWord 2 x r = List.replicate (r 0) (x 0) ++ List.replicate (r 1) (x 1) := by
  simp [prcRepeatWord_def, List.finRange_succ, List.finRange_zero]

private lemma prcClassify_const (b : Bool) (a c : ℕ) :
    prcClassify (List.replicate a b ++ List.replicate c b) =
      if a = 0 ∧ c = 0 then 4 else if b then 1 else 0 := by
  rw [← List.replicate_add]
  cases h : a + c with
  | zero =>
    have ha : a = 0 := by omega
    have hc : c = 0 := by omega
    simp [ha, hc, prcClassify]
  | succ _ =>
    have hne : ¬ (a = 0 ∧ c = 0) := by omega
    cases b <;> simp [hne, List.replicate_succ, prcClassify]

private lemma prcClassify_ft (a c : ℕ) :
    prcClassify (List.replicate a false ++ List.replicate c true) =
      if a = 0 then (if c = 0 then 4 else 1) else (if c = 0 then 0 else 2) := by
  cases a <;> cases c <;> simp [List.replicate_succ, prcClassify]

private lemma prcClassify_tf (a c : ℕ) :
    prcClassify (List.replicate a true ++ List.replicate c false) =
      if a = 0 then (if c = 0 then 4 else 0) else (if c = 0 then 1 else 3) := by
  cases a <;> cases c <;> simp [List.replicate_succ, prcClassify]

private lemma toReal_map_prcPatternPMF_two (lam : ℝ≥0) (g : ℕ → ℕ → Fin 5) (k : Fin 5)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hiff : ∀ a b : ℕ, k = g a b ↔ P a ∧ Q b) :
    (((prcPatternPMF lam 2).map (fun r ↦ g (r 0) (r 1))) k).toReal =
      (∑' a : ℕ, if P a then (poissonPMF lam a).toReal else 0) *
        (∑' b : ℕ, if Q b then (poissonPMF lam b).toReal else 0) := by
  have hP_sum : Summable fun a : ℕ ↦ if P a then (poissonPMF lam a).toReal else 0 :=
    Summable.of_nonneg_of_le (fun a ↦ by split_ifs <;> positivity)
      (fun a ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
      (summable_toReal_pmf (poissonPMF lam))
  have hQ_sum : Summable fun b : ℕ ↦ if Q b then (poissonPMF lam b).toReal else 0 :=
    Summable.of_nonneg_of_le (fun b ↦ by split_ifs <;> positivity)
      (fun b ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
      (summable_toReal_pmf (poissonPMF lam))
  have hprod_sum : Summable fun p : ℕ × ℕ ↦
      (if P p.1 then (poissonPMF lam p.1).toReal else 0) *
        (if Q p.2 then (poissonPMF lam p.2).toReal else 0) :=
    Summable.mul_of_nonneg hP_sum hQ_sum
      (fun a ↦ by dsimp; split_ifs <;> positivity) (fun b ↦ by dsimp; split_ifs <;> positivity)
  rw [PMF.map_apply, ENNReal.tsum_toReal_eq fun r ↦ by
    split_ifs <;> [exact (prcPatternPMF lam 2).apply_ne_top r; exact ENNReal.zero_ne_top]]
  have hpt : ∀ r : Fin 2 → ℕ,
      (@ite ℝ≥0∞ (k = g (r 0) (r 1)) (Classical.propDecidable _)
        (prcPatternPMF lam 2 r) 0).toReal =
      (if P (r 0) then (poissonPMF lam (r 0)).toReal else 0) *
        (if Q (r 1) then (poissonPMF lam (r 1)).toReal else 0) := fun r ↦ by
    by_cases hk : k = g (r 0) (r 1)
    · obtain ⟨hP0, hQ1⟩ := (hiff (r 0) (r 1)).mp hk
      have hite : (@ite ℝ≥0∞ (k = g (r 0) (r 1)) (Classical.propDecidable _)
          (prcPatternPMF lam 2 r) 0) = prcPatternPMF lam 2 r := by
        convert ite_eq_left_iff.mpr fun h ↦ absurd hk h
      rw [hite, prcPatternPMF_apply, Fin.prod_univ_two, ENNReal.toReal_mul]
      simp [hP0, hQ1]
    · have hnot : ¬ (P (r 0) ∧ Q (r 1)) := fun h ↦ hk ((hiff (r 0) (r 1)).mpr h)
      have hite : (@ite ℝ≥0∞ (k = g (r 0) (r 1)) (Classical.propDecidable _)
          (prcPatternPMF lam 2 r) 0) = 0 := by
        convert ite_eq_right_iff.mpr fun h ↦ absurd h hk
      rw [hite, ENNReal.toReal_zero, not_and_or] at *
      rcases hnot with h | h <;> simp [h]
  rw [tsum_congr hpt]
  have hswap : (∑' r : Fin 2 → ℕ,
      (if P (r 0) then (poissonPMF lam (r 0)).toReal else 0) *
        (if Q (r 1) then (poissonPMF lam (r 1)).toReal else 0)) =
      ∑' p : ℕ × ℕ,
        (if P p.1 then (poissonPMF lam p.1).toReal else 0) *
          (if Q p.2 then (poissonPMF lam p.2).toReal else 0) :=
    fin2NatEquiv.tsum_eq fun p : ℕ × ℕ ↦
      (if P p.1 then (poissonPMF lam p.1).toReal else 0) *
        (if Q p.2 then (poissonPMF lam p.2).toReal else 0)
  rw [hswap]
  exact (Summable.tsum_mul_tsum hP_sum hQ_sum hprod_sum).symm

private lemma tsum_poissonPMF_eq_zero (lam : ℝ≥0) :
    (∑' a : ℕ, if a = 0 then (poissonPMF lam a).toReal else 0) = Real.exp (-(lam : ℝ)) := by
  rw [tsum_eq_single 0 (fun a ha ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ha),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), toReal_poissonPMF_apply]
  simp

private lemma tsum_poissonPMF_ne_zero (lam : ℝ≥0) :
    (∑' a : ℕ, if a ≠ 0 then (poissonPMF lam a).toReal else 0) = 1 - Real.exp (-(lam : ℝ)) := by
  have h0 : Summable fun a : ℕ ↦ if a = 0 then (poissonPMF lam a).toReal else 0 :=
    Summable.of_nonneg_of_le (fun a ↦ by split_ifs <;> positivity)
      (fun a ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
      (summable_toReal_pmf (poissonPMF lam))
  have h1 : Summable fun a : ℕ ↦ if a ≠ 0 then (poissonPMF lam a).toReal else 0 :=
    Summable.of_nonneg_of_le (fun a ↦ by split_ifs <;> positivity)
      (fun a ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
      (summable_toReal_pmf (poissonPMF lam))
  have hadd : (fun a : ℕ ↦
      (if a = 0 then (poissonPMF lam a).toReal else 0) +
        (if a ≠ 0 then (poissonPMF lam a).toReal else 0)) =
      fun a : ℕ ↦ (poissonPMF lam a).toReal := funext fun a ↦ by
    by_cases ha : a = 0 <;> simp [ha]
  have htot : (∑' a : ℕ, (poissonPMF lam a).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun a ↦ (poissonPMF lam).apply_ne_top a),
      (poissonPMF lam).tsum_coe, ENNReal.toReal_one]
  have hsum := h0.tsum_add h1
  rw [hadd, htot, tsum_poissonPMF_eq_zero] at hsum
  linarith

private def prcClassifiedChannel (lam : ℝ≥0) : DiscreteChannel (Fin 2 → Bool) (Fin 5) :=
  fun x ↦ (prcBlockChannel lam 2 x).map prcClassify

private lemma prcClassifiedChannel_entry (lam : ℝ≥0) (x : Fin 2 → Bool)
    (g : ℕ → ℕ → Fin 5) (hfn : ∀ r, prcClassify (prcRepeatWord 2 x r) = g (r 0) (r 1))
    (k : Fin 5) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hiff : ∀ a b : ℕ, k = g a b ↔ P a ∧ Q b) :
    (prcClassifiedChannel lam x k).toReal =
      (∑' a : ℕ, if P a then (poissonPMF lam a).toReal else 0) *
        (∑' b : ℕ, if Q b then (poissonPMF lam b).toReal else 0) := by
  rw [prcClassifiedChannel, prcBlockChannel_apply, PMF.map_comp,
    show (prcClassify ∘ prcRepeatWord 2 x) = fun r ↦ g (r 0) (r 1) from funext hfn]
  exact toReal_map_prcPatternPMF_two lam g k P Q hiff

private lemma prcClassifiedChannel_entry_zero (lam : ℝ≥0) (x : Fin 2 → Bool)
    (g : ℕ → ℕ → Fin 5) (hfn : ∀ r, prcClassify (prcRepeatWord 2 x r) = g (r 0) (r 1))
    (k : Fin 5) (hne : ∀ a b : ℕ, k ≠ g a b) :
    (prcClassifiedChannel lam x k).toReal = 0 := by
  rw [prcClassifiedChannel_entry lam x g hfn k (fun _ ↦ False) (fun _ ↦ False)
    (fun a b ↦ ⟨fun h ↦ absurd h (hne a b), fun h ↦ h.1.elim⟩)]
  simp

private lemma prcClassifiedChannel_entry_four (lam : ℝ≥0) (x : Fin 2 → Bool)
    (g : ℕ → ℕ → Fin 5) (hfn : ∀ r, prcClassify (prcRepeatWord 2 x r) = g (r 0) (r 1))
    (hiff : ∀ a b : ℕ, (4 : Fin 5) = g a b ↔ a = 0 ∧ b = 0) :
    (prcClassifiedChannel lam x 4).toReal = Real.exp (-(lam : ℝ)) ^ 2 := by
  rw [prcClassifiedChannel_entry lam x g hfn 4 (· = 0) (· = 0) hiff,
    tsum_poissonPMF_eq_zero, sq]

private lemma sum_fin5_toReal_pmf (μ : PMF (Fin 5)) :
    (μ 0).toReal + (μ 1).toReal + (μ 2).toReal + (μ 3).toReal + (μ 4).toReal = 1 := by
  have h : (∑ k : Fin 5, (μ k).toReal) = 1 := by
    rw [← tsum_fintype (L := SummationFilter.unconditional _),
      ← ENNReal.tsum_toReal_eq (fun k ↦ μ.apply_ne_top k), μ.tsum_coe, ENNReal.toReal_one]
  rw [Fin.sum_univ_five] at h
  linarith

private lemma prcClassifiedChannel_vals (lam : ℝ≥0) :
    let q := Real.exp (-(lam : ℝ))
    (prcClassifiedChannel lam ![false, false] 0).toReal = 1 - q ^ 2 ∧
    (prcClassifiedChannel lam ![false, false] 1).toReal = 0 ∧
    (prcClassifiedChannel lam ![false, false] 2).toReal = 0 ∧
    (prcClassifiedChannel lam ![false, false] 3).toReal = 0 ∧
    (prcClassifiedChannel lam ![true, true] 0).toReal = 0 ∧
    (prcClassifiedChannel lam ![true, true] 1).toReal = 1 - q ^ 2 ∧
    (prcClassifiedChannel lam ![true, true] 2).toReal = 0 ∧
    (prcClassifiedChannel lam ![true, true] 3).toReal = 0 ∧
    (prcClassifiedChannel lam ![false, true] 0).toReal = q * (1 - q) ∧
    (prcClassifiedChannel lam ![false, true] 1).toReal = q * (1 - q) ∧
    (prcClassifiedChannel lam ![false, true] 2).toReal = (1 - q) ^ 2 ∧
    (prcClassifiedChannel lam ![false, true] 3).toReal = 0 ∧
    (prcClassifiedChannel lam ![true, false] 0).toReal = q * (1 - q) ∧
    (prcClassifiedChannel lam ![true, false] 1).toReal = q * (1 - q) ∧
    (prcClassifiedChannel lam ![true, false] 2).toReal = 0 ∧
    (prcClassifiedChannel lam ![true, false] 3).toReal = (1 - q) ^ 2 := by
  intro q
  let g_ff : ℕ → ℕ → Fin 5 := fun a b ↦ if a = 0 ∧ b = 0 then 4 else 0
  let g_tt : ℕ → ℕ → Fin 5 := fun a b ↦ if a = 0 ∧ b = 0 then 4 else 1
  let g_ft : ℕ → ℕ → Fin 5 := fun a b ↦
    if a = 0 then (if b = 0 then 4 else 1) else (if b = 0 then 0 else 2)
  let g_tf : ℕ → ℕ → Fin 5 := fun a b ↦
    if a = 0 then (if b = 0 then 4 else 0) else (if b = 0 then 1 else 3)
  have hff_fn : ∀ r, prcClassify (prcRepeatWord 2 ![false, false] r) = g_ff (r 0) (r 1) :=
    fun r ↦ by simpa [g_ff] using prcRepeatWord_two ![false, false] r ▸
      prcClassify_const false (r 0) (r 1)
  have htt_fn : ∀ r, prcClassify (prcRepeatWord 2 ![true, true] r) = g_tt (r 0) (r 1) :=
    fun r ↦ by simpa [g_tt] using prcRepeatWord_two ![true, true] r ▸
      prcClassify_const true (r 0) (r 1)
  have hft_fn : ∀ r, prcClassify (prcRepeatWord 2 ![false, true] r) = g_ft (r 0) (r 1) :=
    fun r ↦ prcRepeatWord_two ![false, true] r ▸ prcClassify_ft (r 0) (r 1)
  have htf_fn : ∀ r, prcClassify (prcRepeatWord 2 ![true, false] r) = g_tf (r 0) (r 1) :=
    fun r ↦ prcRepeatWord_two ![true, false] r ▸ prcClassify_tf (r 0) (r 1)
  have hff1 : (prcClassifiedChannel lam ![false, false] 1).toReal = 0 :=
    prcClassifiedChannel_entry_zero lam ![false, false] g_ff hff_fn 1
      fun a b ↦ by dsimp [g_ff]; split_ifs <;> decide
  have hff2 : (prcClassifiedChannel lam ![false, false] 2).toReal = 0 :=
    prcClassifiedChannel_entry_zero lam ![false, false] g_ff hff_fn 2
      fun a b ↦ by dsimp [g_ff]; split_ifs <;> decide
  have hff3 : (prcClassifiedChannel lam ![false, false] 3).toReal = 0 :=
    prcClassifiedChannel_entry_zero lam ![false, false] g_ff hff_fn 3
      fun a b ↦ by dsimp [g_ff]; split_ifs <;> decide
  have hff4 : (prcClassifiedChannel lam ![false, false] 4).toReal = q ^ 2 :=
    prcClassifiedChannel_entry_four lam ![false, false] g_ff hff_fn
      fun a b ↦ by dsimp [g_ff]; split_ifs with h <;> simp [h]
  have hff0 : (prcClassifiedChannel lam ![false, false] 0).toReal = 1 - q ^ 2 := by
    linarith [sum_fin5_toReal_pmf (prcClassifiedChannel lam ![false, false])]
  have htt0 : (prcClassifiedChannel lam ![true, true] 0).toReal = 0 :=
    prcClassifiedChannel_entry_zero lam ![true, true] g_tt htt_fn 0
      fun a b ↦ by dsimp [g_tt]; split_ifs <;> decide
  have htt2 : (prcClassifiedChannel lam ![true, true] 2).toReal = 0 :=
    prcClassifiedChannel_entry_zero lam ![true, true] g_tt htt_fn 2
      fun a b ↦ by dsimp [g_tt]; split_ifs <;> decide
  have htt3 : (prcClassifiedChannel lam ![true, true] 3).toReal = 0 :=
    prcClassifiedChannel_entry_zero lam ![true, true] g_tt htt_fn 3
      fun a b ↦ by dsimp [g_tt]; split_ifs <;> decide
  have htt4 : (prcClassifiedChannel lam ![true, true] 4).toReal = q ^ 2 :=
    prcClassifiedChannel_entry_four lam ![true, true] g_tt htt_fn
      fun a b ↦ by dsimp [g_tt]; split_ifs with h <;> simp [h]
  have htt1 : (prcClassifiedChannel lam ![true, true] 1).toReal = 1 - q ^ 2 := by
    linarith [sum_fin5_toReal_pmf (prcClassifiedChannel lam ![true, true])]
  have hft0 : (prcClassifiedChannel lam ![false, true] 0).toReal = q * (1 - q) := by
    rw [prcClassifiedChannel_entry lam ![false, true] g_ft hft_fn 0 (· ≠ 0) (· = 0)
      (fun a b ↦ by dsimp [g_ft]; split_ifs with ha hb hb <;> simp [ha, hb]),
      tsum_poissonPMF_ne_zero, tsum_poissonPMF_eq_zero, mul_comm]
  have hft1 : (prcClassifiedChannel lam ![false, true] 1).toReal = q * (1 - q) := by
    rw [prcClassifiedChannel_entry lam ![false, true] g_ft hft_fn 1 (· = 0) (· ≠ 0)
      (fun a b ↦ by dsimp [g_ft]; split_ifs with ha hb hb <;> simp [ha, hb]),
      tsum_poissonPMF_eq_zero, tsum_poissonPMF_ne_zero]
  have hft3 : (prcClassifiedChannel lam ![false, true] 3).toReal = 0 :=
    prcClassifiedChannel_entry_zero lam ![false, true] g_ft hft_fn 3
      fun a b ↦ by dsimp [g_ft]; split_ifs <;> decide
  have hft4 : (prcClassifiedChannel lam ![false, true] 4).toReal = q ^ 2 :=
    prcClassifiedChannel_entry_four lam ![false, true] g_ft hft_fn
      fun a b ↦ by dsimp [g_ft]; split_ifs with ha hb hb <;> simp [ha, hb]
  have hft2 : (prcClassifiedChannel lam ![false, true] 2).toReal = (1 - q) ^ 2 := by
    linarith [sum_fin5_toReal_pmf (prcClassifiedChannel lam ![false, true])]
  have htf0 : (prcClassifiedChannel lam ![true, false] 0).toReal = q * (1 - q) := by
    rw [prcClassifiedChannel_entry lam ![true, false] g_tf htf_fn 0 (· = 0) (· ≠ 0)
      (fun a b ↦ by dsimp [g_tf]; split_ifs with ha hb hb <;> simp [ha, hb]),
      tsum_poissonPMF_eq_zero, tsum_poissonPMF_ne_zero]
  have htf1 : (prcClassifiedChannel lam ![true, false] 1).toReal = q * (1 - q) := by
    rw [prcClassifiedChannel_entry lam ![true, false] g_tf htf_fn 1 (· ≠ 0) (· = 0)
      (fun a b ↦ by dsimp [g_tf]; split_ifs with ha hb hb <;> simp [ha, hb]),
      tsum_poissonPMF_ne_zero, tsum_poissonPMF_eq_zero, mul_comm]
  have htf2 : (prcClassifiedChannel lam ![true, false] 2).toReal = 0 :=
    prcClassifiedChannel_entry_zero lam ![true, false] g_tf htf_fn 2
      fun a b ↦ by dsimp [g_tf]; split_ifs <;> decide
  have htf4 : (prcClassifiedChannel lam ![true, false] 4).toReal = q ^ 2 :=
    prcClassifiedChannel_entry_four lam ![true, false] g_tf htf_fn
      fun a b ↦ by dsimp [g_tf]; split_ifs with ha hb hb <;> simp [ha, hb]
  have htf3 : (prcClassifiedChannel lam ![true, false] 3).toReal = (1 - q) ^ 2 := by
    linarith [sum_fin5_toReal_pmf (prcClassifiedChannel lam ![true, false])]
  exact ⟨hff0, hff1, hff2, hff3, htt0, htt1, htt2, htt3,
    hft0, hft1, hft2, hft3, htf0, htf1, htf2, htf3⟩

private lemma sum_fin2_bool_eq (f : (Fin 2 → Bool) → ℝ) :
    (∑ x : Fin 2 → Bool, f x) =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  rw [← fin2BoolEquiv.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool]
  change f ![true, true] + f ![true, false] + (f ![false, true] + f ![false, false]) = _
  ring

private lemma uniformFintype_fin2_bool_toReal (x : Fin 2 → Bool) :
    (PMF.uniformFintype (Fin 2 → Bool) x).toReal = 1 / 4 := by
  rw [PMF.uniformFintype_apply]; norm_num

private lemma logb_major_ge_one (q : ℝ) (hq_pos : 0 < q) (hq_lt : q < 1 / 20) :
    (1 : ℝ) ≤ Real.logb 2 ((1 - q ^ 2) / ((1 / 4 : ℝ) * (1 - q) * (1 + 3 * q))) := by
  have h1q_pos : 0 < 1 - q := by linarith
  have h13q_pos : 0 < 1 + 3 * q := by positivity
  have hden_pos : 0 < (1 / 4 : ℝ) * (1 - q) * (1 + 3 * q) := by positivity
  have hgt2 : (2 : ℝ) ≤ (1 - q ^ 2) / ((1 / 4 : ℝ) * (1 - q) * (1 + 3 * q)) := by
    rw [le_div_iff₀ hden_pos]
    have hdiff : (1 - q ^ 2) - 2 * ((1 / 4 : ℝ) * (1 - q) * (1 + 3 * q)) =
        (1 / 2 : ℝ) * (1 - q) * (1 - q) := by ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * (1 - q) * (1 - q) := by positivity
    linarith
  calc (1 : ℝ)
      = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 ((1 - q ^ 2) / ((1 / 4 : ℝ) * (1 - q) * (1 + 3 * q))) :=
        (Real.logb_le_logb (b := 2) (by norm_num) (by norm_num) (by positivity)).mpr hgt2

private lemma logb_minor_ge_neg_six (q : ℝ) (hq_pos : 0 < q) (hq_lt : q < 1 / 20)
    (hlogq : (-6 : ℝ) ≤ Real.logb 2 q) :
    (-6 : ℝ) ≤ Real.logb 2 (q * (1 - q) / ((1 / 4 : ℝ) * (1 - q) * (1 + 3 * q))) := by
  have h1q_pos : 0 < 1 - q := by linarith
  have h13q_pos : 0 < 1 + 3 * q := by positivity
  have hden_pos : 0 < (1 / 4 : ℝ) * (1 - q) * (1 + 3 * q) := by positivity
  have hle : q ≤ q * (1 - q) / ((1 / 4 : ℝ) * (1 - q) * (1 + 3 * q)) := by
    rw [le_div_iff₀ hden_pos]
    have hdiff : q * (1 - q) - q * ((1 / 4 : ℝ) * (1 - q) * (1 + 3 * q)) =
        (3 / 4 : ℝ) * q * (1 - q) * (1 - q) := by ring
    have hnn : 0 ≤ (3 / 4 : ℝ) * q * (1 - q) * (1 - q) := by positivity
    linarith
  exact hlogq.trans
    ((Real.logb_le_logb (b := 2) (by norm_num) hq_pos (by positivity)).mpr hle)

private lemma outputInfoTerm_major_class_ge (W : DiscreteChannel (Fin 2 → Bool) (Fin 5))
    (k : Fin 5) (q : ℝ) (hq_pos : 0 < q) (hq_lt : q < 1 / 20) (hlogq : (-6 : ℝ) ≤ Real.logb 2 q)
    {x_maj x_zero x_min1 x_min2 : Fin 2 → Bool}
    (hsum : ∀ f : (Fin 2 → Bool) → ℝ,
      (∑ x : Fin 2 → Bool, f x) = f x_maj + f x_zero + f x_min1 + f x_min2)
    (hmaj : (W x_maj k).toReal = 1 - q ^ 2)
    (hzero : (W x_zero k).toReal = 0)
    (hmin1 : (W x_min1 k).toReal = q * (1 - q))
    (hmin2 : (W x_min2 k).toReal = q * (1 - q)) :
    (1 / 4 : ℝ) * (1 - q ^ 2) - 3 * q * (1 - q) ≤
      outputInfoTerm (PMF.uniformFintype (Fin 2 → Bool)) W k := by
  set p := PMF.uniformFintype (Fin 2 → Bool)
  have hout : (channelOutputPMF p W k).toReal = (1 / 4 : ℝ) * (1 - q) * (1 + 3 * q) := by
    rw [toReal_channelOutputPMF_apply, hsum]
    simp only [p, uniformFintype_fin2_bool_toReal, hmaj, hzero, hmin1, hmin2]
    ring
  rw [outputInfoTerm_eq_sum_logb, hsum]
  simp only [p, uniformFintype_fin2_bool_toReal, hmaj, hzero, hmin1, hmin2, hout, mul_zero,
    zero_mul, add_zero]
  have h1q_pos : 0 < 1 - q := by linarith
  have hmaj_nn : 0 ≤ (1 / 4 : ℝ) * (1 - q ^ 2) := by
    have hfac : (1 - q ^ 2) = (1 - q) * (1 + q) := by ring
    rw [hfac]
    positivity
  have hmin_nn : 0 ≤ (1 / 4 : ℝ) * (q * (1 - q)) := by positivity
  have h1 := mul_le_mul_of_nonneg_left (logb_major_ge_one q hq_pos hq_lt) hmaj_nn
  have h2 := mul_le_mul_of_nonneg_left (logb_minor_ge_neg_six q hq_pos hq_lt hlogq) hmin_nn
  linarith

private lemma outputInfoTerm_unique_class_eq (W : DiscreteChannel (Fin 2 → Bool) (Fin 5))
    (k : Fin 5) (q : ℝ) (hq_lt : q < 1 / 20)
    {x_uniq x_z1 x_z2 x_z3 : Fin 2 → Bool}
    (hsum : ∀ f : (Fin 2 → Bool) → ℝ,
      (∑ x : Fin 2 → Bool, f x) = f x_uniq + f x_z1 + f x_z2 + f x_z3)
    (huniq : (W x_uniq k).toReal = (1 - q) ^ 2)
    (hz1 : (W x_z1 k).toReal = 0)
    (hz2 : (W x_z2 k).toReal = 0)
    (hz3 : (W x_z3 k).toReal = 0) :
    outputInfoTerm (PMF.uniformFintype (Fin 2 → Bool)) W k = (1 / 2 : ℝ) * (1 - q) ^ 2 := by
  set p := PMF.uniformFintype (Fin 2 → Bool)
  have hout : (channelOutputPMF p W k).toReal = (1 / 4 : ℝ) * (1 - q) ^ 2 := by
    rw [toReal_channelOutputPMF_apply, hsum]
    simp only [p, uniformFintype_fin2_bool_toReal, huniq, hz1, hz2, hz3]
    ring
  rw [outputInfoTerm_eq_sum_logb, hsum]
  simp only [p, uniformFintype_fin2_bool_toReal, huniq, hz1, hz2, hz3, hout, mul_zero,
    zero_mul, add_zero]
  have h1q_ne : (1 - q) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  have hratio : (1 - q) ^ 2 / ((1 / 4 : ℝ) * (1 - q) ^ 2) = 2 ^ (2 : ℕ) := by
    rw [div_eq_iff (mul_ne_zero (by norm_num) h1q_ne)]
    ring
  rw [hratio, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  ring

private lemma classifiedMutualInfo_gt_one (W : DiscreteChannel (Fin 2 → Bool) (Fin 5))
    (q : ℝ) (hq_pos : 0 < q) (hq_lt : q < 1 / 20) (hlogq : (-6 : ℝ) ≤ Real.logb 2 q)
    (hff0 : (W ![false, false] 0).toReal = 1 - q ^ 2)
    (hff1 : (W ![false, false] 1).toReal = 0)
    (hff2 : (W ![false, false] 2).toReal = 0)
    (hff3 : (W ![false, false] 3).toReal = 0)
    (htt0 : (W ![true, true] 0).toReal = 0)
    (htt1 : (W ![true, true] 1).toReal = 1 - q ^ 2)
    (htt2 : (W ![true, true] 2).toReal = 0)
    (htt3 : (W ![true, true] 3).toReal = 0)
    (hft0 : (W ![false, true] 0).toReal = q * (1 - q))
    (hft1 : (W ![false, true] 1).toReal = q * (1 - q))
    (hft2 : (W ![false, true] 2).toReal = (1 - q) ^ 2)
    (hft3 : (W ![false, true] 3).toReal = 0)
    (htf0 : (W ![true, false] 0).toReal = q * (1 - q))
    (htf1 : (W ![true, false] 1).toReal = q * (1 - q))
    (htf2 : (W ![true, false] 2).toReal = 0)
    (htf3 : (W ![true, false] 3).toReal = (1 - q) ^ 2) :
    1 < countableChannelMutualInfo (PMF.uniformFintype (Fin 2 → Bool)) W := by
  set p := PMF.uniformFintype (Fin 2 → Bool)
  have hsum_0 : ∀ f : (Fin 2 → Bool) → ℝ,
      (∑ x, f x) = f ![false, false] + f ![true, true] + f ![false, true] + f ![true, false] :=
    fun f ↦ by rw [sum_fin2_bool_eq]; ring
  have hsum_1 : ∀ f : (Fin 2 → Bool) → ℝ,
      (∑ x, f x) = f ![true, true] + f ![false, false] + f ![false, true] + f ![true, false] :=
    fun f ↦ by rw [sum_fin2_bool_eq]; ring
  have hsum_2 : ∀ f : (Fin 2 → Bool) → ℝ,
      (∑ x, f x) = f ![false, true] + f ![false, false] + f ![true, true] + f ![true, false] :=
    fun f ↦ by rw [sum_fin2_bool_eq]; ring
  have hsum_3 : ∀ f : (Fin 2 → Bool) → ℝ,
      (∑ x, f x) = f ![true, false] + f ![false, false] + f ![true, true] + f ![false, true] :=
    fun f ↦ by rw [sum_fin2_bool_eq]; ring
  have ht0 := outputInfoTerm_major_class_ge W 0 q hq_pos hq_lt hlogq hsum_0 hff0 htt0 hft0 htf0
  have ht1 := outputInfoTerm_major_class_ge W 1 q hq_pos hq_lt hlogq hsum_1 htt1 hff1 hft1 htf1
  have ht2 := outputInfoTerm_unique_class_eq W 2 q hq_lt hsum_2 hft2 hff2 htt2 htf2
  have ht3 := outputInfoTerm_unique_class_eq W 3 q hq_lt hsum_3 htf3 hff3 htt3 hft3
  have ht4 : 0 ≤ outputInfoTerm p W 4 := outputInfoTerm_nonneg p W 4
  have hmi : countableChannelMutualInfo p W =
      outputInfoTerm p W 0 + outputInfoTerm p W 1 + outputInfoTerm p W 2 +
        outputInfoTerm p W 3 + outputInfoTerm p W 4 := by
    rw [countableChannelMutualInfo_def, tsum_fintype (L := SummationFilter.unconditional _),
      Fin.sum_univ_five]
  have hsum_eq : 2 * ((1 / 4 : ℝ) * (1 - q ^ 2) - 3 * q * (1 - q)) +
      (1 / 2 : ℝ) * (1 - q) ^ 2 + (1 / 2 : ℝ) * (1 - q) ^ 2 =
      (1 - q) * ((3 / 2 : ℝ) - (13 / 2 : ℝ) * q) := by ring
  have h1q : (19 / 20 : ℝ) < 1 - q := by linarith
  have hlin : (47 / 40 : ℝ) < (3 / 2 : ℝ) - (13 / 2 : ℝ) * q := by linarith
  have hpoly : 1 < (1 - q) * ((3 / 2 : ℝ) - (13 / 2 : ℝ) * q) := by nlinarith
  linarith

/-- **Strict lower bound on single-block mutual information for $(\lambda, L) = (4, 2)$**:
under uniform input $P(X^2)$, the $2$-bit Poisson-repeat channel $Ch_4(2)$ satisfies
$$1 < I(P(X^2), Ch_4(2)).$$ -/
theorem one_lt_prcBlockMutualInfo_four_two :
    1 < countableChannelMutualInfo (PMF.uniformFintype (Fin 2 → Bool)) (prcBlockChannel 4 2) := by
  set p := PMF.uniformFintype (Fin 2 → Bool)
  set W_c := prcClassifiedChannel 4
  have hdpi := countableChannelMutualInfo_map_le p (prcBlockChannel 4 2) prcClassify
  set q : ℝ := Real.exp (-4)
  have hq_pos : 0 < q := Real.exp_pos (-4)
  have hq_lt : q < 1 / 20 := by
    have hexp1 : (2.2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp4 : (20 : ℝ) < Real.exp 4 := by
      have h1 : (20 : ℝ) < (2.2 : ℝ) ^ 4 := by norm_num
      have h2 : (2.2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by gcongr
      have h3 : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hinv : (Real.exp 4)⁻¹ < (20 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hexp4
    have hq_eq : q = (Real.exp 4)⁻¹ := by dsimp [q]; rw [Real.exp_neg]
    linarith
  have hlogq : (-6 : ℝ) ≤ Real.logb 2 q := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_q : Real.log q = -4 := by dsimp [q]; exact Real.log_exp (-4)
    rw [Real.logb, hlog_q, le_div_iff₀ hlog2_pos]
    linarith [Real.log_two_gt_d9]
  obtain ⟨hff0, hff1, hff2, hff3, htt0, htt1, htt2, htt3,
    hft0, hft1, hft2, hft3, htf0, htf1, htf2, htf3⟩ := prcClassifiedChannel_vals 4
  have hwc := classifiedMutualInfo_gt_one W_c q hq_pos hq_lt hlogq
    hff0 hff1 hff2 hff3 htt0 htt1 htt2 htt3 hft0 hft1 hft2 hft3 htf0 htf1 htf2 htf3
  exact lt_of_lt_of_le hwc hdpi

private lemma exists_patternConditioned_counterexample
    (E : ℕ → Finset (Fin 2 → ℕ)) (R_m : ℕ → ℕ)
    (hq : ∀ n, 0 < prcEventProb 4 2 (E n))
    (hlen : ∀ n, ∀ r ∈ E n, (∑ i : Fin 2, r i) ≤ R_m n)
    (htend : Tendsto (fun n ↦ prcEventProb 4 2 (E n)) atTop (𝓝 1))
    (hent : Tendsto (fun n ↦ binEntropyBase2 (prcEventProb 4 2 (E n))) atTop (𝓝 0)) :
    ∃ n : ℕ, prcAuxCapacity 4 2 <
      prcEventProb 4 2 (E n) *
        infoCapacity (prcPatternConditionedChannel 4 2 (R_m n) (E n) (hq n) (hlen n)) -
      binEntropyBase2 (prcEventProb 4 2 (E n)) := by
  set p := PMF.uniformFintype (Fin 2 → Bool)
  set I := countableChannelMutualInfo p (prcBlockChannel 4 2)
  have hI : 1 < I := one_lt_prcBlockMutualInfo_four_two
  let g : ℕ → ℝ := fun n ↦
    I - (1 - prcEventProb 4 2 (E n)) * 2 - binEntropyBase2 (prcEventProb 4 2 (E n))
  have hg_tend : Tendsto g atTop (𝓝 I) := by
    have h1 : Tendsto (fun n ↦ I - (1 - prcEventProb 4 2 (E n)) * 2) atTop
        (𝓝 (I - (1 - 1) * 2)) :=
      tendsto_const_nhds.sub ((tendsto_const_nhds.sub htend).mul_const 2)
    have h2 := h1.sub hent
    simpa only [g, sub_self, zero_mul, sub_zero] using h2
  obtain ⟨n, hn⟩ := (hg_tend.eventually (isOpen_Ioi.mem_nhds hI)).exists
  refine ⟨n, ?_⟩
  have hcap : prcAuxCapacity 4 2 ≤ 1 := prcAuxCapacity_le_one 4 (by decide : 0 < 2)
  have hle_mi := prcBlockMutualInfo_le_patternConditioned 4 2 (R_m n) (E n) (hq n) (hlen n) p
  have hle_cap : prcEventProb 4 2 (E n) *
      channelMutualInfo p (prcPatternConditionedChannel 4 2 (R_m n) (E n) (hq n) (hlen n)) ≤
      prcEventProb 4 2 (E n) *
        infoCapacity (prcPatternConditionedChannel 4 2 (R_m n) (E n) (hq n) (hlen n)) :=
    mul_le_mul_of_nonneg_left (channelMutualInfo_le_infoCapacity p _) (hq n).le
  have hgn : g n ≤ prcEventProb 4 2 (E n) *
      infoCapacity (prcPatternConditionedChannel 4 2 (R_m n) (E n) (hq n) (hlen n)) -
      binEntropyBase2 (prcEventProb 4 2 (E n)) := by
    dsimp [g, I]
    norm_num at hle_mi
    linarith
  exact lt_of_le_of_lt hcap (lt_of_lt_of_le hn hgn)

/-- **Concrete counterexample disproving literal Section IV Eq. `\eqref{new3}` (per-bit
conditioning)**: in `Mohammad_ISIT_2023_v13.tex` lines 346–348, Eq. `\eqref{new3}` omits the $1/L$
normalization factor and literally states
$C_V \ge P_s \max_{P(X^L)} I(X^L; Y^{L'} \mid S = 1) - H(S)$.
At $(\lambda, L) = (4, 2)$ under per-bit truncation $r_i \le r_m$, $C_V \le 1$ whereas the unscaled
right-hand side exceeds $1$ for sufficiently large $r_m$. -/
theorem literal_eq_new3_perBit_counterexample :
    ∃ r_m : ℕ, prcAuxCapacity 4 2 <
      (poissonCDF r_m 4) ^ 2 * infoCapacity (prcPerBitTruncatedChannel 4 2 r_m) -
        binEntropyBase2 ((poissonCDF r_m 4) ^ 2) := by
  obtain ⟨r_m, hr_m⟩ := exists_patternConditioned_counterexample
    (prcPerBitFinset 2) (fun n ↦ 2 * n)
    (prcEventProb_perBitFinset_pos 4 2)
    (fun n _ hr ↦ sum_le_of_mem_prcPerBitFinset hr)
    (tendsto_prcPerBitProb_atTop 4 2)
    (tendsto_binEntropyBase2_prcPerBitProb_atTop 4 2)
  refine ⟨r_m, ?_⟩
  rw [← prcPatternPMF_sum_perBitFinset 4 2 r_m, prcPerBitTruncatedChannel_def]
  exact hr_m

/-- **Concrete counterexample disproving literal Section IV Eq. `\eqref{new3}` (combined
per-bit and output-length conditioning)**: at $(\lambda, L) = (4, 2)$ under combined truncation
$r_i \le r_m, \sum_i r_i \le R_m$, there exist $(r_m, R_m)$ such that $C_V$ is strictly less than
the unscaled right-hand side of literal Eq. `\eqref{new3}`. -/
theorem literal_eq_new3_combined_counterexample :
    ∃ (r_m R_m : ℕ), prcAuxCapacity 4 2 <
      prcCombinedProb 4 2 r_m R_m * infoCapacity (prcCombinedTruncatedChannel 4 2 r_m R_m) -
        binEntropyBase2 (prcCombinedProb 4 2 r_m R_m) := by
  obtain ⟨n, hn⟩ := exists_patternConditioned_counterexample
    (fun n ↦ prcCombinedFinset 2 n (2 * n)) (fun n ↦ 2 * n)
    (fun n ↦ prcCombinedProb_pos 4 2 n (2 * n))
    (fun n _ hr ↦ ((mem_prcCombinedFinset_iff 2 n (2 * n) _).mp hr).2)
    (tendsto_prcCombinedProb_atTop 4 2)
    (tendsto_binEntropyBase2_prcCombinedProb_atTop 4 2)
  refine ⟨n, 2 * n, ?_⟩
  rw [prcCombinedProb_def, prcCombinedTruncatedChannel_def]
  exact hn

end LiteralEqNew3Counterexample

end Papers.arxiv_2410_02342
