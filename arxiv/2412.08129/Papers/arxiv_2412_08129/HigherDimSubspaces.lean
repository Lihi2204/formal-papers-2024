module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, V. Lalitha, "An
   Analysis of RPA Decoding of Reed-Muller Codes Over the BSC", arXiv:2412.08129 (v1),
   https://arxiv.org/abs/2412.08129v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2412_08129.FirstOrderFHT
public import Papers.arxiv_2412_08129.SubspaceConcentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Dimensional Subspace Aggregation and Recursive Error Bounds for RPA Decoding

This module formalizes the leaf-to-parent aggregation error analysis, recursive tree good-event
probability lower bounds, and overall block-error upper bounds for Recursive
Projection-Aggregation (RPA) decoding of binary Reed–Muller codes using $k$-dimensional subspaces
over the binary symmetric channel (V. Arvind Rameshwar and V. Lalitha, *An Analysis of RPA
Decoding of Reed-Muller Codes Over the BSC*, `arXiv:2412.08129v1`), proved under standard Lean
axioms.

## Main declarations

* `cParam`, `cParam_pos`: logarithmic Reed–Muller order-growth threshold constant
  $c(p) = \frac{\ln 2}{\ln(1 / (1 - 2p))}$ and its positivity on $(0, 1 / 2)$.
* `goodEventLeafHigh`, `measureReal_goodEventLeafHigh_ge`: leaf-sibling ML good event
  $\mathcal{G}_k$ and its Hoeffding union-bound lower bound.
* `goodEventHigh`, `goodEventHigh_succ`: depth-$(j - 1)$ recursive RPA good event
  $\mathcal{G}_k^{(j)}$.
* `thm_agg_high`, `thm_agg_high_rpaDecode`: single-iteration error upper bound at the parents of
  leaf nodes in the $k$-dimensional projection-aggregation tree.
* `thm_Gr_high`, `eq_G1_high`: recursive lower bound on $\Pr[\mathcal{G}_k^{(j)}]$ for
  $1 \le j \le (r - k - 1) / k$ ($k \ge 2$) and its root-children specialization at $j = 1$.
* `eq_temp_higher`, `thm_rpa_error_high_zero`, `thm_rpa_error_high`: upper bounds on the
  all-zeros decoding error probability and uniform-codeword error probability
  $P_{\mathrm{err}}(\mathrm{RM}(m, r))$ under $k$-dimensional subspace RPA decoding for all
  $k \ge 1$ with $k \mid r - 1$.
* `rpaCodeErrorProb_high_lt_one_witness`: concrete non-vacuity witness on $\mathrm{RM}(32, 5)$
  with $2$-dimensional subspaces and $p = 1 / 10$.

## Source correspondence

* `main-result.tex`: lines 17 (`cParam`, `cParam_pos`) and 67–75
  (`\label{thm:rpa-error-high}`, `thm_rpa_error_high`, `thm_rpa_error_high_zero`).
* `higher-subspaces.tex`: lines 47–52 (`\label{eq:newdeltaprime}`,
  `goodEventLeafHigh`, `measureReal_goodEventLeafHigh_ge`), 114–123 (`\label{thm:agg-high}`,
  `thm_agg_high`, `thm_agg_high_rpaDecode`), 128–151 (`\label{thm:Gr-high}`, `goodEventHigh`,
  `thm_Gr_high`), 153–157 (`\label{eq:G1-high}`, `eq_G1_high`), and 159–173
  (`\label{eq:temp-higher}`, `eq_temp_higher`, `thm_rpa_error_high`).

## Formalization Notes

None in the theorem statements formalized in this module (see `Papers/arxiv_2412_08129/Errata.lean`
for the separate corollary specializing $k = r - 1$ in `higher-subspaces.tex:175-186`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators unitInterval

namespace Papers.arxiv_2412_08129

/-! ### 1. Logarithmic-order growth threshold parameter -/

/-- Logarithmic-order growth threshold parameter $c(p) = \frac{\ln 2}{\ln(1 / (1 - 2p))}$ for a
binary symmetric channel with crossover probability $p$. -/
def cParam (p : ℝ) : ℝ := Real.log 2 / Real.log (1 / (1 - 2 * p))
theorem cParam_def (p : ℝ) : cParam p = Real.log 2 / Real.log (1 / (1 - 2 * p)) := by rfl

/-- Positivity of `cParam p` for crossover probabilities $p \in (0, 1 / 2)$. -/
theorem cParam_pos {p : ℝ} (hp : p ∈ Set.Ioo 0 (1 / 2)) : 0 < cParam p := by
  rw [cParam_def]
  exact div_pos (Real.log_pos one_lt_two)
    (Real.log_pos ((one_lt_div (by linarith [hp.2])).mpr (by linarith [hp.1])))

/-! ### 2. Higher-dimensional good events and leaf-sibling Hoeffding union bound -/

private lemma bscMeasure_real_compl_eq (m : ℕ) (p : unitInterval)
    (A : Set ((Fin m → ZMod 2) → ZMod 2)) :
    (bscMeasure m p).real Aᶜ = 1 - (bscMeasure m p).real A :=
  probReal_compl_eq_one_sub (measurableSet_binaryWord m A)

private lemma measureReal_iteratedProj_eq {m k j : ℕ} (S : SubspacePath m k j) (p : unitInterval)
    (T : Set ((Fin (projDim m k j) → ZMod 2) → ZMod 2)) :
    (bscMeasure m p).real (iteratedProj S ⁻¹' T) =
      (bscMeasure (projDim m k j) (pIterUnit p (k * j))).real T := by
  rw [← map_measureReal_apply Measurable.of_discrete (measurableSet_binaryWord _ T),
    lem_ptree_high S p]

private lemma measureReal_subspaceProj_eq {n k : ℕ} (B : kSubspaces n k) (q : unitInterval)
    (T : Set ((Fin (n - k) → ZMod 2) → ZMod 2)) :
    (bscMeasure n q).real (subspaceProj B ⁻¹' T) =
      (bscMeasure (n - k) (pIterUnit q k)).real T := by
  rw [← map_measureReal_apply Measurable.of_discrete (measurableSet_binaryWord _ T),
    map_subspaceProj_bscMeasure B q]

private lemma measureReal_iUnion_kSubspaces_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d k : ℕ} {G : kSubspaces d k → Set Ω} {C : ℝ} (hB : ∀ B, μ.real (G B) ≤ C) :
    μ.real (⋃ B : kSubspaces d k, G B) ≤ (nSubspaces k d : ℝ) * C := by
  let _ : Fintype (kSubspaces d k) := Fintype.ofFinite (kSubspaces d k)
  refine (measureReal_iUnion_fintype_le G).trans ((Finset.sum_le_sum fun B _ ↦ hB B).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, card_kSubspaces, nsmul_eq_mul]

private lemma cast_nSubspaces_projDim_le (m k j : ℕ) :
    (nSubspaces k (projDim m k j) : ℝ) ≤ nSubspaces k m :=
  Nat.cast_le.mpr (nSubspaces_mono k (by rw [projDim_eq]; exact Nat.sub_le _ _))

private lemma mul_div_sub_k_eq {r k : ℕ} (hk : 1 ≤ k) (hkr : k + 1 ≤ r) (hdvd : k ∣ r - 1) :
    k * ((r - 1 - k) / k) = r - k - 1 ∧ k * (((r - 1 - k) / k) + 1) = r - 1 := by
  obtain ⟨L, hL⟩ := hdvd
  have hkr1 : k ≤ r - 1 := by omega
  have hL1 : 1 ≤ L := by nlinarith
  have ht : (r - 1 - k) / k = L - 1 := by
    rw [hL, show k * L - k = k * (L - 1) by rw [Nat.mul_sub_left_distrib, mul_one],
      Nat.mul_div_right _ hk]
  rw [ht, Nat.sub_add_cancel hL1, Nat.mul_sub_left_distrib, mul_one, ← hL]
  exact ⟨by omega, rfl⟩

/-- Leaf-sibling good event $\mathcal{G}_k$ at a depth-$((r - 1 - k) / k)$ subspace path `S`,
requiring that all $k$-dimensional coset projections of $\mathbf{Y}_{/S}$ decode to $\mathbf{0}$
under `mlDecode`. -/
def goodEventLeafHigh (m r k : ℕ) (S : SubspacePath m k ((r - 1 - k) / k)) :
    Set ((Fin m → ZMod 2) → ZMod 2) :=
  {y | ∀ B : kSubspaces (projDim m k ((r - 1 - k) / k)) k,
    mlDecode (projDim m k ((r - 1 - k) / k) - k) (subspaceProj B (iteratedProj S y)) = 0}

theorem goodEventLeafHigh_def (m r k : ℕ) (S : SubspacePath m k ((r - 1 - k) / k)) :
    goodEventLeafHigh m r k S = {y | ∀ B : kSubspaces (projDim m k ((r - 1 - k) / k)) k,
      mlDecode (projDim m k ((r - 1 - k) / k) - k) (subspaceProj B (iteratedProj S y)) = 0} := by
  rfl

/-- Membership in `goodEventLeafHigh` means every $k$-dimensional leaf projection decodes to
`0`. -/
@[simp] theorem mem_goodEventLeafHigh_iff {m r k : ℕ}
    {S : SubspacePath m k ((r - 1 - k) / k)} {y : (Fin m → ZMod 2) → ZMod 2} :
    y ∈ goodEventLeafHigh m r k S ↔ ∀ B : kSubspaces (projDim m k ((r - 1 - k) / k)) k,
      mlDecode (projDim m k ((r - 1 - k) / k) - k) (subspaceProj B (iteratedProj S y)) = 0 := by
  rfl

/-- Hoeffding union-bound lower bound on the probability of `goodEventLeafHigh` across all
$k$-dimensional leaf projections under a depth-$((r - 1 - k) / k)$ node when
$0 < \varepsilon < \overline{\eta}(p^{(r - 1)})$. -/
theorem measureReal_goodEventLeafHigh_ge {m r k : ℕ} (hk : 1 ≤ k) (hkr : k + 1 ≤ r)
    (hrm : r ≤ m) (hdvd : k ∣ r - 1) (S : SubspacePath m k ((r - 1 - k) / k))
    (p : unitInterval) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < etaBar (pIter (p : ℝ) (r - 1))) :
    (bscMeasure m p).real (goodEventLeafHigh m r k S) ≥
      1 - 16 * (nSubspaces k m : ℝ) * (2 ^ (m - (r - 1)) : ℝ) *
        Real.exp (-2 * (2 ^ (m - (r - 1)) : ℝ) * ε ^ 2 / 8) := by
  have _ := hrm
  let t := (r - 1 - k) / k; let d := projDim m k t
  obtain ⟨_, hkt1⟩ := mul_div_sub_k_eq hk hkr hdvd
  let G (B : kSubspaces d k) := {y | mlDecode (d - k) (subspaceProj B (iteratedProj S y)) = 0}
  have hBc (B : kSubspaces d k) : (bscMeasure m p).real (G B)ᶜ ≤
      16 * (2 ^ (m - (r - 1)) : ℝ) * Real.exp (-2 * (2 ^ (m - (r - 1)) : ℝ) * ε ^ 2 / 8) := by
    let T := {z : (Fin (projDim m k (t + 1)) → ZMod 2) → ZMod 2 |
      mlDecode (projDim m k (t + 1)) z = 0}
    have hε1' : ε < etaBar (pIterUnit p (k * (t + 1)) : ℝ) := by rwa [coe_pIterUnit, hkt1]
    have hge : (bscMeasure m p).real (G B) ≥ 1 - 16 * (2 ^ (m - (r - 1)) : ℝ) *
        Real.exp (-2 * (2 ^ (m - (r - 1)) : ℝ) * ε ^ 2 / 8) := by
      rw [show G B = iteratedProj (S.snoc B) ⁻¹' T from rfl, measureReal_iteratedProj_eq]
      refine (mlDecode_eq_zero_ge_hoeffding (pIterUnit p (k * (t + 1))) hε0 hε1').trans'
        (le_of_eq ?_)
      rw [projDim_eq, hkt1]; ring_nf
    linarith [bscMeasure_real_compl_eq m p (G B)]
  have hcompl : (bscMeasure m p).real (goodEventLeafHigh m r k S)ᶜ ≤
      16 * (nSubspaces k m : ℝ) * (2 ^ (m - (r - 1)) : ℝ) *
        Real.exp (-2 * (2 ^ (m - (r - 1)) : ℝ) * ε ^ 2 / 8) := by
    rw [show (goodEventLeafHigh m r k S)ᶜ = ⋃ B : kSubspaces d k, (G B)ᶜ by
      ext y; simp [goodEventLeafHigh_def, G, t, d]]
    exact (measureReal_iUnion_kSubspaces_le _ hBc).trans
      ((mul_le_mul_of_nonneg_right (cast_nSubspaces_projDim_le m k t) (by positivity)).trans_eq
        (by ring))
  linarith [bscMeasure_real_compl_eq m p (goodEventLeafHigh m r k S)]

/-- Recursive good event $\mathcal{G}_k^{(j)}$ at depth $j - 1$, requiring that for every
$k$-dimensional subspace $B$, `rpaDecode` recovers $\mathbf{0}$ on the child projection
$\mathbf{Y}_{/(S, B)}$. -/
def goodEventHigh (m r k M_iter j : ℕ) (S : SubspacePath m k (j - 1)) :
    Set ((Fin m → ZMod 2) → ZMod 2) :=
  {y | ∀ B : kSubspaces (projDim m k (j - 1)) k,
    rpaDecode (projDim m k (j - 1) - k) (r - k * j) k M_iter
      (subspaceProj B (iteratedProj S y)) = 0}

theorem goodEventHigh_def (m r k M_iter j : ℕ) (S : SubspacePath m k (j - 1)) :
    goodEventHigh m r k M_iter j S = {y | ∀ B : kSubspaces (projDim m k (j - 1)) k,
      rpaDecode (projDim m k (j - 1) - k) (r - k * j) k M_iter
        (subspaceProj B (iteratedProj S y)) = 0} := by rfl

/-- For positive tree levels `j = d + 1`, `goodEventHigh` asks `rpaDecode` to output `0` along
every extended path `S.snoc B`. -/
theorem goodEventHigh_succ (m r k M_iter d : ℕ) (S : SubspacePath m k d) :
    goodEventHigh m r k M_iter (d + 1) S =
      {y | ∀ B : kSubspaces (projDim m k d) k,
        rpaDecode (projDim m k (d + 1)) (r - k * (d + 1)) k M_iter
          (iteratedProj (S.snoc B) y) = 0} := by rfl

/-- Membership in `goodEventHigh` means every child projection at level `j` decodes to `0` under
`rpaDecode`. -/
@[simp] theorem mem_goodEventHigh_iff {m r k M_iter j : ℕ}
    {S : SubspacePath m k (j - 1)} {y : (Fin m → ZMod 2) → ZMod 2} :
    y ∈ goodEventHigh m r k M_iter j S ↔ ∀ B : kSubspaces (projDim m k (j - 1)) k,
      rpaDecode (projDim m k (j - 1) - k) (r - k * j) k M_iter
        (subspaceProj B (iteratedProj S y)) = 0 := by rfl

/-! ### 3. Internal concentration and leaf-parent aggregation helpers -/

private def aggExp (q : ℝ) (n k : ℕ) (ε : ℝ) : ℝ :=
  Real.log ((1 - q) / q) * (2 : ℝ) ^ (-2 * (k : ℤ) - 2) * (2 ^ n : ℝ) * ε ^ 2

private lemma aggExp_mono_dim_anti_prob {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂)
    (hq₂ : q₂ < 1 / 2) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (k : ℕ) (ε : ℝ) :
    aggExp q₂ n₁ k ε ≤ aggExp q₁ n₂ k ε := by
  have hdiv_le : (1 - q₂) / q₂ ≤ (1 - q₁) / q₁ :=
    (div_le_div_iff₀ (by linarith) hq₁).mpr (by nlinarith)
  have hlog₂ : 0 < Real.log ((1 - q₂) / q₂) :=
    Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
  have hlog_le := Real.log_le_log (div_pos (by linarith) (by linarith)) hdiv_le
  dsimp [aggExp]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hlog_le (by positivity))
    (pow_le_pow_right₀ (by norm_num) hn) (by positivity)
    (mul_nonneg (hlog₂.le.trans hlog_le) (by positivity))) (sq_nonneg ε)

private lemma neg_aggExp_leafParent_eq {m r k : ℕ} (hkr : k + 1 ≤ r) (hrm : r ≤ m) (p ε : ℝ) :
    -aggExp (pIter p (r - k - 1)) (m - (r - k - 1)) k ε =
      -Real.log ((1 - pIter p (r - k - 1)) / pIter p (r - k - 1)) *
        (2 : ℝ) ^ (-(r : ℤ) - 1 - (k : ℤ)) * (2 ^ m : ℝ) * ε ^ 2 := by
  have hzpow : (2 : ℝ) ^ (-2 * (k : ℤ) - 2) * (2 ^ (m - (r - k - 1)) : ℝ) =
      (2 : ℝ) ^ (-(r : ℤ) - 1 - (k : ℤ)) * (2 ^ m : ℝ) := by
    rw [← zpow_natCast (2 : ℝ) (m - (r - k - 1)), ← zpow_natCast (2 : ℝ) m,
      ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    congr 1; omega
  dsimp [aggExp]
  linear_combination -Real.log ((1 - pIter p (r - k - 1)) / pIter p (r - k - 1)) * ε ^ 2 * hzpow

private lemma measureReal_aggStep_zero_ne_zero_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {q : unitInterval} (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2)) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1 / 2 - pHat (q : ℝ) k) :
    (bscMeasure n q).real
        {w | aggStep w (0 : kSubspaces n k → (Fin (n - k) → ZMod 2) → ZMod 2) ≠ 0} ≤
      2 * (2 ^ n : ℝ) * Real.exp (-aggExp (q : ℝ) n k ε) := by
  have hsub : {w | aggStep w (0 : kSubspaces n k → (Fin (n - k) → ZMod 2) → ZMod 2) ≠ 0} ⊆
      ⋃ x : Fin n → ZMod 2, {w | ε < |phiBarHigh (k := k) w x - phiBarInftyHigh k (q : ℝ) w x|} :=
    fun w hw ↦ by
      by_contra hgood; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hgood
      exact hw (aggStep_eq_zero_of_forall_phiBarHigh_close hkn rfl hgood hε1)
  have hlog : 0 < Real.log ((1 - (q : ℝ)) / (q : ℝ)) :=
    Real.log_pos ((one_lt_div hq.1).mpr (by linarith [hq.2]))
  have hE_nonneg : 0 ≤ aggExp (q : ℝ) n k ε := by dsimp [aggExp]; positivity
  have hxtail (x : Fin n → ZMod 2) :
      (bscMeasure n q).real {w | ε < |phiBarHigh (k := k) w x - phiBarInftyHigh k (q : ℝ) w x|} ≤
        2 * Real.exp (-aggExp (q : ℝ) n k ε) := by
    refine (measureReal_phiBarHigh_sub_gt_le hk hkn hq x hε0).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) two_pos.le)
    have hdiv : aggExp (q : ℝ) n k ε ≤ aggExp (q : ℝ) n k ε / (1 - 2 * (q : ℝ)) :=
      (le_div_iff₀ (by linarith [hq.2])).mpr (by nlinarith [hq.1])
    have hid : -Real.log ((1 - (q : ℝ)) / (q : ℝ)) *
        ((2 ^ n : ℝ) * ε ^ 2 * (2 : ℝ) ^ (-2 * (k : ℤ) - 2)) / (1 - 2 * (q : ℝ)) =
        -(aggExp (q : ℝ) n k ε / (1 - 2 * (q : ℝ))) := by dsimp [aggExp]; ring
    linarith
  refine ((measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)).trans
    ((Finset.sum_le_sum fun x _ ↦ hxtail x).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; ring

private lemma measureReal_aggStep_anc_ne_zero_le {d n k s' s n_leaf : ℕ} (hk : 1 ≤ k)
    (hkd : k ≤ d) (hnd : n ≤ d) (hs : s' ≤ s) (hsk : s' + k ≤ n_leaf)
    {p : unitInterval} (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2)) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < etaBar (pIter (p : ℝ) n_leaf)) :
    (bscMeasure d (pIterUnit p s')).real
        {w | aggStep w (0 : kSubspaces d k → (Fin (d - k) → ZMod 2) → ZMod 2) ≠ 0} ≤
      2 * (2 ^ d : ℝ) * Real.exp (-aggExp (pIter (p : ℝ) s) n k ε) := by
  have hqs' : (pIterUnit p s' : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := pIter_mem_Ioo hp.1 hp.2 s'
  have hqs := pIter_mem_Ioo hp.1 hp.2 s
  have hε_pHat : ε < 1 / 2 - pHat (pIterUnit p s' : ℝ) k :=
    hε1.trans_le (etaBar_pIter_le_half_sub_pHat hp.1.le hp.2.le hsk)
  refine (measureReal_aggStep_zero_ne_zero_le hk hkd hqs' hε0 hε_pHat).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have hmono := aggExp_mono_dim_anti_prob hqs'.1 (pIter_mono hp.1.le hp.2.le hs) hqs.2 hnd k ε
  rw [coe_pIterUnit] at hmono ⊢; linarith

private lemma two_mul_pow_sub_le_pow {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    2 * (2 ^ (n - k) : ℝ) ≤ (2 ^ n : ℝ) := by
  have : (2 ^ (n - k + 1) : ℝ) ≤ (2 ^ n : ℝ) := pow_le_pow_right₀ (by norm_num) (by omega)
  rwa [pow_succ'] at this

private lemma measureReal_mlDecode_subspaceProj_ne_zero_le_aux {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (s : ℕ) {p : unitInterval} (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (B : kSubspaces n k) {ε c : ℝ} (hε0 : 0 < ε) (hε1 : ε < etaBar (pIter (p : ℝ) (s + k)))
    (hge : c * aggExp (pIter (p : ℝ) s) n k ε ≤
      Real.log ((1 - pIter (p : ℝ) (s + k)) / pIter (p : ℝ) (s + k)) *
        (2 ^ (n - k) : ℝ) * ε ^ 2 / (4 * (1 - 2 * pIter (p : ℝ) (s + k)))) :
    (bscMeasure n (pIterUnit p s)).real {w | mlDecode (n - k) (subspaceProj B w) ≠ 0} ≤
      (2 ^ n : ℝ) * Real.exp (-c * aggExp (pIter (p : ℝ) s) n k ε) := by
  let T : Set ((Fin (n - k) → ZMod 2) → ZMod 2) := {z | mlDecode (n - k) z ≠ 0}
  rw [show {w | mlDecode (n - k) (subspaceProj B w) ≠ 0} = subspaceProj B ⁻¹' T from rfl,
    measureReal_subspaceProj_eq, pIterUnit_add]
  have hq' : (pIterUnit p (s + k) : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := pIter_mem_Ioo hp.1 hp.2 (s + k)
  refine (mlDecode_ne_zero_le_raginskySason (n - k) hq' hε0 hε1).trans
    (mul_le_mul (two_mul_pow_sub_le_pow hk hkn) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (by positivity))
  rw [coe_pIterUnit]
  have hid : -Real.log ((1 - pIter (p : ℝ) (s + k)) / pIter (p : ℝ) (s + k)) *
      (2 ^ (n - k) : ℝ) * ε ^ 2 / (4 * (1 - 2 * pIter (p : ℝ) (s + k))) =
      -(Real.log ((1 - pIter (p : ℝ) (s + k)) / pIter (p : ℝ) (s + k)) *
        (2 ^ (n - k) : ℝ) * ε ^ 2 / (4 * (1 - 2 * pIter (p : ℝ) (s + k)))) := by ring
  linarith

private lemma measureReal_rpaStep_leafParent_ne_zero_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (s M_iter : ℕ) {p : unitInterval} (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2)) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < etaBar (pIter (p : ℝ) (s + k))) :
    (bscMeasure n (pIterUnit p s)).real {w | rpaStep n (k + 1) k M_iter w ≠ 0} ≤
      (2 + (nSubspaces k n : ℝ)) * (2 ^ n : ℝ) * Real.exp (-aggExp (pIter (p : ℝ) s) n k ε) := by
  have hsub : {w | rpaStep n (k + 1) k M_iter w ≠ 0} ⊆
      {w | aggStep w (0 : kSubspaces n k → (Fin (n - k) → ZMod 2) → ZMod 2) ≠ 0} ∪
        ⋃ B : kSubspaces n k, {w | mlDecode (n - k) (subspaceProj B w) ≠ 0} := by
    intro w hw; by_contra hgood
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_not] at hgood
    refine hw ?_
    rw [rpaStep_def, show (fun B : kSubspaces n k ↦
        if k = 0 ∨ k + 1 ≤ k + 1 then mlDecode (n - k) (subspaceProj B w)
        else rpaDecode (n - k) (k + 1 - k) k M_iter (subspaceProj B w)) = 0 from by
      funext B; simp [hgood.2 B]]
    exact hgood.1
  have hagg_le := measureReal_aggStep_anc_ne_zero_le hk hkn le_rfl le_rfl le_rfl hp hε0 hε1
  have hleaf (B : kSubspaces n k) :
      (bscMeasure n (pIterUnit p s)).real {w | mlDecode (n - k) (subspaceProj B w) ≠ 0} ≤
        (2 ^ n : ℝ) * Real.exp (-aggExp (pIter (p : ℝ) s) n k ε) := by
    simpa using measureReal_mlDecode_subspaceProj_ne_zero_le_aux (c := 1) hk hkn s hp B hε0 hε1
      (by simpa [aggExp] using fht_raginskySason_exp_ge hkn s hp ε)
  exact (((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    (add_le_add hagg_le (measureReal_iUnion_kSubspaces_le _ hleaf))).trans_eq (by ring)

private lemma rpaDecode_eq_zero_of_aggStep_and_children {d r' k M_iter : ℕ} (hk : 1 ≤ k)
    (hr' : k + 1 < r') (hM : 1 ≤ M_iter) {w : (Fin d → ZMod 2) → ZMod 2}
    (hagg : aggStep w (0 : kSubspaces d k → (Fin (d - k) → ZMod 2) → ZMod 2) = 0)
    (hrec : ∀ B : kSubspaces d k, rpaDecode (d - k) (r' - k) k M_iter (subspaceProj B w) = 0) :
    rpaDecode d r' k M_iter w = 0 := by
  refine rpaDecode_eq_zero_of_first_step hM ?_
  have hk0 : ¬ (k = 0 ∨ r' ≤ k + 1) := by omega
  rw [rpaStep_def, show (fun B : kSubspaces d k ↦
      if k = 0 ∨ r' ≤ k + 1 then mlDecode (d - k) (subspaceProj B w)
      else rpaDecode (d - k) (r' - k) k M_iter (subspaceProj B w)) = 0 from by
    funext B; simp only [hk0, ↓reduceIte]; exact hrec B]
  exact hagg

/-! ### 4. Single-iteration leaf-parent aggregation bound -/

/-- Upper bound on the single-iteration RPA failure probability at a depth-$((r - 1 - k) / k)$
parent of leaf nodes in the $k$-dimensional projection-aggregation tree ($1 \le k$,
$k \mid r - 1$). -/
theorem thm_agg_high {m r k : ℕ} (hk : 1 ≤ k) (hkr : k + 1 ≤ r) (hrm : r ≤ m)
    (hdvd : k ∣ r - 1) (M_iter : ℕ) (S : SubspacePath m k ((r - 1 - k) / k))
    (p : unitInterval) (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < etaBar (pIter (p : ℝ) (r - 1))) :
    1 - (bscMeasure m p).real
        {y | rpaStep (projDim m k ((r - 1 - k) / k)) (k + 1) k M_iter (iteratedProj S y) = 0} ≤
      32 * (nSubspaces k m : ℝ) * ((2 ^ (m - (r - k - 1)) : ℝ) ^ 2) *
        Real.exp (-Real.log ((1 - pIter (p : ℝ) (r - k - 1)) / pIter (p : ℝ) (r - k - 1)) *
          (2 : ℝ) ^ (-2 * (k : ℤ) - 2) * (2 ^ (m - (r - k - 1)) : ℝ) * ε ^ 2) := by
  let t := (r - 1 - k) / k; let n := projDim m k t
  obtain ⟨hkt, _⟩ := mul_div_sub_k_eq hk hkr hdvd
  have hn_eq : n = m - (r - k - 1) := by dsimp [n]; rw [projDim_eq, hkt]
  let A : Set ((Fin m → ZMod 2) → ZMod 2) := {y | rpaStep n (k + 1) k M_iter (iteratedProj S y) = 0}
  let T : Set ((Fin n → ZMod 2) → ZMod 2) := {w | rpaStep n (k + 1) k M_iter w ≠ 0}
  have hAc : (bscMeasure m p).real Aᶜ = (bscMeasure n (pIterUnit p (r - k - 1))).real T := by
    rw [show Aᶜ = iteratedProj S ⁻¹' T from rfl, measureReal_iteratedProj_eq, hkt]
  have hε1' : ε < etaBar (pIter (p : ℝ) ((r - k - 1) + k)) := by
    rwa [show (r - k - 1) + k = r - 1 by omega]
  have hstep := measureReal_rpaStep_leafParent_ne_zero_le hk (by omega : k ≤ n) (r - k - 1)
    M_iter hp hε0 hε1'
  have hsub_pos : (1 : ℝ) ≤ (nSubspaces k m : ℝ) := by exact_mod_cast nSubspaces_pos (by omega)
  have hsub_mono : (nSubspaces k n : ℝ) ≤ (nSubspaces k m : ℝ) := cast_nSubspaces_projDim_le m k t
  have h2n_ge : (1 : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hpref : (2 + (nSubspaces k n : ℝ)) * (2 ^ n : ℝ) ≤
      32 * (nSubspaces k m : ℝ) * ((2 ^ n : ℝ) ^ 2) :=
    mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)
  have hAc_le : (bscMeasure m p).real Aᶜ ≤
      32 * (nSubspaces k m : ℝ) * ((2 ^ (m - (r - k - 1)) : ℝ) ^ 2) *
        Real.exp (-Real.log ((1 - pIter (p : ℝ) (r - k - 1)) / pIter (p : ℝ) (r - k - 1)) *
          (2 : ℝ) ^ (-2 * (k : ℤ) - 2) * (2 ^ (m - (r - k - 1)) : ℝ) * ε ^ 2) := by
    rw [hAc]; refine hstep.trans ?_
    rw [show -Real.log ((1 - pIter (p : ℝ) (r - k - 1)) / pIter (p : ℝ) (r - k - 1)) *
        (2 : ℝ) ^ (-2 * (k : ℤ) - 2) * (2 ^ (m - (r - k - 1)) : ℝ) * ε ^ 2 =
        -aggExp (pIter (p : ℝ) (r - k - 1)) n k ε by rw [← hn_eq]; dsimp [aggExp]; ring, ← hn_eq]
    exact mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le
  change 1 - (bscMeasure m p).real A ≤ _
  linarith [bscMeasure_real_compl_eq m p A]

/-- Full `rpaDecode` counterpart of `thm_agg_high` at a depth-$((r - 1 - k) / k)$ parent of leaf
nodes when $1 \le M_{\mathrm{iter}}$. -/
theorem thm_agg_high_rpaDecode {m r k M_iter : ℕ} (hk : 1 ≤ k) (hkr : k + 1 ≤ r) (hrm : r ≤ m)
    (hdvd : k ∣ r - 1) (hM : 1 ≤ M_iter) (S : SubspacePath m k ((r - 1 - k) / k))
    (p : unitInterval) (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < etaBar (pIter (p : ℝ) (r - 1))) :
    1 - (bscMeasure m p).real
        {y | rpaDecode (projDim m k ((r - 1 - k) / k)) (k + 1) k M_iter (iteratedProj S y) = 0} ≤
      32 * (nSubspaces k m : ℝ) * ((2 ^ (m - (r - k - 1)) : ℝ) ^ 2) *
        Real.exp (-Real.log ((1 - pIter (p : ℝ) (r - k - 1)) / pIter (p : ℝ) (r - k - 1)) *
          (2 : ℝ) ^ (-2 * (k : ℤ) - 2) * (2 ^ (m - (r - k - 1)) : ℝ) * ε ^ 2) := by
  have hmono : (bscMeasure m p).real
      {y | rpaStep (projDim m k ((r - 1 - k) / k)) (k + 1) k M_iter (iteratedProj S y) = 0} ≤
      (bscMeasure m p).real
        {y | rpaDecode (projDim m k ((r - 1 - k) / k)) (k + 1) k M_iter (iteratedProj S y) = 0} :=
    measureReal_mono fun _ hy ↦ rpaDecode_eq_zero_of_first_step hM hy
  linarith [thm_agg_high hk hkr hrm hdvd M_iter S p hp hε0 hε1]

/-! ### 5. Recursive good-event lower bound across projection-aggregation tree levels -/

private lemma goodEventHigh_compl_base_le {m r k M_iter : ℕ} (hk : 2 ≤ k)
    (hkr : 2 * k + 1 ≤ r) (hrm : r ≤ m) (hdvd : k ∣ r - 1) (hM : 1 ≤ M_iter)
    (S : SubspacePath m k ((r - k - 1) / k - 1)) (p : unitInterval)
    (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < etaBar (pIter (p : ℝ) (r - 1))) :
    (bscMeasure m p).real (goodEventHigh m r k M_iter ((r - k - 1) / k) S)ᶜ ≤
      32 * (nSubspaces k m : ℝ) * ((2 ^ (m - (r - k - 1)) : ℝ) ^ 2) *
        Real.exp (-aggExp (pIter (p : ℝ) (r - k - 1)) (m - (r - k - 1)) k ε) := by
  let t := (r - k - 1) / k; let n := m - (r - k - 1)
  let E := aggExp (pIter (p : ℝ) (r - k - 1)) n k ε
  let Bnd := 32 * (nSubspaces k m : ℝ) * ((2 ^ n : ℝ) ^ 2) * Real.exp (-E)
  rcases le_or_gt 1 Bnd with h1 | hlt1
  · have hle1 : (bscMeasure m p).real (goodEventHigh m r k M_iter t S)ᶜ ≤ 1 := by
      linarith [bscMeasure_real_compl_eq m p (goodEventHigh m r k M_iter t S),
        measureReal_nonneg (μ := bscMeasure m p) (s := goodEventHigh m r k M_iter t S)]
    exact hle1.trans h1
  · have ht1 : 1 ≤ t := Nat.div_pos (by omega) (by omega)
    have hkt : k * t = r - k - 1 := by
      rw [show t = (r - 1 - k) / k by dsimp [t]; rw [show r - k - 1 = r - 1 - k by omega]]
      exact (mul_div_sub_k_eq (by omega) (by omega) hdvd).1
    let d₀ := projDim m k (t - 1)
    have h2n_ge : (1 : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have hprod_lt1 : (nSubspaces k m : ℝ) * Real.exp (-E) ≤ 1 := by
      have hsq : (1 : ℝ) ≤ 32 * ((2 ^ n : ℝ) ^ 2) := by nlinarith
      have hnonneg : 0 ≤ (nSubspaces k m : ℝ) * Real.exp (-E) := by positivity
      exact (show (nSubspaces k m : ℝ) * Real.exp (-E) ≤ Bnd by dsimp [Bnd]; nlinarith).trans
        hlt1.le
    have hchild (B : kSubspaces d₀ k) : (bscMeasure m p).real
        {y | rpaDecode (d₀ - k) (r - k * t) k M_iter (subspaceProj B (iteratedProj S y)) ≠ 0} ≤
        3 * (2 ^ n : ℝ) * Real.exp (-E) := by
      let S' : SubspacePath m k ((t - 1) + 1) := S.snoc B
      let d₁ := projDim m k ((t - 1) + 1)
      have hd₁ : d₁ = n := by
        change projDim m k ((t - 1) + 1) = n; rw [Nat.sub_add_cancel ht1, projDim_eq, hkt]
      have hk_d₁ : k ≤ d₁ := by omega
      have hkt' : k * ((t - 1) + 1) = r - k - 1 := by rw [Nat.sub_add_cancel ht1, hkt]
      let T : Set ((Fin d₁ → ZMod 2) → ZMod 2) := {w | rpaDecode d₁ (r - k * t) k M_iter w ≠ 0}
      rw [show {y | rpaDecode (d₀ - k) (r - k * t) k M_iter
        (subspaceProj B (iteratedProj S y)) ≠ 0} = iteratedProj S' ⁻¹' T from rfl,
        measureReal_iteratedProj_eq, hkt']
      have hsub : T ⊆ {w | aggStep w (0 : kSubspaces d₁ k → (Fin (d₁ - k) → ZMod 2) → ZMod 2) ≠ 0}
          ∪ ⋃ B' : kSubspaces d₁ k, {w | mlDecode (d₁ - k) (subspaceProj B' w) ≠ 0} := by
        intro w hw; by_contra hgood
        simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
          not_not] at hgood
        refine hw (rpaDecode_eq_zero_of_first_step hM ?_)
        rw [show r - k * t = k + 1 by omega, rpaStep_def, show (fun B' : kSubspaces d₁ k ↦
            if k = 0 ∨ k + 1 ≤ k + 1 then mlDecode (d₁ - k) (subspaceProj B' w)
            else rpaDecode (d₁ - k) (k + 1 - k) k M_iter (subspaceProj B' w)) = 0 from by
          funext B'; simp [hgood.2 B']]
        exact hgood.1
      have hε1' : ε < etaBar (pIter (p : ℝ) ((r - k - 1) + k)) := by
        rwa [show (r - k - 1) + k = r - 1 by omega]
      have hagg : (bscMeasure d₁ (pIterUnit p (r - k - 1))).real
          {w | aggStep (k := k) w 0 ≠ 0} ≤ 2 * (2 ^ n : ℝ) * Real.exp (-E) :=
        (measureReal_aggStep_anc_ne_zero_le (by omega) hk_d₁ (by omega : n ≤ d₁) le_rfl
          (by omega) hp hε0 hε1).trans_eq (by rw [hd₁])
      have hleaf (B' : kSubspaces d₁ k) : (bscMeasure d₁ (pIterUnit p (r - k - 1))).real
          {w | mlDecode (d₁ - k) (subspaceProj B' w) ≠ 0} ≤
          (2 ^ n : ℝ) * (Real.exp (-E) * Real.exp (-E)) :=
        (measureReal_mlDecode_subspaceProj_ne_zero_le_aux (c := 2) (by omega) hk_d₁ (r - k - 1)
          hp B' hε0 hε1' (by simpa [aggExp] using
            fht_raginskySason_exp_ge_two_mul hk hk_d₁ (r - k - 1) hp ε)).trans_eq (by
          rw [hd₁]; dsimp [E]
          rw [show -2 * aggExp (pIter (p : ℝ) (r - k - 1)) n k ε =
            -aggExp (pIter (p : ℝ) (r - k - 1)) n k ε +
              -aggExp (pIter (p : ℝ) (r - k - 1)) n k ε by ring, Real.exp_add])
      have h1 : (nSubspaces k d₁ : ℝ) * Real.exp (-E) ≤ 1 :=
        (mul_le_mul_of_nonneg_right (cast_nSubspaces_projDim_le m k ((t - 1) + 1))
          (Real.exp_pos _).le).trans hprod_lt1
      have hleaf_prod : (nSubspaces k d₁ : ℝ) * ((2 ^ n : ℝ) * (Real.exp (-E) * Real.exp (-E))) ≤
          (2 ^ n : ℝ) * Real.exp (-E) := by
        calc (nSubspaces k d₁ : ℝ) * ((2 ^ n : ℝ) * (Real.exp (-E) * Real.exp (-E)))
            = ((nSubspaces k d₁ : ℝ) * Real.exp (-E)) * ((2 ^ n : ℝ) * Real.exp (-E)) := by ring
          _ ≤ 1 * ((2 ^ n : ℝ) * Real.exp (-E)) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (2 ^ n : ℝ) * Real.exp (-E) := one_mul _
      exact (((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
        (add_le_add hagg ((measureReal_iUnion_kSubspaces_le _ hleaf).trans hleaf_prod))).trans_eq
        (by ring)
    have hcard_d₀ : (nSubspaces k d₀ : ℝ) ≤ nSubspaces k m :=
      cast_nSubspaces_projDim_le m k (t - 1)
    rw [show (goodEventHigh m r k M_iter t S)ᶜ = ⋃ B : kSubspaces d₀ k,
      {y | rpaDecode (d₀ - k) (r - k * t) k M_iter (subspaceProj B (iteratedProj S y)) ≠ 0} by
      ext y; simp [goodEventHigh_def, t, d₀]]
    refine (measureReal_iUnion_kSubspaces_le _ hchild).trans ?_
    rw [show (nSubspaces k d₀ : ℝ) * (3 * (2 ^ n : ℝ) * Real.exp (-E)) =
      (3 * (nSubspaces k d₀ : ℝ) * (2 ^ n : ℝ)) * Real.exp (-E) by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)) (Real.exp_pos _).le

/-- Recursive lower bound on the probability of the level-$j$ good event `goodEventHigh` for
$2 \le k$, $k \mid r - 1$, $1 \le j \le (r - k - 1) / k$, and
$0 < \varepsilon < \overline{\eta}(p^{(r - 1)})$. -/
theorem thm_Gr_high {m r k M_iter j : ℕ} (hk : 2 ≤ k) (hrm : r ≤ m) (hdvd : k ∣ r - 1)
    (hM : 1 ≤ M_iter) (hj1 : 1 ≤ j) (hj2 : j ≤ (r - k - 1) / k)
    (S : SubspacePath m k (j - 1)) (p : unitInterval) (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < etaBar (pIter (p : ℝ) (r - 1))) :
    (bscMeasure m p).real (goodEventHigh m r k M_iter j S) ≥
      1 - (2 : ℝ) ^ (((k : ℝ) * (4 - (j : ℝ)) + (r : ℝ) - 1) / (k : ℝ)) *
        ((nSubspaces k m : ℝ) ^ ((r - 1 - k * j) / k)) * ((2 ^ (m - k * j) : ℝ) ^ 2) *
        Real.exp (-Real.log ((1 - pIter (p : ℝ) (r - k - 1)) / pIter (p : ℝ) (r - k - 1)) *
          (2 : ℝ) ^ (-2 * (k : ℤ) - 2) * (2 ^ (m - (r - k - 1)) : ℝ) * ε ^ 2) := by
  obtain ⟨L, hL⟩ := hdvd
  have hkr2 : 2 * k + 1 ≤ r := by
    have : k ≤ r - k - 1 := (Nat.le_mul_of_pos_right k hj1).trans
      ((Nat.mul_le_mul_left k hj2).trans (Nat.mul_div_le (r - k - 1) k))
    omega
  have ht_eq : (r - k - 1) / k = L - 1 := by
    rw [show r - k - 1 = r - 1 - k by omega, hL,
      show k * L - k = k * (L - 1) by rw [Nat.mul_sub_left_distrib, mul_one],
      Nat.mul_div_right _ (by omega)]
  let E := aggExp (pIter (p : ℝ) (r - k - 1)) (m - (r - k - 1)) k ε
  have hmain : ∀ s j' : ℕ, 1 ≤ j' → j' + s = L - 1 → ∀ S' : SubspacePath m k (j' - 1),
      (bscMeasure m p).real (goodEventHigh m r k M_iter j' S')ᶜ ≤
        ((2 : ℝ) ^ (4 + L - j')) * ((nSubspaces k m : ℝ) ^ (L - j')) *
          ((2 ^ (m - k * j') : ℝ) ^ 2) * Real.exp (-E) := by
    intro s; induction s with
    | zero =>
      intro j' _ hj's S'
      have hj'_eq : j' = (r - k - 1) / k := by omega
      subst hj'_eq
      refine (goodEventHigh_compl_base_le hk hkr2 hrm ⟨L, hL⟩ hM S' p hp hε0 hε1).trans_eq ?_
      have hkj : k * ((r - k - 1) / k) = r - k - 1 := by
        rw [ht_eq, Nat.mul_sub_left_distrib, mul_one, ← hL]; omega
      rw [show 4 + L - (r - k - 1) / k = 5 by omega, show L - (r - k - 1) / k = 1 by omega, hkj]
      dsimp [E]; norm_num
    | succ s ih =>
      intro j' _ hj's S'
      obtain ⟨j₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j' ≠ 0)
      have hmul1 : k * (j₀ + 1) = k * j₀ + k := Nat.mul_succ k j₀
      have hmul2 : k * (j₀ + 2) = k * j₀ + k + k := by rw [Nat.mul_succ, hmul1]
      let d₀ := projDim m k j₀; let d₁ := projDim m k (j₀ + 1)
      have hd₁_eq : d₁ = m - k * (j₀ + 1) := projDim_eq m k (j₀ + 1)
      have hkj_le : k * (j₀ + 2) ≤ r - k - 1 := by
        have hmul := Nat.mul_le_mul_left k (show j₀ + 2 ≤ L - 1 by omega)
        rw [Nat.mul_sub_left_distrib, mul_one, ← hL] at hmul; omega
      have hchild (B : kSubspaces d₀ k) : (bscMeasure m p).real
          {y | rpaDecode (d₀ - k) (r - k * (j₀ + 1)) k M_iter
            (subspaceProj B (iteratedProj S' y)) ≠ 0} ≤
          (2 * (2 ^ d₁ : ℝ) + ((2 : ℝ) ^ (4 + L - (j₀ + 2))) *
            ((nSubspaces k m : ℝ) ^ (L - (j₀ + 2))) *
            ((2 ^ (m - k * (j₀ + 2)) : ℝ) ^ 2)) * Real.exp (-E) := by
        let P₁ : SubspacePath m k (j₀ + 1) := S'.snoc B
        have hsub : {y | rpaDecode d₁ (r - k * (j₀ + 1)) k M_iter (iteratedProj P₁ y) ≠ 0} ⊆
            {y | aggStep (iteratedProj P₁ y)
              (0 : kSubspaces d₁ k → (Fin (d₁ - k) → ZMod 2) → ZMod 2) ≠ 0} ∪
              (goodEventHigh m r k M_iter (j₀ + 2) P₁)ᶜ := by
          intro y hy; by_contra hgood
          simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not,
            mem_goodEventHigh_iff] at hgood
          refine hy (rpaDecode_eq_zero_of_aggStep_and_children (by omega) (by omega) hM
            hgood.1 ?_)
          rw [show r - k * (j₀ + 1) - k = r - k * (j₀ + 2) by omega]
          exact hgood.2
        have hagg_prob : (bscMeasure m p).real
            {y | aggStep (iteratedProj P₁ y)
              (0 : kSubspaces d₁ k → (Fin (d₁ - k) → ZMod 2) → ZMod 2) ≠ 0} ≤
            2 * (2 ^ d₁ : ℝ) * Real.exp (-E) := by
          let T_agg : Set ((Fin d₁ → ZMod 2) → ZMod 2) :=
            {w | aggStep w (0 : kSubspaces d₁ k → (Fin (d₁ - k) → ZMod 2) → ZMod 2) ≠ 0}
          rw [show {y | aggStep (iteratedProj P₁ y)
            (0 : kSubspaces d₁ k → (Fin (d₁ - k) → ZMod 2) → ZMod 2) ≠ 0} =
            iteratedProj P₁ ⁻¹' T_agg from rfl, measureReal_iteratedProj_eq]
          exact measureReal_aggStep_anc_ne_zero_le (by omega) (by omega) (by omega)
            (by omega) (by omega) hp hε0 hε1
        exact (((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
          (add_le_add hagg_prob (ih (j₀ + 2) (by omega) (by omega) P₁))).trans_eq (by ring)
      have hcard_d₀ : (nSubspaces k d₀ : ℝ) ≤ nSubspaces k m := cast_nSubspaces_projDim_le m k j₀
      have hsub_ge1 : (1 : ℝ) ≤ (nSubspaces k m : ℝ) := by exact_mod_cast nSubspaces_pos (by omega)
      have hpow_sub1 : (nSubspaces k m : ℝ) ≤ (nSubspaces k m : ℝ) ^ (L - (j₀ + 1)) := by
        simpa using pow_le_pow_right₀ hsub_ge1 (by omega : 1 ≤ L - (j₀ + 1))
      have hpow_sub2 : (nSubspaces k m : ℝ) * ((nSubspaces k m : ℝ) ^ (L - (j₀ + 2))) =
          (nSubspaces k m : ℝ) ^ (L - (j₀ + 1)) := by
        rw [← pow_succ', show L - (j₀ + 2) + 1 = L - (j₀ + 1) by omega]
      have h2d_ge1 : (1 : ℝ) ≤ (2 ^ d₁ : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      have h2d_mono : ((2 ^ (m - k * (j₀ + 2)) : ℝ) ^ 2) ≤ (2 ^ d₁ : ℝ) ^ 2 := by
        rw [hd₁_eq]
        exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)) 2
      have hcoeff : 2 + (2 : ℝ) ^ (4 + L - (j₀ + 2)) ≤ (2 : ℝ) ^ (4 + L - (j₀ + 1)) := by
        have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (4 + L - (j₀ + 2)) := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
            (by omega : 1 ≤ 4 + L - (j₀ + 2))
        rw [show 4 + L - (j₀ + 1) = (4 + L - (j₀ + 2)) + 1 by omega, pow_succ]; linarith
      rw [show (goodEventHigh m r k M_iter (j₀ + 1) S')ᶜ = ⋃ B : kSubspaces d₀ k,
        {y | rpaDecode (d₀ - k) (r - k * (j₀ + 1)) k M_iter
          (subspaceProj B (iteratedProj S' y)) ≠ 0} by ext y; simp [goodEventHigh_def, d₀]]
      refine (measureReal_iUnion_kSubspaces_le _ hchild).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hcard_d₀ (by positivity)).trans
        ?_) (Real.exp_pos _).le
      rw [← hd₁_eq]
      have hprod1 : (nSubspaces k m : ℝ) * (2 ^ d₁ : ℝ) ≤
          ((nSubspaces k m : ℝ) ^ (L - (j₀ + 1))) * ((2 ^ d₁ : ℝ) ^ 2) :=
        mul_le_mul hpow_sub1 (by nlinarith) (by positivity) (by positivity)
      have ht2_le : (nSubspaces k m : ℝ) * (((2 : ℝ) ^ (4 + L - (j₀ + 2))) *
            ((nSubspaces k m : ℝ) ^ (L - (j₀ + 2))) * ((2 ^ (m - k * (j₀ + 2)) : ℝ) ^ 2)) ≤
          ((2 : ℝ) ^ (4 + L - (j₀ + 2))) * ((nSubspaces k m : ℝ) ^ (L - (j₀ + 1))) *
            ((2 ^ d₁ : ℝ) ^ 2) := by
        rw [show (nSubspaces k m : ℝ) * (((2 : ℝ) ^ (4 + L - (j₀ + 2))) *
            ((nSubspaces k m : ℝ) ^ (L - (j₀ + 2))) * ((2 ^ (m - k * (j₀ + 2)) : ℝ) ^ 2)) =
            ((2 : ℝ) ^ (4 + L - (j₀ + 2))) * ((nSubspaces k m : ℝ) ^ (L - (j₀ + 1))) *
              ((2 ^ (m - k * (j₀ + 2)) : ℝ) ^ 2) by rw [← hpow_sub2]; ring]
        exact mul_le_mul_of_nonneg_left h2d_mono (by positivity)
      have hsum_le : (nSubspaces k m : ℝ) * (2 * (2 ^ d₁ : ℝ) +
          ((2 : ℝ) ^ (4 + L - (j₀ + 2))) * ((nSubspaces k m : ℝ) ^ (L - (j₀ + 2))) *
            ((2 ^ (m - k * (j₀ + 2)) : ℝ) ^ 2)) ≤
          (2 + (2 : ℝ) ^ (4 + L - (j₀ + 2))) *
            (((nSubspaces k m : ℝ) ^ (L - (j₀ + 1))) * ((2 ^ d₁ : ℝ) ^ 2)) := by linarith
      exact hsum_le.trans ((mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans_eq (by ring))
  have hcompl := hmain (L - 1 - j) j hj1 (by omega) S
  have hrpow_eq : ((2 : ℝ) ^ (4 + L - j)) =
      (2 : ℝ) ^ (((k : ℝ) * (4 - (j : ℝ)) + (r : ℝ) - 1) / (k : ℝ)) := by
    rw [← Real.rpow_natCast]; congr 1
    have hr1 : (r : ℝ) = (k : ℝ) * (L : ℝ) + 1 := by
      rw [show r = k * L + 1 by omega]; push_cast; ring
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub (by omega : j ≤ 4 + L), Nat.cast_add, Nat.cast_ofNat, hr1]
    field_simp [hk_ne]; ring
  have hdiv_eq : L - j = (r - 1 - k * j) / k := by
    rw [hL, show k * L - k * j = k * (L - j) by rw [Nat.mul_sub_left_distrib],
      Nat.mul_div_right _ (by omega)]
  have hcompl' : (bscMeasure m p).real (goodEventHigh m r k M_iter j S)ᶜ ≤
      (2 : ℝ) ^ (((k : ℝ) * (4 - (j : ℝ)) + (r : ℝ) - 1) / (k : ℝ)) *
        ((nSubspaces k m : ℝ) ^ ((r - 1 - k * j) / k)) * ((2 ^ (m - k * j) : ℝ) ^ 2) *
        Real.exp (-Real.log ((1 - pIter (p : ℝ) (r - k - 1)) / pIter (p : ℝ) (r - k - 1)) *
          (2 : ℝ) ^ (-2 * (k : ℤ) - 2) * (2 ^ (m - (r - k - 1)) : ℝ) * ε ^ 2) :=
    hcompl.trans_eq (by rw [hrpow_eq, hdiv_eq]; congr 1; dsimp [E, aggExp]; congr 1; ring)
  linarith [bscMeasure_real_compl_eq m p (goodEventHigh m r k M_iter j S)]

/-- Root-children specialization of `thm_Gr_high` at $j = 1$, bounding
$1 - \Pr[\mathcal{G}_k^{(1)}]$ across all $k$-dimensional projections of the root codeword. -/
theorem eq_G1_high {m r k M_iter : ℕ} (hk : 2 ≤ k) (hkr : 2 * k + 1 ≤ r) (hrm : r ≤ m)
    (hdvd : k ∣ r - 1) (hM : 1 ≤ M_iter) (p : unitInterval)
    (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < etaBar (pIter (p : ℝ) (r - 1))) :
    1 - (bscMeasure m p).real (goodEventHigh m r k M_iter 1 .nil) ≤
      (2 : ℝ) ^ (((r : ℝ) - 1 + 3 * (k : ℝ)) / (k : ℝ) - 2 * (k : ℝ)) *
        ((nSubspaces k m : ℝ) ^ ((r - 1) / k)) * ((2 ^ m : ℝ) ^ 2) *
        Real.exp (-Real.log ((1 - pIter (p : ℝ) (r - k - 1)) / pIter (p : ℝ) (r - k - 1)) *
          (2 : ℝ) ^ (-1 - (r : ℤ) - (k : ℤ)) * (2 ^ m : ℝ) * ε ^ 2) := by
  have h1 := thm_Gr_high hk hrm hdvd hM le_rfl (Nat.div_pos (by omega) (by omega)) .nil p hp hε0 hε1
  have hcompl : 1 - (bscMeasure m p).real (goodEventHigh m r k M_iter 1 .nil) ≤
      (2 : ℝ) ^ (((k : ℝ) * (4 - (1 : ℕ)) + (r : ℝ) - 1) / (k : ℝ)) *
        ((nSubspaces k m : ℝ) ^ ((r - 1 - k * 1) / k)) * ((2 ^ (m - k * 1) : ℝ) ^ 2) *
        Real.exp (-aggExp (pIter (p : ℝ) (r - k - 1)) (m - (r - k - 1)) k ε) := by
    dsimp [aggExp]; rw [show -(Real.log ((1 - pIter (p : ℝ) (r - k - 1)) /
        pIter (p : ℝ) (r - k - 1)) * (2 : ℝ) ^ (-2 * (k : ℤ) - 2) *
        (2 ^ (m - (r - k - 1)) : ℝ) * ε ^ 2) =
      -Real.log ((1 - pIter (p : ℝ) (r - k - 1)) / pIter (p : ℝ) (r - k - 1)) *
        (2 : ℝ) ^ (-2 * (k : ℤ) - 2) * (2 ^ (m - (r - k - 1)) : ℝ) * ε ^ 2 by ring]; linarith
  refine hcompl.trans ?_
  have hpow_mk : ((2 ^ (m - k * 1) : ℝ) ^ 2) = (2 : ℝ) ^ (-2 * (k : ℝ)) * ((2 ^ m : ℝ) ^ 2) := by
    have hmk : (2 ^ m : ℝ) = (2 ^ (m - k) : ℝ) * (2 ^ k : ℝ) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : k ≤ m)]
    have hrpow : (2 : ℝ) ^ (-2 * (k : ℝ)) = 1 / (((2 ^ k : ℝ)) ^ 2) := by
      rw [show -2 * (k : ℝ) = -(((2 * k : ℕ) : ℝ)) by push_cast; ring, Real.rpow_neg two_pos.le,
        Real.rpow_natCast, pow_mul', one_div]
    rw [mul_one, hmk, hrpow]; field_simp [show (2 ^ k : ℝ) ≠ 0 by positivity]
  have hrpow_comb : (2 : ℝ) ^ (((k : ℝ) * (4 - (1 : ℕ)) + (r : ℝ) - 1) / (k : ℝ)) *
      (2 : ℝ) ^ (-2 * (k : ℝ)) =
      (2 : ℝ) ^ (((r : ℝ) - 1 + 3 * (k : ℝ)) / (k : ℝ) - 2 * (k : ℝ)) := by
    rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
  have hsub_le : ((nSubspaces k m : ℝ) ^ ((r - 1 - k * 1) / k)) ≤
      ((nSubspaces k m : ℝ) ^ ((r - 1) / k)) :=
    pow_le_pow_right₀ (by exact_mod_cast nSubspaces_pos (by omega : k ≤ m))
      (Nat.div_le_div_right (Nat.sub_le _ _))
  rw [neg_aggExp_leafParent_eq (by omega) hrm,
    show (-1 - (r : ℤ) - (k : ℤ)) = (-(r : ℤ) - 1 - (k : ℤ)) by omega, hpow_mk,
    show (2 : ℝ) ^ (((k : ℝ) * (4 - (1 : ℕ)) + (r : ℝ) - 1) / (k : ℝ)) *
      ((nSubspaces k m : ℝ) ^ ((r - 1 - k * 1) / k)) *
      ((2 : ℝ) ^ (-2 * (k : ℝ)) * ((2 ^ m : ℝ) ^ 2)) =
      ((2 : ℝ) ^ (((k : ℝ) * (4 - (1 : ℕ)) + (r : ℝ) - 1) / (k : ℝ)) *
        (2 : ℝ) ^ (-2 * (k : ℝ))) *
      ((nSubspaces k m : ℝ) ^ ((r - 1 - k * 1) / k)) * ((2 ^ m : ℝ) ^ 2) by ring, hrpow_comb]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsub_le (Real.rpow_nonneg two_pos.le _)) (by positivity))
    (Real.exp_pos _).le

/-! ### 6. Main higher-dimensional RPA error probability upper bounds -/

/-- Root-level combination of the root aggregation tail and `eq_G1_high` when $2 \le k$ and
$2k + 1 \le r$. -/
theorem eq_temp_higher {m r k M_iter : ℕ} (hk : 2 ≤ k) (hkr : 2 * k + 1 ≤ r) (hrm : r ≤ m)
    (hdvd : k ∣ r - 1) (hM : 1 ≤ M_iter) (p : unitInterval)
    (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < eta (pIter (p : ℝ) (r - 2))) :
    rpaCodeErrorProb m r k M_iter p ≤
      16 * (nSubspaces k m : ℝ) * ((2 ^ m : ℝ) ^ 3) *
        Real.exp (-Real.log ((1 - pIter (p : ℝ) (r - k - 1)) / pIter (p : ℝ) (r - k - 1)) *
          (2 : ℝ) ^ (-2 * (k : ℤ) - 2) * (2 ^ m : ℝ) * ε ^ 2) +
      (2 : ℝ) ^ (((r : ℝ) - 1 + 3 * (k : ℝ)) / (k : ℝ) - 2 * (k : ℝ)) *
        ((nSubspaces k m : ℝ) ^ ((r - 1) / k)) * ((2 ^ m : ℝ) ^ 2) *
        Real.exp (-Real.log ((1 - pIter (p : ℝ) (r - k - 1)) / pIter (p : ℝ) (r - k - 1)) *
          (2 : ℝ) ^ (-1 - (r : ℤ) - (k : ℤ)) * (2 ^ m : ℝ) * ε ^ 2) := by
  have hε_bar : ε < etaBar (pIter (p : ℝ) (r - 1)) := by
    rwa [etaBar_pIter_eq, ← show (r - 2) + 1 = r - 1 by omega, ← eta_pIter_eq]
  rw [rpaCodeErrorProb_eq_zero (by omega) (by omega) hdvd p, rpaErrorProb_def]
  simp_rw [zero_add]
  let A_agg : Set ((Fin m → ZMod 2) → ZMod 2) :=
    {y | aggStep y (0 : kSubspaces m k → (Fin (m - k) → ZMod 2) → ZMod 2) ≠ 0}
  have hsub : {y | rpaDecode m r k M_iter y ≠ 0} ⊆
      A_agg ∪ (goodEventHigh m r k M_iter 1 .nil)ᶜ := fun y hy ↦ by
    by_contra hgood
    simp only [A_agg, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not,
      mem_goodEventHigh_iff, iteratedProj_nil, mul_one] at hgood
    exact hy (rpaDecode_eq_zero_of_aggStep_and_children (by omega) (by omega) hM hgood.1 hgood.2)
  have hagg := measureReal_aggStep_anc_ne_zero_le (s' := 0) (s := r - k - 1) (n := m)
    (by omega) (by omega : k ≤ m) le_rfl (Nat.zero_le _) (by omega) hp hε0 hε_bar
  rw [pIterUnit_zero] at hagg
  have hagg_le : (bscMeasure m p).real A_agg ≤ 16 * (nSubspaces k m : ℝ) * ((2 ^ m : ℝ) ^ 3) *
      Real.exp (-Real.log ((1 - pIter (p : ℝ) (r - k - 1)) / pIter (p : ℝ) (r - k - 1)) *
        (2 : ℝ) ^ (-2 * (k : ℤ) - 2) * (2 ^ m : ℝ) * ε ^ 2) := by
    have hsub1 : (1 : ℝ) ≤ (nSubspaces k m : ℝ) := by exact_mod_cast nSubspaces_pos (by omega)
    have h2m3 : (2 ^ m : ℝ) ≤ (2 ^ m : ℝ) ^ 3 := by
      simpa using pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_two_pow : (1 : ℝ) ≤ 2 ^ m)
        (by decide : 1 ≤ 3)
    have hpref : 2 * (2 ^ m : ℝ) ≤ 16 * (nSubspaces k m : ℝ) * ((2 ^ m : ℝ) ^ 3) :=
      (by linarith [show (0 : ℝ) ≤ 2 ^ m by positivity] :
        2 * (2 ^ m : ℝ) ≤ 16 * 1 * ((2 ^ m : ℝ) ^ 3)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    refine hagg.trans ((mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le).trans_eq ?_)
    congr 1; dsimp [aggExp]; congr 1; ring
  have hg1c : (bscMeasure m p).real (goodEventHigh m r k M_iter 1 .nil)ᶜ ≤
      (2 : ℝ) ^ (((r : ℝ) - 1 + 3 * (k : ℝ)) / (k : ℝ) - 2 * (k : ℝ)) *
        ((nSubspaces k m : ℝ) ^ ((r - 1) / k)) * ((2 ^ m : ℝ) ^ 2) *
        Real.exp (-Real.log ((1 - pIter (p : ℝ) (r - k - 1)) / pIter (p : ℝ) (r - k - 1)) *
          (2 : ℝ) ^ (-1 - (r : ℤ) - (k : ℤ)) * (2 ^ m : ℝ) * ε ^ 2) := by
    linarith [eq_G1_high hk hkr hrm hdvd hM p hp hε0 hε_bar,
      bscMeasure_real_compl_eq m p (goodEventHigh m r k M_iter 1 .nil)]
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (add_le_add hagg_le hg1c)

private lemma measureReal_rpaDecode_ne_zero_le_four_mul {k M_iter : ℕ} (hk : 1 ≤ k)
    (hM : 1 ≤ M_iter) :
    ∀ L : ℕ, 1 ≤ L → ∀ m : ℕ, k * L + 1 ≤ m → ∀ p : unitInterval,
      (p : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) → ∀ {ε : ℝ}, 0 < ε →
        ε < etaBar (pIter (p : ℝ) (k * L)) →
          (bscMeasure m p).real {y | rpaDecode m (k * L + 1) k M_iter y ≠ 0} ≤
            4 * (2 ^ m : ℝ) * ((nSubspaces k m : ℝ) ^ L) *
              Real.exp (-aggExp (pIter (p : ℝ) (k * (L - 1))) (m - k * (L - 1)) k ε) := by
  intro L hL1; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hL1
  induction d with
  | zero =>
    intro m hm p hp ε hε0 hε1
    have hkm : k ≤ m := by omega
    have hsub : {y | rpaDecode m (k * 1 + 1) k M_iter y ≠ 0} ⊆
        {y | rpaStep m (k + 1) k M_iter y ≠ 0} := fun y hy hstep ↦ by
      rw [mul_one] at hy; exact hy (rpaDecode_eq_zero_of_first_step hM hstep)
    have hstep := measureReal_rpaStep_leafParent_ne_zero_le hk hkm 0 M_iter hp hε0
      (by simpa using hε1)
    rw [pIterUnit_zero] at hstep
    refine (measureReal_mono hsub).trans (hstep.trans ?_)
    simp only [Nat.zero_add, Nat.sub_self, mul_zero, pIter_zero, Nat.sub_zero, pow_one]
    have hsub1 : (1 : ℝ) ≤ (nSubspaces k m : ℝ) := by exact_mod_cast nSubspaces_pos hkm
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [show (0 : ℝ) ≤ 2 ^ m by positivity]) (Real.exp_pos _).le
  | succ d ih =>
    intro m hm p hp ε hε0 hε1
    let L := d + 1; have hL1' : 1 ≤ L := Nat.succ_pos d
    let E := aggExp (pIter (p : ℝ) (k * L)) (m - k * L) k ε
    have hkm : k ≤ m := (Nat.le_mul_of_pos_right k (by omega : 0 < d + 1 + 1)).trans (by omega)
    have hsub : {y | rpaDecode m (k * (L + 1) + 1) k M_iter y ≠ 0} ⊆
        {y | aggStep y (0 : kSubspaces m k → (Fin (m - k) → ZMod 2) → ZMod 2) ≠ 0} ∪
          ⋃ B : kSubspaces m k,
            {y | rpaDecode (m - k) (k * L + 1) k M_iter (subspaceProj B y) ≠ 0} := by
      intro y hy; by_contra hgood
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
        not_not] at hgood
      have hk2 : k * 2 ≤ k * (L + 1) := Nat.mul_le_mul_left k (by omega : 2 ≤ L + 1)
      refine hy (rpaDecode_eq_zero_of_aggStep_and_children hk (by omega) hM hgood.1 ?_)
      rw [show k * (L + 1) + 1 - k = k * L + 1 by rw [Nat.mul_succ]; omega]
      exact hgood.2
    have hk_le : 0 + k ≤ k * (d + 1 + 1) := by
      simpa using Nat.le_mul_of_pos_right k (by omega : 0 < d + 1 + 1)
    have hagg : (bscMeasure m p).real {y | aggStep (k := k) y 0 ≠ 0} ≤
        2 * (2 ^ m : ℝ) * ((nSubspaces k m : ℝ) ^ (L + 1)) * Real.exp (-E) := by
      have h0 := measureReal_aggStep_anc_ne_zero_le (s' := 0) (s := k * L) (n := m - k * L)
        hk hkm (Nat.sub_le m (k * L)) (Nat.zero_le _) hk_le hp hε0 hε1
      rw [pIterUnit_zero] at h0
      have hpow1 : (1 : ℝ) ≤ (nSubspaces k m : ℝ) ^ (L + 1) :=
        one_le_pow₀ (by exact_mod_cast nSubspaces_pos hkm)
      refine h0.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      simpa using mul_le_mul_of_nonneg_left hpow1 (by positivity : (0 : ℝ) ≤ 2 * 2 ^ m)
    have hchild_le (B : kSubspaces m k) : (bscMeasure m p).real
        {y | rpaDecode (m - k) (k * L + 1) k M_iter (subspaceProj B y) ≠ 0} ≤
        2 * (2 ^ m : ℝ) * ((nSubspaces k m : ℝ) ^ L) * Real.exp (-E) := by
      let T : Set ((Fin (m - k) → ZMod 2) → ZMod 2) :=
        {w | rpaDecode (m - k) (k * L + 1) k M_iter w ≠ 0}
      rw [show {y | rpaDecode (m - k) (k * L + 1) k M_iter (subspaceProj B y) ≠ 0} =
        subspaceProj B ⁻¹' T from rfl, measureReal_subspaceProj_eq]
      have hp' : (pIterUnit p k : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := pIter_mem_Ioo hp.1 hp.2 k
      have hε1' : ε < etaBar (pIter (pIterUnit p k : ℝ) (k * L)) := by
        rwa [coe_pIterUnit, pIter_add, show k + k * L = k * (d + 1 + 1) by dsimp [L]; ring]
      have hih := ih hL1' (m - k) (by rw [Nat.mul_succ] at hm; omega) (pIterUnit p k) hp' hε0 hε1'
      have hkL : k + k * (L - 1) = k * L := by
        rw [Nat.mul_sub_left_distrib, mul_one,
          Nat.add_sub_of_le (Nat.le_mul_of_pos_right k hL1')]
      rw [coe_pIterUnit, pIter_add, hkL, Nat.sub_sub, hkL] at hih
      refine hih.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      exact mul_le_mul (by linarith [two_mul_pow_sub_le_pow hk hkm])
        (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (nSubspaces_mono k (Nat.sub_le m k))) L)
        (by positivity) (by positivity)
    change _ ≤ 4 * (2 ^ m : ℝ) * ((nSubspaces k m : ℝ) ^ (L + 1)) * Real.exp (-E)
    refine ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans ?_
    refine (add_le_add hagg (measureReal_iUnion_kSubspaces_le _ hchild_le)).trans_eq ?_
    rw [pow_succ]; ring

/-- Upper bound on the all-zeros decoding error probability of `rpaDecode` using $k$-dimensional
subspaces for all $1 \le k$, $2 \le r \le m$, $k \mid r - 1$, $1 \le M_{\mathrm{iter}}$,
$p \in (0, 1 / 2)$, and $0 < \varepsilon < \eta(p^{(r - 2)})$. -/
theorem thm_rpa_error_high_zero {m r k M_iter : ℕ} (hk : 1 ≤ k) (hr : 2 ≤ r) (hrm : r ≤ m)
    (hdvd : k ∣ r - 1) (hM : 1 ≤ M_iter) (p : unitInterval)
    (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < eta (pIter (p : ℝ) (r - 2))) :
    (bscMeasure m p).real {y | rpaDecode m r k M_iter y ≠ 0} ≤
      64 * ((2 ^ m : ℝ) ^ 3) * ((nSubspaces k m : ℝ) ^ ((r - 1) / k)) *
        Real.exp (-Real.log ((1 - pIter (p : ℝ) (r - k - 1)) / pIter (p : ℝ) (r - k - 1)) *
          (2 : ℝ) ^ (-(r : ℤ) - 1 - (k : ℤ)) * (2 ^ m : ℝ) * ε ^ 2) := by
  let L := (r - 1) / k
  have hkL : k * L = r - 1 := Nat.mul_div_cancel' hdvd
  have hkr : k ≤ r - 1 := Nat.le_of_dvd (by omega : 0 < r - 1) hdvd
  have hL1 : 1 ≤ L := by nlinarith
  have hr_eq : r = k * L + 1 := by omega
  have hε_bar : ε < etaBar (pIter (p : ℝ) (k * L)) := by
    rwa [hkL, etaBar_pIter_eq, ← show (r - 2) + 1 = r - 1 by omega, ← eta_pIter_eq]
  have hfour := measureReal_rpaDecode_ne_zero_le_four_mul hk hM L hL1 m (by omega) p hp hε0 hε_bar
  rw [← hr_eq, show k * (L - 1) = r - k - 1 by
    rw [Nat.mul_sub_left_distrib, mul_one, hkL]; omega,
    neg_aggExp_leafParent_eq (by omega) hrm] at hfour
  refine hfour.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  have h2m3 : (2 ^ m : ℝ) ≤ (2 ^ m : ℝ) ^ 3 := by
    simpa using pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_two_pow : (1 : ℝ) ≤ 2 ^ m)
      (by decide : 1 ≤ 3)
  exact mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ 2 ^ m by positivity])
    (by positivity)

/-- Upper bound on the uniform-codeword block error probability
$P_{\mathrm{err}}(\mathrm{RM}(m, r))$ of RPA decoding using $k$-dimensional subspaces for all
$1 \le k$, $2 \le r \le m$, $k \mid r - 1$, $1 \le M_{\mathrm{iter}}$, $p \in (0, 1 / 2)$, and
$0 < \varepsilon < \eta(p^{(r - 2)})$. -/
theorem thm_rpa_error_high {m r k M_iter : ℕ} (hk : 1 ≤ k) (hr : 2 ≤ r) (hrm : r ≤ m)
    (hdvd : k ∣ r - 1) (hM : 1 ≤ M_iter) (p : unitInterval)
    (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < eta (pIter (p : ℝ) (r - 2))) :
    rpaCodeErrorProb m r k M_iter p ≤
      64 * ((2 ^ m : ℝ) ^ 3) * ((nSubspaces k m : ℝ) ^ ((r - 1) / k)) *
        Real.exp (-Real.log ((1 - pIter (p : ℝ) (r - k - 1)) / pIter (p : ℝ) (r - k - 1)) *
          (2 : ℝ) ^ (-(r : ℤ) - 1 - (k : ℤ)) * (2 ^ m : ℝ) * ε ^ 2) := by
  rw [rpaCodeErrorProb_eq_zero hk (by omega) hdvd p, rpaErrorProb_def]
  simpa only [zero_add] using thm_rpa_error_high_zero hk hr hrm hdvd hM p hp hε0 hε1

/-! ### 7. Intended-domain joint non-vacuity witness -/

/-- Concrete intended-domain witness on $\mathrm{RM}(32, 5)$ with $2$-dimensional subspaces
($k = 2 \ge 2$, $2k + 1 = 5 \le r$, $k \mid r - 1$), $M_{\mathrm{iter}} = 1$, and $p = 1 / 10$,
verifying that all hypotheses of `thm_rpa_error_high` and `thm_Gr_high` hold simultaneously and
the resulting block-error upper bound is strictly less than $1$. -/
theorem rpaCodeErrorProb_high_lt_one_witness :
    ∃ (p : unitInterval) (ε : ℝ),
      (p : ℝ) = 1 / 10 ∧ (p : ℝ) ∈ Set.Ioo 0 (1 / 2) ∧
      0 < ε ∧ ε < eta (pIter (p : ℝ) (5 - 2)) ∧
      rpaCodeErrorProb 32 5 2 1 p ≤
        64 * ((2 ^ 32 : ℝ) ^ 3) * ((nSubspaces 2 32 : ℝ) ^ ((5 - 1) / 2)) *
          Real.exp (-Real.log ((1 - pIter (p : ℝ) (5 - 2 - 1)) / pIter (p : ℝ) (5 - 2 - 1)) *
            (2 : ℝ) ^ (-(5 : ℤ) - 1 - (2 : ℤ)) * (2 ^ 32 : ℝ) * ε ^ 2) ∧
      64 * ((2 ^ 32 : ℝ) ^ 3) * ((nSubspaces 2 32 : ℝ) ^ ((5 - 1) / 2)) *
          Real.exp (-Real.log ((1 - pIter (p : ℝ) (5 - 2 - 1)) / pIter (p : ℝ) (5 - 2 - 1)) *
            (2 : ℝ) ^ (-(5 : ℤ) - 1 - (2 : ℤ)) * (2 ^ 32 : ℝ) * ε ^ 2) < 1 := by
  let p : unitInterval := ⟨1 / 10, by norm_num⟩; let ε : ℝ := 1 / 100
  have hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2) := by change (1 / 10 : ℝ) ∈ Set.Ioo 0 (1 / 2); norm_num
  have hε0 : 0 < ε := by norm_num
  have hε1 : ε < eta (pIter (p : ℝ) (5 - 2)) := by
    rw [eta_pIter_eq]; change (1 / 100 : ℝ) < (1 - 2 * (1 / 10)) ^ (2 ^ 4) / 2; norm_num
  refine ⟨p, ε, rfl, hp, hε0, hε1,
    thm_rpa_error_high (by decide) (by decide) (by decide) ⟨2, rfl⟩ le_rfl p hp hε0 hε1, ?_⟩
  have hnsub : (nSubspaces 2 32 : ℝ) ≤ (2 : ℝ) ^ 62 := by
    exact_mod_cast nSubspaces_le_pow (k := 2) (m := 32) (by decide)
  have hpref : 64 * ((2 ^ 32 : ℝ) ^ 3) * ((nSubspaces 2 32 : ℝ) ^ ((5 - 1) / 2)) ≤
      (2 : ℝ) ^ 226 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnsub 2)
      (by positivity)).trans_eq (by norm_num)
  have h2_le_exp : (2 : ℝ) ^ 226 ≤ Real.exp 226 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    simpa [Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) h2 226
  have hp2 : (1 - pIter (p : ℝ) 2) / pIter (p : ℝ) 2 = 881 / 369 := by
    change (1 - pIter (1 / 10) 2) / pIter (1 / 10) 2 = 881 / 369; rw [pIter_def]; norm_num
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log ((1 - pIter (p : ℝ) 2) / pIter (p : ℝ) 2) := by
    rw [hp2, Real.le_log_iff_exp_le (by norm_num)]
    have hexp_sq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
    have hexp_half : Real.exp (1 / 2) ≤ 2 := by
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
    linarith
  have hexp_le : Real.exp (-Real.log ((1 - pIter (p : ℝ) (5 - 2 - 1)) /
        pIter (p : ℝ) (5 - 2 - 1)) * (2 : ℝ) ^ (-(5 : ℤ) - 1 - (2 : ℤ)) *
        (2 ^ 32 : ℝ) * ε ^ 2) ≤ Real.exp (-800) := by
    refine Real.exp_le_exp.mpr ?_
    have hc : (0 : ℝ) ≤ (2 : ℝ) ^ (-(5 : ℤ) - 1 - (2 : ℤ)) * (2 ^ 32 : ℝ) * ε ^ 2 := by
      positivity
    have hmul := mul_le_mul_of_nonneg_right hlog_ge hc
    have hval : (800 : ℝ) ≤ (1 / 2 : ℝ) *
        ((2 : ℝ) ^ (-(5 : ℤ) - 1 - (2 : ℤ)) * (2 ^ 32 : ℝ) * ε ^ 2) := by dsimp [ε]; norm_num
    linarith
  calc 64 * ((2 ^ 32 : ℝ) ^ 3) * ((nSubspaces 2 32 : ℝ) ^ ((5 - 1) / 2)) *
        Real.exp (-Real.log ((1 - pIter (p : ℝ) (5 - 2 - 1)) / pIter (p : ℝ) (5 - 2 - 1)) *
          (2 : ℝ) ^ (-(5 : ℤ) - 1 - (2 : ℤ)) * (2 ^ 32 : ℝ) * ε ^ 2)
      ≤ Real.exp 226 * Real.exp (-800) :=
          mul_le_mul (hpref.trans h2_le_exp) hexp_le (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (-574) := by rw [← Real.exp_add]; norm_num
    _ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)

end Papers.arxiv_2412_08129

end
