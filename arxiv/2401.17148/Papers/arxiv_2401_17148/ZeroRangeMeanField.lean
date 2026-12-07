module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pietro Caputo, Florentin Münch, Justin
   Salez, "Entropy and curvature: Beyond the Peres-Tetali conjecture", arXiv:2401.17148,
   https://arxiv.org/abs/2401.17148, DOI: https://doi.org/10.1090/tran/9395. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17148.ZeroRange

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Mean-Field Zero-Range Process: Uniform MLSI and Index Erratum Witness

Formalization of the rank-1 mean-field Zero-Range Process (ZRP) entropy-decay corollary from
Caputo, Münch, and Salez, *Entropy and curvature: beyond the Peres-Tetali conjecture*
(`arXiv:2401.17148`), Section 3.5:

1. **Minimum rate increment**: `zrpMinRateIncrement` ($\delta = \min_{i \in [n], k \in [m]}
   (r_i(k) - r_i(k - 1))$), repairing the off-by-one index range of `def:delta`.
2. **Geometric contraction and uniform MLSI**: `zrp_meanField_hasGeometricContraction` and
   `zrp_meanField_mlsi`, establishing $H(\mu P_t \mid \pi) \le e^{-\delta t} H(\mu \mid \pi)$
   uniformly in the maximum rate increment $\Delta$.
3. **Literal-index counterexample and non-vacuity witness**: `zrpLiteralDelta` and
   `zrp_literal_delta_counterexample` refuting the literal $k \in [m]$ formula
   $\min_{i \in [n], k \in [m]} (r_i(k + 1) - r_i(k))$, together with
   `zrp_meanField_nonVacuity_witness` demonstrating joint satisfiability on a genuine
   inhomogeneous nonlinear $2$-site, $2$-particle mean-field ZRP.

## Main declarations

* `Papers.arxiv_2401_17148.zrpMinRateIncrement`,
  `Papers.arxiv_2401_17148.zrp_meanField_hasGeometricContraction`,
  `Papers.arxiv_2401_17148.zrp_meanField_mlsi`.
* `Papers.arxiv_2401_17148.zrpLiteralDelta`,
  `Papers.arxiv_2401_17148.zrp_literal_delta_counterexample`,
  `Papers.arxiv_2401_17148.zrp_meanField_nonVacuity_witness`.

## Source correspondence

* Section 3.5 (`sec:ZRP`):
  * Eq. (`def:MFZRP`), Corollary 7 (`co:ZRP`): `zrpMinRateIncrement`,
    `zrp_meanField_hasGeometricContraction`, `zrp_meanField_mlsi`.

## Formalization Notes

* Section 3.5 (`co:ZRP`, Eq. `def:delta` in `arXiv:2401.17148v2`): defines the minimal rate
  increment as $\delta := \min_{i \in [n], k \in [m]} \{r_i(k+1) - r_i(k)\}$, which misses the
  $0$-to-$1$ jump increment $r_i(1) - r_i(0)$ and includes the unreachable increment
  $r_i(m+1) - r_i(m)$. Repaired as `zrpMinRateIncrement`
  ($\min_{i \in [n], k \in [m]} \{r_i(k) - r_i(k-1)\}$, equivalently $0 \le k < m$ in
  $r_i(k+1) - r_i(k)$); `zrp_literal_delta_counterexample` constructs a genuine $2$-site,
  $1$-particle mean-field ZRP violating the literal $k \in [m]$ bound.
-/

public section

open scoped BigOperators Matrix Topology
open Filter Finset ProbabilityTheory

namespace Papers.arxiv_2401_17148

section ZRPMeanFieldAndErratum

/-- Repaired minimum rate increment
$\delta = \min_{i \in [n],\, k \in [m]} (r_i(k) - r_i(k - 1))$
controlling coalescence in the mean-field ZRP coupling (`0` when `n = 0` or `m = 0`). -/
noncomputable def zrpMinRateIncrement {n : ℕ} (m : ℕ) (r : Fin n → ℕ → ℝ) : ℝ :=
  if h : 1 ≤ n ∧ 1 ≤ m then
    ((Finset.univ : Finset (Fin n)) ×ˢ Finset.Icc 1 m).inf'
      ⟨(⟨0, h.1⟩, 1), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨le_rfl, h.2⟩⟩⟩
      (fun p ↦ r p.1 p.2 - r p.1 (p.2 - 1))
  else 0

lemma zrpMinRateIncrement_def {n : ℕ} (m : ℕ) (r : Fin n → ℕ → ℝ) :
    zrpMinRateIncrement m r =
      if h : 1 ≤ n ∧ 1 ≤ m then
        ((Finset.univ : Finset (Fin n)) ×ˢ Finset.Icc 1 m).inf'
          ⟨(⟨0, h.1⟩, 1),
            Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨le_rfl, h.2⟩⟩⟩
          (fun p ↦ r p.1 p.2 - r p.1 (p.2 - 1))
      else 0 := by
  rfl

lemma zrpMinRateIncrement_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (r : Fin n → ℕ → ℝ)
    {i : Fin n} {k : ℕ} (hk : k ∈ Finset.Icc 1 m) :
    zrpMinRateIncrement m r ≤ r i k - r i (k - 1) := by
  rw [zrpMinRateIncrement_def, dite_eq_left ⟨hn, hm⟩]
  exact Finset.inf'_le (f := fun p : Fin n × ℕ ↦ r p.1 p.2 - r p.1 (p.2 - 1)) (b := (i, k))
    (Finset.mem_product.mpr ⟨Finset.mem_univ i, hk⟩)

lemma zrpMinRateIncrement_nonneg {n m : ℕ} (hm : 1 ≤ m) {r : Fin n → ℕ → ℝ}
    (hr_mono : ∀ i, ∀ k ∈ Finset.Icc 1 m, r i (k - 1) ≤ r i k) :
    0 ≤ zrpMinRateIncrement m r := by
  by_cases hn : 1 ≤ n
  · rw [zrpMinRateIncrement_def, dite_eq_left ⟨hn, hm⟩]
    refine Finset.le_inf' _ _ fun p hp ↦ ?_
    exact sub_nonneg.mpr (hr_mono p.1 p.2 (Finset.mem_product.mp hp).2)
  · rw [zrpMinRateIncrement_def, dite_eq_right (by omega)]

private lemma isStochasticMatrix_of_meanField {n : ℕ} {ν : Fin n → ℝ} (hν : IsProbDist ν)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG_mf : ∀ i j, G i j = ν j) : IsStochasticMatrix G :=
  ⟨fun i j ↦ hG_mf i j ▸ hν.nonneg j, fun i ↦ by simp [hG_mf, hν.sum_eq_one]⟩

private lemma isIrreducible_of_pos {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG_pos : ∀ i j, 0 < G i j) : G.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos (fun i j ↦ (hG_pos i j).le)]
  exact fun i j ↦ ⟨1, one_pos, by simpa using hG_pos i j⟩

/-- Geometric contraction of the mean-field ZRP semigroup $P_t = e^{t L}$ at rate
$1 - e^{-\delta t}$, where $\delta = \min_{i \in [n], k \in [m]} (r_i(k) - r_i(k - 1))$. -/
theorem zrp_meanField_hasGeometricContraction {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ν : Fin n → ℝ} (hν_prob : IsProbDist ν) (hν_pos : ∀ i, 0 < ν i)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG_mf : ∀ i j, G i j = ν j) {r : Fin n → ℕ → ℝ}
    (hr0 : ∀ i, r i 0 = 0) (hr_pos : ∀ i k, 1 ≤ k → 0 < r i k)
    (hr_mono : ∀ i, ∀ k ∈ Finset.Icc 1 m, r i (k - 1) ≤ r i k) {t : ℝ} (ht : 0 ≤ t) :
    HasGeometricContraction (NormedSpace.exp (t • zrpGenerator (m := m) G r))
      (1 - Real.exp (-zrpMinRateIncrement m r * t)) := by
  let δ := zrpMinRateIncrement m r
  let c : Fin n → ℝ := fun v ↦ δ * ν v
  let Q := zrpCoupledGenerator (m := m) G r c
  have hG : IsStochasticMatrix G := isStochasticMatrix_of_meanField hν_prob hG_mf
  have hr_nn : ∀ i, ∀ k ∈ Finset.Icc 1 m, 0 ≤ r i k :=
    fun i k hk ↦ (hr_pos i k (Finset.mem_Icc.mp hk).1).le
  have hδ_nn : 0 ≤ δ := zrpMinRateIncrement_nonneg hm hr_mono
  have hc_nn : ∀ v, 0 ≤ c v := fun v ↦ mul_nonneg hδ_nn (hν_pos v).le
  have hc_le : ∀ (z : ZRPConfig n (m - 1)) (i v : Fin n),
      c v ≤ (r i (z.toFun i + 1) - r i (z.toFun i)) * G i v := fun z i v ↦ by
    have hz : z.toFun i ≤ m - 1 :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq z.sum_eq
    have hle := zrpMinRateIncrement_le hn hm r (i := i) (k := z.toFun i + 1)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [Nat.add_sub_cancel] at hle
    rw [hG_mf]
    exact mul_le_mul_of_nonneg_right hle (hν_pos v).le
  have hQ : Q.IsMarkovGenerator :=
    isMarkovGenerator_zrpCoupledGenerator hm hG.nonneg hr_nn hr_mono hc_nn hc_le
  have hg : ∀ s, (Q *ᵥ zrpOffDiagInd) s ≤ -δ * zrpOffDiagInd s := by
    rintro ⟨z, i, j⟩
    dsimp only [Q]
    rw [zrpCoupledGenerator_mulVec_apply]
    have hbg0 :
        (∑ u : Fin n, ∑ v : Fin n,
          if hu : 0 < z.toFun u then
            r u (z.toFun u) * G u v *
              (zrpOffDiagInd (zrpStep z u v hu, i, j) - zrpOffDiagInd (z, i, j))
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases hu : 0 < z.toFun u
      · simp [dite_eq_left hu]
      · simp [dite_eq_right hu]
    rw [hbg0, zero_add]
    by_cases hij : i = j
    · subst hij
      simp
    · simp only [ite_eq_right hij, zrpOffDiagInd_apply, ↓reduceIte, mul_one]
      have hc_sum : (∑ v : Fin n, c v * ((0 : ℝ) - 1)) = -δ := by
        simp [c, ← Finset.mul_sum, hν_prob.sum_eq_one]
      have hle_j :
          ∑ v : Fin n, ((r i (z.toFun i + 1) - r i (z.toFun i)) * G i v - c v) *
            ((if v = j then (0 : ℝ) else 1) - 1) ≤ 0 :=
        Finset.sum_nonpos fun v _ ↦ mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (hc_le z i v)) (by split_ifs <;> norm_num)
      have hle_i :
          ∑ v : Fin n, ((r j (z.toFun j + 1) - r j (z.toFun j)) * G j v - c v) *
            ((if i = v then (0 : ℝ) else 1) - 1) ≤ 0 :=
        Finset.sum_nonpos fun v _ ↦ mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (hc_le z j v)) (by split_ifs <;> norm_num)
      linarith
  have hPt : IsStochasticMatrix (NormedSpace.exp (t • zrpGenerator (m := m) G r)) :=
    Matrix.isStochasticMatrix_exp_smul (isMarkovGenerator_zrpGenerator hG.nonneg hr_nn) ht
  refine hasGeometricContraction_of_isGeneratingSet hPt
    (isGeneratingSet_zrpConfig_dist_eq_one n m) fun x y hxy ↦ ?_
  obtain ⟨_, z, i, j, hij, rfl, rfl⟩ := exists_zrpInsert_of_dist_eq_one hxy
  obtain ⟨Γ, hΓ, _, hW⟩ := zrpCoupled_coupling_of_state hm hQ hr0 ht (z, i, j)
  rw [zrpProj₁_apply, zrpProj₂_apply] at hΓ
  calc wassersteinDist (NormedSpace.exp (t • zrpGenerator (m := m) G r) (zrpInsert hm z i))
        (NormedSpace.exp (t • zrpGenerator (m := m) G r) (zrpInsert hm z j))
      ≤ ∑ x' : ZRPConfig n m, ∑ y' : ZRPConfig n m, Γ x' y' * dist x' y' :=
        wassersteinDist_le_of_isCouplingMatrix (isProbDist_row hPt _) (isProbDist_row hPt _) hΓ
    _ = (NormedSpace.exp (t • Q) *ᵥ zrpOffDiagInd) (z, i, j) := hW
    _ ≤ Real.exp (-δ * t) * zrpOffDiagInd (z, i, j) :=
        exp_smul_mulVec_le_exp_neg_mul hQ hg ht (z, i, j)
    _ = (1 - (1 - Real.exp (-δ * t))) * dist (zrpInsert hm z i) (zrpInsert hm z j) := by
        rw [dist_zrpInsert_eq, ite_eq_right hij]; simp [hij]

/-- Uniform Modified Log-Sobolev Inequality for the mean-field Zero-Range Process: under the
rank-1 mean-field condition $G_{ij} = \nu_j$ with $\nu > 0$ and monotone rates
$r_i(k) \ge r_i(k - 1)$,
$$H(\mu P_t \mid \pi) \le e^{-\delta t} H(\mu \mid \pi)$$
with $\delta = \min_{i \in [n],\, k \in [m]} (r_i(k) - r_i(k - 1))$ for all probability laws
$\mu$ and all $t \ge 0$. -/
theorem zrp_meanField_mlsi {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ν : Fin n → ℝ} (hν_prob : IsProbDist ν) (hν_pos : ∀ i, 0 < ν i)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG_mf : ∀ i j, G i j = ν j) {r : Fin n → ℕ → ℝ}
    (hr0 : ∀ i, r i 0 = 0) (hr_pos : ∀ i k, 1 ≤ k → 0 < r i k)
    (hr_mono : ∀ i, ∀ k ∈ Finset.Icc 1 m, r i (k - 1) ≤ r i k) {t : ℝ} (ht : 0 ≤ t)
    {μ : ZRPConfig n m → ℝ} (hμ : IsProbDist μ) :
    relEntropy (μ ᵥ* NormedSpace.exp (t • zrpGenerator (m := m) G r))
        (zrpStationaryMeasure G r) ≤
      Real.exp (-zrpMinRateIncrement m r * t) * relEntropy μ (zrpStationaryMeasure G r) := by
  have _ : Nonempty (ZRPConfig n m) := zrpConfig_nonempty hn
  have hG : IsStochasticMatrix G := isStochasticMatrix_of_meanField hν_prob hG_mf
  have hIrr : G.IsIrreducible := isIrreducible_of_pos fun i j ↦ hG_mf i j ▸ hν_pos j
  have hr_nn : ∀ i, ∀ k ∈ Finset.Icc 1 m, 0 ≤ r i k :=
    fun i k hk ↦ (hr_pos i k (Finset.mem_Icc.mp hk).1).le
  have hr_pos' : ∀ i, ∀ k ∈ Finset.Icc 1 m, 0 < r i k :=
    fun i k hk ↦ hr_pos i k (Finset.mem_Icc.mp hk).1
  have hEC := hasEntropicContraction_exp_smul
    (isMarkovGenerator_zrpGenerator hG.nonneg hr_nn)
    (zrpStationaryMeasure_vecMul_zrpGenerator hn hG hIrr hr_pos')
    (isProbDist_zrpStationaryMeasure hn hIrr hr_pos')
    (zrpStationaryMeasure_pos hn hIrr hr_pos') ht
    (zrp_hasNonnegSectionalCurvature hn hm hG hIrr hr0 hr_pos hr_mono ht).2
    (zrp_meanField_hasGeometricContraction hn hm hν_prob hν_pos hG_mf hr0 hr_pos hr_mono ht)
  simpa [sub_sub_cancel] using hEC μ hμ

/-- Shifted minimum-increment formula $\min_{i \in [n],\, k \in [m]} (r_i(k + 1) - r_i(k))$,
which omits the zero-to-one increment $r_i(1) - r_i(0)$ and queries $r_i(m + 1) - r_i(m)$. -/
noncomputable def zrpLiteralDelta {n : ℕ} (m : ℕ) (r : Fin n → ℕ → ℝ) : ℝ :=
  if h : 1 ≤ n ∧ 1 ≤ m then
    ((Finset.univ : Finset (Fin n)) ×ˢ Finset.Icc 1 m).inf'
      ⟨(⟨0, h.1⟩, 1), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨le_rfl, h.2⟩⟩⟩
      (fun p ↦ r p.1 (p.2 + 1) - r p.1 p.2)
  else 0

lemma zrpLiteralDelta_def {n : ℕ} (m : ℕ) (r : Fin n → ℕ → ℝ) :
    zrpLiteralDelta m r =
      if h : 1 ≤ n ∧ 1 ≤ m then
        ((Finset.univ : Finset (Fin n)) ×ˢ Finset.Icc 1 m).inf'
          ⟨(⟨0, h.1⟩, 1),
            Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨le_rfl, h.2⟩⟩⟩
          (fun p ↦ r p.1 (p.2 + 1) - r p.1 p.2)
      else 0 := by
  rfl

/-- Explicit counterexample to the shifted minimum-increment formula `zrpLiteralDelta`: for
$n = 2$, $m = 1$, $G_{ij} = 1/2$, and $r_i(0) = 0$, $r_i(1) = 1$, $r_i(k) = 10$ ($k \ge 2$), all
standing and monotonicity assumptions hold and `zrpLiteralDelta 1 r = 9`, yet the relative entropy
decay inequality with rate `9` fails at $t = \log 2$ for $\mu = \delta_{(1, 0)}$. -/
theorem zrp_literal_delta_counterexample :
    ∃ (n m : ℕ) (_ : 1 ≤ n) (_ : 1 ≤ m) (ν : Fin n → ℝ) (_ : IsProbDist ν)
      (_ : ∀ i, 0 < ν i) (G : Matrix (Fin n) (Fin n) ℝ) (_ : IsStochasticMatrix G)
      (_ : G.IsIrreducible) (_ : ∀ i j, G i j = ν j)
      (r : Fin n → ℕ → ℝ) (_ : ∀ i, r i 0 = 0) (_ : ∀ i k, 1 ≤ k → 0 < r i k)
      (_ : ∀ i k, 1 ≤ k → r i (k - 1) ≤ r i k) (t : ℝ) (_ : 0 ≤ t)
      (μ : ZRPConfig n m → ℝ) (_ : IsProbDist μ),
      Real.exp (-zrpLiteralDelta m r * t) * relEntropy μ (zrpStationaryMeasure G r) <
        relEntropy (μ ᵥ* NormedSpace.exp (t • zrpGenerator (m := m) G r))
          (zrpStationaryMeasure G r) := by
  let ν : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  let r : Fin 2 → ℕ → ℝ := fun _ k ↦ if k = 0 then 0 else if k = 1 then 1 else 10
  let x₀ : ZRPConfig 2 1 := ⟨fun i ↦ if i = 0 then 1 else 0, by simp⟩
  let x₁ : ZRPConfig 2 1 := ⟨fun i ↦ if i = 1 then 1 else 0, by simp⟩
  have hx_ne : x₀ ≠ x₁ := fun h ↦ by simpa [x₀, x₁] using congrArg (fun x ↦ x.toFun 0) h
  have hx_cases (x : ZRPConfig 2 1) : x = x₀ ∨ x = x₁ := by
    have hs := x.sum_eq; rw [Fin.sum_univ_two] at hs
    by_cases h0 : x.toFun 0 = 1
    · left; ext i; fin_cases i <;> simp [x₀] <;> omega
    · right; ext i; fin_cases i <;> simp [x₁] <;> omega
  have hsum_two (f : ZRPConfig 2 1 → ℝ) : ∑ x : ZRPConfig 2 1, f x = f x₀ + f x₁ := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ x₀)]
    have her : Finset.univ.erase x₀ = {x₁} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
      exact ⟨fun hne ↦ (hx_cases x).resolve_left hne, fun hx ↦ hx ▸ hx_ne.symm⟩
    rw [her, Finset.sum_singleton]
  have hν_prob : IsProbDist ν := ⟨fun _ ↦ by norm_num, by simp [ν]⟩
  have hν_pos : ∀ i, 0 < ν i := fun _ ↦ by norm_num
  have hr0 : ∀ i, r i 0 = 0 := fun _ ↦ by simp [r]
  have hr_pos : ∀ i k, 1 ≤ k → 0 < r i k := fun i k hk ↦ by
    dsimp [r]; split_ifs <;> first | omega | norm_num
  have hr_mono : ∀ i k, 1 ≤ k → r i (k - 1) ≤ r i k := fun i k hk ↦ by
    dsimp [r]; rcases k with _ | _ | _ | k <;> first | omega | norm_num
  have hdelta : zrpLiteralDelta 1 r = 9 := by
    rw [zrpLiteralDelta_def, dite_eq_left ⟨by omega, by omega⟩]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun p hp ↦ ?_)
    · exact (Finset.inf'_le (f := fun p : Fin 2 × ℕ ↦ r p.1 (p.2 + 1) - r p.1 p.2)
        (b := ((0 : Fin 2), 1))
        (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩)).trans_eq
        (by norm_num [r])
    · have hp2 : p.2 = 1 := by
        have := (Finset.mem_product.mp hp).2; rw [Finset.mem_Icc] at this; omega
      norm_num [hp2, r]
  have hG : IsStochasticMatrix G := isStochasticMatrix_of_meanField hν_prob fun _ _ ↦ rfl
  have hIrr : G.IsIrreducible := isIrreducible_of_pos fun _ _ ↦ by norm_num [G]
  have hGstat : Matrix.stationaryDist G = ν :=
    (Matrix.eq_stationaryDist_of_isStationaryMeasure hG hIrr
      ((isStationaryMeasure_iff G ν).mpr (by ext j; simp [Matrix.vecMul, dotProduct, G, ν]))
      hν_prob).symm
  have hw0 : zrpWeight ν r x₀ = 1 / 2 := by
    rw [zrpWeight_def]; simp [Fin.prod_univ_two, x₀, ν, r, Finset.Icc_self]
  have hw1 : zrpWeight ν r x₁ = 1 / 2 := by
    rw [zrpWeight_def]; simp [Fin.prod_univ_two, x₁, ν, r, Finset.Icc_self]
  have hπ0 : zrpStationaryMeasure G r x₀ = 1 / 2 := by
    simp [zrpStationaryMeasure_def, zrpInvMeasure_def, hGstat, hsum_two, hw0, hw1]; norm_num
  have hπ1 : zrpStationaryMeasure G r x₁ = 1 / 2 := by
    simp [zrpStationaryMeasure_def, zrpInvMeasure_def, hGstat, hsum_two, hw0, hw1]; norm_num
  let L := zrpGenerator (m := 1) G r
  have hL_eval (a b : ZRPConfig 2 1) : L a b = (L *ᵥ diracDist b) a := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single b (fun _ _ hy ↦ by simp [hy]) (by simp)]
    simp [diracDist_apply]
  have hL00 : L x₀ x₀ = -(1 / 2) := by
    rw [hL_eval, zrpGenerator_mulVec_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    have hs : zrpStep x₀ 0 1 (by simp [x₀]) = x₁ := by ext k; fin_cases k <;> simp [x₀, x₁]
    simp [x₀, r, G, hs, hx_ne.symm]
  have hL01 : L x₀ x₁ = 1 / 2 := by
    rw [hL_eval, zrpGenerator_mulVec_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    have hs : zrpStep x₀ 0 1 (by simp [x₀]) = x₁ := by ext k; fin_cases k <;> simp [x₀, x₁]
    simp [x₀, r, G, hs, hx_ne]
  have hL10 : L x₁ x₀ = 1 / 2 := by
    rw [hL_eval, zrpGenerator_mulVec_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    have hs : zrpStep x₁ 1 0 (by simp [x₁]) = x₀ := by ext k; fin_cases k <;> simp [x₀, x₁]
    simp [x₁, r, G, hs, hx_ne.symm]
  have hL11 : L x₁ x₁ = -(1 / 2) := by
    rw [hL_eval, zrpGenerator_mulVec_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    have hs : zrpStep x₁ 1 0 (by simp [x₁]) = x₀ := by ext k; fin_cases k <;> simp [x₀, x₁]
    simp [x₁, r, G, hs, hx_ne]
  have hderiv_entry (b : ZRPConfig 2 1) (τ : ℝ) :
      HasDerivAt (fun u ↦ NormedSpace.exp (u • L) x₀ b) ((NormedSpace.exp (τ • L) * L) x₀ b) τ :=
    HasFDerivAtFilter.of_isLittleOTVS
      ((((Matrix.hasDerivAt_exp_smul L τ).isLittleOTVS.proj x₀).proj b))
  have hb_const (τ : ℝ) : NormedSpace.exp (τ • L) x₀ x₀ + NormedSpace.exp (τ • L) x₀ x₁ = 1 := by
    let B : ℝ → ℝ := fun u ↦ NormedSpace.exp (u • L) x₀ x₀ + NormedSpace.exp (u • L) x₀ x₁
    have hB (u : ℝ) : HasDerivAt B 0 u := by
      refine ((hderiv_entry x₀ u).add (hderiv_entry x₁ u)).congr_deriv ?_
      simp only [Matrix.mul_apply, hsum_two, hL00, hL01, hL10, hL11]; ring
    have hEq := is_const_of_deriv_eq_zero (fun u ↦ (hB u).differentiableAt)
      (fun u ↦ (hB u).deriv) τ 0
    simpa [B, hx_ne] using hEq
  let A : ℝ → ℝ := fun u ↦ Real.exp u * (NormedSpace.exp (u • L) x₀ x₀ - 1 / 2)
  have hA_deriv (u : ℝ) : HasDerivAt A 0 u := by
    have h1 : HasDerivAt (fun v ↦ NormedSpace.exp (v • L) x₀ x₀ - 1 / 2)
        (-(NormedSpace.exp (u • L) x₀ x₀ - 1 / 2)) u := by
      refine ((hderiv_entry x₀ u).sub_const _).congr_deriv ?_
      simp only [Matrix.mul_apply, hsum_two, hL00, hL10]
      linarith [hb_const u]
    refine ((Real.hasDerivAt_exp u).mul h1).congr_deriv ?_; ring
  have hA_eq := is_const_of_deriv_eq_zero (fun u ↦ (hA_deriv u).differentiableAt)
    (fun u ↦ (hA_deriv u).deriv) (Real.log 2) 0
  have h00 : NormedSpace.exp (Real.log 2 • L) x₀ x₀ = 3 / 4 := by
    dsimp [A] at hA_eq; simp [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hA_eq; linarith
  have h01 : NormedSpace.exp (Real.log 2 • L) x₀ x₁ = 1 / 4 := by
    linarith [hb_const (Real.log 2), h00]
  refine ⟨2, 1, by omega, by omega, ν, hν_prob, hν_pos, G, hG, hIrr, (fun _ _ ↦ rfl), r, hr0,
    hr_pos, hr_mono, Real.log 2, Real.log_nonneg (by norm_num), diracDist x₀,
    isProbDist_diracDist x₀, ?_⟩
  have hL_ent : relEntropy (diracDist x₀ ᵥ* NormedSpace.exp (Real.log 2 • L))
      (zrpStationaryMeasure G r) = (3 / 4) * Real.log (3 / 2) + (1 / 4) * Real.log (1 / 2) := by
    rw [diracDist_vecMul, relEntropy_def, hsum_two, hπ0, hπ1, h00, h01]; norm_num
  have hR_ent : relEntropy (diracDist x₀) (zrpStationaryMeasure G r) = Real.log 2 := by
    rw [relEntropy_def, hsum_two, hπ0, hπ1]
    simp [diracDist_apply, hx_ne.symm]
  have hexp9 : Real.exp (-zrpLiteralDelta 1 r * Real.log 2) = 1 / 512 := by
    rw [hdelta, show (-(9 : ℝ) * Real.log 2) = -((9 : ℕ) * Real.log 2) by norm_num, Real.exp_neg,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
    norm_num
  have hlog_ineq : Real.log 2 < 2 * Real.log (27 / 16) := by
    have h2 : (2 : ℝ) * Real.log (27 / 16) = Real.log ((27 / 16 : ℝ) ^ (2 : ℕ)) := by
      rw [Real.log_pow]; norm_num
    rw [h2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hlog27 : Real.log (27 / 16) = 3 * Real.log (3 / 2) + Real.log (1 / 2) := by
    rw [show (27 / 16 : ℝ) = (3 / 2) ^ 3 * (1 / 2) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hL_ent, hR_ent, hexp9]
  linarith

/-- Joint non-vacuity witness for the mean-field Zero-Range Process curvature and entropy-decay
bounds: a 2-site, 2-particle inhomogeneous non-uniform mean-field ZRP (`ν = (1/3, 2/3)`) with
distinct nonlinear monotone site rates satisfying `zrpMinRateIncrement 2 r = 1 > 0`, non-negative
sectional curvature, geometric contraction, and exponential relative entropy decay. -/
theorem zrp_meanField_nonVacuity_witness :
    ∃ (n m : ℕ) (_ : 1 ≤ n) (_ : 1 ≤ m) (ν : Fin n → ℝ) (_ : IsProbDist ν)
      (_ : ∀ i, 0 < ν i) (G : Matrix (Fin n) (Fin n) ℝ) (_ : ∀ i j, G i j = ν j)
      (r : Fin n → ℕ → ℝ) (_ : ∀ i, r i 0 = 0) (_ : ∀ i k, 1 ≤ k → 0 < r i k)
      (_ : ∀ i, ∀ k ∈ Finset.Icc 1 m, r i (k - 1) ≤ r i k),
      0 < zrpMinRateIncrement m r ∧
      (∀ t : ℝ, 0 ≤ t →
        HasNonnegSectionalCurvature (NormedSpace.exp (t • zrpGenerator (m := m) G r)) ∧
        HasNonnegSectionalCurvature
          (adjointMatrix (NormedSpace.exp (t • zrpGenerator (m := m) G r))
            (zrpStationaryMeasure G r)) ∧
        HasGeometricContraction (NormedSpace.exp (t • zrpGenerator (m := m) G r))
          (1 - Real.exp (-zrpMinRateIncrement m r * t)) ∧
        ∀ μ : ZRPConfig n m → ℝ, IsProbDist μ →
          relEntropy (μ ᵥ* NormedSpace.exp (t • zrpGenerator (m := m) G r))
            (zrpStationaryMeasure G r) ≤
            Real.exp (-zrpMinRateIncrement m r * t) *
              relEntropy μ (zrpStationaryMeasure G r)) := by
  let ν : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 3 else 2 / 3
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ ν j
  let r : Fin 2 → ℕ → ℝ := fun i k ↦
    if i = 0 then (if k = 0 then 0 else if k = 1 then 1 else 3)
    else (if k = 0 then 0 else if k = 1 then 2 else 5)
  have hν_prob : IsProbDist ν :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [ν], by simp [ν, Fin.sum_univ_two]; norm_num⟩
  have hν_pos : ∀ i, 0 < ν i := fun i ↦ by fin_cases i <;> norm_num [ν]
  have hr0 : ∀ i, r i 0 = 0 := fun i ↦ by fin_cases i <;> simp [r]
  have hr_pos : ∀ i k, 1 ≤ k → 0 < r i k := fun i k hk ↦ by
    fin_cases i <;> dsimp [r] <;> split_ifs <;> first | omega | norm_num
  have hr_mono : ∀ i, ∀ k ∈ Finset.Icc 1 2, r i (k - 1) ≤ r i k := fun i k hk ↦ by
    rw [Finset.mem_Icc] at hk
    fin_cases i <;> rcases k with _ | _ | _ | k <;> dsimp [r] <;> first | omega | norm_num
  have hδ : zrpMinRateIncrement 2 r = 1 := by
    rw [zrpMinRateIncrement_def, dite_eq_left ⟨by omega, by omega⟩]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun p hp ↦ ?_)
    · exact (Finset.inf'_le (f := fun p : Fin 2 × ℕ ↦ r p.1 p.2 - r p.1 (p.2 - 1))
        (b := ((0 : Fin 2), 1))
        (Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩⟩)).trans_eq (by norm_num [r])
    · have hp2 := (Finset.mem_product.mp hp).2
      rw [Finset.mem_Icc] at hp2
      rcases p with ⟨i, k⟩
      fin_cases i <;> rcases k with _ | _ | _ | k <;> dsimp [r] <;> first | omega | norm_num
  have hG : IsStochasticMatrix G := isStochasticMatrix_of_meanField hν_prob fun _ _ ↦ rfl
  have hIrr : G.IsIrreducible :=
    isIrreducible_of_pos fun _ j ↦ by simp only [G, Matrix.of_apply]; exact hν_pos j
  refine ⟨2, 2, by omega, by omega, ν, hν_prob, hν_pos, G, (fun _ _ ↦ rfl), r, hr0, hr_pos,
    hr_mono, by rw [hδ]; norm_num, fun t ht ↦ ?_⟩
  exact ⟨(zrp_hasNonnegSectionalCurvature (by omega) (by omega) hG hIrr hr0 hr_pos hr_mono ht).1,
    (zrp_hasNonnegSectionalCurvature (by omega) (by omega) hG hIrr hr0 hr_pos hr_mono ht).2,
    zrp_meanField_hasGeometricContraction (by omega) (by omega) hν_prob hν_pos (fun _ _ ↦ rfl)
      hr0 hr_pos hr_mono ht,
    fun μ hμ ↦ zrp_meanField_mlsi (by omega) (by omega) hν_prob hν_pos (fun _ _ ↦ rfl)
      hr0 hr_pos hr_mono ht hμ⟩

end ZRPMeanFieldAndErratum

end Papers.arxiv_2401_17148
