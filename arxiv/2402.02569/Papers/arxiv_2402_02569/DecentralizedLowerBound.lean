module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyan Bai, Yuxing Liu, Luo Luo, "On the
   Complexity of Finite-Sum Smooth Optimization under the Polyak-{\L}ojasiewicz Condition",
   arXiv:2402.02569v1, https://arxiv.org/abs/2402.02569v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02569.HardInstance
public import Papers.arxiv_2402_02569.ScamanMixing
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Decentralized Lower Bounds for Communication and Time Complexity (`arXiv:2402.02569v1`)

This module formalizes Section 4 and Appendices B.1--B.3 of `arXiv:2402.02569v1`:

- **Alternating chain splitting** (`q1Hard`, `q2Hard`, `rHard`, `hDec`, eqs. `\label{eq:q1}`--
  `\label{eq:h}`): decomposition $g_{T,t}(\mathbf{x}) = q_1(\mathbf{b} - \mathbf{x}) +
  q_2(\mathbf{b} - \mathbf{x}) + r(\mathbf{x})$ for even $T > 0$ and agent assignment
  $h_i^{\mathcal{C}}$ on $\mathcal{C}$ and $\mathcal{C}_\sigma = \mathrm{farSet}(G, \mathcal{C},
  \sigma)$.
- **Lemma 4.1 (`decentralized_instance_props`)**:
  $(33/n + \max\{2/|\mathcal{C}|, 2/|\mathcal{C}_\sigma|\})$-mean-squared smoothness,
  $\frac{1}{anT}$-Polyak--Łojasiewicz property, and $h(\mathbf{0}) - h^* \le 3T/n$.
- **Lemma 4.2 (`decentralized_comm_time_lower_bound`, `decentralized_realTime_lower_bound`)**:
  repaired lower bounds $T t \sigma / 2$ on communication rounds and
  $T t (1 + \sigma \tau) / 2$ on elapsed time (in both discrete `DFOExecution` and
  concurrent `RealTimeDFO` models) under `t = hardTParam δ`, paired with an explicit compiling
  `DFOExecution` counterexample (`decentralized_comm_counterexample_t72`) under the literal formula
  $t_{\mathrm{lit}} = 2 \lfloor \log_{8/7}(2 / (3\delta)) \rfloor = 72$.
- **Theorem 4.3 (`thm_decentralized_lower_bound`)**:
  for all $L \ge 194 a \mu$, $\gamma \in (0, 1]$, $\epsilon \in (0, 0.01 \Delta)$, and $\tau \ge 0$,
  existence of a network $G$, exact-gap mixing matrix $\mathbf{W}$ ($\gamma(\mathbf{W}) = \gamma$),
  and $L$-mean-squared smooth, $\mu$-PL finite-sum instance in ambient dimension
  $d = \mathcal{O}(\kappa \log(\Delta / \epsilon))$ forcing
  $\Omega(\kappa / \sqrt{\gamma} \log(\Delta / \epsilon))$ communication rounds and
  $\Omega(\kappa (1 + \tau / \sqrt{\gamma}) \log(\Delta / \epsilon))$ time cost.

## Main declarations

- `Papers.arxiv_2402_02569.q1Hard`, `q2Hard`, `rHard`, `hDec`: splitting functions and agent
  objectives (`\label{eq:q1}`--`\label{eq:h}`).
- `Papers.arxiv_2402_02569.q1Hard_add_q2Hard_eq_qHard`, `gHard_eq_q1_add_q2_add_r`: exact
  decomposition identities.
- `Papers.arxiv_2402_02569.decentralized_instance_props`: Lemma 4.1.
- `Papers.arxiv_2402_02569.decentralized_comm_time_lower_bound`,
  `decentralized_realTime_lower_bound`: Lemma 4.2.
- `Papers.arxiv_2402_02569.decentralized_comm_counterexample_t72`: compiling `DFOExecution`
  counterexample to the unhalved $t = 72$ formula in Lemma 4.2.
- `Papers.arxiv_2402_02569.thm_decentralized_lower_bound`: Theorem 4.3.

## Source correspondence

- `main.tex`, lines 382--440 and 977--1212.

## Formalization Notes

- Lemma 4.2 (`main.tex:424`) and Theorem 4.3's proof (`main.tex:1130, 1184`) inherit the unhalved
  block-count formula $t = 2 \lfloor \log_{8/7}(2 / (3\delta)) \rfloor$ from Lemma 3.1(e): at
  $\delta = \frac{2}{3}(7/8)^{36} \in (0, 0.01)$ ($t_{\mathrm{lit}} = 72$) on the 2-node path graph
  `SimpleGraph.pathGraph 2` with $\mathcal{C} = \{0\}$, $\sigma = 1$, $T = 2$, an explicit
  `DFOExecution` (`decentralized_comm_counterexample_t72`) achieves $< 3 \alpha T \delta / n$
  suboptimality in $71 < 72 = T t_{\mathrm{lit}} \sigma / 2$ communication rounds. Using
  `hardTParam δ` restores Lemma 4.2 and Theorem 4.3 with explicit universal constants.
-/

public section

namespace Papers.arxiv_2402_02569

open Filter Topology BigOperators Set
open scoped RealInnerProductSpace

/-! ### Splitting functions $q_1, q_2, r$ and agent objectives $h_i^{\mathcal{C}}$ -/

private noncomputable def alphaSplit (T m : ℕ) : ℝ :=
  if m = 0 then 0 else if m % T = 0 then 7 / 8 else 1

private theorem alphaSplit_nonneg (T m : ℕ) : 0 ≤ alphaSplit T m := by
  unfold alphaSplit; split_ifs <;> norm_num

private theorem alphaSplit_le_one (T m : ℕ) : alphaSplit T m ≤ 1 := by
  unfold alphaSplit; split_ifs <;> norm_num

private theorem qHardPrev_eq_alphaSplit {T t : ℕ} (x : EuclideanSpace ℝ (Fin (T * t)))
    (m : Fin (T * t)) :
    qHardPrev T t x m =
      if hm : m.val = 0 then 0 else alphaSplit T m.val * x ⟨m.val - 1, by omega⟩ := by
  rw [qHardPrev_def]
  unfold alphaSplit
  split_ifs <;> simp

/-- Odd-step quadratic coupling
$q_1(\mathbf{x}) = \frac{1}{2}\sum_{k=0}^{Tt/2 - 1} (x_{2k} - x_{2k+1})^2$. -/
noncomputable def q1Hard (T t : ℕ) (x : EuclideanSpace ℝ (Fin (T * t))) : ℝ :=
  (1 / 2 : ℝ) * ∑ m : Fin (T * t),
    if m.val % 2 = 1 then (x m - qHardPrev T t x m) ^ 2 else 0

/-- Even-step and block-boundary quadratic coupling $q_2(\mathbf{x})$. -/
noncomputable def q2Hard (T t : ℕ) (x : EuclideanSpace ℝ (Fin (T * t))) : ℝ :=
  if 0 < T then
    (1 / 2 : ℝ) * ∑ m : Fin (T * t),
      if m.val % 2 = 0 then (x m - qHardPrev T t x m) ^ 2 else 0
  else 0

/-- Separable nonconvex bump sum $r(\mathbf{x}) = \sum_{m} \psi_{b_m}(b_m - x_m)$. -/
noncomputable def rHard (T t : ℕ) (x : EuclideanSpace ℝ (Fin (T * t))) : ℝ :=
  ∑ m : Fin (T * t), psi (hardB T t m) (hardB T t m - x m)

theorem rHard_def (T t : ℕ) (x : EuclideanSpace ℝ (Fin (T * t))) :
    rHard T t x = ∑ m : Fin (T * t), psi (hardB T t m) (hardB T t m - x m) := by rfl

/-- When $T$ is even, every odd coordinate index $m \equiv 1 \pmod 2$ is strictly inside a block
($m \not\equiv 0 \pmod T$), so `qHardPrev T t x m = x (m - 1)` and `q1Hard` sums adjacent pairs
$(x_{2k} - x_{2k+1})^2$. -/
theorem q1Hard_eq_sum_pairs {T t : ℕ} (hTeven : Even T)
    (x : EuclideanSpace ℝ (Fin (T * t))) :
    q1Hard T t x = (1 / 2 : ℝ) * ∑ k : Fin (T * t / 2),
      (x ⟨2 * k.val, by omega⟩ - x ⟨2 * k.val + 1, by omega⟩) ^ 2 := by
  rcases hTeven with ⟨K, rfl⟩
  unfold q1Hard; congr 1
  have hrew : ∀ m : Fin ((K + K) * t),
      (if m.val % 2 = 1 then (x m - qHardPrev (K + K) t x m) ^ 2 else 0) =
        if hm : m.val % 2 = 1 then (x ⟨m.val - 1, by omega⟩ - x m) ^ 2 else 0 := fun m ↦ by
    by_cases hm : m.val % 2 = 1
    · have hm0 : m.val ≠ 0 := by omega
      have hmodT : m.val % (K + K) ≠ 0 := fun hdiv ↦ by
        have h2 : 2 ∣ m.val :=
          dvd_trans ⟨K, by omega⟩ (Nat.dvd_of_mod_eq_zero hdiv)
        omega
      rw [qHardPrev_eq_alphaSplit]
      simp only [hm, ↓reduceIte, ↓reduceDIte, hm0, alphaSplit, hmodT, one_mul]; ring
    · simp [hm]
  simp_rw [hrew]
  let emb : Fin ((K + K) * t / 2) ↪ Fin ((K + K) * t) :=
    ⟨fun k ↦ ⟨2 * k.val + 1, by omega⟩, fun a b h ↦ Fin.ext (by
      have := congr_arg Fin.val h; dsimp at this; omega)⟩
  have hemb_val : ∀ k : Fin ((K + K) * t / 2), (emb k).val = 2 * k.val + 1 := fun _ ↦ rfl
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmem : (emb k).val % 2 = 1 := by rw [hemb_val]; omega
    simp only [hmem, ↓reduceDIte]
    have hpred : (⟨(emb k).val - 1, by omega⟩ : Fin ((K + K) * t)) = ⟨2 * k.val, by omega⟩ :=
      Fin.ext (by dsimp; rw [hemb_val]; omega)
    rw [hpred, show emb k = ⟨2 * k.val + 1, by omega⟩ from rfl]
  · intro m _ hm_not
    have hnot_odd : ¬ (m.val % 2 = 1) := fun hodd ↦ hm_not <| by
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨⟨m.val / 2, by omega⟩, Fin.ext (by rw [hemb_val]; dsimp; omega)⟩
    simp [hnot_odd]

/-- Exact quadratic splitting $q_1(\mathbf{y}) + q_2(\mathbf{y}) = q_{T,t}(\mathbf{y})$
for $T > 0$. -/
theorem q1Hard_add_q2Hard_eq_qHard {T t : ℕ} (hT : 0 < T)
    (y : EuclideanSpace ℝ (Fin (T * t))) :
    q1Hard T t y + q2Hard T t y = qHard T t y := by
  rw [qHard_eq_sum_sq hT]
  unfold q1Hard q2Hard
  simp only [hT, ↓reduceIte, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rcases Nat.mod_two_eq_zero_or_one m.val with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Exact objective decomposition $g_{T,t}(\mathbf{x}) = q_1(\mathbf{b} - \mathbf{x}) +
q_2(\mathbf{b} - \mathbf{x}) + r(\mathbf{x})$ for $T > 0$. -/
theorem gHard_eq_q1_add_q2_add_r {T t : ℕ} (hT : 0 < T)
    (x : EuclideanSpace ℝ (Fin (T * t))) :
    gHard T t x = q1Hard T t (hardB T t - x) + q2Hard T t (hardB T t - x) + rHard T t x := by
  rw [q1Hard_add_q2Hard_eq_qHard hT, gHard_def, rHard_def]

/-- Decentralized agent objective $h_i^{\mathcal{C}} : \mathbb{R}^{Tt} \to \mathbb{R}$ assigning
$q_1 / |\mathcal{C}|$ to agents in $\mathcal{C}$ and $q_2 / |\mathcal{C}_\sigma|$ to agents in
$\mathcal{C}_\sigma$. -/
noncomputable def hDec {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) (σ T t : ℕ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin (T * t))) : ℝ :=
  if i ∈ C then rHard T t x / n + q1Hard T t (hardB T t - x) / C.card
  else if i ∈ farSet G C σ then rHard T t x / n + q2Hard T t (hardB T t - x) / (farSet G C σ).card
  else rHard T t x / n

theorem hDec_def {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) (σ T t : ℕ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin (T * t))) :
    hDec G C σ T t i x =
      if i ∈ C then rHard T t x / n + q1Hard T t (hardB T t - x) / C.card
      else if i ∈ farSet G C σ then
        rHard T t x / n + q2Hard T t (hardB T t - x) / (farSet G C σ).card
      else rHard T t x / n := by rfl

/-- Finite-sum average identity
$\frac{1}{n}\sum_{i=1}^n h_i^{\mathcal{C}}(\mathbf{x}) = g_{T,t}(\mathbf{x}) / n$. -/
theorem finiteSumObj_hDec_eq {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    {σ T t : ℕ} (hn : 0 < n) (hT : 0 < T) (hσ : 1 ≤ σ)
    (hC : C.Nonempty) (hCσ : (farSet G C σ).Nonempty)
    (x : EuclideanSpace ℝ (Fin (T * t))) :
    TauCeti.finiteSumObj (hDec G C σ T t) x = gHard T t x / n := by
  have hdisj : Disjoint C (farSet G C σ) := disjoint_farSet G C hσ
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hCR : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
  have hCσR : ((farSet G C σ).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hCσ.card_pos.ne'
  have hpoint : ∀ i : Fin n, hDec G C σ T t i x =
      rHard T t x / n + (if i ∈ C then q1Hard T t (hardB T t - x) / C.card else 0) +
        (if i ∈ farSet G C σ then q2Hard T t (hardB T t - x) / (farSet G C σ).card else 0) := by
    intro i; rw [hDec_def]
    by_cases hiC : i ∈ C
    · simp [hiC, Finset.disjoint_left.mp hdisj hiC]
    · by_cases hiFar : i ∈ farSet G C σ <;> simp [hiC, hiFar]
  rw [TauCeti.finiteSumObj_def]; simp_rw [hpoint, Finset.sum_add_distrib]
  have hs1 : ∑ _i : Fin n, rHard T t x / (n : ℝ) = rHard T t x := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hnR]
  have hs2 : (∑ i : Fin n, if i ∈ C then q1Hard T t (hardB T t - x) / C.card else 0) =
      q1Hard T t (hardB T t - x) := by
    rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
    field_simp [hCR]
  have hs3 : (∑ i : Fin n,
      if i ∈ farSet G C σ then q2Hard T t (hardB T t - x) / (farSet G C σ).card else 0) =
      q2Hard T t (hardB T t - x) := by
    rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
    field_simp [hCσR]
  rw [hs1, hs2, hs3, gHard_eq_q1_add_q2_add_r hT]; ring

/-! ### Gradients, $2$-smoothness of $q_1, q_2$, $33$-smoothness of $r$, and Lemma 4.1 -/

private noncomputable def qSplitDiff (T t : ℕ) (u : EuclideanSpace ℝ (Fin (T * t)))
    (m : Fin (T * t)) : ℝ := u m - qHardPrev T t u m

private noncomputable def qSplitDiffCLM (T t : ℕ) (m : Fin (T * t)) :
    EuclideanSpace ℝ (Fin (T * t)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ qSplitDiff T t u m
      map_add' := fun u v ↦ by
        simp only [qSplitDiff, PiLp.add_apply, qHardPrev_eq_alphaSplit]; split_ifs <;> ring
      map_smul' := fun c u ↦ by
        simp only [qSplitDiff, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
          qHardPrev_eq_alphaSplit]; split_ifs <;> ring }

private noncomputable def qParityGradCoord (rem T t : ℕ) (u : EuclideanSpace ℝ (Fin (T * t)))
    (m : Fin (T * t)) : ℝ :=
  (if m.val % 2 = rem then qSplitDiff T t u m else 0) -
    if hm : m.val + 1 < T * t then
      if (m.val + 1) % 2 = rem then
        alphaSplit T (m.val + 1) * qSplitDiff T t u ⟨m.val + 1, hm⟩
      else 0
    else 0

private noncomputable def qParityGrad (rem T t : ℕ) (u : EuclideanSpace ℝ (Fin (T * t))) :
    EuclideanSpace ℝ (Fin (T * t)) :=
  WithLp.toLp 2 fun m ↦ qParityGradCoord rem T t u m

private theorem qParityGrad_sub (rem T t : ℕ) (u v : EuclideanSpace ℝ (Fin (T * t))) :
    qParityGrad rem T t u - qParityGrad rem T t v = qParityGrad rem T t (u - v) := by
  ext m
  change qParityGradCoord rem T t u m - qParityGradCoord rem T t v m =
    qParityGradCoord rem T t (u - v) m
  have hdiff : ∀ k : Fin (T * t),
      qSplitDiff T t (u - v) k = qSplitDiff T t u k - qSplitDiff T t v k := fun k ↦ by
    simp only [qSplitDiff, PiLp.sub_apply, qHardPrev_eq_alphaSplit]; split_ifs <;> ring
  simp only [qParityGradCoord, hdiff]; split_ifs <;> ring

private theorem sum_shift_pred_fin {d : ℕ} (f : (m : Fin d) → m.val ≠ 0 → ℝ) :
    ∑ m : Fin d, (if hm : m.val = 0 then 0 else f m hm) =
      ∑ r : Fin d,
        (if hr : r.val + 1 < d then f ⟨r.val + 1, hr⟩ (Nat.succ_ne_zero _) else 0) := by
  rcases d with _ | d'
  · simp
  · rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, ↓reduceDIte, zero_add, Fin.val_succ, Fin.val_castSucc, Fin.val_last,
      lt_irrefl, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr : r.val + 1 < d' + 1 := Nat.succ_lt_succ r.isLt
    simp only [hr, Nat.succ_ne_zero, ↓reduceDIte]; rfl

private theorem sum_qParityGradCoord_mul (rem T t : ℕ) (u v : EuclideanSpace ℝ (Fin (T * t))) :
    ∑ m : Fin (T * t), qParityGradCoord rem T t u m * v m =
      ∑ m : Fin (T * t),
        if m.val % 2 = rem then qSplitDiff T t u m * qSplitDiff T t v m else 0 := by
  have h1 : ∀ m : Fin (T * t),
      (if m.val % 2 = rem then qSplitDiff T t u m * qSplitDiff T t v m else 0) =
        (if m.val % 2 = rem then qSplitDiff T t u m else 0) * v m -
          (if hm : m.val = 0 then 0 else if m.val % 2 = rem then
             alphaSplit T m.val * qSplitDiff T t u m * v ⟨m.val - 1, by omega⟩ else 0) := fun m ↦ by
    simp only [qSplitDiff, qHardPrev_eq_alphaSplit]; split_ifs <;> ring
  simp_rw [h1, Finset.sum_sub_distrib]
  rw [sum_shift_pred_fin (d := T * t) (fun m _ ↦ if m.val % 2 = rem then
      alphaSplit T m.val * qSplitDiff T t u m * v ⟨m.val - 1, by omega⟩ else 0),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [qParityGradCoord]; split_ifs
  · rw [show (⟨r.val + 1 - 1, by omega⟩ : Fin (T * t)) = r from Fin.ext (by simp)]; ring
  · ring
  · ring
  · rw [show (⟨r.val + 1 - 1, by omega⟩ : Fin (T * t)) = r from Fin.ext (by simp)]; ring
  · ring
  · ring

private theorem hasGradientAt_qParity (rem T t : ℕ) (u : EuclideanSpace ℝ (Fin (T * t))) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin (T * t)) ↦ (1 / 2 : ℝ) * ∑ m : Fin (T * t),
      if m.val % 2 = rem then (qSplitDiff T t z m) ^ 2 else 0) (qParityGrad rem T t u) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfd : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin (T * t)) ↦ (1 / 2 : ℝ) * ∑ m : Fin (T * t),
        if m.val % 2 = rem then (qSplitDiffCLM T t m z) ^ 2 else 0)
      ((1 / 2 : ℝ) • ∑ m : Fin (T * t),
        if m.val % 2 = rem then ((2 : ℝ) * qSplitDiffCLM T t m u) • qSplitDiffCLM T t m else 0)
      u := by
    refine (HasFDerivAt.fun_sum fun m _ ↦ ?_).const_mul (1 / 2 : ℝ)
    by_cases hm : m.val % 2 = rem
    · simp only [hm, ↓reduceIte]
      refine (((hasDerivAt_id' (qSplitDiffCLM T t m u)).pow 2).hasFDerivAt.comp u
        (qSplitDiffCLM T t m).hasFDerivAt).congr_fderiv ?_
      ext w; simp [mul_comm]
    · simp only [hm, ↓reduceIte]; exact hasFDerivAt_const 0 u
  refine hfd.congr_fderiv ?_; ext v
  simp only [smul_apply, sum_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, qParityGrad]
  have hrhs : ∑ m : Fin (T * t), v m * qParityGradCoord rem T t u m =
      ∑ m : Fin (T * t), qParityGradCoord rem T t u m * v m :=
    Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  change (1 / 2 : ℝ) * ∑ m : Fin (T * t),
      (if m.val % 2 = rem then ((2 : ℝ) * qSplitDiffCLM T t m u) • qSplitDiffCLM T t m else 0) v =
    ∑ m : Fin (T * t), v m * qParityGradCoord rem T t u m
  rw [hrhs, sum_qParityGradCoord_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : m.val % 2 = rem
  · simp only [hm, ↓reduceIte, smul_apply, smul_eq_mul]
    change (1 / 2 : ℝ) * (2 * qSplitDiff T t u m * qSplitDiff T t v m) =
      qSplitDiff T t u m * qSplitDiff T t v m; ring
  · simp [hm]

private theorem hasGradientAt_q1Hard_sub (T t : ℕ) (x : EuclideanSpace ℝ (Fin (T * t))) :
    HasGradientAt (fun z ↦ q1Hard T t (hardB T t - z)) (-qParityGrad 1 T t (hardB T t - x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (T * t)) ↦ hardB T t - z)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (T * t)))) x :=
    ((hasFDerivAt_const (hardB T t) x).sub
      (ContinuousLinearMap.id ℝ _).hasFDerivAt).congr_fderiv (zero_sub _)
  have hq : HasFDerivAt (q1Hard T t)
      (InnerProductSpace.toDual ℝ _ (qParityGrad 1 T t (hardB T t - x))) (hardB T t - x) :=
    hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_qParity 1 T t (hardB T t - x))
  refine (hq.comp x hsub).congr_fderiv ?_; ext v; simp

private theorem hasGradientAt_q2Hard_sub {T t : ℕ} (hT : 0 < T)
    (x : EuclideanSpace ℝ (Fin (T * t))) :
    HasGradientAt (fun z ↦ q2Hard T t (hardB T t - z)) (-qParityGrad 0 T t (hardB T t - x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (T * t)) ↦ hardB T t - z)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (T * t)))) x :=
    ((hasFDerivAt_const (hardB T t) x).sub
      (ContinuousLinearMap.id ℝ _).hasFDerivAt).congr_fderiv (zero_sub _)
  have hq_eq : q2Hard T t = fun z ↦ (1 / 2 : ℝ) * ∑ m : Fin (T * t),
      if m.val % 2 = 0 then (qSplitDiff T t z m) ^ 2 else 0 := by
    ext z; simp [q2Hard, hT, qSplitDiff]
  have hq : HasFDerivAt (q2Hard T t)
      (InnerProductSpace.toDual ℝ _ (qParityGrad 0 T t (hardB T t - x))) (hardB T t - x) := by
    rw [hq_eq]; exact hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_qParity 0 T t (hardB T t - x))
  refine (hq.comp x hsub).congr_fderiv ?_; ext v; simp

private noncomputable def rHardGrad (T t : ℕ) (x : EuclideanSpace ℝ (Fin (T * t))) :
    EuclideanSpace ℝ (Fin (T * t)) :=
  WithLp.toLp 2 fun m ↦ -psiDeriv (hardB T t m) (hardB T t m - x m)

private theorem hasGradientAt_rHard {T t : ℕ} (hT : 0 < T)
    (x : EuclideanSpace ℝ (Fin (T * t))) :
    HasGradientAt (rHard T t) (rHardGrad T t x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfd : HasFDerivAt (rHard T t)
      (∑ m : Fin (T * t),
        (-psiDeriv (hardB T t m) (hardB T t m - x m)) • EuclideanSpace.proj (𝕜 := ℝ) m) x := by
    refine HasFDerivAt.fun_sum fun m _ ↦ ?_
    have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (T * t)) ↦ hardB T t m - z m)
        (-(EuclideanSpace.proj (𝕜 := ℝ) m)) x :=
      ((hasFDerivAt_const (hardB T t m) x).sub
        (EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt).congr_fderiv (zero_sub _)
    refine ((hasDerivAt_psi (hardB_pos hT m) (hardB T t m - x m)).hasFDerivAt.comp x
      hsub).congr_fderiv ?_
    ext v; simp [mul_comm]
  refine hfd.congr_fderiv ?_; ext v
  simp only [sum_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, rHardGrad]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  change -psiDeriv (hardB T t m) (hardB T t m - x m) * v m =
    v m * -psiDeriv (hardB T t m) (hardB T t m - x m); ring

private theorem norm_qParityGrad_le {rem T t : ℕ} (_hrem : rem < 2)
    (w : EuclideanSpace ℝ (Fin (T * t))) :
    ‖qParityGrad rem T t w‖ ≤ 2 * ‖w‖ := by
  have hsq : ‖qParityGrad rem T t w‖ ^ 2 ≤ (2 * ‖w‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    have hpt : ∀ m : Fin (T * t), (qParityGrad rem T t w m) ^ 2 ≤
        (if m.val % 2 = rem then (qSplitDiff T t w m) ^ 2 else 0) +
          if hm : m.val + 1 < T * t then
            if (m.val + 1) % 2 = rem then (qSplitDiff T t w ⟨m.val + 1, hm⟩) ^ 2 else 0
          else 0 := fun m ↦ by
      change (qParityGradCoord rem T t w m) ^ 2 ≤ _; unfold qParityGradCoord
      by_cases h1 : m.val % 2 = rem
      · simp only [h1, show (m.val + 1) % 2 ≠ rem by omega, ↓reduceIte]; split_ifs <;> linarith
      · simp only [h1, ↓reduceIte, zero_sub, zero_add]
        split_ifs with hm h2
        · have ha2 : (alphaSplit T (m.val + 1)) ^ 2 ≤ 1 := by
            nlinarith [alphaSplit_nonneg T (m.val + 1), alphaSplit_le_one T (m.val + 1)]
          rw [neg_sq, mul_pow]; nlinarith [sq_nonneg (qSplitDiff T t w ⟨m.val + 1, hm⟩)]
        all_goals norm_num
    have hsum1 := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ hpt m
    rw [Finset.sum_add_distrib, ← sum_shift_pred_fin (d := T * t)
      (fun m _ ↦ if m.val % 2 = rem then (qSplitDiff T t w m) ^ 2 else 0),
      ← Finset.sum_add_distrib] at hsum1
    have hpair : ∀ m : Fin (T * t),
        (if m.val % 2 = rem then (qSplitDiff T t w m) ^ 2 else 0) +
          (if hm : m.val = 0 then 0
           else if m.val % 2 = rem then (qSplitDiff T t w m) ^ 2 else 0) ≤
        (if m.val % 2 = rem then 4 * (w m) ^ 2 else 0) +
          (if hm : m.val = 0 then 0
           else if m.val % 2 = rem then 4 * (w ⟨m.val - 1, by omega⟩) ^ 2 else 0) := fun m ↦ by
      by_cases hmod : m.val % 2 = rem
      · by_cases hm0 : m.val = 0
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hmod h),
            dite_eq_left_iff.mpr (fun h ↦ absurd hm0 h),
            dite_eq_left_iff.mpr (fun h ↦ absurd hm0 h)]
          simp only [qSplitDiff, qHardPrev_eq_alphaSplit, hm0, ↓reduceDIte, sub_zero, add_zero]
          nlinarith [sq_nonneg (w m)]
        · simp only [hmod, hm0, ↓reduceIte, ↓reduceDIte, qSplitDiff, qHardPrev_eq_alphaSplit]
          have ha2 : (alphaSplit T m.val) ^ 2 ≤ 1 := by
            nlinarith [alphaSplit_nonneg T m.val, alphaSplit_le_one T m.val]
          have hsq' : (alphaSplit T m.val * w ⟨m.val - 1, by omega⟩) ^ 2 ≤
              (w ⟨m.val - 1, by omega⟩) ^ 2 := by
            rw [mul_pow]; nlinarith [sq_nonneg (w ⟨m.val - 1, by omega⟩)]
          nlinarith [sq_nonneg (w m + alphaSplit T m.val * w ⟨m.val - 1, by omega⟩)]
      · simp [hmod]
    have hsum2 := hsum1.trans (Finset.sum_le_sum fun m _ ↦ hpair m)
    rw [Finset.sum_add_distrib, sum_shift_pred_fin (d := T * t)
      (fun m _ ↦ if m.val % 2 = rem then 4 * (w ⟨m.val - 1, by omega⟩) ^ 2 else 0),
      ← Finset.sum_add_distrib] at hsum2
    refine hsum2.trans (by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_
      by_cases h1 : r.val % 2 = rem
      · simp only [h1, show (r.val + 1) % 2 ≠ rem by omega, ↓reduceIte]; split_ifs <;> linarith
      · simp only [h1, ↓reduceIte, zero_add]
        split_ifs with hr h2
        · rw [show (⟨r.val + 1 - 1, by omega⟩ : Fin (T * t)) = r from Fin.ext (by simp)]; linarith
        all_goals positivity)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private theorem isSmooth_q1Hard_sub (T t : ℕ) :
    IsSmooth 2 (fun z ↦ q1Hard T t (hardB T t - z)) := by
  refine (isSmooth_of_hasGradientAt (L := 2) (by norm_num) (hasGradientAt_q1Hard_sub T t)
    fun x y ↦ ?_).1
  have hsub : -qParityGrad 1 T t (hardB T t - x) - (-qParityGrad 1 T t (hardB T t - y)) =
      qParityGrad 1 T t (x - y) := by
    rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, qParityGrad_sub]; congr 1; abel
  rw [hsub]; exact norm_qParityGrad_le (by norm_num) (x - y)

private theorem isSmooth_q2Hard_sub {T t : ℕ} (hT : 0 < T) :
    IsSmooth 2 (fun z ↦ q2Hard T t (hardB T t - z)) := by
  refine (isSmooth_of_hasGradientAt (L := 2) (by norm_num) (hasGradientAt_q2Hard_sub hT)
    fun x y ↦ ?_).1
  have hsub : -qParityGrad 0 T t (hardB T t - x) - (-qParityGrad 0 T t (hardB T t - y)) =
      qParityGrad 0 T t (x - y) := by
    rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, qParityGrad_sub]; congr 1; abel
  rw [hsub]; exact norm_qParityGrad_le (by norm_num) (x - y)

private theorem isSmooth_rHard {T t : ℕ} (hT : 0 < T) : IsSmooth 33 (rHard T t) := by
  refine (isSmooth_of_hasGradientAt (L := 33) (by norm_num) (hasGradientAt_rHard hT)
    fun x y ↦ ?_).1
  have hsq : ‖rHardGrad T t x - rHardGrad T t y‖ ^ 2 ≤ (33 * ‖x - y‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    simp only [Real.norm_eq_abs, sq_abs]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    change (-psiDeriv (hardB T t m) (hardB T t m - x m) -
        (-psiDeriv (hardB T t m) (hardB T t m - y m))) ^ 2 ≤ 33 ^ 2 * (x m - y m) ^ 2
    have hlip := abs_psiDeriv_sub_le (hardB_pos hT m) (hardB T t m - y m) (hardB T t m - x m)
    rw [show (hardB T t m - y m) - (hardB T t m - x m) = x m - y m by ring] at hlip
    have hsq_m := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hlip
    rwa [mul_pow, sq_abs, sq_abs, show (psiDeriv (hardB T t m) (hardB T t m - y m) -
      psiDeriv (hardB T t m) (hardB T t m - x m)) ^ 2 =
      (-psiDeriv (hardB T t m) (hardB T t m - x m) -
        (-psiDeriv (hardB T t m) (hardB T t m - y m))) ^ 2 by ring] at hsq_m
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private theorem isSmooth_div_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L c : ℝ} {g : E → ℝ} (hg : IsSmooth L g) (hc : 0 ≤ c) :
    IsSmooth (L / c) (fun x ↦ g x / c) := by
  rw [show (fun x ↦ g x / c) = fun x ↦ c⁻¹ * g ((1 : ℝ) • x) by ext x; simp [div_eq_inv_mul],
    div_eq_inv_mul]
  simpa using hg.scale (α := c⁻¹) (β := 1) (inv_nonneg.mpr hc)

private theorem hasGradientAt_add_fun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {g₁ g₂ : E → ℝ} {v₁ v₂ x : E}
    (h₁ : HasGradientAt g₁ v₁ x) (h₂ : HasGradientAt g₂ v₂ x) :
    HasGradientAt (fun z ↦ g₁ z + g₂ z) (v₁ + v₂) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at h₁ h₂ ⊢
  exact (h₁.add h₂).congr_fderiv (by ext w; simp)

private theorem hasGradientAt_const_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {g : E → ℝ} {v x : E}
    (hg : HasGradientAt g v x) (c : ℝ) :
    HasGradientAt (fun z ↦ c * g z) (c • v) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢
  exact (hg.const_mul c).congr_fderiv (by ext w; simp)

private theorem isSmooth_add_fun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L₁ L₂ : ℝ} {g₁ g₂ : E → ℝ} (h₁ : IsSmooth L₁ g₁) (h₂ : IsSmooth L₂ g₂) :
    IsSmooth (L₁ + L₂) (fun x ↦ g₁ x + g₂ x) := by
  refine (isSmooth_of_hasGradientAt (add_nonneg h₁.nonneg h₂.nonneg)
    (fun x ↦ hasGradientAt_add_fun (h₁.differentiable x).hasGradientAt
      (h₂.differentiable x).hasGradientAt) fun x y ↦ ?_).1
  calc
    ‖(gradient g₁ x + gradient g₂ x) - (gradient g₁ y + gradient g₂ y)‖
        = ‖(gradient g₁ x - gradient g₁ y) + (gradient g₂ x - gradient g₂ y)‖ := by congr 1; abel
    _ ≤ ‖gradient g₁ x - gradient g₁ y‖ + ‖gradient g₂ x - gradient g₂ y‖ := norm_add_le _ _
    _ ≤ L₁ * ‖x - y‖ + L₂ * ‖x - y‖ := add_le_add (h₁.lipschitz x y) (h₂.lipschitz x y)
    _ = (L₁ + L₂) * ‖x - y‖ := by ring

/-- The decentralized split instance $\{h_i^{\mathcal{C}}\}_{i=1}^n$ is
$(33/n + \max\{2/|\mathcal{C}|, 2/|\mathcal{C}_\sigma|\})$-mean-squared smooth, its average
$h = g_{T,t} / n$ is $1 / (a n T)$-PL, and $h(\mathbf{0}) - h^* \le 3 T / n$. -/
theorem decentralized_instance_props {n σ T t : ℕ} (G : SimpleGraph (Fin n))
    (C : Finset (Fin n)) (hn : 0 < n) (hT : 0 < T) (hσ : 1 ≤ σ)
    (hC : C.Nonempty) (hCσ : (farSet G C σ).Nonempty) :
    IsMeanSquaredSmooth
        (33 / (n : ℝ) + max (2 / (C.card : ℝ)) (2 / ((farSet G C σ).card : ℝ)))
        (hDec G C σ T t) ∧
      IsPL (1 / (plConstA * (n : ℝ) * (T : ℝ)))
        (TauCeti.finiteSumObj (hDec G C σ T t)) ∧
      TauCeti.finiteSumObj (hDec G C σ T t) 0 -
        optVal (TauCeti.finiteSumObj (hDec G C σ T t)) ≤ 3 * (T : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hC_pos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC.card_pos
  have hCσ_pos : (0 : ℝ) < (farSet G C σ).card := Nat.cast_pos.mpr hCσ.card_pos
  set Ldec : ℝ := 33 / (n : ℝ) + max (2 / (C.card : ℝ)) (2 / ((farSet G C σ).card : ℝ))
  have hEach : ∀ i : Fin n, IsSmooth Ldec (hDec G C σ T t i) := fun i ↦ by
    by_cases hiC : i ∈ C
    · rw [show hDec G C σ T t i = fun x ↦ rHard T t x / (n : ℝ) +
          q1Hard T t (hardB T t - x) / (C.card : ℝ) by ext x; simp [hDec, hiC]]
      exact (isSmooth_add_fun (isSmooth_div_const (isSmooth_rHard hT) hn_pos.le)
        (isSmooth_div_const (isSmooth_q1Hard_sub T t) hC_pos.le)).mono
        (add_le_add_right (le_max_left _ _) _)
    · by_cases hiFar : i ∈ farSet G C σ
      · rw [show hDec G C σ T t i = fun x ↦ rHard T t x / (n : ℝ) +
            q2Hard T t (hardB T t - x) / ((farSet G C σ).card : ℝ) by
          ext x; simp [hDec, hiC, hiFar]]
        exact (isSmooth_add_fun (isSmooth_div_const (isSmooth_rHard hT) hn_pos.le)
          (isSmooth_div_const (isSmooth_q2Hard_sub hT) hCσ_pos.le)).mono
          (add_le_add_right (le_max_right _ _) _)
      · rw [show hDec G C σ T t i = fun x ↦ rHard T t x / (n : ℝ) by ext x; simp [hDec, hiC, hiFar]]
        have hmax_nn : 0 ≤ max (2 / (C.card : ℝ)) (2 / ((farSet G C σ).card : ℝ)) :=
          le_trans (by positivity) (le_max_left _ _)
        exact (isSmooth_div_const (isSmooth_rHard hT) hn_pos.le).mono (by dsimp [Ldec]; linarith)
  have hObj_eq : TauCeti.finiteSumObj (hDec G C σ T t) =
      fun x ↦ (n : ℝ)⁻¹ * gHard T t ((1 : ℝ) • x) := by
    ext x; rw [finiteSumObj_hDec_eq G C hn hT hσ hC hCσ x, div_eq_inv_mul, one_smul]
  refine ⟨isMeanSquaredSmooth_of_forall_isSmooth (by positivity) hEach, ?_, ?_⟩
  · rw [hObj_eq]
    have hsc := (isPL_gHard hT (t := t)).scale (α := (n : ℝ)⁻¹) (β := 1)
      (inv_pos.mpr hn_pos) one_pos
    rwa [show (n : ℝ)⁻¹ * (1 : ℝ) ^ 2 * (1 / (plConstA * (T : ℝ))) =
      1 / (plConstA * (n : ℝ) * (T : ℝ)) by field_simp [hn_pos.ne']] at hsc
  · rw [hObj_eq]
    have hopt := (optVal_scale (isLowerBounded_gHard T t) (inv_nonneg.mpr hn_pos.le)
      (one_ne_zero (α := ℝ))).2
    dsimp only; rw [hopt, one_smul, ← mul_sub, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (gHard_zero_le hT) (inv_nonneg.mpr hn_pos.le)

/-! ### Zero-chain parity propagation and Lemma 4.2 -/

private theorem hasGradientAt_hDec {n T t : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (σ : ℕ) (hT : 0 < T) (i : Fin n) (x : EuclideanSpace ℝ (Fin (T * t))) :
    HasGradientAt (hDec G C σ T t i)
      ((n : ℝ)⁻¹ • rHardGrad T t x +
        if i ∈ C then (C.card : ℝ)⁻¹ • (-qParityGrad 1 T t (hardB T t - x))
        else if i ∈ farSet G C σ then
          ((farSet G C σ).card : ℝ)⁻¹ • (-qParityGrad 0 T t (hardB T t - x))
        else 0) x := by
  have hr : HasGradientAt (fun z ↦ rHard T t z / (n : ℝ)) ((n : ℝ)⁻¹ • rHardGrad T t x) x := by
    rw [show (fun z ↦ rHard T t z / (n : ℝ)) = fun z ↦ (n : ℝ)⁻¹ * rHard T t z by ext z; ring]
    exact hasGradientAt_const_mul (hasGradientAt_rHard hT x) _
  by_cases hiC : i ∈ C
  · have hq : HasGradientAt (fun z ↦ q1Hard T t (hardB T t - z) / (C.card : ℝ))
        ((C.card : ℝ)⁻¹ • (-qParityGrad 1 T t (hardB T t - x))) x := by
      rw [show (fun z ↦ q1Hard T t (hardB T t - z) / (C.card : ℝ)) =
        fun z ↦ (C.card : ℝ)⁻¹ * q1Hard T t (hardB T t - z) by ext z; ring]
      exact hasGradientAt_const_mul (hasGradientAt_q1Hard_sub T t x) _
    rw [show hDec G C σ T t i = fun z ↦ rHard T t z / (n : ℝ) +
      q1Hard T t (hardB T t - z) / (C.card : ℝ) by ext z; simp [hDec, hiC]]
    simp only [hiC, ↓reduceIte]; exact hasGradientAt_add_fun hr hq
  · by_cases hiFar : i ∈ farSet G C σ
    · have hq : HasGradientAt (fun z ↦ q2Hard T t (hardB T t - z) / ((farSet G C σ).card : ℝ))
          (((farSet G C σ).card : ℝ)⁻¹ • (-qParityGrad 0 T t (hardB T t - x))) x := by
        rw [show (fun z ↦ q2Hard T t (hardB T t - z) / ((farSet G C σ).card : ℝ)) =
          fun z ↦ ((farSet G C σ).card : ℝ)⁻¹ * q2Hard T t (hardB T t - z) by ext z; ring]
        exact hasGradientAt_const_mul (hasGradientAt_q2Hard_sub hT x) _
      rw [show hDec G C σ T t i = fun z ↦ rHard T t z / (n : ℝ) +
        q2Hard T t (hardB T t - z) / ((farSet G C σ).card : ℝ) by
        ext z; simp [hDec, hiC, hiFar]]
      simp only [hiC, hiFar, ↓reduceIte]; exact hasGradientAt_add_fun hr hq
    · rw [show hDec G C σ T t i = fun z ↦ rHard T t z / (n : ℝ) by ext z; simp [hDec, hiC, hiFar]]
      simp only [hiC, hiFar, ↓reduceIte, add_zero]; exact hr

private theorem gradient_hDec_eq {n T t : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (σ : ℕ) (hT : 0 < T) (i : Fin n) (x : EuclideanSpace ℝ (Fin (T * t))) :
    gradient (hDec G C σ T t i) x =
      (n : ℝ)⁻¹ • rHardGrad T t x +
        if i ∈ C then (C.card : ℝ)⁻¹ • (-qParityGrad 1 T t (hardB T t - x))
        else if i ∈ farSet G C σ then
          ((farSet G C σ).card : ℝ)⁻¹ • (-qParityGrad 0 T t (hardB T t - x))
        else 0 :=
  (hasGradientAt_hDec G C σ hT i x).gradient

private theorem gradient_rHard_prefix {T t : ℕ} (hT : 0 < T) (s : ℕ)
    {x : EuclideanSpace ℝ (Fin (T * t))} (hx : IsSupportedPrefix s x) :
    IsSupportedPrefix s (rHardGrad T t x) := by
  rw [isSupportedPrefix_iff]; intro m hm
  change -psiDeriv (hardB T t m) (hardB T t m - x m) = 0
  rw [hx.apply_eq_zero m hm, sub_zero, psiDeriv_self (hardB_pos hT m).le, neg_zero]

private theorem gradient_qParity_sub_prefix {rem T t : ℕ} (hT : 0 < T) (s : ℕ)
    {x : EuclideanSpace ℝ (Fin (T * t))} (hx : IsSupportedPrefix s x) :
    IsSupportedPrefix (if s % 2 = rem then s + 1 else s)
      (-qParityGrad rem T t (hardB T t - x)) := by
  rw [isSupportedPrefix_iff]; intro m hm
  set u := hardB T t - x
  have hu_eq : ∀ r : Fin (T * t), s ≤ r.val → u r = hardB T t r := fun r hr ↦ by
    simp [u, hx.apply_eq_zero r hr]
  have hqd0 : ∀ r : Fin (T * t), s < r.val → qSplitDiff T t u r = 0 := fun r hr ↦ by
    have hr_pos : 0 < r.val := by omega
    simp only [qSplitDiff, qHardPrev_eq_alphaSplit,
      dite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hr_pos.ne')]
    rw [hu_eq r (by omega), hu_eq ⟨r.val - 1, by omega⟩ (by dsimp; omega)]
    have hb := qHardPrev_hardB (t := t) hT hr_pos
    rw [qHardPrev_eq_alphaSplit, dite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hr_pos.ne')] at hb
    rw [hb, sub_self]
  change -qParityGradCoord rem T t u m = 0; unfold qParityGradCoord
  have hsecond : (if hm1 : m.val + 1 < T * t then
      if (m.val + 1) % 2 = rem then
        alphaSplit T (m.val + 1) * qSplitDiff T t u ⟨m.val + 1, hm1⟩ else 0 else 0) = 0 := by
    split_ifs with hm1 hmod1
    · rw [hqd0 ⟨m.val + 1, hm1⟩ (by dsimp; split_ifs at hm <;> omega), mul_zero]
    · rfl
    · rfl
  have hfirst : (if m.val % 2 = rem then qSplitDiff T t u m else 0) = 0 := by
    split_ifs with hmod
    · exact hqd0 m (by split_ifs at hm <;> omega)
    · rfl
  rw [hfirst, hsecond]; ring

private theorem gradient_scaled_hDec_prefix {n T t : ℕ} (G : SimpleGraph (Fin n))
    (C : Finset (Fin n)) (σ : ℕ) (hT : 0 < T) (α β : ℝ) (i : Fin n) (s : ℕ)
    {x : EuclideanSpace ℝ (Fin (T * t))} (hx : IsSupportedPrefix s x) :
    IsSupportedPrefix
      (if (i ∈ C ∧ s % 2 = 1) ∨ (i ∉ C ∧ i ∈ farSet G C σ ∧ s % 2 = 0) then s + 1 else s)
      (gradient (fun z ↦ α * hDec G C σ T t i (β • z)) x) := by
  have hdiff : Differentiable ℝ (hDec G C σ T t i) :=
    fun z ↦ (hasGradientAt_hDec G C σ hT i z).differentiableAt
  rw [gradient_scale hdiff α β x, gradient_hDec_eq G C σ hT i (β • x)]
  refine IsSupportedPrefix.smul (α * β) ?_
  have hrp := (gradient_rHard_prefix hT s (hx.smul β)).smul (n : ℝ)⁻¹
  by_cases hiC : i ∈ C
  · simp only [hiC, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
    have hqp := (gradient_qParity_sub_prefix (rem := 1) hT s (hx.smul β)).smul (C.card : ℝ)⁻¹
    by_cases hs : s % 2 = 1 <;> simp only [hs, ↓reduceIte] at hqp ⊢
    · exact (hrp.mono (Nat.le_succ s)).add hqp
    · exact hrp.add hqp
  · by_cases hiFar : i ∈ farSet G C σ
    · simp only [hiC, hiFar, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or]
      have hqp :=
        (gradient_qParity_sub_prefix (rem := 0) hT s (hx.smul β)).smul ((farSet G C σ).card : ℝ)⁻¹
      by_cases hs : s % 2 = 0 <;> simp only [hs, ↓reduceIte] at hqp ⊢
      · exact (hrp.mono (Nat.le_succ s)).add hqp
      · exact hrp.add hqp
    · simp only [hiC, hiFar, ↓reduceIte, add_zero, false_and, and_false, or_self]
      exact hrp

private noncomputable def distToC {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (σ : ℕ) (i : Fin n) : ℕ :=
  sSup {r : ℕ | r ≤ σ ∧ ∀ u ∈ C, (r : ℕ∞) ≤ G.edist u i}

private theorem distToC_mem {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (σ : ℕ) (i : Fin n) :
    distToC G C σ i ≤ σ ∧ ∀ u ∈ C, (distToC G C σ i : ℕ∞) ≤ G.edist u i := by
  let S : Set ℕ := {r : ℕ | r ≤ σ ∧ ∀ u ∈ C, (r : ℕ∞) ≤ G.edist u i}
  exact Nat.sSup_mem (s := S) ⟨0, Nat.zero_le σ, fun _ _ ↦ by simp⟩ ⟨σ, fun _ hr ↦ hr.1⟩

private theorem distToC_eq_zero_of_mem {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (σ : ℕ) {i : Fin n} (hi : i ∈ C) : distToC G C σ i = 0 := by
  have hle := (distToC_mem G C σ i).2 i hi; rw [SimpleGraph.edist_self] at hle
  have h0 : distToC G C σ i ≤ 0 := by exact_mod_cast hle
  omega

private theorem distToC_eq_sigma_of_mem_farSet {n : ℕ} (G : SimpleGraph (Fin n))
    (C : Finset (Fin n)) (σ : ℕ) {i : Fin n} (hi : i ∈ farSet G C σ) :
    distToC G C σ i = σ :=
  le_antisymm (distToC_mem G C σ i).1
    (le_csSup ⟨σ, fun _ hx ↦ hx.1⟩ ⟨le_rfl, mem_farSet_iff.mp hi⟩)

private theorem distToC_adj_le {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (σ : ℕ) {i j : Fin n} (hij : G.Adj i j ∨ j = i) :
    distToC G C σ i ≤ distToC G C σ j + 1 := by
  rcases hij with hadj | rfl
  · rcases Nat.eq_zero_or_pos (distToC G C σ i) with h0 | hpos
    · omega
    · have hle : distToC G C σ i - 1 ≤ distToC G C σ j := by
        refine le_csSup ⟨σ, fun _ hx ↦ hx.1⟩
          ⟨by have := (distToC_mem G C σ i).1; omega, fun u hu ↦ ?_⟩
        have htri : G.edist u i ≤ G.edist u j + G.edist j i := SimpleGraph.edist_triangle
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj.symm] at htri
        have hsum : ((distToC G C σ i - 1 : ℕ) : ℕ∞) + 1 = (distToC G C σ i : ℕ∞) := by
          norm_cast; omega
        have hcomb : ((distToC G C σ i - 1 : ℕ) : ℕ∞) + 1 ≤ G.edist u j + 1 :=
          hsum.symm ▸ ((distToC_mem G C σ i).2 u hu).trans htri
        cases hval : G.edist u j with
        | top => simp
        | coe k =>
          rw [hval] at hcomb
          have hnat : distToC G C σ i - 1 + 1 ≤ k + 1 := by exact_mod_cast hcomb
          exact_mod_cast (show distToC G C σ i - 1 ≤ k by omega)
      omega
  · omega

private def commPot (σ b r : ℕ) : ℕ :=
  if b = 0 then 0 else if b % 2 = 1 then (b - 1) * σ + (σ - r) else (b - 1) * σ + r

private theorem commPot_succ_ge (σ k r : ℕ) : k * σ ≤ commPot σ (k + 1) r := by
  unfold commPot; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  split_ifs <;> exact Nat.le_add_right _ _

private theorem commPot_mono_b {σ b₁ b₂ r : ℕ} (hr : r ≤ σ) (hb : b₁ ≤ b₂) :
    commPot σ b₁ r ≤ commPot σ b₂ r := by
  have hstep : ∀ b : ℕ, commPot σ b r ≤ commPot σ (b + 1) r := fun b ↦ by
    unfold commPot
    rcases Nat.eq_zero_or_pos b with rfl | hbp
    · simp
    · simp only [hbp.ne', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hmul : (b - 1) * σ + σ = b * σ := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hbp]
      by_cases hmod : b % 2 = 1
      · simp only [hmod, show (b + 1) % 2 ≠ 1 by omega, ↓reduceIte]; omega
      · simp only [hmod, show (b + 1) % 2 = 1 by omega, ↓reduceIte]; omega
  induction hb with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hstep _)

private theorem commPot_adj_le {σ b r₁ r₂ : ℕ} (hr₁ : r₁ ≤ σ) (hr₂ : r₂ ≤ σ)
    (h12 : r₁ ≤ r₂ + 1) (h21 : r₂ ≤ r₁ + 1) :
    commPot σ b r₁ ≤ commPot σ b r₂ + 1 := by
  unfold commPot; split_ifs <;> omega

private theorem commPot_adv_C {σ b : ℕ} (hb : b % 2 = 1) :
    commPot σ (b + 1) 0 = commPot σ b 0 := by
  unfold commPot
  simp only [show b ≠ 0 by omega, Nat.succ_ne_zero, hb, show (b + 1) % 2 ≠ 1 by omega,
    ↓reduceIte, Nat.add_sub_cancel, add_zero, Nat.sub_zero]
  rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]

private theorem commPot_adv_far {σ b : ℕ} (hb : b % 2 = 0) :
    commPot σ (b + 1) σ = commPot σ b σ := by
  unfold commPot
  rcases Nat.eq_zero_or_pos b with rfl | hbp
  · simp
  · simp only [hbp.ne', Nat.succ_ne_zero, show b % 2 ≠ 1 by omega, show (b + 1) % 2 = 1 by omega,
      ↓reduceIte, Nat.add_sub_cancel, Nat.sub_self, add_zero]
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hbp]

private def dfoCompSteps {n d : ℕ} (steps : List (DFOStep n d)) : ℕ :=
  (steps.filter fun s ↦ match s with | DFOStep.comp _ => true | DFOStep.comm => false).length

private theorem dfoTimeCost_eq_comp_add_comm {n d : ℕ} (τ : ℝ) (steps : List (DFOStep n d)) :
    dfoTimeCost τ steps = (dfoCompSteps steps : ℝ) + τ * (dfoCommRounds steps : ℝ) := by
  induction steps with
  | nil => simp [dfoCompSteps]
  | cons s rest ih =>
    cases s with
    | comp q =>
      simp only [dfoTimeCost_cons_comp, dfoCommRounds_cons_comp, dfoCompSteps, List.filter_cons,
        ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢; linarith
    | comm =>
      simp only [dfoTimeCost_cons_comm, dfoCommRounds_cons_comm, dfoCompSteps, List.filter_cons,
        Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one] at ih ⊢; linarith

private theorem validDFOMemory_prefix_invariant {n σ T t : ℕ} (G : SimpleGraph (Fin n))
    (C : Finset (Fin n)) (hT : 0 < T) (α β : ℝ)
    (exec : DFOExecution G (fun i x ↦ α * hDec G C σ T t i (β • x)) 0) :
    ∀ (k : ℕ) (hk : k ≤ exec.steps.length),
      ∃ B : Fin n → ℕ,
        (∀ i : Fin n, ∀ v ∈ exec.mem ⟨k, Nat.lt_succ_of_le hk⟩ i, IsSupportedPrefix (B i) v) ∧
        (∀ i : Fin n, B i ≤ dfoCompSteps (exec.steps.take k)) ∧
        (∀ i : Fin n, commPot σ (B i) (distToC G C σ i) ≤ dfoCommRounds (exec.steps.take k)) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun _ ↦ 0, fun i v hv ↦ ?_, fun _ ↦ Nat.zero_le _, fun _ ↦ by simp [commPot]⟩
    rcases Submodule.mem_span_singleton.mp (exec.init_mem i hv) with ⟨c, rfl⟩
    rw [smul_zero]; exact isSupportedPrefix_zero_vec 0
  | succ k ih =>
    have hk_lt : k < exec.steps.length := Nat.lt_of_succ_le hk
    obtain ⟨B, hB_pref, hB_comp, hB_comm⟩ := ih (Nat.le_of_lt hk_lt)
    have htake : exec.steps.take (k + 1) = exec.steps.take k ++ [exec.steps[k]] :=
      List.take_succ_eq_append_getElem hk_lt
    have hstep := (validDFOMemory_def G _ _ _ ▸ exec.valid) k hk_lt
    cases hst : exec.steps[k] with
    | comp queries =>
      rw [hst] at hstep htake
      have hcomp_succ : dfoCompSteps (exec.steps.take (k + 1)) =
          dfoCompSteps (exec.steps.take k) + 1 := by
        rw [htake]; simp [dfoCompSteps, List.filter_append]
      have hcomm_succ : dfoCommRounds (exec.steps.take (k + 1)) =
          dfoCommRounds (exec.steps.take k) := by rw [htake]; simp
      let B' : Fin n → ℕ := fun i ↦
        if (i ∈ C ∧ B i % 2 = 1) ∨ (i ∉ C ∧ i ∈ farSet G C σ ∧ B i % 2 = 0) then B i + 1 else B i
      refine ⟨B', fun i v hv ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · refine isSupportedPrefix_of_mem_span (k := B' i) (fun w hw ↦ ?_) ((hstep i).2 hv)
        rcases hw with hw_old | ⟨x, hxQ, rfl⟩
        · exact (hB_pref i w hw_old).mono (by dsimp [B']; split_ifs <;> omega)
        · exact gradient_scaled_hDec_prefix G C σ hT α β i (B i) (hB_pref i x ((hstep i).1 x hxQ))
      · rw [hcomp_succ]; have := hB_comp i; dsimp [B']; split_ifs <;> omega
      · rw [hcomm_succ]; have hBi := hB_comm i; dsimp [B']
        split_ifs with hcond
        · rcases hcond with ⟨hiC, hodd⟩ | ⟨_, hiFar, heven⟩
          · rw [distToC_eq_zero_of_mem G C σ hiC, commPot_adv_C hodd]
            rwa [distToC_eq_zero_of_mem G C σ hiC] at hBi
          · rw [distToC_eq_sigma_of_mem_farSet G C σ hiFar, commPot_adv_far heven]
            rwa [distToC_eq_sigma_of_mem_farSet G C σ hiFar] at hBi
        · exact hBi
    | comm =>
      rw [hst] at hstep htake
      have hcomp_succ : dfoCompSteps (exec.steps.take (k + 1)) =
          dfoCompSteps (exec.steps.take k) := by
        rw [htake]; simp [dfoCompSteps, List.filter_append]
      have hcomm_succ : dfoCommRounds (exec.steps.take (k + 1)) =
          dfoCommRounds (exec.steps.take k) + 1 := by rw [htake]; simp
      classical
      let nbr : Fin n → Finset (Fin n) := fun i ↦ Finset.univ.filter fun j ↦ G.Adj i j ∨ j = i
      have hnbr_ne : ∀ i : Fin n, (nbr i).Nonempty := fun i ↦ ⟨i, by simp [nbr]⟩
      let B' : Fin n → ℕ := fun i ↦ (nbr i).sup' (hnbr_ne i) B
      refine ⟨B', fun i v hv ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · refine isSupportedPrefix_of_mem_span (k := B' i) (fun w hw ↦ ?_) (hstep i hv)
        rcases Set.mem_iUnion.mp hw with ⟨j, hw⟩
        rcases Set.mem_iUnion.mp hw with ⟨hij, hw⟩
        exact (hB_pref j w hw).mono (Finset.le_sup' B (by simp [nbr, hij]))
      · rw [hcomp_succ]; exact Finset.sup'_le _ _ fun j _ ↦ hB_comp j
      · rw [hcomm_succ]
        obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_sup' (hnbr_ne i) B
        rw [show B' i = B j from hj_eq]
        have hij : G.Adj i j ∨ j = i := by simpa [nbr] using hj_mem
        have hji : G.Adj j i ∨ i = j := hij.imp (fun h ↦ h.symm) Eq.symm
        exact (commPot_adj_le (distToC_mem G C σ i).1 (distToC_mem G C σ j).1
          (distToC_adj_le G C σ hij) (distToC_adj_le G C σ hji)).trans
          (Nat.add_le_add_right (hB_comm j) 1)

private theorem scaled_hDec_subopt_gt_of_prefix {n σ T t : ℕ} {α β δ : ℝ}
    (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (hn : 0 < n) (hT : 0 < T) (hσ : 1 ≤ σ)
    (hC : C.Nonempty) (hCσ : (farSet G C σ).Nonempty)
    (hα : 0 < α) (hβ : 0 < β) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 100) (ht : t = hardTParam δ)
    {x : EuclideanSpace ℝ (Fin (T * t))} (hx : IsSupportedPrefix (T * t / 2) x) :
    3 * α * (T : ℝ) * δ / (n : ℝ) <
      TauCeti.finiteSumObj (fun i z ↦ α * hDec G C σ T t i (β • z)) x -
        optVal (TauCeti.finiteSumObj (fun i z ↦ α * hDec G C σ T t i (β • z))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hf_eq : TauCeti.finiteSumObj (fun i z ↦ α * hDec G C σ T t i (β • z)) =
      fun z ↦ (α / (n : ℝ)) * gHard T t (β • z) := by
    ext z
    rw [TauCeti.finiteSumObj_def, ← Finset.mul_sum]
    have havg := finiteSumObj_hDec_eq G C hn hT hσ hC hCσ (β • z)
    rw [TauCeti.finiteSumObj_def] at havg
    calc
      (n : ℝ)⁻¹ * (α * ∑ i : Fin n, hDec G C σ T t i (β • z))
          = α * ((n : ℝ)⁻¹ * ∑ i : Fin n, hDec G C σ T t i (β • z)) := by ring
      _ = α * (gHard T t (β • z) / (n : ℝ)) := by rw [havg]
      _ = (α / (n : ℝ)) * gHard T t (β • z) := by ring
  have hopt := (optVal_scale (isLowerBounded_gHard T t)
    (div_nonneg hα.le hn_pos.le) hβ.ne').2
  have hsub_gt := gHard_lower_bound_repaired hT hδ0 hδ1 ht (hx.smul β)
  rw [hf_eq, hopt, ← mul_sub]
  have hmul := mul_lt_mul_of_pos_left hsub_gt (div_pos hα hn_pos)
  linarith [show α / (n : ℝ) * (3 * (T : ℝ) * δ) = 3 * α * (T : ℝ) * δ / (n : ℝ) by ring]

private theorem nat_half_mul_cast {T t σ : ℕ} (hTeven : Even T) :
    ((T * t / 2 : ℕ) : ℝ) = (T : ℝ) * (t : ℝ) / 2 ∧
      ((T * t * σ / 2 : ℕ) : ℝ) = (T : ℝ) * (t : ℝ) * (σ : ℝ) / 2 := by
  obtain ⟨q, hq⟩ := dvd_mul_of_dvd_left (even_iff_two_dvd.mp hTeven) t
  have hmulR : (T : ℝ) * (t : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hq
  refine ⟨?_, ?_⟩
  · rw [hq, Nat.mul_div_right _ two_pos, hmulR]; ring
  · rw [hq, show 2 * q * σ = 2 * (q * σ) by ring, Nat.mul_div_right _ two_pos, hmulR]
    push_cast; ring

/-- For any discrete `DFOExecution` on $f_i(\mathbf{x}) = \alpha h_i^{\mathcal{C}}(\beta
\mathbf{x})$ with $\delta \in (0, 0.01)$ and $t = \mathrm{hardTParam}(\delta)$, achieving a
$(3 \alpha T \delta / n)$-suboptimal output at any agent requires at least $T t \sigma / 2$
communication rounds and at least $T t (1 + \sigma \tau) / 2$ time cost. -/
theorem decentralized_comm_time_lower_bound {n σ T t : ℕ} {α β δ τ : ℝ}
    (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (hn : 0 < n) (hT : 0 < T) (hTeven : Even T) (hσ : 1 ≤ σ)
    (hC : C.Nonempty) (hCσ : (farSet G C σ).Nonempty)
    (hα : 0 < α) (hβ : 0 < β) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 100)
    (ht : t = hardTParam δ) (hτ : 0 ≤ τ)
    (exec : DFOExecution G (fun i x ↦ α * hDec G C σ T t i (β • x)) 0)
    (i₀ : Fin n)
    (heps : IsEpsSuboptimal (3 * α * (T : ℝ) * δ / (n : ℝ))
      (TauCeti.finiteSumObj (fun i x ↦ α * hDec G C σ T t i (β • x))) (exec.outVec i₀)) :
    T * t * σ / 2 ≤ dfoCommRounds exec.steps ∧
      (T * t : ℝ) * (1 + (σ : ℝ) * τ) / 2 ≤ dfoTimeCost τ exec.steps := by
  obtain ⟨B, hB_pref, hB_comp, hB_comm⟩ :=
    validDFOMemory_prefix_invariant G C hT α β exec exec.steps.length le_rfl
  have htake_all : exec.steps.take exec.steps.length = exec.steps := List.take_length
  have hB_ge : T * t / 2 + 1 ≤ B i₀ := by
    by_contra hlt; push Not at hlt
    have hpref := (hB_pref i₀ (exec.outVec i₀) (exec.out_mem i₀)).mono (Nat.le_of_lt_succ hlt)
    have hgt := scaled_hDec_subopt_gt_of_prefix G C hn hT hσ hC hCσ hα hβ hδ0 hδ1 ht hpref
    rw [isEpsSuboptimal_iff] at heps; linarith
  have hcomm_lb : T * t * σ / 2 ≤ dfoCommRounds exec.steps := by
    have hpot_lb : T * t / 2 * σ ≤ commPot σ (B i₀) (distToC G C σ i₀) :=
      (commPot_succ_ge σ (T * t / 2) _).trans (commPot_mono_b (distToC_mem G C σ i₀).1 hB_ge)
    have hdiv_eq : T * t * σ / 2 = T * t / 2 * σ := by
      obtain ⟨q, hq⟩ := dvd_mul_of_dvd_left (even_iff_two_dvd.mp hTeven) t
      rw [hq, show 2 * q * σ = 2 * (q * σ) by ring, Nat.mul_div_right _ two_pos,
        Nat.mul_div_right _ two_pos]
    rw [hdiv_eq]; have hc := hB_comm i₀; rw [htake_all] at hc; exact hpot_lb.trans hc
  have hcomp_lb : T * t / 2 ≤ dfoCompSteps exec.steps := by
    have hc := hB_comp i₀; rw [htake_all] at hc; omega
  obtain ⟨hcast_half, hcast_comm⟩ := nat_half_mul_cast (t := t) (σ := σ) hTeven
  refine ⟨hcomm_lb, ?_⟩
  rw [dfoTimeCost_eq_comp_add_comm]
  have h1 : (T : ℝ) * (t : ℝ) / 2 ≤ (dfoCompSteps exec.steps : ℝ) := by
    rw [← hcast_half]; exact_mod_cast hcomp_lb
  have h2 : (T : ℝ) * (t : ℝ) * (σ : ℝ) / 2 ≤ (dfoCommRounds exec.steps : ℝ) := by
    rw [← hcast_comm]; exact_mod_cast hcomm_lb
  nlinarith

private theorem realTimeDFO_prefix_invariant {n σ T t : ℕ} {α β τ : ℝ}
    (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) (hT : 0 < T)
    (exec : RealTimeDFO G (fun i x ↦ α * hDec G C σ T t i (β • x)) τ) :
    ∀ (m : ℕ) (s : ℝ), s ≤ (m : ℝ) * min 1 τ →
      ∀ (i : Fin n) (B : ℕ), s ≤ (B : ℝ) + (commPot σ (B + 1) (distToC G C σ i) : ℝ) * τ →
        ∀ v ∈ exec.mem s i, IsSupportedPrefix B v := by
  intro m; induction m with
  | zero =>
    intro s hs i B _ v hv
    simp only [Nat.cast_zero, zero_mul] at hs
    rw [exec.mem_nonpos s hs i] at hv
    rw [Set.mem_singleton_iff.mp hv]; exact isSupportedPrefix_zero_vec B
  | succ m ih =>
    intro s hs i B hB v hv
    by_cases hs0 : s ≤ 0
    · rw [exec.mem_nonpos s hs0 i] at hv
      rw [Set.mem_singleton_iff.mp hv]; exact isSupportedPrefix_zero_vec B
    · push Not at hs0
      have hs1_le : s - 1 ≤ (m : ℝ) * min 1 τ := by
        push_cast at hs; linarith [min_le_left (1 : ℝ) τ]
      have hst_le : s - τ ≤ (m : ℝ) * min 1 τ := by
        push_cast at hs; linarith [min_le_right (1 : ℝ) τ]
      refine isSupportedPrefix_of_mem_span (k := B) (fun w hw ↦ ?_) (exec.mem_pos s hs0 i hv)
      rcases hw with (hw_prev | ⟨x, hx_prev, rfl⟩) | hw_comm
      · exact ih (s - 1) hs1_le i B (by linarith) w hw_prev
      · by_cases hcond : (i ∈ C ∧ B % 2 = 1) ∨ (i ∉ C ∧ i ∈ farSet G C σ ∧ B % 2 = 0)
        · rcases hcond with ⟨hiC, hodd⟩ | ⟨_, hiFar, heven⟩
          · have hBpos : 0 < B := by omega
            have hpot : commPot σ B (distToC G C σ i) = commPot σ (B + 1) (distToC G C σ i) := by
              rw [distToC_eq_zero_of_mem G C σ hiC, commPot_adv_C hodd]
            have hx_pref : IsSupportedPrefix (B - 1) x := by
              refine ih (s - 1) hs1_le i (B - 1) ?_ x hx_prev
              rw [Nat.sub_add_cancel hBpos, hpot, Nat.cast_sub hBpos, Nat.cast_one]; linarith
            exact (gradient_scaled_hDec_prefix G C σ hT α β i (B - 1) hx_pref).mono
              (by split_ifs <;> omega)
          · rcases Nat.eq_zero_or_pos B with rfl | hBpos
            · have hpot0 : commPot σ 1 (distToC G C σ i) = 0 := by
                rw [distToC_eq_sigma_of_mem_farSet G C σ hiFar]; simp [commPot]
              rw [hpot0] at hB; simp only [Nat.cast_zero, zero_mul, add_zero] at hB
              exact absurd hB (not_le_of_gt hs0)
            · have hpot : commPot σ B (distToC G C σ i) = commPot σ (B + 1) (distToC G C σ i) := by
                rw [distToC_eq_sigma_of_mem_farSet G C σ hiFar, commPot_adv_far heven]
              have hx_pref : IsSupportedPrefix (B - 1) x := by
                refine ih (s - 1) hs1_le i (B - 1) ?_ x hx_prev
                rw [Nat.sub_add_cancel hBpos, hpot, Nat.cast_sub hBpos, Nat.cast_one]; linarith
              exact (gradient_scaled_hDec_prefix G C σ hT α β i (B - 1) hx_pref).mono
                (by split_ifs <;> omega)
        · have hx_pref : IsSupportedPrefix B x := ih (s - 1) hs1_le i B (by linarith) x hx_prev
          have hstep := gradient_scaled_hDec_prefix G C σ hT α β i B hx_pref
          rwa [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hcond)] at hstep
      · rcases Set.mem_iUnion.mp hw_comm with ⟨j, hw_comm⟩
        rcases Set.mem_iUnion.mp hw_comm with ⟨hij, hw_comm⟩
        have hji : G.Adj j i ∨ i = j := hij.imp (fun h ↦ h.symm) Eq.symm
        have hpot_R : (commPot σ (B + 1) (distToC G C σ i) : ℝ) ≤
            (commPot σ (B + 1) (distToC G C σ j) : ℝ) + 1 := by
          exact_mod_cast commPot_adj_le (distToC_mem G C σ i).1 (distToC_mem G C σ j).1
            (distToC_adj_le G C σ hij) (distToC_adj_le G C σ hji)
        exact ih (s - τ) hst_le j B (by nlinarith [exec.tau_pos]) w hw_comm

/-- Continuous-time concurrent communication lower bound: in `RealTimeDFO`, achieving a
$(3 \alpha T \delta / n)$-suboptimal vector in any agent's memory at time $s$ requires
$s > T t (1 + \sigma \tau) / 2$. -/
theorem decentralized_realTime_lower_bound {n σ T t : ℕ} {α β δ τ s : ℝ}
    (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (hn : 0 < n) (hT : 0 < T) (hTeven : Even T) (hσ : 1 ≤ σ)
    (hC : C.Nonempty) (hCσ : (farSet G C σ).Nonempty)
    (hα : 0 < α) (hβ : 0 < β) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 100)
    (ht : t = hardTParam δ)
    (exec : RealTimeDFO G (fun i x ↦ α * hDec G C σ T t i (β • x)) τ)
    (i₀ : Fin n) {x : EuclideanSpace ℝ (Fin (T * t))} (hx : x ∈ exec.mem s i₀)
    (heps : IsEpsSuboptimal (3 * α * (T : ℝ) * δ / (n : ℝ))
      (TauCeti.finiteSumObj (fun i x ↦ α * hDec G C σ T t i (β • x))) x) :
    (T * t : ℝ) * (1 + (σ : ℝ) * τ) / 2 < s := by
  by_contra hle; push Not at hle
  obtain ⟨m, hm⟩ := exists_nat_gt (s / min 1 τ)
  have hs_le : s ≤ (m : ℝ) * min 1 τ := ((div_lt_iff₀ (lt_min one_pos exec.tau_pos)).mp hm).le
  have hcast_half := (nat_half_mul_cast (t := t) (σ := σ) hTeven).1
  have hpot_R : (T : ℝ) * (t : ℝ) / 2 * (σ : ℝ) ≤
      (commPot σ (T * t / 2 + 1) (distToC G C σ i₀) : ℝ) := by
    rw [← hcast_half]; exact_mod_cast commPot_succ_ge σ (T * t / 2) _
  have hpref : IsSupportedPrefix (T * t / 2) x :=
    realTimeDFO_prefix_invariant G C hT exec m s hs_le i₀ (T * t / 2)
      (by rw [hcast_half]; nlinarith [exec.tau_pos]) x hx
  have hgt := scaled_hDec_subopt_gt_of_prefix G C hn hT hσ hC hCσ hα hβ hδ0 hδ1 ht hpref
  rw [isEpsSuboptimal_iff] at heps; linarith

/-! ### Compiling `DFOExecution` counterexample at $t_{\mathrm{lit}} = 72$
(`README.md#formalization-notes` Item 1) -/

private noncomputable def stdBasisVec (d : ℕ) (k : Fin d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun m : Fin d ↦ if m = k then 1 else 0

private noncomputable def prefixVec (T t k : ℕ) : EuclideanSpace ℝ (Fin (T * t)) :=
  WithLp.toLp 2 fun m : Fin (T * t) ↦ if m.val < k then hardB T t m else 0

private noncomputable def prefixSubspace (d k : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ {v | ∃ m : Fin d, m.val < k ∧ v = stdBasisVec d m}

private theorem mem_prefixSubspace_of_supported {d k : ℕ}
    {v : EuclideanSpace ℝ (Fin d)} (hv : IsSupportedPrefix k v) :
    v ∈ prefixSubspace d k := by
  have hv_sum : v = ∑ m : Fin d, if m.val < k then v m • stdBasisVec d m else 0 := by
    ext r
    change v r = (∑ m : Fin d, if m.val < k then v m • stdBasisVec d m else 0) r
    have heval : (∑ m : Fin d, if m.val < k then v m • stdBasisVec d m else 0) r =
        ∑ m : Fin d, (if m.val < k then v m • stdBasisVec d m else 0) r := by simp
    rw [heval, Finset.sum_eq_single r]
    · by_cases hr : r.val < k
      · simp [hr, stdBasisVec]
      · simp [hr, hv.apply_eq_zero r (Nat.le_of_not_lt hr)]
    · intro m _ hne; by_cases hm : m.val < k <;> simp [hm, stdBasisVec, hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hv_sum]; refine Submodule.sum_mem _ fun m _ ↦ ?_
  by_cases hm : m.val < k
  · simp only [hm, ↓reduceIte]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hm, rfl⟩)
  · simp [hm]

private theorem gradient_hDec_prefixVec_adv {T t : ℕ} (hT : 0 < T) {k : ℕ} (hk : k < T * t) :
    let G := SimpleGraph.pathGraph 2
    let C : Finset (Fin 2) := {0}
    let i : Fin 2 := if k % 2 = 0 then 1 else 0
    stdBasisVec (T * t) ⟨k, hk⟩ ∈
      Submodule.span ℝ ((prefixSubspace (T * t) k : Set _) ∪
        {gradient (hDec G C 1 T t i) (prefixVec T t k)}) := by
  intro G C i
  have hC0 : (0 : Fin 2) ∈ C := by simp [C]
  have hC1 : (1 : Fin 2) ∉ C := by simp [C]
  have hFar1 : (1 : Fin 2) ∈ farSet G C 1 := by
    rw [mem_farSet_iff]; intro u hu
    have hu0 : u = 0 := by simpa [C] using hu
    subst hu0; rw [edist_pathGraph_eq]; simp [Nat.dist]
  have hFar0 : (0 : Fin 2) ∉ farSet G C 1 :=
    Finset.disjoint_left.mp (disjoint_farSet G C le_rfl) hC0
  have hCcard : (C.card : ℝ) = 1 := by simp [C]
  have hFarcard : ((farSet G C 1).card : ℝ) = 1 := by
    rw [show farSet G C 1 = {1} by ext v; fin_cases v <;> simp [hFar0, hFar1]]; simp
  set x := prefixVec T t k
  set u := hardB T t - x
  have hu_apply : ∀ m : Fin (T * t), u m = if m.val < k then 0 else hardB T t m := fun m ↦ by
    change hardB T t m - (if m.val < k then hardB T t m else 0) = _; split_ifs <;> ring
  have hr_zero : rHardGrad T t x ⟨k, hk⟩ = 0 := by
    change -psiDeriv (hardB T t ⟨k, hk⟩) (hardB T t ⟨k, hk⟩ - x ⟨k, hk⟩) = 0
    have hxm : x ⟨k, hk⟩ = 0 := by change (if k < k then hardB T t ⟨k, hk⟩ else 0) = 0; simp
    rw [hxm, sub_zero, psiDeriv_self (hardB_pos hT ⟨k, hk⟩).le, neg_zero]
  have hqd_k : qSplitDiff T t u ⟨k, hk⟩ = hardB T t ⟨k, hk⟩ := by
    simp only [qSplitDiff, qHardPrev_eq_alphaSplit, hu_apply]
    by_cases h0 : k = 0
    · simp [h0]
    · have hpred : k - 1 < k := by omega
      simp [h0, hpred]
  set g := gradient (hDec G C 1 T t i) x
  have hg_k : g ⟨k, hk⟩ = -hardB T t ⟨k, hk⟩ := by
    have hg_eq := gradient_hDec_eq G C 1 hT i x
    by_cases hk0 : k % 2 = 0
    · have hi1 : i = 1 := by simp [i, hk0]
      rw [hi1] at hg_eq; simp only [hC1, hFar1, ↓reduceIte, hFarcard, inv_one, one_smul] at hg_eq
      change (gradient (hDec G C 1 T t i) x) ⟨k, hk⟩ = _; rw [hi1, hg_eq]
      change ((2 : ℕ) : ℝ)⁻¹ * rHardGrad T t x ⟨k, hk⟩ + (-qParityGradCoord 0 T t u ⟨k, hk⟩) = _
      rw [hr_zero, mul_zero, zero_add]; unfold qParityGradCoord
      have hnot_next : (k + 1) % 2 ≠ 0 := by omega
      simp only [hk0, hnot_next, ↓reduceIte, hqd_k]; split_ifs <;> ring
    · have hk1 : k % 2 = 1 := by omega
      have hi0 : i = 0 := by simp [i, hk0]
      rw [hi0] at hg_eq; simp only [hC0, ↓reduceIte, hCcard, inv_one, one_smul] at hg_eq
      change (gradient (hDec G C 1 T t i) x) ⟨k, hk⟩ = _; rw [hi0, hg_eq]
      change ((2 : ℕ) : ℝ)⁻¹ * rHardGrad T t x ⟨k, hk⟩ + (-qParityGradCoord 1 T t u ⟨k, hk⟩) = _
      rw [hr_zero, mul_zero, zero_add]; unfold qParityGradCoord
      have hnot_next : (k + 1) % 2 ≠ 1 := by omega
      simp only [hk1, hnot_next, ↓reduceIte, hqd_k]; split_ifs <;> ring
  have hg_pref : IsSupportedPrefix (k + 1) g := by
    have hx_pref : IsSupportedPrefix k x := by
      rw [isSupportedPrefix_iff]; intro m hm
      change (if m.val < k then hardB T t m else 0) = 0; simp [Nat.not_lt.mpr hm]
    have hpr := gradient_scaled_hDec_prefix G C 1 hT 1 1 i k hx_pref
    have hfn : (fun z ↦ (1 : ℝ) * hDec G C 1 T t i ((1 : ℝ) • z)) = hDec G C 1 T t i := by
      ext z; simp
    rw [hfn] at hpr; exact hpr.mono (by split_ifs <;> omega)
  let w : EuclideanSpace ℝ (Fin (T * t)) := g - g ⟨k, hk⟩ • stdBasisVec (T * t) ⟨k, hk⟩
  have hw_pref : IsSupportedPrefix k w := by
    rw [isSupportedPrefix_iff]; intro m hm
    change g m - g ⟨k, hk⟩ * (if m = ⟨k, hk⟩ then 1 else 0) = 0
    by_cases hmk : m = ⟨k, hk⟩
    · subst hmk; simp
    · simp [hmk, hg_pref.apply_eq_zero m (by have : m.val ≠ k := fun h ↦ hmk (Fin.ext h); omega)]
  have hgk_ne : g ⟨k, hk⟩ ≠ 0 := by rw [hg_k]; linarith [hardB_pos hT ⟨k, hk⟩]
  rw [show stdBasisVec (T * t) ⟨k, hk⟩ = (g ⟨k, hk⟩)⁻¹ • (g - w) by
    dsimp [w]; rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hgk_ne, one_smul]]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (Submodule.subset_span (Or.inr rfl))
    (Submodule.subset_span (Or.inl (mem_prefixSubspace_of_supported hw_pref))))

/-- Counterexample to the unhalved $t = 2 \lfloor \log_{8/7}(2 / (3\delta)) \rfloor$ block-count
formula in the decentralized communication bound: on the $2$-node path graph
`SimpleGraph.pathGraph 2` with $\mathcal{C} = \{0\}$, $\sigma = 1$, $T = 2$, $\alpha = \beta = 1$,
and $\delta = \frac{2}{3}(7/8)^{36} \in (0, 0.01)$ ($t_{\mathrm{lit}} = 72$), there exists a valid
`DFOExecution` achieving strict suboptimality $< 3 \alpha T \delta / n$ in $71 < 72 =
T t_{\mathrm{lit}} \sigma / 2$ communication rounds. -/
theorem decentralized_comm_counterexample_t72 :
    ∃ (δ : ℝ)
      (exec : DFOExecution (SimpleGraph.pathGraph 2)
        (fun i x ↦ (1 : ℝ) * hDec (SimpleGraph.pathGraph 2) {0} 1 2 72 i ((1 : ℝ) • x)) 0),
      0 < δ ∧ δ < 1 / 100 ∧
      2 * Nat.floor (Real.logb (8 / 7) (2 / (3 * δ))) = 72 ∧
      dfoCommRounds exec.steps < 2 * 72 * 1 / 2 ∧
      TauCeti.finiteSumObj
          (fun i x ↦ (1 : ℝ) * hDec (SimpleGraph.pathGraph 2) {0} 1 2 72 i ((1 : ℝ) • x))
          (exec.outVec 0) -
        optVal (TauCeti.finiteSumObj
          (fun i x ↦ (1 : ℝ) * hDec (SimpleGraph.pathGraph 2) {0} 1 2 72 i ((1 : ℝ) • x))) <
        3 * (1 : ℝ) * (2 : ℝ) * δ / (2 : ℝ) := by
  obtain ⟨δ, xStar, hδ0, hδ1, hfloor, hxStar_pref, hsub_lt⟩ :=
    gHard_counterexample_t72 (T := 2) (by norm_num)
  let G := SimpleGraph.pathGraph 2
  let C : Finset (Fin 2) := {0}
  let f : Fin 2 → EuclideanSpace ℝ (Fin (2 * 72)) → ℝ :=
    fun i x ↦ (1 : ℝ) * hDec G C 1 2 72 i ((1 : ℝ) • x)
  have hf_eq : ∀ i : Fin 2, f i = hDec G C 1 2 72 i := fun i ↦ by ext x; simp [f]
  let qStep : ℕ → DFOStep 2 (2 * 72) := fun k ↦
    DFOStep.comp (fun i ↦
      if i = (if k % 2 = 0 then (1 : Fin 2) else 0) then {prefixVec 2 72 k} else ∅)
  let steps : List (DFOStep 2 (2 * 72)) :=
    (List.range 143).map fun r ↦ if r % 2 = 0 then qStep (r / 2) else DFOStep.comm
  have hlen : steps.length = 143 := by simp [steps]
  have hcomm_eq : dfoCommRounds steps = 71 := by
    have hcount : ∀ m : ℕ, dfoCommRounds ((List.range m).map fun r ↦
        if r % 2 = 0 then qStep (r / 2) else DFOStep.comm) = m / 2 := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, dfoCommRounds_append, ih, List.map_singleton]
        by_cases hm : m % 2 = 0
        · simp only [hm, ↓reduceIte, qStep, dfoCommRounds_cons_comp, dfoCommRounds_nil]; omega
        · simp only [hm, ↓reduceIte, dfoCommRounds_cons_comm, dfoCommRounds_nil]; omega
    exact hcount 143
  let mem : Fin (steps.length + 1) → Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin (2 * 72))) :=
    fun r i ↦
      if r.val % 2 = 0 then prefixSubspace (2 * 72) (r.val / 2)
      else if i = (if (r.val / 2) % 2 = 0 then (1 : Fin 2) else 0) then
        prefixSubspace (2 * 72) (r.val / 2 + 1)
      else prefixSubspace (2 * 72) (r.val / 2)
  have hinit : ∀ i : Fin 2, mem 0 i ≤ Submodule.span ℝ {(0 : EuclideanSpace ℝ (Fin (2 * 72)))} := by
    intro i v hv
    rw [show mem 0 i = prefixSubspace (2 * 72) 0 by simp [mem], prefixSubspace,
      show {w : EuclideanSpace ℝ (Fin (2 * 72)) |
        ∃ m : Fin (2 * 72), m.val < 0 ∧ w = stdBasisVec (2 * 72) m} = ∅ by ext w; simp,
      Submodule.span_empty, Submodule.mem_bot] at hv
    rw [hv]; exact Submodule.zero_mem _
  have hvalid : ValidDFOMemory G f steps mem := by
    rw [validDFOMemory_def]
    intro r hr
    rw [show steps[r] = if r % 2 = 0 then qStep (r / 2) else DFOStep.comm by simp [steps]]
    by_cases hpar : r % 2 = 0
    · simp only [hpar, ↓reduceIte, qStep]; intro i
      have hr1_odd : (r + 1) % 2 ≠ 0 := by omega
      have hdiv_eq : (r + 1) / 2 = r / 2 := by omega
      have hmem_r : mem ⟨r, Nat.lt_succ_of_lt hr⟩ i = prefixSubspace (2 * 72) (r / 2) := by
        simp [mem, hpar]
      constructor
      · intro x hx
        by_cases hi : i = (if (r / 2) % 2 = 0 then (1 : Fin 2) else 0)
        · simp only [hi, ↓reduceIte, Finset.mem_singleton] at hx; subst hx; rw [hmem_r]
          refine mem_prefixSubspace_of_supported ?_
          rw [isSupportedPrefix_iff]; intro m hm
          change (if m.val < r / 2 then hardB 2 72 m else 0) = 0; simp [Nat.not_lt.mpr hm]
        · simp [hi] at hx
      · by_cases hi : i = (if (r / 2) % 2 = 0 then (1 : Fin 2) else 0)
        · have hqset : (if i = (if (r / 2) % 2 = 0 then (1 : Fin 2) else 0)
              then ({prefixVec 2 72 (r / 2)} : Finset _) else ∅) = {prefixVec 2 72 (r / 2)} := by
            simp [hi]
          rw [show mem ⟨r + 1, Nat.succ_lt_succ hr⟩ i = prefixSubspace (2 * 72) (r / 2 + 1) by
            simp [mem, hr1_odd, hdiv_eq, hi], hmem_r, hqset, Finset.coe_singleton,
            Set.image_singleton, hf_eq i, prefixSubspace, Submodule.span_le]
          rintro w ⟨m, hm, rfl⟩
          by_cases hlt : m.val < r / 2
          · exact Submodule.subset_span (Or.inl (Submodule.subset_span ⟨m, hlt, rfl⟩))
          · rw [show m = ⟨r / 2, by omega⟩ from Fin.ext (by dsimp; omega)]
            simpa [G, C, hi] using gradient_hDec_prefixVec_adv (T := 2) (t := 72) (by norm_num)
              (k := r / 2) (by omega)
        · rw [show mem ⟨r + 1, Nat.succ_lt_succ hr⟩ i = prefixSubspace (2 * 72) (r / 2) by
            simp [mem, hr1_odd, hdiv_eq, hi], hmem_r]
          exact fun v hv ↦ Submodule.subset_span (Or.inl hv)
    · simp only [hpar, ↓reduceIte]; intro i
      rw [show mem ⟨r + 1, Nat.succ_lt_succ hr⟩ i = prefixSubspace (2 * 72) (r / 2 + 1) by
        simp [mem, show (r + 1) % 2 = 0 by omega, show (r + 1) / 2 = r / 2 + 1 by omega]]
      let j : Fin 2 := if (r / 2) % 2 = 0 then 1 else 0
      have hij : G.Adj i j ∨ j = i := by
        have hadj_all : ∀ a b : Fin 2, G.Adj a b ∨ b = a := fun a b ↦ by
          fin_cases a <;> fin_cases b <;> simp [G, SimpleGraph.pathGraph_adj]
        exact hadj_all i j
      have hmem_j : mem ⟨r, Nat.lt_succ_of_lt hr⟩ j = prefixSubspace (2 * 72) (r / 2 + 1) := by
        simp [mem, hpar, j]
      intro v hv
      exact Submodule.subset_span (Set.mem_iUnion.mpr
        ⟨j, Set.mem_iUnion.mpr ⟨hij, by simpa [hmem_j] using hv⟩⟩)
  have hxStar_mem : xStar ∈ mem (Fin.last steps.length) 0 := by
    rw [show mem (Fin.last steps.length) 0 = prefixSubspace (2 * 72) 72 by simp [mem, hlen]]
    exact mem_prefixSubspace_of_supported (by simpa using hxStar_pref)
  let outVec : Fin 2 → EuclideanSpace ℝ (Fin (2 * 72)) := fun i ↦ if i = 0 then xStar else 0
  let exec : DFOExecution G f 0 :=
    { steps := steps, mem := mem, init_mem := hinit, valid := hvalid, outVec := outVec,
      out_mem := fun i ↦ by by_cases hi : i = 0 <;> [subst hi; skip] <;>
        [simpa [outVec] using hxStar_mem; simp [outVec, hi]] }
  have hFar1 : (farSet G C 1).Nonempty := ⟨1, by
    rw [mem_farSet_iff]; intro u hu; have hu0 : u = 0 := by simpa [C] using hu
    subst hu0; rw [edist_pathGraph_eq]; simp [Nat.dist]⟩
  have hobj_eq : TauCeti.finiteSumObj f = fun x ↦ (2 : ℝ)⁻¹ * gHard 2 72 ((1 : ℝ) • x) := by
    ext x
    have h1 : TauCeti.finiteSumObj f x = TauCeti.finiteSumObj (hDec G C 1 2 72) x := by
      simp [TauCeti.finiteSumObj_def, hf_eq]
    rw [h1, finiteSumObj_hDec_eq G C (by norm_num) (by norm_num) le_rfl (by simp [C]) hFar1 x,
      div_eq_inv_mul, one_smul]; norm_num
  have hopt_eq := (optVal_scale (isLowerBounded_gHard 2 72)
    (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (one_ne_zero (α := ℝ))).2
  refine ⟨δ, exec, hδ0, hδ1, hfloor, by dsimp [exec]; omega, ?_⟩
  have hval0 : TauCeti.finiteSumObj f (exec.outVec 0) = (2 : ℝ)⁻¹ * gHard 2 72 xStar := by
    rw [show exec.outVec 0 = xStar by simp [exec, outVec], hobj_eq]; simp
  rw [hval0, hobj_eq, hopt_eq, ← mul_sub]
  have hsub_lt' : gHard 2 72 xStar - optVal (gHard 2 72) < 6 * δ := by norm_num at hsub_lt; linarith
  linarith

/-! ### Theorem 4.3 (`\label{thm:decentralized-lower}`, `main.tex:433-439, 1101-1212`) -/

private theorem decentralized_lower_from_graph {n σ : ℕ} {L μ Δ γ ε τ : ℝ}
    (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (hn : 3 ≤ n) (hσ1 : 1 ≤ σ) (hC1 : 1 ≤ C.card)
    (hC_le_far : C.card ≤ (farSet G C σ).card)
    (hC_lb : (n : ℝ) / 32 ≤ (C.card : ℝ))
    (hσ_lb : 1 / (5 * Real.sqrt γ) ≤ (σ : ℝ))
    (hμ : 0 < μ) (hκ : 194 * plConstA * μ ≤ L)
    (hγ : γ ∈ Ioc (0 : ℝ) 1) (hΔ : 0 < Δ) (hε0 : 0 < ε) (hε1 : ε < 1 / 100 * Δ)
    (hτ : 0 ≤ τ) :
    ∃ (d : ℕ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ),
      (d : ℝ) ≤ (1 / (97 * plConstA * Real.log (8 / 7))) * conditionNumber L μ *
        Real.log (Δ / ε) ∧
      IsMeanSquaredSmooth L f ∧
      IsPL μ (TauCeti.finiteSumObj f) ∧
      TauCeti.finiteSumObj f 0 - optVal (TauCeti.finiteSumObj f) ≤ Δ ∧
      (∀ (exec : DFOExecution G f 0) (i₀ : Fin n),
        IsEpsSuboptimal ε (TauCeti.finiteSumObj f) (exec.outVec i₀) →
          (1 / (7760 * plConstA)) * (conditionNumber L μ / Real.sqrt γ) * Real.log (Δ / ε) ≤
            (dfoCommRounds exec.steps : ℝ) ∧
          (1 / (7760 * plConstA)) * conditionNumber L μ * (1 + τ / Real.sqrt γ) *
            Real.log (Δ / ε) ≤ dfoTimeCost τ exec.steps) ∧
      (∀ (exec : RealTimeDFO G f τ) (s : ℝ) (i₀ : Fin n)
          (x : EuclideanSpace ℝ (Fin d)),
        x ∈ exec.mem s i₀ →
        IsEpsSuboptimal ε (TauCeti.finiteSumObj f) x →
          (1 / (7760 * plConstA)) * conditionNumber L μ * (1 + τ / Real.sqrt γ) *
            Real.log (Δ / ε) < s) := by
  have hn_pos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hL : 0 < L := by
    have hpos : 0 < 194 * plConstA * μ := by rw [plConstA_def]; positivity
    linarith
  have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hFar_ne : (farSet G C σ).Nonempty := Finset.card_pos.mp (by omega)
  let κ := conditionNumber L μ
  have hκ_ge : 194 * plConstA ≤ κ := by
    dsimp [κ]; rw [conditionNumber_def, le_div_iff₀ hμ]; exact hκ
  let K : ℕ := Nat.floor (κ / (194 * plConstA))
  have hK_ge1 : 1 ≤ K := Nat.le_floor (by
    rw [Nat.cast_one, one_le_div (by rw [plConstA_def]; positivity)]; exact hκ_ge)
  let T : ℕ := 2 * K
  have hT_pos : 0 < T := by omega
  have hT_even : Even T := ⟨K, by omega⟩
  have hTR_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  have hT_le : (T : ℝ) ≤ κ / (97 * plConstA) := by
    have hκ_nn : 0 ≤ κ := by dsimp [κ]; rw [conditionNumber_def]; positivity
    have hfl : (K : ℝ) ≤ κ / (194 * plConstA) :=
      Nat.floor_le (div_nonneg hκ_nn (by rw [plConstA_def]; positivity))
    dsimp [T]; push_cast
    have h2 : 2 * (κ / (194 * plConstA)) = κ / (97 * plConstA) := by rw [plConstA_def]; ring
    linarith
  have hT_ge : κ / (194 * plConstA) ≤ (T : ℝ) := by
    have hfl : κ / (194 * plConstA) - 1 < (K : ℝ) := Nat.sub_one_lt_floor _
    have hK_real : (1 : ℝ) ≤ K := by exact_mod_cast hK_ge1
    dsimp [T]; push_cast; linarith
  let δ : ℝ := ε / Δ
  have hδ0 : 0 < δ := div_pos hε0 hΔ
  have hδ1 : δ < 1 / 100 := (div_lt_iff₀ hΔ).mpr hε1
  let t : ℕ := hardTParam δ
  have ht_ub : (t : ℝ) ≤ Real.log (Δ / ε) / Real.log (8 / 7) := by
    rw [show Δ / ε = 1 / δ by dsimp [δ]; rw [one_div_div]]
    exact hardTParam_le hδ0 (by linarith)
  have hd_ub : ((T * t : ℕ) : ℝ) ≤
      (1 / (97 * plConstA * Real.log (8 / 7))) * κ * Real.log (Δ / ε) := by
    push_cast
    calc
      (T : ℝ) * (t : ℝ)
          ≤ (κ / (97 * plConstA)) * (Real.log (Δ / ε) / Real.log (8 / 7)) :=
            mul_le_mul hT_le ht_ub (Nat.cast_nonneg t) ((Nat.cast_nonneg T).trans hT_le)
      _ = (1 / (97 * plConstA * Real.log (8 / 7))) * κ * Real.log (Δ / ε) := by
            rw [div_mul_div_comm]; ring
  let α : ℝ := (n : ℝ) * Δ / (3 * (T : ℝ))
  let β : ℝ := Real.sqrt (3 * L * (T : ℝ) / (97 * Δ))
  have hα_pos : 0 < α := by positivity
  have hβ_sq : β ^ 2 = 3 * L * (T : ℝ) / (97 * Δ) := Real.sq_sqrt (by positivity)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by positivity)
  have hαβ2 : α * β ^ 2 = (n : ℝ) * L / 97 := by
    rw [hβ_sq]; dsimp [α]; field_simp [hTR_pos.ne', hΔ.ne']
  let f : Fin n → EuclideanSpace ℝ (Fin (T * t)) → ℝ := fun i x ↦ α * hDec G C σ T t i (β • x)
  obtain ⟨hDec_ms, hDec_pl, hDec_gap⟩ :=
    decentralized_instance_props G C hn_pos hT_pos hσ1 hC_ne hFar_ne (t := t)
  have hf_ms : IsMeanSquaredSmooth L f := by
    refine (hDec_ms.scale (α := α) (β := β) hα_pos.le).mono ?_
    rw [hαβ2]
    have hC_pos : (0 : ℝ) < C.card := Nat.cast_pos.mpr (by omega)
    have hFar_pos : (0 : ℝ) < (farSet G C σ).card := Nat.cast_pos.mpr (by omega)
    have hC_le_farR : (C.card : ℝ) ≤ ((farSet G C σ).card : ℝ) := by exact_mod_cast hC_le_far
    have hmax_le : max (2 / (C.card : ℝ)) (2 / ((farSet G C σ).card : ℝ)) ≤ 64 / (n : ℝ) :=
      max_le ((div_le_div_iff₀ hC_pos hnR).mpr (by linarith))
        ((div_le_div_iff₀ hFar_pos hnR).mpr (by linarith))
    have hsum_le : 33 / (n : ℝ) + max (2 / (C.card : ℝ)) (2 / ((farSet G C σ).card : ℝ)) ≤
        97 / (n : ℝ) := by linarith [show (33 : ℝ) / n + 64 / n = 97 / n by ring]
    calc
      (n : ℝ) * L / 97 *
          (33 / (n : ℝ) + max (2 / (C.card : ℝ)) (2 / ((farSet G C σ).card : ℝ)))
          ≤ (n : ℝ) * L / 97 * (97 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = L := by field_simp [hnR.ne']
  have hf_obj : TauCeti.finiteSumObj f =
      fun x ↦ α * TauCeti.finiteSumObj (hDec G C σ T t) (β • x) := by
    ext x; simp only [TauCeti.finiteSumObj_def, f, ← Finset.mul_sum]; ring
  have hf_pl : IsPL μ (TauCeti.finiteSumObj f) := by
    rw [hf_obj]
    refine (hDec_pl.scale (α := α) (β := β) hα_pos hβ_pos).mono hμ ?_
    rw [hαβ2, show (n : ℝ) * L / 97 * (1 / (plConstA * (n : ℝ) * (T : ℝ))) =
        L / (97 * plConstA * (T : ℝ)) by
      field_simp [hnR.ne', hTR_pos.ne', show plConstA ≠ 0 by rw [plConstA_def]; norm_num],
      le_div_iff₀ (by rw [plConstA_def]; positivity)]
    have hT_mul : 97 * plConstA * (T : ℝ) ≤ κ := by
      rw [le_div_iff₀ (by rw [plConstA_def]; positivity)] at hT_le; linarith
    have hκ_mul : κ * μ = L := by dsimp [κ]; rw [conditionNumber_def, div_mul_cancel₀ _ hμ.ne']
    nlinarith
  have hf_gap : TauCeti.finiteSumObj f 0 - optVal (TauCeti.finiteSumObj f) ≤ Δ := by
    rw [hf_obj]; dsimp only
    rw [smul_zero, (optVal_scale hDec_pl.isLowerBounded hα_pos.le hβ_pos.ne').2, ← mul_sub]
    have h1 := mul_le_mul_of_nonneg_left hDec_gap hα_pos.le
    have h2 : α * (3 * (T : ℝ) / (n : ℝ)) = Δ := by dsimp [α]; field_simp [hnR.ne', hTR_pos.ne']
    linarith
  have heps_eq : 3 * α * (T : ℝ) * δ / (n : ℝ) = ε := by
    dsimp [α, δ]; field_simp [hnR.ne', hTR_pos.ne', hΔ.ne']
  have hlog_nn : 0 ≤ Real.log (Δ / ε) := Real.log_nonneg ((one_le_div hε0).mpr (by linarith))
  have ht_lb : (1 / 4 : ℝ) * Real.log (Δ / ε) ≤ (t : ℝ) := by
    rw [show Δ / ε = 1 / δ by dsimp [δ]; rw [one_div_div]]; exact hardTParam_ge_mul_log hδ0 hδ1
  have hTt_lb : (1 / (1552 * plConstA)) * κ * Real.log (Δ / ε) ≤ (T * t : ℝ) / 2 := by
    have h1 := mul_le_mul hT_ge ht_lb (by positivity) hTR_pos.le
    linarith [show (κ / (194 * plConstA)) * ((1 / 4 : ℝ) * Real.log (Δ / ε)) / 2 =
      (1 / (1552 * plConstA)) * κ * Real.log (Δ / ε) by ring]
  have hsqrt_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ.1
  have hcomm_comb : (1 / (7760 * plConstA)) * (κ / Real.sqrt γ) * Real.log (Δ / ε) ≤
      (T * t : ℝ) * (σ : ℝ) / 2 := by
    have h1 := mul_le_mul hTt_lb hσ_lb (by positivity) (by positivity)
    linarith [show ((1 / (1552 * plConstA)) * κ * Real.log (Δ / ε)) * (1 / (5 * Real.sqrt γ)) =
      (1 / (7760 * plConstA)) * (κ / Real.sqrt γ) * Real.log (Δ / ε) by ring]
  have htime_comb : (1 / (7760 * plConstA)) * κ * (1 + τ / Real.sqrt γ) * Real.log (Δ / ε) ≤
      (T * t : ℝ) * (1 + (σ : ℝ) * τ) / 2 := by
    have hfact : (1 / 5 : ℝ) * (1 + τ / Real.sqrt γ) ≤ 1 + (σ : ℝ) * τ := by
      have hmul := mul_le_mul_of_nonneg_right hσ_lb hτ
      linarith [show (1 / 5 : ℝ) * (τ / Real.sqrt γ) = (1 / (5 * Real.sqrt γ)) * τ by ring]
    have h1 := mul_le_mul hTt_lb hfact (by positivity) (by positivity)
    linarith [show ((1 / (1552 * plConstA)) * κ * Real.log (Δ / ε)) *
      ((1 / 5 : ℝ) * (1 + τ / Real.sqrt γ)) =
      (1 / (7760 * plConstA)) * κ * (1 + τ / Real.sqrt γ) * Real.log (Δ / ε) by ring]
  refine ⟨T * t, f, hd_ub, hf_ms, hf_pl, hf_gap, ?_, ?_⟩
  · intro exec i₀ heps; rw [← heps_eq] at heps
    obtain ⟨hc, ht_cost⟩ := decentralized_comm_time_lower_bound G C hn_pos hT_pos hT_even hσ1
      hC_ne hFar_ne hα_pos hβ_pos hδ0 hδ1 rfl hτ exec i₀ heps
    have hcR : (T * t : ℝ) * (σ : ℝ) / 2 ≤ (dfoCommRounds exec.steps : ℝ) := by
      rw [← (nat_half_mul_cast (t := t) (σ := σ) hT_even).2]; exact_mod_cast hc
    exact ⟨hcomm_comb.trans hcR, htime_comb.trans ht_cost⟩
  · intro exec s i₀ x hx heps; rw [← heps_eq] at heps
    exact lt_of_le_of_lt htime_comb (decentralized_realTime_lower_bound G C hn_pos hT_pos hT_even
      hσ1 hC_ne hFar_ne hα_pos hβ_pos hδ0 hδ1 rfl exec i₀ hx heps)

/-- Decentralized communication and time-cost lower bound: for all $L, \mu, \Delta, \gamma,
\epsilon, \tau$ with $\mu > 0$, $L \ge 194 a \mu$, $\gamma \in (0, 1]$, $\Delta > 0$,
$0 < \epsilon < 0.01 \Delta$, and $\tau \ge 0$, there exist a network $G$ on $n \ge 3$ agents, a
mixing matrix $\mathbf{W}$ with exact spectral gap $\gamma(\mathbf{W}) = \gamma$, an ambient
dimension $d = \mathcal{O}(\kappa \log(\Delta / \epsilon))$, and an $L$-mean-squared smooth
finite-sum instance $\{f_i : \mathbb{R}^d \to \mathbb{R}\}_{i=1}^n$ whose average $f$ is $\mu$-PL
with $f(\mathbf{0}) - f^* \le \Delta$, such that any discrete `DFOExecution` (and any concurrent
`RealTimeDFO`) finding an $\epsilon$-suboptimal point requires
$\Omega\big(\frac{\kappa}{\sqrt{\gamma}}\log(\Delta/\epsilon)\big)$ communication rounds and
$\Omega\big(\kappa(1 + \tau/\sqrt{\gamma})\log(\Delta/\epsilon)\big)$ time cost. -/
theorem thm_decentralized_lower_bound {L μ Δ γ ε τ : ℝ}
    (hμ : 0 < μ) (hκ : 194 * plConstA * μ ≤ L)
    (hγ : γ ∈ Ioc (0 : ℝ) 1) (hΔ : 0 < Δ) (hε0 : 0 < ε) (hε1 : ε < 1 / 100 * Δ)
    (hτ : 0 ≤ τ) :
    ∃ (n d : ℕ) (G : SimpleGraph (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ)
      (hW : IsMixingMatrix G γ W)
      (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ),
      3 ≤ n ∧
      (d : ℝ) ≤ (1 / (97 * plConstA * Real.log (8 / 7))) * conditionNumber L μ *
        Real.log (Δ / ε) ∧
      spectralGap W hW.isHermitian = γ ∧
      IsMeanSquaredSmooth L f ∧
      IsPL μ (TauCeti.finiteSumObj f) ∧
      TauCeti.finiteSumObj f 0 - optVal (TauCeti.finiteSumObj f) ≤ Δ ∧
      (∀ (exec : DFOExecution G f 0) (i₀ : Fin n),
        IsEpsSuboptimal ε (TauCeti.finiteSumObj f) (exec.outVec i₀) →
          (1 / (7760 * plConstA)) * (conditionNumber L μ / Real.sqrt γ) * Real.log (Δ / ε) ≤
            (dfoCommRounds exec.steps : ℝ) ∧
          (1 / (7760 * plConstA)) * conditionNumber L μ * (1 + τ / Real.sqrt γ) *
            Real.log (Δ / ε) ≤ dfoTimeCost τ exec.steps) ∧
      (∀ (exec : RealTimeDFO G f τ) (s : ℝ) (i₀ : Fin n)
          (x : EuclideanSpace ℝ (Fin d)),
        x ∈ exec.mem s i₀ →
        IsEpsSuboptimal ε (TauCeti.finiteSumObj f) x →
          (1 / (7760 * plConstA)) * conditionNumber L μ * (1 + τ / Real.sqrt γ) *
            Real.log (Δ / ε) < s) := by
  by_cases hγ_le : γ ≤ 1 / 3
  · obtain ⟨hn, hσ1, hC1, hC_real, hC_le_far, hσ_lb, W, hW, hgap⟩ :=
      exists_pathGraph_mixingMatrix ⟨hγ.1, hγ_le⟩
    obtain ⟨d, f, hd_ub, hms, hpl, hgap_f, hdfo, hrt⟩ :=
      decentralized_lower_from_graph (SimpleGraph.pathGraph (scamanM γ))
        (pathSourceSet (scamanM γ)) hn hσ1 hC1 hC_le_far hC_real hσ_lb hμ hκ hγ hΔ hε0 hε1 hτ
    exact ⟨scamanM γ, d, SimpleGraph.pathGraph (scamanM γ), W, hW, f, hn, hd_ub, hgap, hms, hpl,
      hgap_f, hdfo, hrt⟩
  · push Not at hγ_le
    obtain ⟨hW, hgap, hfar_card, hσ_lb⟩ := exists_k3_mixingMatrix ⟨hγ_le, hγ.2⟩
    obtain ⟨d, f, hd_ub, hms, hpl, hgap_f, hdfo, hrt⟩ :=
      decentralized_lower_from_graph (⊤ : SimpleGraph (Fin 3)) ({0} : Finset (Fin 3))
        (le_refl 3) le_rfl (by simp) (by rw [hfar_card]; simp) (by norm_num)
        (by simpa using hσ_lb) hμ hκ hγ hΔ hε0 hε1 hτ
    exact ⟨3, d, ⊤, k3MixingMatrix γ, hW, f, le_refl 3, hd_ub, hgap, hms, hpl, hgap_f, hdfo, hrt⟩

end Papers.arxiv_2402_02569
