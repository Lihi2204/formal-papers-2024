module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, Haishan Ye, Luo Luo,
   "Near-Optimal Distributed Minimax Optimization under the Second-Order Similarity",
   arXiv:2405.16126, https://arxiv.org/abs/2405.16126. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16126.Basic
public import Papers.arxiv_2405_16126.LowerBoundsCC
public import Papers.arxiv_2405_16126.LowerBoundsCCRounds
public import Papers.arxiv_2405_16126.LowerBoundsCCComm
public import Papers.arxiv_2405_16126.LowerBoundsSCSC
public import Papers.arxiv_2405_16126.LowerBoundsSCSCRounds
public import Papers.arxiv_2405_16126.LowerBoundsSCSCComm

import Papers.arxiv_2405_16126.ErrataSCSCCounterexamples

/-!
# Formalization Note Counterexamples for Row-Split and $L = \mu$ SCSC Lower Bounds

Machine-checked counterexamples on canonical carriers for verified edge-case discrepancies in the
lower bounds of `main.tex` (`arXiv:2405.16126`):

1. `Papers.arxiv_2405_16126.erratum6e_rowSplit_fails_smoothness_cc_and_scsc`: at $n = 100$,
   $d = 3$, $\delta = \mu = L = 1$, both the convex-concave row-split instance `ccCommLocalObj`
   and the SCSC row-split instance `scscCommObj` violate $L$-smoothness (`IsSmoothOp`) at client
   `i = 1` with test point $(0, e_0)$, because local operators scale by $\Theta(\sqrt{n}\delta)$.
2. `Papers.arxiv_2405_16126.erratum6d_rowSplit_comm_exceeds_grads_counterexample` (together with
   its convex-concave and SCSC parts `erratum6d_cc_rowSplit_comm_exceeds_grads` and
   `erratum6d_scsc_rowSplit_comm_exceeds_grads`): under Definition 1 (`BatchDFOExecution` and
   `BatchDFOTrace`), full-batch communication (`bs r = n`) over $2 d$ rounds with local gradient
   calls restricted strictly to the single active row-owner client per coordinate unlocks all $d$
   coordinates in only $2 d$ total gradient calls while incurring $2 d n$ total communication,
   refuting $C \ge V$ and $M \le 2 C / n$ for every $n \ge 5$ and $d \ge 1$.
3. `Papers.arxiv_2405_16126.erratum7d_scsc_lowerboundKscsc_fails_at_L_eq_mu` and
   `Papers.arxiv_2405_16126.erratum7e_scsc_lowerboundGG2scsc_fails_at_L_eq_mu`: at $\mu = \delta =
   L = 1$ ($L \ge \max\{\mu, \delta\}$) and $n = 3$, for every $d \ge 1$ and every $1$-smooth
   $1$-SCSC distributed objective $f$, an explicit $1$-round DFO trace / `BatchDFOExecution`
   (`rounds = 1`, `comm = 3`, `grads = 3`) recovers the exact saddle point $z^*$ with zero error
   $\|z - z^*\|^2 = 0 \le \varepsilon$ for every $\varepsilon > 0$.

## Formalization notes

See `Papers/arxiv_2405_16126/README.md` (`## Formalization Notes`, Notes 6–7). All statements are
verified on canonical carriers under standard Lean axioms.
-/

public section

open Filter Set Topology Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16126

/-! ### Shared Basis, Bidiagonal, Memory Monotonicity, and Full-Batch Helpers -/

section SharedHelpers

private noncomputable def stdBasisVec (d k : ℕ) : Vec d :=
  if hk : k < d then EuclideanSpace.single (⟨k, hk⟩ : Fin d) (1 : ℝ) else 0

private lemma stdBasisVec_of_lt {d k : ℕ} (hk : k < d) :
    stdBasisVec d k = EuclideanSpace.single (⟨k, hk⟩ : Fin d) (1 : ℝ) := by
  simp [stdBasisVec, hk]

private lemma stdBasisVec_apply {d k : ℕ} (hk : k < d) (j : Fin d) :
    (stdBasisVec d k).ofLp j = if j.val = k then (1 : ℝ) else 0 := by
  rw [stdBasisVec_of_lt hk]
  simp [EuclideanSpace.single, PiLp.single_apply, Fin.ext_iff]

private lemma stdBasis0_eq_stdBasisVec {d : ℕ} (hd : 0 < d) :
    stdBasis0 d = stdBasisVec d 0 := by
  apply WithLp.ofLp_injective 2; ext j
  rw [stdBasis0_apply, stdBasisVec_apply hd]

private lemma lowerBidiagMul_zero {d : ℕ} : lowerBidiagMul (0 : Vec d) = 0 := by
  apply WithLp.ofLp_injective 2; ext j
  rw [lowerBidiagMul_apply]; split_ifs <;> simp

private lemma lowerBidiagMul_stdBasisVec {d k : ℕ} (hk : k + 1 < d) :
    lowerBidiagMul (stdBasisVec d k) = stdBasisVec d k - stdBasisVec d (k + 1) := by
  apply WithLp.ofLp_injective 2; ext j
  change (lowerBidiagMul (stdBasisVec d k)).ofLp j =
    (stdBasisVec d k).ofLp j - (stdBasisVec d (k + 1)).ofLp j
  rw [lowerBidiagMul_apply, stdBasisVec_apply (by omega : k < d), stdBasisVec_apply hk]
  by_cases hj0 : j.val = 0
  · simp [hj0]
  · simp only [hj0, ↓reduceIte, stdBasisVec_apply (by omega : k < d)]
    by_cases hjk : j.val = k + 1
    · simp [hjk]
    · simp [hjk, show j.val - 1 ≠ k by omega]

private lemma upperBidiagMul_stdBasisVec {d k : ℕ} (hk : k < d) :
    upperBidiagMul (stdBasisVec d k) =
      if k = 0 then stdBasisVec d 0 else stdBasisVec d k - stdBasisVec d (k - 1) := by
  apply WithLp.ofLp_injective 2; ext j
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte, upperBidiagMul_apply, stdBasisVec_apply hk]
    by_cases hlt : j.val + 1 < d
    · simp [hlt]
    · simp [hlt]
  · simp only [hk0, ↓reduceIte]
    change (upperBidiagMul (stdBasisVec d k)).ofLp j =
      (stdBasisVec d k).ofLp j - (stdBasisVec d (k - 1)).ofLp j
    rw [upperBidiagMul_apply, stdBasisVec_apply hk, stdBasisVec_apply (by omega : k - 1 < d)]
    by_cases hlt : j.val + 1 < d
    · simp only [hlt, ↓reduceDIte, stdBasisVec_apply hk]
      by_cases hjk : j.val = k
      · simp [hjk, show k ≠ k - 1 by omega]
      · by_cases hj1 : j.val + 1 = k
        · have hj_eq : j.val = k - 1 := by omega
          simp [hj_eq, show k - 1 ≠ k by omega, show k - 1 + 1 = k by omega]
        · simp [hjk, hj1, show j.val ≠ k - 1 by omega]
    · simp [hlt, show j.val ≠ k - 1 by omega]

private lemma memX_le_localGradCall {n d : ℕ} (M : DFOMemory n d)
    (gX gY : Fin n → Vec d → Vec d → Vec d) (i : Fin n) (x' y' : Vec d) (j : Fin n) :
    M.memX j ≤ (M.localGradCall gX gY i x' y').memX j := by
  simp only [DFOMemory.localGradCall_memX]; split_ifs with h
  · subst h; exact le_sup_left
  · exact le_rfl

private lemma memY_le_localGradCall {n d : ℕ} (M : DFOMemory n d)
    (gX gY : Fin n → Vec d → Vec d → Vec d) (i : Fin n) (x' y' : Vec d) (j : Fin n) :
    M.memY j ≤ (M.localGradCall gX gY i x' y').memY j := by
  simp only [DFOMemory.localGradCall_memY]; split_ifs with h
  · subst h; exact le_sup_left
  · exact le_rfl

private lemma memX_le_commServerToClient {n d : ℕ} (hn : 0 < n) (M : DFOMemory n d)
    (S : Finset (Fin n)) (j : Fin n) :
    M.memX j ≤ (M.commServerToClient hn S).memX j := by
  simp only [DFOMemory.commServerToClient_memX]; split_ifs
  · exact le_sup_left
  · exact le_rfl

private lemma memY_le_commServerToClient {n d : ℕ} (hn : 0 < n) (M : DFOMemory n d)
    (S : Finset (Fin n)) (j : Fin n) :
    M.memY j ≤ (M.commServerToClient hn S).memY j := by
  simp only [DFOMemory.commServerToClient_memY]; split_ifs
  · exact le_sup_left
  · exact le_rfl

private lemma memX_le_commClientToServer {n d : ℕ} (hn : 0 < n) (M : DFOMemory n d)
    (S : Finset (Fin n)) (j : Fin n) :
    M.memX j ≤ (M.commClientToServer hn S).memX j := by
  simp only [DFOMemory.commClientToServer_memX]; split_ifs with h
  · subst h; exact le_sup_left
  · exact le_rfl

private lemma memY_le_commClientToServer {n d : ℕ} (hn : 0 < n) (M : DFOMemory n d)
    (S : Finset (Fin n)) (j : Fin n) :
    M.memY j ≤ (M.commClientToServer hn S).memY j := by
  simp only [DFOMemory.commClientToServer_memY]; split_ifs with h
  · subst h; exact le_sup_left
  · exact le_rfl

private lemma not_le_zeroChainSubspace_pred {d : ℕ} (hd : 1 ≤ d) {S : Submodule ℝ (Vec d)}
    (hmem : EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) (1 : ℝ) ∈ S) :
    ¬ S ≤ zeroChainSubspace d (d - 1) := by
  intro hle
  have hzc : inZeroChain (d - 1) (EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) (1 : ℝ)) :=
    hle hmem
  have hval := hzc ⟨d - 1, by omega⟩ le_rfl
  simp [EuclideanSpace.single] at hval

private lemma vec_mem_of_single_mem {d : ℕ} {S : Submodule ℝ (Vec d)}
    (hbas : ∀ k : ℕ, (hk : k < d) →
      EuclideanSpace.single (⟨k, hk⟩ : Fin d) (1 : ℝ) ∈ S) (v : Vec d) : v ∈ S := by
  have hv : v = ∑ k : Fin d, (v.ofLp k) • EuclideanSpace.single k (1 : ℝ) := by
    apply WithLp.ofLp_injective 2; ext j
    have hsum : (∑ k : Fin d, (v.ofLp k) • EuclideanSpace.single k (1 : ℝ)).ofLp j =
        ∑ k : Fin d, ((v.ofLp k) • EuclideanSpace.single k (1 : ℝ)).ofLp j := by
      induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change ((v.ofLp a) • EuclideanSpace.single a (1 : ℝ)).ofLp j +
          (∑ k ∈ s, (v.ofLp k) • EuclideanSpace.single k (1 : ℝ)).ofLp j = _
        rw [ih]
    rw [hsum, Finset.sum_eq_single j]
    · simp [EuclideanSpace.single]
    · intro k _ hk; simp [EuclideanSpace.single, hk.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hv]
  exact Submodule.sum_mem S fun k _ ↦ Submodule.smul_mem S (v.ofLp k) (hbas k.val k.isLt)

private lemma lowerBidiag_saddle_dualityGap_zero {d : ℕ} (hd : 0 < d) {c Rx Ry : ℝ}
    (hRx : 0 ≤ Rx) (hRy : 0 < Ry) {f : SaddleSpace (Vec d) (Vec d) → ℝ}
    (hf : ∀ z, f z = c * inner ℝ z.fst (lowerBidiagMul z.snd) -
      (c * Ry / Real.sqrt d) * inner ℝ (stdBasis0 d) z.fst) :
    let Xset : Set (Vec d) := Metric.closedBall 0 Rx
    let Yset : Set (Vec d) := Metric.closedBall 0 Ry
    let xStar : Vec d := 0
    let yStar : Vec d := WithLp.toLp 2 fun _ : Fin d ↦ Ry / Real.sqrt d
    xStar ∈ Xset ∧ yStar ∈ Yset ∧ dualityGap Xset Yset f (mkZ xStar yStar) = 0 := by
  intro Xset Yset xStar yStar
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hyStar_mem : yStar ∈ Yset := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖yStar‖ ^ 2 = Ry ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [yStar, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, div_pow, Real.sq_sqrt hdR.le]
      field_simp [hdR.ne']
    nlinarith [norm_nonneg yStar]
  have hBy : lowerBidiagMul yStar = (Ry / Real.sqrt d) • stdBasis0 d := by
    apply WithLp.ofLp_injective 2; ext j
    by_cases hj : j.val = 0 <;> simp [lowerBidiagMul_apply, yStar, stdBasis0_apply, hj]
  have hf_x : ∀ x' : Vec d, f (mkZ x' yStar) = 0 := fun x' ↦ by
    rw [hf]; simp only [mkZ_fst, mkZ_snd, hBy, inner_smul_right, real_inner_comm (stdBasis0 d) x']
    ring
  have hf_y : ∀ y' : Vec d, f (mkZ xStar y') = 0 := fun y' ↦ by
    rw [hf]; simp only [xStar, mkZ_fst, mkZ_snd, inner_zero_left, inner_zero_right, mul_zero,
      sub_zero]
  have h0X : (0 : Vec d) ∈ Xset := Metric.mem_closedBall_self hRx
  have h0Y : (0 : Vec d) ∈ Yset := Metric.mem_closedBall_self hRy.le
  have hgap : dualityGap Xset Yset f (mkZ xStar yStar) = 0 := by
    rw [dualityGap_def, mkZ_fst, mkZ_snd]
    have hS1 : (fun y' ↦ f (mkZ xStar y')) '' Yset = {0} := by
      ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨y', _, hy'⟩ ↦ hy' ▸ hf_y y', fun hr ↦ ⟨0, h0Y, hr ▸ hf_y 0⟩⟩
    have hS2 : (fun x' ↦ f (mkZ x' yStar)) '' Xset = {0} := by
      ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨x', _, hx'⟩ ↦ hx' ▸ hf_x x', fun hr ↦ ⟨0, h0X, hr ▸ hf_x 0⟩⟩
    rw [hS1, hS2, csSup_singleton, csInf_singleton, sub_self]
  exact ⟨h0X, hyStar_mem, hgap⟩

private lemma scscCommMat_adj_local {n d : ℕ} (hn : 3 ≤ n) (δ : ℝ) (i : Fin n) (x y : Vec d) :
    inner ℝ x (scscCommMat hn d δ i y) = inner ℝ (scscCommMatT hn d δ i x) y := by
  change inner ℝ x (((Real.sqrt n * δ / 4) • maskedUpperBidiag (scscCommPred hn i) d) y) =
    inner ℝ (((Real.sqrt n * δ / 4) • maskedLowerBidiag (scscCommPred hn i) d) x) y
  simp only [smul_apply, inner_smul_right, inner_smul_left, conj_trivial]
  rw [inner_maskedUpperBidiag]

end SharedHelpers

/-! ### Note 6e: Row-Split Instances Fail Literal $L$-Smoothness -/

section Erratum6e

/-- **Note 6e Counterexample**: at $n = 100$, $d = 3$, $\delta = \mu = L = 1$ (satisfying
$L = \max(\mu, \delta) = 1$), both the convex-concave row-split instance `ccCommLocalObj` and
the SCSC row-split instance `scscCommObj` fail global $L$-smoothness (`IsSmoothOp`) at client
`i = 1` and test point $z_1 = (0, e_0)$, $z_2 = 0$: we have $\|z_1 - z_2\| = 1$ whereas
$\|F_1(z_1) - F_1(0)\| = 5 / 4 > 1$ for `ccCommLocalObj` and
$\|F_1(z_1) - F_1(0)\| = \sqrt{29 / 4} > 1$ for `scscCommObj`. -/
theorem erratum6e_rowSplit_fails_smoothness_cc_and_scsc :
    ¬ (∀ i : Fin 100,
        IsSmoothOp (canonicalSaddleOp
          (ccCommLocalObj (n := 100) (by norm_num : 2 ≤ 100) 3 1 1 i)) 1) ∧
    ¬ (∀ i : Fin 100,
        IsSmoothOp (canonicalSaddleOp
          (scscCommObj (n := 100) (by norm_num : 3 ≤ 100) 3 1 1 1 i)) 1) := by
  have h100 : Real.sqrt (100 : ℝ) = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have he0_norm : ‖stdBasis0 3‖ = 1 := by
    have hsq : ‖stdBasis0 3‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [stdBasis0_apply]
    nlinarith [norm_nonneg (stdBasis0 3)]
  have hz_norm : ‖mkZ (0 : Vec 3) (stdBasis0 3) - 0‖ = 1 := by
    have hsq : ‖mkZ (0 : Vec 3) (stdBasis0 3) - 0‖ ^ 2 = 1 := by
      rw [sub_zero, norm_mkZ_sq, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add,
        he0_norm, one_pow]
    nlinarith [norm_nonneg (mkZ (0 : Vec 3) (stdBasis0 3) - 0)]
  constructor
  · intro hsm
    have hlip := hsm ⟨1, by norm_num⟩ (mkZ 0 (stdBasis0 3)) 0
    have hrow0 : rowSplitLowerMul (by norm_num : 2 ≤ 100) ⟨1, by norm_num⟩ (stdBasis0 3) =
        stdBasis0 3 := by
      apply WithLp.ofLp_injective 2; ext j
      change (rowProj (by norm_num : 2 ≤ 100) ⟨1, by norm_num⟩
        (lowerBidiagMul (stdBasis0 3))).ofLp j = (stdBasis0 3).ofLp j
      rw [rowProj_apply]
      have hown0 : rowOwner (by norm_num : 2 ≤ 100) 0 = ⟨1, by norm_num⟩ :=
        Fin.ext (by rw [rowOwner_val])
      have hown1 : rowOwner (by norm_num : 2 ≤ 100) 1 = ⟨2, by norm_num⟩ :=
        Fin.ext (by rw [rowOwner_val])
      have hown2 : rowOwner (by norm_num : 2 ≤ 100) 2 = ⟨3, by norm_num⟩ :=
        Fin.ext (by rw [rowOwner_val])
      fin_cases j
      · simp [hown0, lowerBidiagMul_apply, stdBasis0_apply]
      · simp [hown1, stdBasis0_apply]
      · simp [hown2, stdBasis0_apply]
    have hF1 : canonicalSaddleOp
          (ccCommLocalObj (by norm_num : 2 ≤ 100) 3 1 1 ⟨1, by norm_num⟩)
          (mkZ 0 (stdBasis0 3)) -
        canonicalSaddleOp (ccCommLocalObj (by norm_num : 2 ≤ 100) 3 1 1 ⟨1, by norm_num⟩) 0 =
        mkZ ((5 / 4 : ℝ) • stdBasis0 3) 0 := by
      have hadj := inner_ccCommOp (by norm_num : 2 ≤ 100) (1 : ℝ) ⟨1, by norm_num⟩ (d := 3)
      simp only [ccCommLocalObj_def, canonicalSaddleOp_bilinearObj _ _ _ hadj]
      apply saddleSpace_ext
      · change (ccCommOp (by norm_num : 2 ≤ 100) 3 1 ⟨1, by norm_num⟩ (stdBasis0 3) -
            ccCommShift (by norm_num : 2 ≤ 100) 3 1 1 ⟨1, by norm_num⟩) -
          (ccCommOp (by norm_num : 2 ≤ 100) 3 1 ⟨1, by norm_num⟩ 0 -
            ccCommShift (by norm_num : 2 ≤ 100) 3 1 1 ⟨1, by norm_num⟩) = _
        have hscale : Real.sqrt (100 : ℕ) * (1 : ℝ) / 8 = (5 / 4 : ℝ) := by
          rw [Nat.cast_ofNat, h100]; norm_num
        change (Real.sqrt (100 : ℕ) * (1 : ℝ) / 8) •
              rowSplitLowerCLM _ 3 ⟨1, by norm_num⟩ (stdBasis0 3) - _ -
          ((Real.sqrt (100 : ℕ) * (1 : ℝ) / 8) •
              rowSplitLowerCLM _ 3 ⟨1, by norm_num⟩ 0 - _) = _
        simp only [map_zero, sub_sub_sub_cancel_right, rowSplitLowerCLM_apply, hrow0, hscale,
          smul_zero, sub_zero, mkZ_fst]
      · change -ccCommOpAdj (by norm_num : 2 ≤ 100) 3 1 ⟨1, by norm_num⟩ 0 -
          -ccCommOpAdj (by norm_num : 2 ≤ 100) 3 1 ⟨1, by norm_num⟩ 0 = 0
        abel
    rw [hF1, hz_norm, one_mul] at hlip
    have hnorm : ‖mkZ ((5 / 4 : ℝ) • stdBasis0 3) (0 : Vec 3)‖ = 5 / 4 := by
      have hsq : ‖mkZ ((5 / 4 : ℝ) • stdBasis0 3) (0 : Vec 3)‖ ^ 2 = (5 / 4 : ℝ) ^ 2 := by
        rw [norm_mkZ_sq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 4),
          he0_norm, mul_one, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      nlinarith [norm_nonneg (mkZ ((5 / 4 : ℝ) • stdBasis0 3) (0 : Vec 3))]
    linarith
  · intro hsm
    have hlip := hsm ⟨1, by norm_num⟩ (mkZ 0 (stdBasis0 3)) 0
    have hmat0 : scscCommMat (by norm_num : 3 ≤ 100) 3 1 ⟨1, by norm_num⟩ (stdBasis0 3) =
        (5 / 2 : ℝ) • stdBasis0 3 := by
      have hmask : maskedUpperBidiag (scscCommPred (by norm_num : 3 ≤ 100) ⟨1, by norm_num⟩) 3
          (stdBasis0 3) = stdBasis0 3 := by
        apply WithLp.ofLp_injective 2; ext j
        rw [maskedUpperBidiag_apply, coordMask_apply, upperBidiagMul_apply]
        change (if scscRowOwner (by norm_num : 3 ≤ 100) j.val = ⟨1, by norm_num⟩ then
          if h : j.val + 1 < 3 then (stdBasis0 3).ofLp j - (stdBasis0 3).ofLp ⟨j.val + 1, h⟩
          else (stdBasis0 3).ofLp j else 0) = (stdBasis0 3).ofLp j
        have hown0 : scscRowOwner (by norm_num : 3 ≤ 100) 0 = ⟨1, by norm_num⟩ := rfl
        have hown1 : scscRowOwner (by norm_num : 3 ≤ 100) 1 = ⟨2, by norm_num⟩ := rfl
        have hown2 : scscRowOwner (by norm_num : 3 ≤ 100) 2 = ⟨3, by norm_num⟩ := rfl
        fin_cases j
        · simp [hown0, stdBasis0_apply]
        · simp [hown1, stdBasis0_apply]
        · simp [hown2, stdBasis0_apply]
      have hscale : Real.sqrt (100 : ℕ) * (1 : ℝ) / 4 = (5 / 2 : ℝ) := by
        rw [Nat.cast_ofNat, h100]; norm_num
      change (Real.sqrt (100 : ℕ) * (1 : ℝ) / 4) •
        maskedUpperBidiag (scscCommPred (by norm_num : 3 ≤ 100) ⟨1, by norm_num⟩) 3 (stdBasis0 3)
        = _
      rw [hmask, hscale]
    have hF1 : canonicalSaddleOp
          (scscCommObj (by norm_num : 3 ≤ 100) 3 1 1 1 ⟨1, by norm_num⟩)
          (mkZ 0 (stdBasis0 3)) -
        canonicalSaddleOp
          (scscCommObj (by norm_num : 3 ≤ 100) 3 1 1 1 ⟨1, by norm_num⟩) 0 =
        mkZ ((5 / 2 : ℝ) • stdBasis0 3) (stdBasis0 3) := by
      have hadj := scscCommMat_adj_local (by norm_num : 3 ≤ 100) 1 ⟨1, by norm_num⟩ (d := 3)
      change canonicalSaddleOp
          (quadBilinearObj (scscCommMat (by norm_num : 3 ≤ 100) 3 1 ⟨1, by norm_num⟩) 1
            (scscCommLin (by norm_num : 3 ≤ 100) 1 ⟨1, by norm_num⟩))
          (mkZ 0 (stdBasis0 3)) -
        canonicalSaddleOp
          (quadBilinearObj (scscCommMat (by norm_num : 3 ≤ 100) 3 1 ⟨1, by norm_num⟩) 1
            (scscCommLin (by norm_num : 3 ≤ 100) 1 ⟨1, by norm_num⟩)) 0 = _
      rw [canonicalSaddleOp_quadBilinear_sub hadj]
      apply saddleSpace_ext
      · change scscCommMat (by norm_num : 3 ≤ 100) 3 1 ⟨1, by norm_num⟩ (stdBasis0 3 - 0) +
          (1 : ℝ) • ((0 : Vec 3) - 0) = (5 / 2 : ℝ) • stdBasis0 3
        rw [sub_zero, sub_self, smul_zero, add_zero, hmat0]
      · change -(scscCommMatT (by norm_num : 3 ≤ 100) 3 1 ⟨1, by norm_num⟩ ((0 : Vec 3) - 0)) +
          (1 : ℝ) • (stdBasis0 3 - 0) = stdBasis0 3
        rw [sub_self, map_zero, neg_zero, zero_add, sub_zero, one_smul]
    rw [hF1, hz_norm, one_mul] at hlip
    have hsq : (1 : ℝ) ^ 2 < ‖mkZ ((5 / 2 : ℝ) • stdBasis0 3) (stdBasis0 3)‖ ^ 2 := by
      rw [norm_mkZ_sq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2),
        he0_norm, mul_one]
      norm_num
    nlinarith [norm_nonneg (mkZ ((5 / 2 : ℝ) • stdBasis0 3) (stdBasis0 3))]

end Erratum6e

/-! ### Note 6d: Full-Batch Communication Strictly Exceeds Local Gradient Calls -/

section Erratum6d

private lemma rowProj_stdBasisVec_self {n d : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : k < d) :
    rowProj hn (rowOwner hn k) (stdBasisVec d k) = stdBasisVec d k := by
  apply WithLp.ofLp_injective 2; ext j
  rw [rowProj_apply, stdBasisVec_apply hk]
  by_cases hjk : j.val = k <;> simp [hjk]

private lemma rowSplitLowerMul_prev_eq_neg_next {n d : ℕ} (hn3 : 3 ≤ n) {k : ℕ}
    (hk1 : 1 ≤ k) (hkd : k < d) :
    rowSplitLowerMul (by omega : 2 ≤ n) (rowOwner (by omega) k) (stdBasisVec d (k - 1)) =
      -(stdBasisVec d k) := by
  have hn2 : 2 ≤ n := by omega
  have hprev : (k - 1) + 1 = k := by omega
  apply WithLp.ofLp_injective 2; ext j
  change (rowProj hn2 (rowOwner hn2 k) (lowerBidiagMul (stdBasisVec d (k - 1)))).ofLp j =
    -((stdBasisVec d k).ofLp j)
  rw [lowerBidiagMul_stdBasisVec (by omega : (k - 1) + 1 < d), hprev, rowProj_apply]
  change (if rowOwner hn2 j.val = rowOwner hn2 k then
      (stdBasisVec d (k - 1)).ofLp j - (stdBasisVec d k).ofLp j else 0) =
    -((stdBasisVec d k).ofLp j)
  rw [stdBasisVec_apply (by omega : k - 1 < d), stdBasisVec_apply hkd]
  by_cases hjk : j.val = k
  · simp [hjk, show k ≠ k - 1 by omega]
  · by_cases hjp : j.val = k - 1
    · have hne_own : rowOwner hn2 (k - 1) ≠ rowOwner hn2 k := by
        have h := rowOwner_succ_ne hn3 (k - 1)
        rw [hprev] at h
        exact h.symm
      simp [hjp, hne_own, show k - 1 ≠ k by omega]
    · simp [hjk, hjp]

private lemma ccCounterRoundGrads_sum (d : ℕ) (hd : 1 ≤ d) :
    1 + ∑ r : Fin (2 * d), (if r.val % 2 = 0 then (if r.val = 0 then 1 else 2) else 0) =
      2 * d := by
  let f : ℕ → ℕ := fun r ↦ if r % 2 = 0 then (if r = 0 then 1 else 2) else 0
  have hrange : ∀ m : ℕ, 1 ≤ m → 1 + ∑ r ∈ Finset.range (2 * m), f r = 2 * m := by
    intro m
    induction m with
    | zero => omega
    | succ m ih =>
      intro _
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [f, Finset.sum_range_succ]
      · have hih := ih hm
        have hsplit : ∑ r ∈ Finset.range (2 * (m + 1)), f r =
            (∑ r ∈ Finset.range (2 * m), f r) + f (2 * m) + f (2 * m + 1) := by
          rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ]
        have h1 : f (2 * m) = 2 := by
          dsimp only [f]
          simp [show (2 * m) % 2 = 0 by omega, show 2 * m ≠ 0 by omega]
        have h2 : f (2 * m + 1) = 0 := by
          dsimp only [f]
          simp
        rw [hsplit, h1, h2]
        omega
  have hfin : ∑ r : Fin (2 * d), f r.val = ∑ r ∈ Finset.range (2 * d), f r := by
    rw [Fin.sum_univ_eq_sum_range]
  change 1 + ∑ r : Fin (2 * d), f r.val = 2 * d
  rw [hfin]
  exact hrange d hd

private noncomputable def ccCounterStep {n : ℕ} (hn : 2 ≤ n) (d : ℕ) (δ Ry : ℝ) (r : ℕ)
    (M : DFOMemory n d) : DFOMemory n d :=
  let gX := ccCommGradX hn d δ Ry
  let gY := ccCommGradY hn d δ
  if r % 2 = 0 then
    let k := r / 2
    let M1 := M.commServerToClient (by omega : 0 < n) Finset.univ
    if k = 0 then
      M1.localGradCall gX gY (rowOwner hn 0) (stdBasisVec d 0) 0
    else
      let M2 := M1.localGradCall gX gY (rowOwner hn k) 0 (stdBasisVec d (k - 1))
      M2.localGradCall gX gY (rowOwner hn k) (stdBasisVec d k) 0
  else
    M.commClientToServer (by omega : 0 < n) Finset.univ

private noncomputable def ccCounterMem {n : ℕ} (hn : 2 ≤ n) (d : ℕ) (δ Ry : ℝ) :
    ℕ → DFOMemory n d
  | 0 => (DFOMemory.init n d).localGradCall (ccCommGradX hn d δ Ry) (ccCommGradY hn d δ)
      ⟨0, by omega⟩ 0 0
  | r + 1 => ccCounterStep hn d δ Ry r (ccCounterMem hn d δ Ry r)

private lemma ccCounterStep_mono {n : ℕ} (hn : 2 ≤ n) (d : ℕ) (δ Ry : ℝ) (r : ℕ)
    (M : DFOMemory n d) (i : Fin n) :
    M.memX i ≤ (ccCounterStep hn d δ Ry r M).memX i ∧
    M.memY i ≤ (ccCounterStep hn d δ Ry r M).memY i := by
  unfold ccCounterStep
  dsimp only
  split_ifs
  · exact ⟨le_trans (memX_le_commServerToClient _ _ _ _) (memX_le_localGradCall _ _ _ _ _ _ _),
      le_trans (memY_le_commServerToClient _ _ _ _) (memY_le_localGradCall _ _ _ _ _ _ _)⟩
  · exact ⟨le_trans (memX_le_commServerToClient _ _ _ _)
        (le_trans (memX_le_localGradCall _ _ _ _ _ _ _) (memX_le_localGradCall _ _ _ _ _ _ _)),
      le_trans (memY_le_commServerToClient _ _ _ _)
        (le_trans (memY_le_localGradCall _ _ _ _ _ _ _) (memY_le_localGradCall _ _ _ _ _ _ _))⟩
  · exact ⟨memX_le_commClientToServer _ _ _ _, memY_le_commClientToServer _ _ _ _⟩

private lemma rowSplitLevel_full_eq {n R : ℕ} (hn : 2 ≤ n)
    (ω : BatchDFOOutcome (by omega : 0 < n) (fun _ : Fin R ↦ n)) :
    ∀ (r : ℕ) (hr : r ≤ R), rowSplitLevel hn (fun _ : Fin R ↦ n) ω r hr = r := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro hr
    change (if rowOwner hn (rowSplitLevel hn (fun _ : Fin R ↦ n) ω r (by omega)) ∈
        (ω ⟨r, hr⟩).val
      then rowSplitLevel hn (fun _ : Fin R ↦ n) ω r (by omega) + 1
      else rowSplitLevel hn (fun _ : Fin R ↦ n) ω r (by omega)) = r + 1
    simp only [ih (by omega), batchSampleSpace_full_eq (by omega : 0 < n) ω, Finset.mem_univ,
      ↓reduceIte]

/-- **Note 6d (Part A — Convex-Concave `BatchDFOExecution`)**: for every $n \ge 5$, $d \ge 1$,
$\delta > 0$, $R_x \ge 0$, and $R_y > 0$, there exists an explicit $2 d$-round randomized batch DFO
execution on `ccCommLocalObj` with full-batch communication `bs r = n` ($\sum_r b_r = 2 d n$)
using at most $2 d$ total local gradient calls on every outcome $\omega$ (calling the gradient
oracle only on the single active row-owner client per coordinate rather than on all $n$
communicated clients), whose final server memory contains all $d$ standard basis vectors and the
exact saddle point $(0, \frac{R_y}{\sqrt{d}}\mathbf{1})$ with `dualityGap = 0`, strictly
violating both $V \le \mathbb{E}[C]$ and $d \le 2\mathbb{E}[C]/n$. -/
theorem erratum6d_cc_rowSplit_comm_exceeds_grads {n d : ℕ} (hn : 5 ≤ n) (hd : 1 ≤ d)
    {δ Rx Ry : ℝ} (hδ : 0 < δ) (hRx : 0 ≤ Rx) (hRy : 0 < Ry) :
    let hn0 : 0 < n := by omega
    let hn2 : 2 ≤ n := by omega
    let bs : Fin (2 * d) → ℕ := fun _ ↦ n
    let Xset : Set (Vec d) := Metric.closedBall 0 Rx
    let Yset : Set (Vec d) := Metric.closedBall 0 Ry
    let xStar : Vec d := 0
    let yStar : Vec d := WithLp.toLp 2 fun _ : Fin d ↦ Ry / Real.sqrt d
    ∃ exec : BatchDFOExecution hn0 bs
        (fun i x y ↦ (gradient (ccCommLocalObj hn2 d δ Ry i) (mkZ x y)).fst)
        (fun i x y ↦ (gradient (ccCommLocalObj hn2 d δ Ry i) (mkZ x y)).snd),
      (∀ r, 1 ≤ bs r) ∧ (∀ r, bs r ≤ n) ∧ (∑ r : Fin (2 * d), bs r = 2 * d * n) ∧
      (∀ ω : BatchDFOOutcome hn0 bs, exec.totalGrads ω ≤ 2 * d) ∧
      (∀ ω : BatchDFOOutcome hn0 bs,
        xStar ∈ Xset ∧ yStar ∈ Yset ∧
        xStar ∈ (exec.mem (2 * d) le_rfl ω).memX ⟨0, hn0⟩ ∧
        yStar ∈ (exec.mem (2 * d) le_rfl ω).memY ⟨0, hn0⟩ ∧
        dualityGap Xset Yset (avgObjective (ccCommLocalObj hn2 d δ Ry)) (mkZ xStar yStar) = 0 ∧
        (∀ k : ℕ, (hk : k < d) →
          EuclideanSpace.single (⟨k, hk⟩ : Fin d) (1 : ℝ) ∈
            (exec.mem (2 * d) le_rfl ω).memY ⟨0, hn0⟩) ∧
        d ≤ rowSplitLevel hn2 bs ω (2 * d) le_rfl ∧
        ¬ (exec.mem (2 * d) le_rfl ω).memY ⟨0, hn0⟩ ≤ zeroChainSubspace d (d - 1)) ∧
      ¬ ((∑ r : Fin (2 * d), (bs r : ℝ)) ≤
          batchDFOExp hn0 bs (fun ω ↦ (exec.totalGrads ω : ℝ))) ∧
      ¬ ((d : ℝ) ≤ 2 * batchDFOExp hn0 bs (fun ω ↦ (exec.totalGrads ω : ℝ)) / (n : ℝ)) := by
  intro hn0 hn2 bs Xset Yset xStar yStar
  have hn3 : 3 ≤ n := by omega
  have hsc_ne : Real.sqrt n * δ / 8 ≠ 0 := by positivity
  have hshift_ne : Real.sqrt n * δ * Ry / (8 * Real.sqrt d) ≠ 0 := by positivity
  let gX := ccCommGradX hn2 d δ Ry
  let gY := ccCommGradY hn2 d δ
  have he0_init : stdBasisVec d 0 ∈ (ccCounterMem hn2 d δ Ry 0).memX ⟨0, hn0⟩ := by
    have hg0 : gX ⟨0, hn0⟩ 0 0 =
        (-(Real.sqrt n * δ * Ry / (8 * Real.sqrt d))) • stdBasisVec d 0 := by
      rw [← stdBasis0_eq_stdBasisVec hd]
      change (Real.sqrt n * δ / 8) • rowSplitLowerCLM hn2 d ⟨0, hn0⟩ 0 -
          (if (⟨0, hn0⟩ : Fin n) = ⟨0, hn0⟩ then
            (Real.sqrt n * δ * Ry / (8 * Real.sqrt d)) • stdBasis0 d else 0) = _
      simp only [map_zero, smul_zero, ↓reduceIte, zero_sub, neg_smul]
    have hmem : gX ⟨0, hn0⟩ 0 0 ∈ (ccCounterMem hn2 d δ Ry 0).memX ⟨0, hn0⟩ := by
      simp only [ccCounterMem, DFOMemory.localGradCall_memX, ↓reduceIte]
      exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    rw [hg0] at hmem
    have hsm := Submodule.smul_mem _ (-(Real.sqrt n * δ * Ry / (8 * Real.sqrt d)))⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hshift_ne), one_smul] at hsm
  have hinv : ∀ k : ℕ, k ≤ d →
      stdBasisVec d 0 ∈ (ccCounterMem hn2 d δ Ry (2 * k)).memX ⟨0, hn0⟩ ∧
      (∀ j : ℕ, j < k →
        stdBasisVec d j ∈ (ccCounterMem hn2 d δ Ry (2 * k)).memX ⟨0, hn0⟩ ∧
        stdBasisVec d j ∈ (ccCounterMem hn2 d δ Ry (2 * k)).memY ⟨0, hn0⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨he0_init, fun j hj ↦ by omega⟩
    | succ k ih =>
      intro hkd
      obtain ⟨he0_prev, hprev⟩ := ih (by omega)
      have hmono1 := ccCounterStep_mono hn2 d δ Ry (2 * k) (ccCounterMem hn2 d δ Ry (2 * k))
      have hmono2 := ccCounterStep_mono hn2 d δ Ry (2 * k + 1)
        (ccCounterMem hn2 d δ Ry (2 * k + 1))
      have hstep_ev : ccCounterMem hn2 d δ Ry (2 * k + 1) =
          ccCounterStep hn2 d δ Ry (2 * k) (ccCounterMem hn2 d δ Ry (2 * k)) := rfl
      have hstep_od : ccCounterMem hn2 d δ Ry (2 * (k + 1)) =
          (ccCounterMem hn2 d δ Ry (2 * k + 1)).commClientToServer hn0 Finset.univ := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
        change ccCounterStep hn2 d δ Ry (2 * k + 1) (ccCounterMem hn2 d δ Ry (2 * k + 1)) = _
        unfold ccCounterStep
        simp
      have hle_X : (ccCounterMem hn2 d δ Ry (2 * k)).memX ⟨0, hn0⟩ ≤
          (ccCounterMem hn2 d δ Ry (2 * (k + 1))).memX ⟨0, hn0⟩ := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
        exact le_trans (hmono1 ⟨0, hn0⟩).1 (hmono2 ⟨0, hn0⟩).1
      have hle_Y : (ccCounterMem hn2 d δ Ry (2 * k)).memY ⟨0, hn0⟩ ≤
          (ccCounterMem hn2 d δ Ry (2 * (k + 1))).memY ⟨0, hn0⟩ := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
        exact le_trans (hmono1 ⟨0, hn0⟩).2 (hmono2 ⟨0, hn0⟩).2
      have hk_new : stdBasisVec d k ∈ (ccCounterMem hn2 d δ Ry (2 * (k + 1))).memX ⟨0, hn0⟩ ∧
          stdBasisVec d k ∈ (ccCounterMem hn2 d δ Ry (2 * (k + 1))).memY ⟨0, hn0⟩ := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · have hM1 : ccCounterMem hn2 d δ Ry 1 =
              ((ccCounterMem hn2 d δ Ry 0).commServerToClient hn0 Finset.univ).localGradCall
                gX gY (rowOwner hn2 0) (stdBasisVec d 0) 0 := by
            rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, hstep_ev]
            unfold ccCounterStep
            simp; rfl
          have hgY0 : gY (rowOwner hn2 0) (stdBasisVec d 0) 0 =
              (Real.sqrt n * δ / 8) • stdBasisVec d 0 := by
            change (Real.sqrt n * δ / 8) •
              upperBidiagMul (rowProj hn2 (rowOwner hn2 0) (stdBasisVec d 0)) = _
            rw [rowProj_stdBasisVec_self hn2 hd, upperBidiagMul_stdBasisVec hd]
            simp
          have he0_client :
              stdBasisVec d 0 ∈ (ccCounterMem hn2 d δ Ry 1).memY (rowOwner hn2 0) := by
            have hmem : gY (rowOwner hn2 0) (stdBasisVec d 0) 0 ∈
                (ccCounterMem hn2 d δ Ry 1).memY (rowOwner hn2 0) := by
              rw [hM1]; simp only [DFOMemory.localGradCall_memY, ↓reduceIte]
              exact Submodule.mem_sup_right (Submodule.subset_span rfl)
            rw [hgY0] at hmem
            have hsm := Submodule.smul_mem _ (Real.sqrt n * δ / 8)⁻¹ hmem
            rwa [smul_smul, inv_mul_cancel₀ hsc_ne, one_smul] at hsm
          refine ⟨hle_X he0_prev, ?_⟩
          rw [hstep_od]
          simp only [DFOMemory.commClientToServer_memY, ↓reduceIte]
          exact Submodule.mem_sup_right
            (Finset.le_sup (f := (ccCounterMem hn2 d δ Ry 1).memY)
              (Finset.mem_univ (rowOwner hn2 0)) he0_client)
        · let M1 := (ccCounterMem hn2 d δ Ry (2 * k)).commServerToClient hn0 Finset.univ
          let M2 := M1.localGradCall gX gY (rowOwner hn2 k) 0 (stdBasisVec d (k - 1))
          let M3 := M2.localGradCall gX gY (rowOwner hn2 k) (stdBasisVec d k) 0
          have hM3 : ccCounterMem hn2 d δ Ry (2 * k + 1) = M3 := by
            rw [hstep_ev]; unfold ccCounterStep
            have hev : (2 * k) % 2 = 0 := by omega
            have hdiv : (2 * k) / 2 = k := by omega
            have hne : k ≠ 0 := by omega
            simp only [hev, ↓reduceIte, hdiv, hne, M1, M2, M3]; rfl
          have hprevY_client : stdBasisVec d (k - 1) ∈ M1.memY (rowOwner hn2 k) := by
            simp only [M1, DFOMemory.commServerToClient_memY, Finset.mem_univ, ↓reduceIte]
            exact Submodule.mem_sup_right (hprev (k - 1) (by omega)).2
          have hgXk : gX (rowOwner hn2 k) 0 (stdBasisVec d (k - 1)) =
              (-(Real.sqrt n * δ / 8)) • stdBasisVec d k := by
            change (Real.sqrt n * δ / 8) •
                rowSplitLowerCLM hn2 d (rowOwner hn2 k) (stdBasisVec d (k - 1)) -
              (if rowOwner hn2 k = ⟨0, by omega⟩ then
                (Real.sqrt n * δ * Ry / (8 * Real.sqrt d)) • stdBasis0 d else 0) = _
            rw [rowSplitLowerCLM_apply, rowSplitLowerMul_prev_eq_neg_next hn3 hkpos (by omega)]
            simp only [rowOwner_ne_zero hn2 k, ↓reduceIte, sub_zero, smul_neg, neg_smul]
          have hek_M2 : stdBasisVec d k ∈ M2.memX (rowOwner hn2 k) := by
            have hmem : gX (rowOwner hn2 k) 0 (stdBasisVec d (k - 1)) ∈
                M2.memX (rowOwner hn2 k) := by
              simp only [M2, DFOMemory.localGradCall_memX, ↓reduceIte]
              exact Submodule.mem_sup_right (Submodule.subset_span rfl)
            rw [hgXk] at hmem
            have hsm := Submodule.smul_mem _ (-(Real.sqrt n * δ / 8))⁻¹ hmem
            rwa [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hsc_ne), one_smul] at hsm
          have hek_M3X : stdBasisVec d k ∈ M3.memX (rowOwner hn2 k) :=
            memX_le_localGradCall M2 gX gY (rowOwner hn2 k) (stdBasisVec d k) 0 _ hek_M2
          have hgYk : gY (rowOwner hn2 k) (stdBasisVec d k) 0 =
              (Real.sqrt n * δ / 8) • (stdBasisVec d k - stdBasisVec d (k - 1)) := by
            change (Real.sqrt n * δ / 8) •
              upperBidiagMul (rowProj hn2 (rowOwner hn2 k) (stdBasisVec d k)) = _
            rw [rowProj_stdBasisVec_self hn2 (by omega), upperBidiagMul_stdBasisVec (by omega)]
            simp [show k ≠ 0 by omega]
          have hek_M3Y : stdBasisVec d k ∈ M3.memY (rowOwner hn2 k) := by
            have hmem : gY (rowOwner hn2 k) (stdBasisVec d k) 0 ∈ M3.memY (rowOwner hn2 k) := by
              simp only [M3, DFOMemory.localGradCall_memY, ↓reduceIte]
              exact Submodule.mem_sup_right (Submodule.subset_span rfl)
            rw [hgYk] at hmem
            have hdiff : stdBasisVec d k - stdBasisVec d (k - 1) ∈ M3.memY (rowOwner hn2 k) := by
              have hsm := Submodule.smul_mem _ (Real.sqrt n * δ / 8)⁻¹ hmem
              rwa [smul_smul, inv_mul_cancel₀ hsc_ne, one_smul] at hsm
            have hprev_M3 : stdBasisVec d (k - 1) ∈ M3.memY (rowOwner hn2 k) :=
              memY_le_localGradCall M2 _ _ _ _ _ _
                (memY_le_localGradCall M1 _ _ _ _ _ _ hprevY_client)
            simpa using Submodule.add_mem _ hdiff hprev_M3
          rw [hstep_od, hM3]
          constructor
          · simp only [DFOMemory.commClientToServer_memX, ↓reduceIte]
            exact Submodule.mem_sup_right
              (Finset.le_sup (f := M3.memX) (Finset.mem_univ (rowOwner hn2 k)) hek_M3X)
          · simp only [DFOMemory.commClientToServer_memY, ↓reduceIte]
            exact Submodule.mem_sup_right
              (Finset.le_sup (f := M3.memY) (Finset.mem_univ (rowOwner hn2 k)) hek_M3Y)
      refine ⟨hle_X he0_prev, fun j hj ↦ ?_⟩
      by_cases hjk : j < k
      · exact ⟨hle_X (hprev j hjk).1, hle_Y (hprev j hjk).2⟩
      · have heq : j = k := by omega
        subst heq; exact hk_new
  have hstep_exec : ∀ (r : Fin (2 * d)) (ω : BatchDFOOutcome hn0 bs),
      BatchDFORoundStep hn0 gX gY (ω r).val
        (ccCounterMem hn2 d δ Ry r.val)
        (ccCounterMem hn2 d δ Ry (r.val + 1))
        (if r.val % 2 = 0 then (if r.val = 0 then 1 else 2) else 0) := by
    intro r ω
    rw [batchSampleSpace_full_eq hn0 ω r]
    change BatchDFORoundStep hn0 gX gY Finset.univ (ccCounterMem hn2 d δ Ry r.val)
      (ccCounterStep hn2 d δ Ry r.val (ccCounterMem hn2 d δ Ry r.val))
      (if r.val % 2 = 0 then (if r.val = 0 then 1 else 2) else 0)
    unfold ccCounterStep
    split_ifs with hev hr0
    · have hk0 : r.val / 2 = 0 := by omega
      simp only [hk0, ↓reduceIte]
      rw [hr0]
      refine BatchDFORoundStep.serverToClient ?_
      refine LocalGradClosure.step (rowOwner hn2 0) (stdBasisVec d 0) 0 ?_
        (Submodule.zero_mem _) (LocalGradClosure.refl _)
      simp only [DFOMemory.commServerToClient_memX, Finset.mem_univ, ↓reduceIte]
      exact Submodule.mem_sup_right he0_init
    · set k := r.val / 2
      have hk_pos : 1 ≤ k := by omega
      have hk_ne : k ≠ 0 := by omega
      have hr_eq : r.val = 2 * k := by omega
      have hkd : k < d := by omega
      simp only [hk_ne, ↓reduceIte]
      rw [hr_eq]
      let M1 := (ccCounterMem hn2 d δ Ry (2 * k)).commServerToClient hn0 Finset.univ
      let M2 := M1.localGradCall gX gY (rowOwner hn2 k) 0 (stdBasisVec d (k - 1))
      have hprevY : stdBasisVec d (k - 1) ∈ M1.memY (rowOwner hn2 k) := by
        simp only [M1, DFOMemory.commServerToClient_memY, Finset.mem_univ, ↓reduceIte]
        exact Submodule.mem_sup_right ((hinv k (by omega)).2 (k - 1) (by omega)).2
      have hgXk : gX (rowOwner hn2 k) 0 (stdBasisVec d (k - 1)) =
          (-(Real.sqrt n * δ / 8)) • stdBasisVec d k := by
        change (Real.sqrt n * δ / 8) •
            rowSplitLowerCLM hn2 d (rowOwner hn2 k) (stdBasisVec d (k - 1)) -
          (if rowOwner hn2 k = ⟨0, by omega⟩ then
            (Real.sqrt n * δ * Ry / (8 * Real.sqrt d)) • stdBasis0 d else 0) = _
        rw [rowSplitLowerCLM_apply, rowSplitLowerMul_prev_eq_neg_next hn3 hk_pos hkd]
        simp only [rowOwner_ne_zero hn2 k, ↓reduceIte, sub_zero, smul_neg, neg_smul]
      have hek_M2 : stdBasisVec d k ∈ M2.memX (rowOwner hn2 k) := by
        have hmem : gX (rowOwner hn2 k) 0 (stdBasisVec d (k - 1)) ∈ M2.memX (rowOwner hn2 k) := by
          simp only [M2, DFOMemory.localGradCall_memX, ↓reduceIte]
          exact Submodule.mem_sup_right (Submodule.subset_span rfl)
        rw [hgXk] at hmem
        have hsm := Submodule.smul_mem _ (-(Real.sqrt n * δ / 8))⁻¹ hmem
        rwa [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hsc_ne), one_smul] at hsm
      refine BatchDFORoundStep.serverToClient ?_
      exact LocalGradClosure.step (rowOwner hn2 k) (stdBasisVec d k) 0 hek_M2
        (Submodule.zero_mem _)
        (LocalGradClosure.step (rowOwner hn2 k) 0 (stdBasisVec d (k - 1))
          (Submodule.zero_mem _) hprevY (LocalGradClosure.refl _))
    · exact BatchDFORoundStep.clientToServer (LocalGradClosure.refl _)
  let execRaw : BatchDFOExecution hn0 bs gX gY :=
    { mem := fun r _ _ ↦ ccCounterMem hn2 d δ Ry r
      initGrads := fun _ ↦ 1
      roundGrads := fun r _ ↦ if r.val % 2 = 0 then (if r.val = 0 then 1 else 2) else 0
      hinit := fun _ ↦
        LocalGradClosure.step ⟨0, hn0⟩ 0 0 (Submodule.zero_mem _) (Submodule.zero_mem _)
          (LocalGradClosure.refl _)
      hstep := hstep_exec }
  have hgradX : gX = fun i x y ↦ (gradient (ccCommLocalObj hn2 d δ Ry i) (mkZ x y)).fst := by
    funext i x y
    rw [ccCommLocalObj_def, gradient_bilinearObj _ _ _ (inner_ccCommOp hn2 δ i)]; rfl
  have hgradY : gY = fun i x y ↦ (gradient (ccCommLocalObj hn2 d δ Ry i) (mkZ x y)).snd := by
    funext i x y
    rw [ccCommLocalObj_def, gradient_bilinearObj _ _ _ (inner_ccCommOp hn2 δ i)]; rfl
  let exec := execRaw.congr hgradX hgradY
  have htot : ∀ ω : BatchDFOOutcome hn0 bs, exec.totalGrads ω = 2 * d := fun ω ↦ by
    change 1 + ∑ r : Fin (2 * d), (if r.val % 2 = 0 then (if r.val = 0 then 1 else 2) else 0) =
      2 * d
    exact ccCounterRoundGrads_sum d hd
  have hexp_eq : batchDFOExp hn0 bs (fun ω ↦ (exec.totalGrads ω : ℝ)) = (2 * d : ℝ) := by
    have hfun : (fun ω : BatchDFOOutcome hn0 bs ↦ (exec.totalGrads ω : ℝ)) =
        fun _ ↦ (2 * d : ℝ) := funext fun ω ↦ by rw [htot ω]; push_cast; ring
    rw [hfun, batchDFOExp_const]
  have hsum_bs : ∑ r : Fin (2 * d), bs r = 2 * d * n := by simp [bs]
  have hsum_bsR : ∑ r : Fin (2 * d), (bs r : ℝ) = (2 * d : ℝ) * (n : ℝ) := by simp [bs]
  obtain ⟨hx_mem, hy_mem, hgap⟩ := lowerBidiag_saddle_dualityGap_zero hd hRx hRy
    (c := δ / (8 * Real.sqrt n)) (avgObjective_ccCommLocalObj hn2 δ Ry)
  have hbasY : ∀ k : ℕ, (hk : k < d) →
      EuclideanSpace.single (⟨k, hk⟩ : Fin d) (1 : ℝ) ∈
        (ccCounterMem hn2 d δ Ry (2 * d)).memY ⟨0, hn0⟩ := fun k hk ↦ by
    rw [← stdBasisVec_of_lt hk]
    exact ((hinv d le_rfl).2 k hk).2
  refine ⟨exec, fun _ ↦ by dsimp [bs]; omega, fun _ ↦ le_rfl, hsum_bs, fun ω ↦ (htot ω).le,
    fun ω ↦ ⟨hx_mem, hy_mem, Submodule.zero_mem _, vec_mem_of_single_mem hbasY yStar, hgap,
      hbasY, by rw [rowSplitLevel_full_eq hn2 ω (2 * d) le_rfl]; omega,
      not_le_zeroChainSubspace_pred hd (hbasY (d - 1) (by omega))⟩, ?_, ?_⟩
  · rw [hsum_bsR, hexp_eq]
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  · rw [hexp_eq]
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hn
    intro hle
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < n)).mp hle
    nlinarith

private lemma coordMask_scsc_upperBidiag_stdBasisVec {n d : ℕ} (hn3 : 3 ≤ n) {k : ℕ}
    (hk : k < d) :
    coordMask (scscCommPred hn3 (scscRowOwner hn3 k)) d (upperBidiagMul (stdBasisVec d k)) =
      stdBasisVec d k := by
  apply WithLp.ofLp_injective 2; ext j
  rw [coordMask_apply, upperBidiagMul_stdBasisVec hk]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte, stdBasisVec_apply hk]
    change (if scscRowOwner hn3 j.val = scscRowOwner hn3 0 then
        if j.val = 0 then (1 : ℝ) else 0 else 0) = if j.val = 0 then 1 else 0
    by_cases hj0 : j.val = 0 <;> simp [hj0]
  · simp only [hk0, ↓reduceIte]
    change (if scscRowOwner hn3 j.val = scscRowOwner hn3 k then
        (stdBasisVec d k).ofLp j - (stdBasisVec d (k - 1)).ofLp j else 0) =
      (stdBasisVec d k).ofLp j
    rw [stdBasisVec_apply hk, stdBasisVec_apply (by omega : k - 1 < d)]
    by_cases hjk : j.val = k
    · simp [hjk, show k ≠ k - 1 by omega]
    · by_cases hjp : j.val = k - 1
      · have hne_own : scscRowOwner hn3 (k - 1) ≠ scscRowOwner hn3 k := by
          have h := scscRowOwner_succ_ne hn3 (k - 1)
          rw [show (k - 1) + 1 = k by omega] at h
          exact h.symm
        simp [hjp, hne_own, show k - 1 ≠ k by omega]
      · simp [hjk, hjp]

private lemma coordMask_scsc_self {n d : ℕ} (hn3 : 3 ≤ n) {k : ℕ} (hk : k < d) :
    coordMask (scscCommPred hn3 (scscRowOwner hn3 k)) d (stdBasisVec d k) = stdBasisVec d k := by
  apply WithLp.ofLp_injective 2; ext j
  rw [coordMask_apply, stdBasisVec_apply hk]
  change (if scscRowOwner hn3 j.val = scscRowOwner hn3 k then
      if j.val = k then (1 : ℝ) else 0 else 0) = if j.val = k then 1 else 0
  by_cases hjk : j.val = k <;> simp [hjk]

private lemma scscFrontierAt_full_eq {n R : ℕ} (hn3 : 3 ≤ n)
    (ω : BatchDFOOutcome (by omega : 0 < n) (fun _ : Fin R ↦ n)) :
    ∀ (r : ℕ) (hr : r ≤ R), scscFrontierAt hn3 (fun _ : Fin R ↦ n) ω r hr = r := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro hr
    change scscFrontierAt hn3 (fun _ : Fin R ↦ n) ω r (by omega) +
        (if scscRowOwner hn3 (scscFrontierAt hn3 (fun _ : Fin R ↦ n) ω r (by omega)) ∈
          (ω ⟨r, hr⟩).val then 1 else 0) = r + 1
    simp only [ih (by omega), batchSampleSpace_full_eq (by omega : 0 < n) ω, Finset.mem_univ,
      ↓reduceIte]

private noncomputable def scscCounterMem {n d : ℕ} (hn0 : 0 < n) (hn3 : 3 ≤ n)
    (gX gY : Fin n → Vec d → Vec d → Vec d) : ℕ → DFOMemory n d
  | 0 => (DFOMemory.init n d).localGradCall gX gY ⟨0, hn0⟩ 0 0
  | k + 1 =>
    let M1 := (scscCounterMem hn0 hn3 gX gY k).commServerToClient hn0 Finset.univ
    let i_k := scscRowOwner hn3 k
    let M2 := M1.localGradCall gX gY i_k 0 (stdBasisVec d k)
    let M3 := M2.localGradCall gX gY i_k (stdBasisVec d k) 0
    M3.commClientToServer hn0 Finset.univ

private noncomputable def scscFinalCounterMem {n d : ℕ} (hn0 : 0 < n) (hn3 : 3 ≤ n)
    (gX gY : Fin n → Vec d → Vec d → Vec d) : DFOMemory n d :=
  let M := scscCounterMem hn0 hn3 gX gY (d - 1)
  let M1 := M.commServerToClient hn0 Finset.univ
  let i_last := scscRowOwner hn3 (d - 1)
  let M2 := M1.localGradCall gX gY i_last 0 (stdBasisVec d (d - 1))
  M2.commClientToServer hn0 Finset.univ

/-- **Note 6d (Part B — SCSC `BatchDFOExecution`)**: for every $n \ge 5$, $d \ge 1$, $\mu \in
\mathbb{R}$ (in particular every $\mu > 0$), $\delta > 0$, and $b_0 > 0$, there exists an explicit
$2 d$-round `BatchDFOExecution` on `scscCommObj` with full-batch communication `bs r = n`
($\sum_r b_r = 2 d n$) using at most $2 d$ total local gradient calls on every outcome $\omega$,
whose final server memory contains all $d$ standard basis vectors in both `memX 0` and `memY 0`
(so `scscFrontier ≥ d` and `¬ memY 0 ≤ zeroChainSubspace d (d - 1)`), strictly violating both
$V \le \mathbb{E}[C]$ and $d \le 2\mathbb{E}[C]/n$. -/
theorem erratum6d_scsc_rowSplit_comm_exceeds_grads {n d : ℕ} (hn : 5 ≤ n) (hd : 1 ≤ d)
    {μ δ b₀ : ℝ} (hδ : 0 < δ) (hb₀ : 0 < b₀) :
    let hn0 : 0 < n := by omega
    let hn3 : 3 ≤ n := by omega
    let bs : Fin (2 * d) → ℕ := fun _ ↦ n
    ∃ exec : BatchDFOExecution hn0 bs
        (fun i x y ↦ (gradient (scscCommObj hn3 d μ δ b₀ i) (mkZ x y)).fst)
        (fun i x y ↦ (gradient (scscCommObj hn3 d μ δ b₀ i) (mkZ x y)).snd),
      (∀ r, 1 ≤ bs r) ∧ (∀ r, bs r ≤ n) ∧ (∑ r : Fin (2 * d), bs r = 2 * d * n) ∧
      (∀ ω : BatchDFOOutcome hn0 bs, exec.totalGrads ω ≤ 2 * d) ∧
      (∀ ω : BatchDFOOutcome hn0 bs,
        (∀ k : ℕ, (hk : k < d) →
          EuclideanSpace.single (⟨k, hk⟩ : Fin d) (1 : ℝ) ∈
            (exec.mem (2 * d) le_rfl ω).memX ⟨0, hn0⟩ ∧
          EuclideanSpace.single (⟨k, hk⟩ : Fin d) (1 : ℝ) ∈
            (exec.mem (2 * d) le_rfl ω).memY ⟨0, hn0⟩) ∧
        d ≤ scscFrontier hn3 bs ω ∧
        ¬ (exec.mem (2 * d) le_rfl ω).memY ⟨0, hn0⟩ ≤ zeroChainSubspace d (d - 1)) ∧
      ¬ ((∑ r : Fin (2 * d), (bs r : ℝ)) ≤
          batchDFOExp hn0 bs (fun ω ↦ (exec.totalGrads ω : ℝ))) ∧
      ¬ ((d : ℝ) ≤ 2 * batchDFOExp hn0 bs (fun ω ↦ (exec.totalGrads ω : ℝ)) / (n : ℝ)) := by
  intro hn0 hn3 bs
  let gX : Fin n → Vec d → Vec d → Vec d :=
    fun i x y ↦ (gradient (scscCommObj hn3 d μ δ b₀ i) (mkZ x y)).fst
  let gY : Fin n → Vec d → Vec d → Vec d :=
    fun i x y ↦ (gradient (scscCommObj hn3 d μ δ b₀ i) (mkZ x y)).snd
  have hgX_eq : ∀ i x y, gX i x y =
      (Real.sqrt n * δ / 4) • coordMask (scscCommPred hn3 i) d (upperBidiagMul y) + μ • x := by
    intro i x y
    change (gradient (quadBilinearObj (scscCommMat hn3 d δ i) μ (scscCommLin hn3 b₀ i))
      (mkZ x y)).fst = _
    rw [gradient_quadBilinear (scscCommMat_adj_local hn3 δ i)]
    simp only [quadBilinearGradMap_apply, mkZ_add, mkZ_fst, mkZ_snd, add_zero]
    change ((Real.sqrt n * δ / 4) • maskedUpperBidiag (scscCommPred hn3 i) d) y + μ • x = _
    simp only [smul_apply, maskedUpperBidiag_apply]
  have hgY_eq : ∀ i x y, gY i x y =
      (Real.sqrt n * δ / 4) • lowerBidiagMul (coordMask (scscCommPred hn3 i) d x) - μ • y +
        (scscCommLin hn3 b₀ i) • stdBasis0 d := by
    intro i x y
    change (gradient (quadBilinearObj (scscCommMat hn3 d δ i) μ (scscCommLin hn3 b₀ i))
      (mkZ x y)).snd = _
    rw [gradient_quadBilinear (scscCommMat_adj_local hn3 δ i)]
    simp only [quadBilinearGradMap_apply, mkZ_add, mkZ_fst, mkZ_snd]
    change ((Real.sqrt n * δ / 4) • maskedLowerBidiag (scscCommPred hn3 i) d) x - μ • y +
        scscCommLin hn3 b₀ i • stdBasis0 d = _
    simp only [smul_apply, maskedLowerBidiag_apply]
  have hsc_ne : Real.sqrt n * δ / 4 ≠ 0 := by positivity
  have hlin_ne : (n : ℝ) * b₀ ≠ 0 := by positivity
  have hmem_k : ∀ k : ℕ, k < d →
      (∀ j : ℕ, j ≤ k → stdBasisVec d j ∈ (scscCounterMem hn0 hn3 gX gY k).memY ⟨0, hn0⟩) ∧
      (∀ j : ℕ, j < k → stdBasisVec d j ∈ (scscCounterMem hn0 hn3 gX gY k).memX ⟨0, hn0⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      have he0 : stdBasisVec d 0 ∈ (scscCounterMem hn0 hn3 gX gY 0).memY ⟨0, hn0⟩ := by
        have hg0 : gY ⟨0, hn0⟩ 0 0 = ((n : ℝ) * b₀) • stdBasisVec d 0 := by
          rw [hgY_eq, map_zero, lowerBidiagMul_zero, smul_zero, smul_zero, sub_zero, zero_add,
            ← stdBasis0_eq_stdBasisVec hd]
          change (if (⟨0, hn0⟩ : Fin n) = ⟨0, by omega⟩ then (n : ℝ) * b₀ else 0) •
            stdBasis0 d = _
          simp
        have hmem : gY ⟨0, hn0⟩ 0 0 ∈ (scscCounterMem hn0 hn3 gX gY 0).memY ⟨0, hn0⟩ := by
          simp only [scscCounterMem, DFOMemory.localGradCall_memY, ↓reduceIte]
          exact Submodule.mem_sup_right (Submodule.subset_span rfl)
        rw [hg0] at hmem
        have hmem' := Submodule.smul_mem _ ((n : ℝ) * b₀)⁻¹ hmem
        rw [smul_smul, inv_mul_cancel₀ hlin_ne, one_smul] at hmem'; exact hmem'
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ by omega⟩
      have hj_eq : j = 0 := (by omega); subst hj_eq; exact he0
    | succ k ih =>
      intro hk1
      obtain ⟨hY, hX⟩ := ih (by omega)
      set M := scscCounterMem hn0 hn3 gX gY k
      set M1 := M.commServerToClient hn0 Finset.univ
      set i_k := scscRowOwner hn3 k
      have hek_Y1 : stdBasisVec d k ∈ M1.memY i_k := by
        simp only [M1, DFOMemory.commServerToClient_memY, Finset.mem_univ, ↓reduceIte]
        exact Submodule.mem_sup_right (hY k le_rfl)
      set M2 := M1.localGradCall gX gY i_k 0 (stdBasisVec d k)
      have hek_X2 : stdBasisVec d k ∈ M2.memX i_k := by
        have hgX : gX i_k 0 (stdBasisVec d k) = (Real.sqrt n * δ / 4) • stdBasisVec d k := by
          rw [hgX_eq, smul_zero, add_zero,
            coordMask_scsc_upperBidiag_stdBasisVec hn3 (by omega : k < d)]
        have hmem : gX i_k 0 (stdBasisVec d k) ∈ M2.memX i_k := by
          simp only [M2, DFOMemory.localGradCall_memX, ↓reduceIte]
          exact Submodule.mem_sup_right (Submodule.subset_span rfl)
        rw [hgX] at hmem
        have hmem' := Submodule.smul_mem _ (Real.sqrt n * δ / 4)⁻¹ hmem
        rw [smul_smul, inv_mul_cancel₀ hsc_ne, one_smul] at hmem'; exact hmem'
      set M3 := M2.localGradCall gX gY i_k (stdBasisVec d k) 0
      have hek_X3 : stdBasisVec d k ∈ M3.memX i_k :=
        memX_le_localGradCall M2 gX gY i_k (stdBasisVec d k) 0 i_k hek_X2
      have hek1_Y3 : stdBasisVec d (k + 1) ∈ M3.memY i_k := by
        have hgY : gY i_k (stdBasisVec d k) 0 =
            (Real.sqrt n * δ / 4) • (stdBasisVec d k - stdBasisVec d (k + 1)) := by
          rw [hgY_eq, smul_zero, sub_zero, coordMask_scsc_self hn3 (by omega),
            lowerBidiagMul_stdBasisVec hk1]
          change _ + (if i_k = ⟨0, by omega⟩ then (n : ℝ) * b₀ else 0) • stdBasis0 d = _
          simp [i_k, scscRowOwner_ne_zero hn3 k]
        have hmem : gY i_k (stdBasisVec d k) 0 ∈ M3.memY i_k := by
          simp only [M3, DFOMemory.localGradCall_memY, ↓reduceIte]
          exact Submodule.mem_sup_right (Submodule.subset_span rfl)
        rw [hgY] at hmem
        have hdiff : stdBasisVec d k - stdBasisVec d (k + 1) ∈ M3.memY i_k := by
          have hmem' := Submodule.smul_mem _ (Real.sqrt n * δ / 4)⁻¹ hmem
          rw [smul_smul, inv_mul_cancel₀ hsc_ne, one_smul] at hmem'; exact hmem'
        have hek_Y3 : stdBasisVec d k ∈ M3.memY i_k :=
          memY_le_localGradCall M2 _ _ _ _ _ _ (memY_le_localGradCall M1 _ _ _ _ _ _ hek_Y1)
        have hsub := Submodule.sub_mem _ hek_Y3 hdiff; rwa [sub_sub_cancel] at hsub
      set M4 := M3.commClientToServer hn0 Finset.univ
      have hle0_X : M.memX ⟨0, hn0⟩ ≤ M4.memX ⟨0, hn0⟩ :=
        le_trans (memX_le_commServerToClient hn0 M _ _)
          (le_trans (memX_le_localGradCall M1 _ _ _ _ _ _)
            (le_trans (memX_le_localGradCall M2 _ _ _ _ _ _)
              (memX_le_commClientToServer hn0 M3 _ _)))
      have hle0_Y : M.memY ⟨0, hn0⟩ ≤ M4.memY ⟨0, hn0⟩ :=
        le_trans (memY_le_commServerToClient hn0 M _ _)
          (le_trans (memY_le_localGradCall M1 _ _ _ _ _ _)
            (le_trans (memY_le_localGradCall M2 _ _ _ _ _ _)
              (memY_le_commClientToServer hn0 M3 _ _)))
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · by_cases hjk : j ≤ k
        · exact hle0_Y (hY j hjk)
        · have hj_eq : j = k + 1 := (by omega); subst hj_eq
          change stdBasisVec d (k + 1) ∈ M4.memY ⟨0, hn0⟩
          simp only [M4, DFOMemory.commClientToServer_memY, ↓reduceIte]
          exact Submodule.mem_sup_right
            (Finset.le_sup (f := M3.memY) (Finset.mem_univ i_k) hek1_Y3)
      · by_cases hjk : j < k
        · exact hle0_X (hX j hjk)
        · have hj_eq : j = k := (by omega); rw [hj_eq]
          change stdBasisVec d k ∈ M4.memX ⟨0, hn0⟩
          simp only [M4, DFOMemory.commClientToServer_memX, ↓reduceIte]
          exact Submodule.mem_sup_right
            (Finset.le_sup (f := M3.memX) (Finset.mem_univ i_k) hek_X3)
  have hfinal_bas : ∀ k : ℕ, (hk : k < d) →
      stdBasisVec d k ∈ (scscFinalCounterMem hn0 hn3 gX gY).memX ⟨0, hn0⟩ ∧
      stdBasisVec d k ∈ (scscFinalCounterMem hn0 hn3 gX gY).memY ⟨0, hn0⟩ := by
    obtain ⟨hY, hX⟩ := hmem_k (d - 1) (by omega)
    set M := scscCounterMem hn0 hn3 gX gY (d - 1)
    set M1 := M.commServerToClient hn0 Finset.univ
    set i_last := scscRowOwner hn3 (d - 1)
    have helast_Y1 : stdBasisVec d (d - 1) ∈ M1.memY i_last := by
      simp only [M1, DFOMemory.commServerToClient_memY, Finset.mem_univ, ↓reduceIte]
      exact Submodule.mem_sup_right (hY (d - 1) le_rfl)
    set M2 := M1.localGradCall gX gY i_last 0 (stdBasisVec d (d - 1))
    have helast_X2 : stdBasisVec d (d - 1) ∈ M2.memX i_last := by
      have hgX : gX i_last 0 (stdBasisVec d (d - 1)) =
          (Real.sqrt n * δ / 4) • stdBasisVec d (d - 1) := by
        rw [hgX_eq, smul_zero, add_zero,
          coordMask_scsc_upperBidiag_stdBasisVec hn3 (by omega : d - 1 < d)]
      have hmem : gX i_last 0 (stdBasisVec d (d - 1)) ∈ M2.memX i_last := by
        simp only [M2, DFOMemory.localGradCall_memX, ↓reduceIte]
        exact Submodule.mem_sup_right (Submodule.subset_span rfl)
      rw [hgX] at hmem
      have hmem' := Submodule.smul_mem _ (Real.sqrt n * δ / 4)⁻¹ hmem
      rw [smul_smul, inv_mul_cancel₀ hsc_ne, one_smul] at hmem'; exact hmem'
    set M3 := M2.commClientToServer hn0 Finset.univ
    have hle0_X : M.memX ⟨0, hn0⟩ ≤ M3.memX ⟨0, hn0⟩ :=
      le_trans (memX_le_commServerToClient hn0 M _ _)
        (le_trans (memX_le_localGradCall M1 _ _ _ _ _ _)
          (memX_le_commClientToServer hn0 M2 _ _))
    have hle0_Y : M.memY ⟨0, hn0⟩ ≤ M3.memY ⟨0, hn0⟩ :=
      le_trans (memY_le_commServerToClient hn0 M _ _)
        (le_trans (memY_le_localGradCall M1 _ _ _ _ _ _)
          (memY_le_commClientToServer hn0 M2 _ _))
    intro k hk; refine ⟨?_, hle0_Y (hY k (by omega))⟩
    by_cases hkl : k < d - 1
    · exact hle0_X (hX k hkl)
    · have hk_eq : k = d - 1 := (by omega); subst hk_eq
      change stdBasisVec d (d - 1) ∈ M3.memX ⟨0, hn0⟩
      simp only [M3, DFOMemory.commClientToServer_memX, ↓reduceIte]
      exact Submodule.mem_sup_right
        (Finset.le_sup (f := M2.memX) (Finset.mem_univ i_last) helast_X2)
  let scscMidCounterMem : ℕ → DFOMemory n d := fun k ↦
    let M1 := (scscCounterMem hn0 hn3 gX gY k).commServerToClient hn0 Finset.univ
    let i_k := scscRowOwner hn3 k
    let M2 := M1.localGradCall gX gY i_k 0 (stdBasisVec d k)
    if k = d - 1 then M2 else M2.localGradCall gX gY i_k (stdBasisVec d k) 0
  let memFn : ℕ → DFOMemory n d := fun r ↦
    if hr_fin : r = 2 * d then scscFinalCounterMem hn0 hn3 gX gY
    else if Even r then scscCounterMem hn0 hn3 gX gY (r / 2)
    else scscMidCounterMem (r / 2)
  have hmemFn_zero : memFn 0 = scscCounterMem hn0 hn3 gX gY 0 := by
    simp [memFn, show (0 : ℕ) ≠ 2 * d by omega]
  have hmemFn_fin : memFn (2 * d) = scscFinalCounterMem hn0 hn3 gX gY := by simp [memFn]
  have hmemFn_even : ∀ k : ℕ, k < d → memFn (2 * k) = scscCounterMem hn0 hn3 gX gY k := by
    intro k hk
    simp [memFn, show 2 * k ≠ 2 * d by omega, Nat.mul_div_right k (by norm_num : 0 < 2)]
  have hmemFn_odd : ∀ k : ℕ, k < d → memFn (2 * k + 1) = scscMidCounterMem k := by
    intro k hk
    have hodd : ¬ Even (2 * k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
    simp [memFn, show 2 * k + 1 ≠ 2 * d by omega, hodd, show (2 * k + 1) / 2 = k by omega]
  let roundGradsFn : Fin (2 * d) → ℕ := fun r ↦
    if Even r.val then (if r.val = 2 * (d - 1) then 1 else 2) else 0
  let exec : BatchDFOExecution hn0 bs gX gY :=
    { mem := fun r _ _ ↦ memFn r
      initGrads := fun _ ↦ 1
      roundGrads := fun r _ ↦ roundGradsFn r
      hinit := fun _ ↦ by
        rw [hmemFn_zero]
        exact LocalGradClosure.step ⟨0, hn0⟩ 0 0 (Submodule.zero_mem _) (Submodule.zero_mem _)
          (LocalGradClosure.refl _)
      hstep := fun r ω ↦ by
        rw [batchSampleSpace_full_eq hn0 ω r]
        rcases Nat.even_or_odd r.val with ⟨k, hk_eq⟩ | ⟨k, hk_eq⟩
        · have hk2 : r.val = 2 * k := by omega
          have hk_lt : k < d := by omega
          rw [hk2]; dsimp only [roundGradsFn]; rw [hk2]
          simp only [even_two, Even.mul_right, ↓reduceIte]
          rw [hmemFn_even k hk_lt, hmemFn_odd k hk_lt]
          by_cases hlast : k = d - 1
          · simp only [show 2 * k = 2 * (d - 1) by omega, ↓reduceIte]; subst hlast
            dsimp only [scscMidCounterMem]; simp only [↓reduceIte]
            set M1 := (scscCounterMem hn0 hn3 gX gY (d - 1)).commServerToClient hn0 Finset.univ
            have helast_Y1 : stdBasisVec d (d - 1) ∈ M1.memY (scscRowOwner hn3 (d - 1)) := by
              simp only [M1, DFOMemory.commServerToClient_memY, Finset.mem_univ, ↓reduceIte]
              exact Submodule.mem_sup_right ((hmem_k (d - 1) hk_lt).1 (d - 1) le_rfl)
            exact BatchDFORoundStep.serverToClient
              (LocalGradClosure.step (scscRowOwner hn3 (d - 1)) 0 (stdBasisVec d (d - 1))
                (Submodule.zero_mem _) helast_Y1 (LocalGradClosure.refl _))
          · simp only [show 2 * k ≠ 2 * (d - 1) by omega, ↓reduceIte]
            dsimp only [scscMidCounterMem]; simp only [hlast, ↓reduceIte]
            set M1 := (scscCounterMem hn0 hn3 gX gY k).commServerToClient hn0 Finset.univ
            set i_k := scscRowOwner hn3 k
            have hek_Y1 : stdBasisVec d k ∈ M1.memY i_k := by
              simp only [M1, DFOMemory.commServerToClient_memY, Finset.mem_univ, ↓reduceIte]
              exact Submodule.mem_sup_right ((hmem_k k hk_lt).1 k le_rfl)
            set M2 := M1.localGradCall gX gY i_k 0 (stdBasisVec d k)
            have hek_X2 : stdBasisVec d k ∈ M2.memX i_k := by
              have hgX : gX i_k 0 (stdBasisVec d k) = (Real.sqrt n * δ / 4) • stdBasisVec d k := by
                rw [hgX_eq, smul_zero, add_zero, coordMask_scsc_upperBidiag_stdBasisVec hn3 hk_lt]
              have hmem : gX i_k 0 (stdBasisVec d k) ∈ M2.memX i_k := by
                simp only [M2, DFOMemory.localGradCall_memX, ↓reduceIte]
                exact Submodule.mem_sup_right (Submodule.subset_span rfl)
              rw [hgX] at hmem
              have hmem' := Submodule.smul_mem _ (Real.sqrt n * δ / 4)⁻¹ hmem
              rw [smul_smul, inv_mul_cancel₀ hsc_ne, one_smul] at hmem'; exact hmem'
            exact BatchDFORoundStep.serverToClient
              (LocalGradClosure.step i_k (stdBasisVec d k) 0 hek_X2 (Submodule.zero_mem _)
                (LocalGradClosure.step i_k 0 (stdBasisVec d k) (Submodule.zero_mem _) hek_Y1
                  (LocalGradClosure.refl _)))
        · have hk_lt : k < d := by omega
          have hnot : ¬ Even (2 * k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
          rw [hk_eq]; dsimp only [roundGradsFn]; rw [hk_eq]; simp only [hnot, ↓reduceIte]
          rw [hmemFn_odd k hk_lt]
          by_cases hlast : k = d - 1
          · subst hlast; rw [show 2 * (d - 1) + 1 + 1 = 2 * d by omega, hmemFn_fin]
            dsimp only [scscMidCounterMem]; simp only [↓reduceIte]
            exact BatchDFORoundStep.clientToServer (LocalGradClosure.refl _)
          · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, hmemFn_even (k + 1) (by omega)]
            dsimp only [scscMidCounterMem]; simp only [hlast, ↓reduceIte]
            exact BatchDFORoundStep.clientToServer (LocalGradClosure.refl _) }
  have hsum_bs : ∑ r : Fin (2 * d), bs r = 2 * d * n := by simp [bs]
  have hsum_bsR : ∑ r : Fin (2 * d), (bs r : ℝ) = (2 * d : ℝ) * (n : ℝ) := by simp [bs]
  have htot : ∀ ω : BatchDFOOutcome hn0 bs, exec.totalGrads ω ≤ 2 * d := fun ω ↦ by
    rw [BatchDFOExecution.totalGrads_def]
    have hpt : ∀ r : Fin (2 * d), roundGradsFn r + (if r.val = 2 * (d - 1) then 1 else 0) =
        if Even r.val then 2 else 0 := fun r ↦ by
      rcases Nat.even_or_odd r.val with he | ho
      · by_cases hlast : r.val = 2 * (d - 1) <;> simp [roundGradsFn, he, hlast]
      · have hnot : ¬ Even r.val := Nat.not_even_iff_odd.mpr ho
        by_cases hlast : r.val = 2 * (d - 1)
        · exact False.elim (hnot ⟨d - 1, by omega⟩)
        · simp [roundGradsFn, hnot, hlast]
    have heven_sum : ∀ m : ℕ, ∑ r ∈ Finset.range (2 * m), (if Even r then 2 else 0) = 2 * m := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        have hev : Even (2 * m) := ⟨m, by ring⟩
        have hodd : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih]
        simp only [hev, hodd, ↓reduceIte]
    have h1_sum : ∑ r : Fin (2 * d), (if r.val = 2 * (d - 1) then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single (⟨2 * (d - 1), by omega⟩ : Fin (2 * d))]
      · simp
      · intro r _ hr; simp [show r.val ≠ 2 * (d - 1) from fun h ↦ hr (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_add : (∑ r : Fin (2 * d), roundGradsFn r) +
        ∑ r : Fin (2 * d), (if r.val = 2 * (d - 1) then 1 else 0) = 2 * d := by
      rw [← Finset.sum_add_distrib]; simp_rw [hpt]
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ if Even r then 2 else 0), heven_sum d]
    rw [h1_sum] at hsum_add; dsimp only [exec]; omega
  have hexp_le : batchDFOExp hn0 bs (fun ω ↦ (exec.totalGrads ω : ℝ)) ≤ (2 * d : ℝ) := by
    have hprod_pos : 0 < ∏ r : Fin (2 * d), ((batchSampleSpace hn0 (bs r)).card : ℝ) :=
      Finset.prod_pos fun r _ ↦ Nat.cast_pos.mpr (batchSampleSpace_card_pos hn0)
    rw [← batchDFOExp_const hn0 bs (2 * (d : ℝ)), batchDFOExp_def, batchDFOExp_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ ?_)
      (inv_nonneg.mpr hprod_pos.le)
    have hle : ((exec.totalGrads ω : ℕ) : ℝ) ≤ ((2 * d : ℕ) : ℝ) := Nat.cast_le.mpr (htot ω)
    push_cast at hle; exact hle
  refine ⟨exec, fun _ ↦ by dsimp [bs]; omega, fun _ ↦ le_rfl, hsum_bs, htot, fun ω ↦ ?_, ?_, ?_⟩
  · have hbas' : ∀ k : ℕ, (hk : k < d) →
        EuclideanSpace.single (⟨k, hk⟩ : Fin d) (1 : ℝ) ∈
          (exec.mem (2 * d) le_rfl ω).memX ⟨0, hn0⟩ ∧
        EuclideanSpace.single (⟨k, hk⟩ : Fin d) (1 : ℝ) ∈
          (exec.mem (2 * d) le_rfl ω).memY ⟨0, hn0⟩ := fun k hk ↦ by
      rw [← stdBasisVec_of_lt hk]
      change stdBasisVec d k ∈ (memFn (2 * d)).memX ⟨0, hn0⟩ ∧
        stdBasisVec d k ∈ (memFn (2 * d)).memY ⟨0, hn0⟩
      rw [hmemFn_fin]; exact hfinal_bas k hk
    refine ⟨hbas', ?_, not_le_zeroChainSubspace_pred hd (hbas' (d - 1) (by omega)).2⟩
    change d ≤ scscFrontierAt hn3 bs ω (2 * d) le_rfl
    rw [scscFrontierAt_full_eq hn3 ω (2 * d) le_rfl]; omega
  · rw [hsum_bsR]
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  · have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hn
    intro hle; have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < n)).mp hle; nlinarith

/-- **Note 6d Counterexample**: combined convex-concave (`BatchDFOExecution` on
`ccCommLocalObj`) and SCSC (`BatchDFOExecution` on `scscCommObj`) refutation of the claims $C \ge V$
and $M \le 2 C / n$ under Definition 1: for every $n \ge 5$, $d \ge 1$, $\mu \in \mathbb{R}$
(in particular every $\mu > 0$), $\delta, R_y, b_0 > 0$, and $R_x \ge 0$, full-batch communication
(`bs r = n`) over $2 d$ rounds achieves all $d$ coordinate basis vectors (and exact zero duality
gap in the convex-concave case) using at most $2 d$ total local gradient calls while communicating
$2 d n$ messages, strictly violating both $\sum_r b_r \le \mathbb{E}[C]$ and
$d \le 2\mathbb{E}[C]/n$. -/
theorem erratum6d_rowSplit_comm_exceeds_grads_counterexample {n d : ℕ} (hn : 5 ≤ n) (hd : 1 ≤ d)
    {μ δ Rx Ry b₀ : ℝ} (hδ : 0 < δ) (hRx : 0 ≤ Rx) (hRy : 0 < Ry) (hb₀ : 0 < b₀) :
    let hn0 : 0 < n := by omega
    let hn2 : 2 ≤ n := by omega
    let hn3 : 3 ≤ n := by omega
    let bs : Fin (2 * d) → ℕ := fun _ ↦ n
    let Xset : Set (Vec d) := Metric.closedBall 0 Rx
    let Yset : Set (Vec d) := Metric.closedBall 0 Ry
    let xStar : Vec d := 0
    let yStar : Vec d := WithLp.toLp 2 fun _ : Fin d ↦ Ry / Real.sqrt d
    (∃ exec : BatchDFOExecution hn0 bs
        (fun i x y ↦ (gradient (ccCommLocalObj hn2 d δ Ry i) (mkZ x y)).fst)
        (fun i x y ↦ (gradient (ccCommLocalObj hn2 d δ Ry i) (mkZ x y)).snd),
      (∀ r, 1 ≤ bs r) ∧ (∀ r, bs r ≤ n) ∧ (∑ r : Fin (2 * d), bs r = 2 * d * n) ∧
      (∀ ω : BatchDFOOutcome hn0 bs, exec.totalGrads ω ≤ 2 * d) ∧
      (∀ ω : BatchDFOOutcome hn0 bs,
        xStar ∈ Xset ∧ yStar ∈ Yset ∧
        xStar ∈ (exec.mem (2 * d) le_rfl ω).memX ⟨0, hn0⟩ ∧
        yStar ∈ (exec.mem (2 * d) le_rfl ω).memY ⟨0, hn0⟩ ∧
        dualityGap Xset Yset (avgObjective (ccCommLocalObj hn2 d δ Ry)) (mkZ xStar yStar) = 0 ∧
        (∀ k : ℕ, (hk : k < d) →
          EuclideanSpace.single (⟨k, hk⟩ : Fin d) (1 : ℝ) ∈
            (exec.mem (2 * d) le_rfl ω).memY ⟨0, hn0⟩) ∧
        d ≤ rowSplitLevel hn2 bs ω (2 * d) le_rfl ∧
        ¬ (exec.mem (2 * d) le_rfl ω).memY ⟨0, hn0⟩ ≤ zeroChainSubspace d (d - 1)) ∧
      ¬ ((∑ r : Fin (2 * d), (bs r : ℝ)) ≤
          batchDFOExp hn0 bs (fun ω ↦ (exec.totalGrads ω : ℝ))) ∧
      ¬ ((d : ℝ) ≤ 2 * batchDFOExp hn0 bs (fun ω ↦ (exec.totalGrads ω : ℝ)) / (n : ℝ))) ∧
    (∃ exec : BatchDFOExecution hn0 bs
        (fun i x y ↦ (gradient (scscCommObj hn3 d μ δ b₀ i) (mkZ x y)).fst)
        (fun i x y ↦ (gradient (scscCommObj hn3 d μ δ b₀ i) (mkZ x y)).snd),
      (∀ r, 1 ≤ bs r) ∧ (∀ r, bs r ≤ n) ∧ (∑ r : Fin (2 * d), bs r = 2 * d * n) ∧
      (∀ ω : BatchDFOOutcome hn0 bs, exec.totalGrads ω ≤ 2 * d) ∧
      (∀ ω : BatchDFOOutcome hn0 bs,
        (∀ k : ℕ, (hk : k < d) →
          EuclideanSpace.single (⟨k, hk⟩ : Fin d) (1 : ℝ) ∈
            (exec.mem (2 * d) le_rfl ω).memX ⟨0, hn0⟩ ∧
          EuclideanSpace.single (⟨k, hk⟩ : Fin d) (1 : ℝ) ∈
            (exec.mem (2 * d) le_rfl ω).memY ⟨0, hn0⟩) ∧
        d ≤ scscFrontier hn3 bs ω ∧
        ¬ (exec.mem (2 * d) le_rfl ω).memY ⟨0, hn0⟩ ≤ zeroChainSubspace d (d - 1)) ∧
      ¬ ((∑ r : Fin (2 * d), (bs r : ℝ)) ≤
          batchDFOExp hn0 bs (fun ω ↦ (exec.totalGrads ω : ℝ))) ∧
      ¬ ((d : ℝ) ≤ 2 * batchDFOExp hn0 bs (fun ω ↦ (exec.totalGrads ω : ℝ)) / (n : ℝ))) :=
  ⟨erratum6d_cc_rowSplit_comm_exceeds_grads hn hd hδ hRx hRy,
   erratum6d_scsc_rowSplit_comm_exceeds_grads hn hd hδ hb₀⟩

end Erratum6d

/-! ### Notes 7d–7e: $L = \mu$ Collapse of SCSC Lower Bounds (Theorems 6 and 7) -/

section Erratum7de

private lemma differentiable_of_isSmoothOp_convexConcave
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {f : SaddleSpace X Y → ℝ} {F : SaddleSpace X Y → SaddleSpace X Y} {L : ℝ}
    (hL : 0 ≤ L) (hsm : IsSmoothOp F L) (hcc : IsConvexConcave f F) :
    Differentiable ℝ f := by
  intro z
  refine HasFDerivAt.differentiableAt
    (f' := InnerProductSpace.toDual ℝ (SaddleSpace X Y) (signFlip X Y (F z))) ?_
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc; rw [Metric.eventually_nhds_iff]
  refine ⟨c / (2 * L + 1), by positivity, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  let z₁ : SaddleSpace X Y := mkZ z.fst (z.snd + h.snd)
  have hlow1 := hcc.1 (z.fst + h.fst) z.fst (z.snd + h.snd)
  have hlow2 := hcc.2 z.fst z.snd (z.snd + h.snd)
  have hupp1 := hcc.1 z.fst (z.fst + h.fst) (z.snd + h.snd)
  have hupp2 := hcc.2 z.fst (z.snd + h.snd) z.snd
  have hz_eq : mkZ z.fst z.snd = z := mkZ_eta z
  have hzh_eq : mkZ (z.fst + h.fst) (z.snd + h.snd) = z + h := rfl
  rw [hzh_eq] at hlow1 hupp1; rw [hz_eq] at hlow2 hupp2
  have hlow_inner : inner ℝ (signFlip X Y (F z₁)) h ≤ f (z + h) - f z := by
    rw [inner_eq, signFlip_apply_fst, signFlip_apply_snd, inner_neg_left]
    rw [show (z.fst + h.fst) - z.fst = h.fst by abel] at hlow1
    rw [show z.snd - (z.snd + h.snd) = -h.snd by abel, inner_neg_right] at hlow2; linarith
  have hupp_inner : f (z + h) - f z ≤
      inner ℝ (F (z + h)).fst h.fst - inner ℝ (F z).snd h.snd := by
    rw [show z.fst - (z.fst + h.fst) = -h.fst by abel, inner_neg_right] at hupp1
    rw [show (z.snd + h.snd) - z.snd = h.snd by abel] at hupp2; linarith
  have hrem_lb : -(L * ‖h‖ ^ 2) ≤
      f (z + h) - f z - InnerProductSpace.toDual ℝ (SaddleSpace X Y) (signFlip X Y (F z)) h := by
    rw [InnerProductSpace.toDual_apply_apply]
    have hdiff : inner ℝ (signFlip X Y (F z₁)) h - inner ℝ (signFlip X Y (F z)) h =
        inner ℝ (signFlip X Y (F z₁ - F z)) h := by rw [map_sub, inner_sub_left]
    have hcs := abs_real_inner_le_norm (signFlip X Y (F z₁ - F z)) h; rw [norm_signFlip] at hcs
    have hz1_norm : ‖z₁ - z‖ ≤ ‖h‖ := by
      have hsq : ‖z₁ - z‖ ^ 2 ≤ ‖h‖ ^ 2 := by
        rw [show z₁ - z =
          mkZ 0 h.snd from saddleSpace_ext (sub_self z.fst) (add_sub_cancel_left _ _),
          norm_mkZ_sq, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, norm_sq_eq h]
        linarith [sq_nonneg ‖h.fst‖]
      nlinarith [norm_nonneg (z₁ - z), norm_nonneg h]
    have hmul : ‖F z₁ - F z‖ * ‖h‖ ≤ L * ‖h‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right
        (le_trans (hsm z₁ z) (mul_le_mul_of_nonneg_left hz1_norm hL)) (norm_nonneg h)]
    linarith [le_trans (neg_le_abs _) (le_trans hcs hmul)]
  have hrem_ub :
      f (z + h) - f z - InnerProductSpace.toDual ℝ (SaddleSpace X Y) (signFlip X Y (F z)) h ≤
      L * ‖h‖ ^ 2 := by
    rw [InnerProductSpace.toDual_apply_apply, inner_eq, signFlip_apply_fst, signFlip_apply_snd,
      inner_neg_left]
    have hfst_norm : ‖(F (z + h) - F z).fst‖ ≤ ‖F (z + h) - F z‖ := by
      have hsq : ‖(F (z + h) - F z).fst‖ ^ 2 ≤ ‖F (z + h) - F z‖ ^ 2 := by
        rw [norm_sq_eq (F (z + h) - F z)]; linarith [sq_nonneg ‖(F (z + h) - F z).snd‖]
      nlinarith [norm_nonneg (F (z + h) - F z).fst, norm_nonneg (F (z + h) - F z)]
    have hcs : inner ℝ (F (z + h) - F z).fst h.fst ≤ ‖F (z + h) - F z‖ * ‖h‖ :=
      le_trans (le_trans (le_abs_self _) (abs_real_inner_le_norm _ _))
        (mul_le_mul hfst_norm (by
          have hsq : ‖h.fst‖ ^ 2 ≤ ‖h‖ ^ 2 := by rw [norm_sq_eq h]; linarith [sq_nonneg ‖h.snd‖]
          nlinarith [norm_nonneg h.fst, norm_nonneg h]) (norm_nonneg _) (norm_nonneg _))
    have hmul : ‖F (z + h) - F z‖ * ‖h‖ ≤ L * ‖h‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right
        (by simpa only [add_sub_cancel_left] using hsm (z + h) z) (norm_nonneg h)]
    have hsub_eq : inner ℝ (F (z + h)).fst h.fst - inner ℝ (F z).fst h.fst =
        inner ℝ (F (z + h) - F z).fst h.fst := by rw [← inner_sub_left]; rfl
    linarith
  rw [Real.norm_eq_abs, abs_le]
  have hLh2 : L * ‖h‖ ^ 2 ≤ c * ‖h‖ := by
    have h1 := mul_le_mul_of_nonneg_right
      (show L * ‖h‖ ≤ c by
        have := (lt_div_iff₀ (by positivity : 0 < 2 * L + 1)).mp hh; nlinarith [norm_nonneg h])
      (norm_nonneg h)
    linarith
  exact ⟨by linarith, by linarith⟩

private lemma scsc_one_collapse_zStar {d : ℕ}
    (f : Fin 3 → SaddleSpace (Vec d) (Vec d) → ℝ)
    (zStar : SaddleSpace (Vec d) (Vec d))
    (hsm : ∀ i, IsSmoothOp (canonicalSaddleOp (f i)) 1)
    (hcc : ∀ i, IsConvexConcave (f i) (canonicalSaddleOp (f i)))
    (hsc : IsStronglyConvexConcave (avgObjective f) (canonicalSaddleOp (avgObjective f)) 1)
    (hstat : canonicalSaddleOp (avgObjective f) zStar = 0) :
    zStar.fst = -((3 : ℝ)⁻¹ • ∑ i : Fin 3, (gradient (f i) (mkZ 0 0)).fst) ∧
    zStar.snd = (3 : ℝ)⁻¹ • ∑ i : Fin 3, (gradient (f i) (mkZ 0 0)).snd := by
  have hf_diff : ∀ i, Differentiable ℝ (f i) :=
    fun i ↦ differentiable_of_isSmoothOp_convexConcave zero_le_one (hsm i) (hcc i)
  have havg_eq : canonicalSaddleOp (avgObjective f) =
      avgOp (fun i ↦ canonicalSaddleOp (f i)) :=
    funext (canonicalSaddleOp_avgObjective hf_diff)
  have hsm_avg : IsSmoothOp (canonicalSaddleOp (avgObjective f)) 1 := by
    rw [havg_eq]; exact isSmoothOp_avgOp (by norm_num : 0 < 3) hsm
  have hsc_avg : ∀ z₁ z₂, (1 : ℝ) * ‖z₁ - z₂‖ ^ 2 ≤
      inner ℝ (canonicalSaddleOp (avgObjective f) z₁ - canonicalSaddleOp (avgObjective f) z₂)
        (z₁ - z₂) :=
    inner_saddleOp_sub_ge_of_stronglyConvexConcave hsc
  have hcoll := (erratum7a_L_eq_mu_affine_collapse (by norm_num : (0 : ℝ) < 1)
    hsm_avg hsc_avg zStar).1
  rw [hstat, one_smul] at hcoll
  have hz_eq : zStar = -canonicalSaddleOp (avgObjective f) 0 :=
    eq_neg_of_add_eq_zero_left hcoll.symm
  have hF0 : canonicalSaddleOp (avgObjective f) 0 =
      (3 : ℝ)⁻¹ • ∑ i : Fin 3, signFlip (Vec d) (Vec d) (gradient (f i) (mkZ 0 0)) := by
    rw [havg_eq, avgOp_def]; rfl
  constructor
  · have hfst : zStar.fst = -(canonicalSaddleOp (avgObjective f) 0).fst :=
      congrArg (fun z : SaddleSpace (Vec d) (Vec d) ↦ z.fst) hz_eq
    rw [hfst, hF0]
    change -((3 : ℝ)⁻¹ • (∑ i : Fin 3, signFlip (Vec d) (Vec d) (gradient (f i) (mkZ 0 0))).fst) = _
    rw [fst_sum]
    simp only [signFlip_apply_fst]
  · have hsnd : zStar.snd = -(canonicalSaddleOp (avgObjective f) 0).snd :=
      congrArg (fun z : SaddleSpace (Vec d) (Vec d) ↦ z.snd) hz_eq
    rw [hsnd, hF0]
    change -((3 : ℝ)⁻¹ • (∑ i : Fin 3, signFlip (Vec d) (Vec d) (gradient (f i) (mkZ 0 0))).snd) = _
    rw [snd_sum]
    simp only [signFlip_apply_snd, Finset.sum_neg_distrib, smul_neg, neg_neg]

private noncomputable def erratum7Mem3 {d : ℕ}
    (gradX gradY : Fin 3 → Vec d → Vec d → Vec d) : DFOMemory 3 d :=
  let M0 := DFOMemory.init 3 d
  let M1 := M0.localGradCall gradX gradY 0 0 0
  let M2 := M1.localGradCall gradX gradY 1 0 0
  M2.localGradCall gradX gradY 2 0 0

private lemma erratum7Mem3_closure {d : ℕ}
    (gradX gradY : Fin 3 → Vec d → Vec d → Vec d) :
    LocalGradClosure gradX gradY (DFOMemory.init 3 d) (erratum7Mem3 gradX gradY) 3 := by
  let M0 := DFOMemory.init 3 d
  let M1 := M0.localGradCall gradX gradY 0 0 0
  let M2 := M1.localGradCall gradX gradY 1 0 0
  exact LocalGradClosure.step 2 0 0 (Submodule.zero_mem _) (Submodule.zero_mem _)
    (LocalGradClosure.step 1 0 0 (Submodule.zero_mem _) (Submodule.zero_mem _)
      (LocalGradClosure.step 0 0 0 (Submodule.zero_mem _) (Submodule.zero_mem _)
        (LocalGradClosure.refl M0)))

private lemma erratum7Mem3_server_mem {d : ℕ}
    (gradX gradY : Fin 3 → Vec d → Vec d → Vec d) :
    let M4 := (erratum7Mem3 gradX gradY).commClientToServer (by norm_num : 0 < 3) Finset.univ
    ∀ i : Fin 3, gradX i 0 0 ∈ M4.memX ⟨0, by norm_num⟩ ∧
      gradY i 0 0 ∈ M4.memY ⟨0, by norm_num⟩ := by
  intro M4 i
  have hmem3 : gradX i 0 0 ∈ (erratum7Mem3 gradX gradY).memX i ∧
      gradY i 0 0 ∈ (erratum7Mem3 gradX gradY).memY i := by
    fin_cases i <;>
      · simp only [erratum7Mem3, DFOMemory.localGradCall_memX, DFOMemory.localGradCall_memY,
          Fin.ext_iff]
        norm_num
  simp only [M4, DFOMemory.commClientToServer_memX, DFOMemory.commClientToServer_memY, ↓reduceIte]
  exact ⟨Submodule.mem_sup_right
      (Finset.le_sup (f := (erratum7Mem3 gradX gradY).memX) (Finset.mem_univ i) hmem3.1),
    Submodule.mem_sup_right
      (Finset.le_sup (f := (erratum7Mem3 gradX gradY).memY) (Finset.mem_univ i) hmem3.2)⟩

/-- **Note 7d Counterexample** (Theorem 6 at $L = \mu$, `main.tex:601`): at
$\mu = \delta = L = 1$ ($L \ge \max\{\mu, \delta\}$) and $n = 3$, for every $d : \mathbb{N}$ and
every $1$-smooth, convex-concave distributed objective $f$ whose average is $1$-SCSC with saddle
point $z^*$, an explicit $1$-round DFO trace (`rounds = 1`, `comm = 3`, `grads = 3`) recovers the
exact saddle point $z^*$ in server memory with $\|z - z^*\|^2 = 0 \le \varepsilon$ for every
$\varepsilon > 0$. -/
theorem erratum7d_scsc_lowerboundKscsc_fails_at_L_eq_mu (d : ℕ)
    (f : Fin 3 → SaddleSpace (Vec d) (Vec d) → ℝ)
    (zStar : SaddleSpace (Vec d) (Vec d))
    (hsm : ∀ i, IsSmoothOp (canonicalSaddleOp (f i)) 1)
    (hcc : ∀ i, IsConvexConcave (f i) (canonicalSaddleOp (f i)))
    (hsc : IsStronglyConvexConcave (avgObjective f) (canonicalSaddleOp (avgObjective f)) 1)
    (hstat : canonicalSaddleOp (avgObjective f) zStar = 0) :
    ∃ M : DFOMemory 3 d,
      DFOTrace (by norm_num : 0 < 3)
        (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
        (fun i x y ↦ (gradient (f i) (mkZ x y)).snd) M 1 3 3 ∧
      zStar.fst ∈ M.memX ⟨0, by norm_num⟩ ∧
      zStar.snd ∈ M.memY ⟨0, by norm_num⟩ ∧
      ‖mkZ zStar.fst zStar.snd - zStar‖ ^ 2 = 0 ∧
      ∀ ε : ℝ, 0 < ε → ‖mkZ zStar.fst zStar.snd - zStar‖ ^ 2 ≤ ε := by
  let gX : Fin 3 → Vec d → Vec d → Vec d := fun i x y ↦ (gradient (f i) (mkZ x y)).fst
  let gY : Fin 3 → Vec d → Vec d → Vec d := fun i x y ↦ (gradient (f i) (mkZ x y)).snd
  let M3 := erratum7Mem3 gX gY
  let M4 := M3.commClientToServer (by norm_num : 0 < 3) Finset.univ
  have htr3 : DFOTrace (by norm_num : 0 < 3) gX gY M3 0 0 3 :=
    DFOTrace.localCall 2 0 0 (Submodule.zero_mem _) (Submodule.zero_mem _)
      (DFOTrace.localCall 1 0 0 (Submodule.zero_mem _) (Submodule.zero_mem _)
        (DFOTrace.localCall 0 0 0 (Submodule.zero_mem _) (Submodule.zero_mem _) DFOTrace.init))
  have htr4 : DFOTrace (by norm_num : 0 < 3) gX gY M4 1 3 3 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      DFOTrace.clientToServer Finset.univ htr3
  obtain ⟨hzX, hzY⟩ := scsc_one_collapse_zStar f zStar hsm hcc hsc hstat
  have hmem := erratum7Mem3_server_mem gX gY
  have hx_mem : zStar.fst ∈ M4.memX ⟨0, by norm_num⟩ := by
    rw [hzX]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun i _ ↦ (hmem i).1))
  have hy_mem : zStar.snd ∈ M4.memY ⟨0, by norm_num⟩ := by
    rw [hzY]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ (hmem i).2)
  have herr0 : ‖mkZ zStar.fst zStar.snd - zStar‖ ^ 2 = 0 := by
    rw [mkZ_eta, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  exact ⟨M4, htr4, hx_mem, hy_mem, herr0, fun ε hε ↦ herr0 ▸ hε.le⟩

/-- **Note 7e Counterexample** (Theorem 7 at $L = \mu$, `main.tex:607, 1716–1726`): at
$\mu = \delta = L = 1$ ($L \ge \max\{\mu, \delta\}$) and $n = 3$, for every $d : \mathbb{N}$ and
every $1$-smooth, convex-concave distributed objective $f$ whose average is $1$-SCSC with saddle
point $z^*$, an explicit $1$-round randomized batch DFO execution (`R = 1`, `bs 0 = 3`, `comm = 3`,
`grads = 3`) recovers $z^*$ on every outcome with $\|z - z^*\|^2 = 0 \le \varepsilon$ for every
$\varepsilon > 0$. -/
theorem erratum7e_scsc_lowerboundGG2scsc_fails_at_L_eq_mu (d : ℕ)
    (f : Fin 3 → SaddleSpace (Vec d) (Vec d) → ℝ)
    (zStar : SaddleSpace (Vec d) (Vec d))
    (hsm : ∀ i, IsSmoothOp (canonicalSaddleOp (f i)) 1)
    (hcc : ∀ i, IsConvexConcave (f i) (canonicalSaddleOp (f i)))
    (hsc : IsStronglyConvexConcave (avgObjective f) (canonicalSaddleOp (avgObjective f)) 1)
    (hstat : canonicalSaddleOp (avgObjective f) zStar = 0) :
    let bs : Fin 1 → ℕ := fun _ ↦ 3
    ∃ (exec : BatchDFOExecution (by norm_num : 0 < 3) bs
        (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
        (fun i x y ↦ (gradient (f i) (mkZ x y)).snd))
      (out : BatchDFOOutcome (by norm_num : 0 < 3) bs → SaddleSpace (Vec d) (Vec d)),
      (∀ r, 1 ≤ bs r) ∧ (∀ r, bs r ≤ 3) ∧ (∑ r : Fin 1, bs r = 3) ∧
      (∀ ω, exec.totalGrads ω = 3) ∧
      batchDFOExp (by norm_num : 0 < 3) bs (fun ω ↦ (exec.totalGrads ω : ℝ)) = 3 ∧
      (∀ ω, (out ω).fst ∈ (exec.mem 1 le_rfl ω).memX ⟨0, by norm_num⟩ ∧
        (out ω).snd ∈ (exec.mem 1 le_rfl ω).memY ⟨0, by norm_num⟩) ∧
      (∀ ω, ‖mkZ (out ω).fst (out ω).snd - zStar‖ ^ 2 = 0) ∧
      ∀ ε : ℝ, 0 < ε →
        batchDFOExp (by norm_num : 0 < 3) bs
          (fun ω ↦ ‖mkZ (out ω).fst (out ω).snd - zStar‖ ^ 2) ≤ ε := by
  intro bs
  let gX : Fin 3 → Vec d → Vec d → Vec d := fun i x y ↦ (gradient (f i) (mkZ x y)).fst
  let gY : Fin 3 → Vec d → Vec d → Vec d := fun i x y ↦ (gradient (f i) (mkZ x y)).snd
  let M3 := erratum7Mem3 gX gY
  let M4 := M3.commClientToServer (by norm_num : 0 < 3) Finset.univ
  let exec : BatchDFOExecution (by norm_num : 0 < 3) bs gX gY :=
    { mem := fun r _ _ ↦ if r = 0 then M3 else M4
      initGrads := fun _ ↦ 3
      roundGrads := fun _ _ ↦ 0
      hinit := fun _ ↦ erratum7Mem3_closure gX gY
      hstep := fun r ω ↦ by
        have hr0 : r = 0 := Fin.ext (by omega)
        subst hr0
        have hfull : (ω 0).val = Finset.univ := batchSampleSpace_full_eq (by norm_num : 0 < 3) ω 0
        rw [hfull]
        exact BatchDFORoundStep.clientToServer (LocalGradClosure.refl _) }
  obtain ⟨hzX, hzY⟩ := scsc_one_collapse_zStar f zStar hsm hcc hsc hstat
  have hmem := erratum7Mem3_server_mem gX gY
  have hx_mem : zStar.fst ∈ M4.memX ⟨0, by norm_num⟩ := by
    rw [hzX]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun i _ ↦ (hmem i).1))
  have hy_mem : zStar.snd ∈ M4.memY ⟨0, by norm_num⟩ := by
    rw [hzY]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ (hmem i).2)
  have htot : ∀ ω, exec.totalGrads ω = 3 := fun ω ↦ by
    simp [BatchDFOExecution.totalGrads_def, exec]
  have hexp_grads : batchDFOExp (by norm_num : 0 < 3) bs (fun ω ↦ (exec.totalGrads ω : ℝ)) = 3 := by
    have hfn : (fun ω : BatchDFOOutcome (by norm_num : 0 < 3) bs ↦ (exec.totalGrads ω : ℝ)) =
        fun _ ↦ (3 : ℝ) := funext fun ω ↦ by rw [htot ω]; norm_num
    rw [hfn, batchDFOExp_const]
  have herr0 : ‖mkZ zStar.fst zStar.snd - zStar‖ ^ 2 = 0 := by
    rw [mkZ_eta, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  refine ⟨exec, fun _ ↦ zStar, fun _ ↦ by norm_num, fun _ ↦ le_rfl, by simp [bs], htot,
    hexp_grads, fun _ ↦ ⟨hx_mem, hy_mem⟩, fun _ ↦ herr0, fun ε hε ↦ ?_⟩
  have hfn0 : (fun _ : BatchDFOOutcome (by norm_num : 0 < 3) bs ↦
      ‖mkZ zStar.fst zStar.snd - zStar‖ ^ 2) = fun _ ↦ (0 : ℝ) := funext fun _ ↦ herr0
  rw [hfn0, batchDFOExp_const]
  exact hε.le

end Erratum7de

end Papers.arxiv_2405_16126
