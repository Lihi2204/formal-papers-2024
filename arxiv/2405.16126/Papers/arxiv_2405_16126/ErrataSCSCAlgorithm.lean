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
public import Papers.arxiv_2405_16126.DFOBatchTrace

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Small-Similarity SCSC Upper Bound (Picard Iteration in the DFO Model)

Constructive counterexample showing why the strongly-convex-strongly-concave lower bounds in
Section 5.2 of `main.tex` (`arXiv:2405.16126`) require the
large-similarity constraint $\delta \ge \sqrt{n}\mu$ (Formalization Note 7f): at $\mu = 1$,
$L = 2$, and sufficiently small $\delta > 0$ (depending only on $c > 0$), a deterministic
full-batch Picard outer loop with $K_{\mathrm{loc}}$ local contraction steps at node $0$ achieves
$\varepsilon$-error in `BatchDFOTrace` with strictly fewer than
$c (n + \sqrt{n}\delta/\mu) \log(1/(16\varepsilon))$ communications and strictly fewer than
$c (n + (\sqrt{n}\delta + L)/\mu) \log(1/(16\varepsilon))$ local gradients for small
$\varepsilon > 0$.

## Main declarations

- `Papers.arxiv_2405_16126.erratum7f_scsc_small_delta_beats_n_log_inv_eps`: exhibits fixed
  $n \ge 2$, $\mu = 1$, $L = 2$, and $0 < \delta < 1/4$ (independent of $d, f, z^*, \varepsilon$)
  whose full-batch Picard `BatchDFOTrace` beats both $c$-scaled complexity bounds as
  $\varepsilon \to 0^+$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.16126`):
- Section 5.2.
- Appendix D, Appendix F.

## Formalization notes

Verified on canonical Euclidean `SaddleSpace` and `BatchDFOTrace` carriers under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). See `Papers/arxiv_2405_16126/README.md`
(`## Formalization Notes`, Note 7).
-/

public section

open Filter Set Topology Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16126

/-! ### DFO Memory Monotonicity and Trace Transport Helpers -/

private lemma memX_le_localGradCall {n d : ℕ} (M : DFOMemory n d)
    (gX gY : Fin n → Vec d → Vec d → Vec d) (i : Fin n) (x' y' : Vec d) (j : Fin n) :
    M.memX j ≤ (M.localGradCall gX gY i x' y').memX j := by
  rw [DFOMemory.localGradCall_memX]; split_ifs with h
  · subst h; exact le_sup_left
  · exact le_rfl

private lemma memY_le_localGradCall {n d : ℕ} (M : DFOMemory n d)
    (gX gY : Fin n → Vec d → Vec d → Vec d) (i : Fin n) (x' y' : Vec d) (j : Fin n) :
    M.memY j ≤ (M.localGradCall gX gY i x' y').memY j := by
  rw [DFOMemory.localGradCall_memY]; split_ifs with h
  · subst h; exact le_sup_left
  · exact le_rfl

private lemma memX_localGradCall_self {n d : ℕ} (M : DFOMemory n d)
    (gX gY : Fin n → Vec d → Vec d → Vec d) (i : Fin n) (x' y' : Vec d) :
    gX i x' y' ∈ (M.localGradCall gX gY i x' y').memX i := by
  simp only [DFOMemory.localGradCall_memX, ↓reduceIte]
  exact Submodule.mem_sup_right (Submodule.subset_span rfl)

private lemma memY_localGradCall_self {n d : ℕ} (M : DFOMemory n d)
    (gX gY : Fin n → Vec d → Vec d → Vec d) (i : Fin n) (x' y' : Vec d) :
    gY i x' y' ∈ (M.localGradCall gX gY i x' y').memY i := by
  simp only [DFOMemory.localGradCall_memY, ↓reduceIte]
  exact Submodule.mem_sup_right (Submodule.subset_span rfl)

private lemma batchDFOTrace_cast {n d R : ℕ} {hn : 0 < n} {bs : Fin R → ℕ}
    {gX gY : Fin n → Vec d → Vec d → Vec d} {ω : BatchDFOOutcome hn bs}
    {M M' : DFOMemory n d} {r r' : ℕ} {hr : r ≤ R} {hr' : r' ≤ R}
    {comm comm' grads grads' : ℕ}
    (hM : M = M') (hr_eq : r = r') (hc_eq : comm = comm') (hg_eq : grads = grads')
    (htr : BatchDFOTrace hn bs gX gY ω M r hr comm grads) :
    BatchDFOTrace hn bs gX gY ω M' r' hr' comm' grads' := by
  cases hM; cases hr_eq; cases hc_eq; cases hg_eq; exact htr

/-! ### Local Contraction and Picard Outer Iteration -/

private lemma strong_mono_node0 {n d : ℕ} (hn : 0 < n)
    {f : Fin n → SaddleSpace (Vec d) (Vec d) → ℝ} {δ : ℝ} (hδ : δ ≤ 1 / 4)
    (hsc : IsStronglyConvexConcave (avgObjective f) (canonicalSaddleOp (avgObjective f)) 1)
    (hss : IsSecondOrderSimilar f δ) (u v : SaddleSpace (Vec d) (Vec d)) :
    (3 / 4 : ℝ) * ‖u - v‖ ^ 2 ≤
      inner ℝ (canonicalSaddleOp (f ⟨0, hn⟩) u - canonicalSaddleOp (f ⟨0, hn⟩) v) (u - v) := by
  set F₀ := canonicalSaddleOp (f ⟨0, hn⟩)
  set F := canonicalSaddleOp (avgObjective f)
  have hmon : 1 * ‖u - v‖ ^ 2 ≤ inner ℝ (F u - F v) (u - v) :=
    inner_saddleOp_sub_ge_of_stronglyConvexConcave hsc u v
  have hlip : ‖(F₀ u - F u) - (F₀ v - F v)‖ ≤ δ * ‖u - v‖ :=
    lipschitz_sub_avgSaddleOp_of_secondOrderSimilar hss ⟨0, hn⟩ u v
  have hdiff : inner ℝ (F u - F v) (u - v) - inner ℝ (F₀ u - F₀ v) (u - v) =
      inner ℝ ((F u - F₀ u) - (F v - F₀ v)) (u - v) := by rw [← inner_sub_left]; congr 1; abel
  have hcs : inner ℝ ((F u - F₀ u) - (F v - F₀ v)) (u - v) ≤
      ‖(F₀ u - F u) - (F₀ v - F v)‖ * ‖u - v‖ := by
    rw [show ‖(F₀ u - F u) - (F₀ v - F v)‖ = ‖(F u - F₀ u) - (F v - F₀ v)‖ by
      rw [← norm_neg]; congr 1; abel]
    exact real_inner_le_norm _ _
  have hmul := mul_le_mul_of_nonneg_right hlip (norm_nonneg (u - v))
  have hsq_nn : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _
  change (3 / 4 : ℝ) * ‖u - v‖ ^ 2 ≤ inner ℝ (F₀ u - F₀ v) (u - v)
  nlinarith

private noncomputable def picardStep {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F₀ F : SaddleSpace X Y → SaddleSpace X Y) (z u : SaddleSpace X Y) : SaddleSpace X Y :=
  u - (3 / 16 : ℝ) • (F₀ u - F₀ z + F z)

private lemma picardStep_norm_sq_le {n d : ℕ} (hn : 0 < n)
    {f : Fin n → SaddleSpace (Vec d) (Vec d) → ℝ} {δ : ℝ} (hδ : δ ≤ 1 / 4)
    (hsm : IsSmoothOp (canonicalSaddleOp (f ⟨0, hn⟩)) 2)
    (hsc : IsStronglyConvexConcave (avgObjective f) (canonicalSaddleOp (avgObjective f)) 1)
    (hss : IsSecondOrderSimilar f δ) (z u v : SaddleSpace (Vec d) (Vec d)) :
    ‖picardStep (canonicalSaddleOp (f ⟨0, hn⟩)) (canonicalSaddleOp (avgObjective f)) z u -
        picardStep (canonicalSaddleOp (f ⟨0, hn⟩)) (canonicalSaddleOp (avgObjective f)) z v‖ ^ 2 ≤
      (55 / 64 : ℝ) * ‖u - v‖ ^ 2 := by
  set F₀ := canonicalSaddleOp (f ⟨0, hn⟩)
  set F := canonicalSaddleOp (avgObjective f)
  have hsub : picardStep F₀ F z u - picardStep F₀ F z v =
      (u - v) - (3 / 16 : ℝ) • (F₀ u - F₀ v) := by
    simp only [picardStep, smul_add, smul_sub]; abel
  rw [hsub, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 16), mul_pow]
  have hmono : (3 / 4 : ℝ) * ‖u - v‖ ^ 2 ≤ inner ℝ (u - v) (F₀ u - F₀ v) := by
    rw [real_inner_comm]; exact strong_mono_node0 hn hδ hsc hss u v
  have hlip : ‖F₀ u - F₀ v‖ ≤ 2 * ‖u - v‖ := hsm u v
  have hlip_sq : ‖F₀ u - F₀ v‖ ^ 2 ≤ 4 * ‖u - v‖ ^ 2 := by
    have := norm_nonneg (F₀ u - F₀ v); nlinarith
  nlinarith

private lemma picardStep_contracting {n d : ℕ} (hn : 0 < n)
    {f : Fin n → SaddleSpace (Vec d) (Vec d) → ℝ} {δ : ℝ} (hδ : δ ≤ 1 / 4)
    (hsm : IsSmoothOp (canonicalSaddleOp (f ⟨0, hn⟩)) 2)
    (hsc : IsStronglyConvexConcave (avgObjective f) (canonicalSaddleOp (avgObjective f)) 1)
    (hss : IsSecondOrderSimilar f δ) (z : SaddleSpace (Vec d) (Vec d)) :
    ContractingWith ⟨Real.sqrt (55 / 64), Real.sqrt_nonneg _⟩
      (picardStep (canonicalSaddleOp (f ⟨0, hn⟩)) (canonicalSaddleOp (avgObjective f)) z) := by
  refine ⟨?_, lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ ?_⟩
  · change Real.sqrt (55 / 64) < 1
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · change ‖picardStep (canonicalSaddleOp (f ⟨0, hn⟩)) (canonicalSaddleOp (avgObjective f)) z u -
        picardStep (canonicalSaddleOp (f ⟨0, hn⟩)) (canonicalSaddleOp (avgObjective f)) z v‖ ≤
      Real.sqrt (55 / 64) * ‖u - v‖
    have hsq := picardStep_norm_sq_le hn hδ hsm hsc hss z u v
    have hrhs : (Real.sqrt (55 / 64) * ‖u - v‖) ^ 2 = (55 / 64 : ℝ) * ‖u - v‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (55 / 64)) (norm_nonneg (u - v)),
      norm_nonneg (picardStep (canonicalSaddleOp (f ⟨0, hn⟩))
        (canonicalSaddleOp (avgObjective f)) z u -
        picardStep (canonicalSaddleOp (f ⟨0, hn⟩)) (canonicalSaddleOp (avgObjective f)) z v)]

private lemma pow_sqrt_55_64_le_delta {δ : ℝ} (hδ_pos : 0 < δ) :
    (Real.sqrt (55 / 64)) ^ Nat.ceil (2 * Real.log (1 / δ) / Real.log (64 / 55)) ≤ δ := by
  set K : ℕ := Nat.ceil (2 * Real.log (1 / δ) / Real.log (64 / 55))
  have hmul : 2 * Real.log (1 / δ) ≤ (K : ℝ) * Real.log (64 / 55 : ℝ) :=
    (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 64 / 55))).mp (Nat.le_ceil _)
  rw [one_div, Real.log_inv,
    show Real.log (64 / 55 : ℝ) = -Real.log (55 / 64 : ℝ) by rw [← Real.log_inv]; congr 1; norm_num]
    at hmul
  have hexp := Real.exp_le_exp.mpr (show (K : ℝ) * Real.log (55 / 64) ≤ 2 * Real.log δ by linarith)
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num),
    show (2 : ℝ) * Real.log δ = ((2 : ℕ) : ℝ) * Real.log δ by norm_num,
    Real.exp_nat_mul, Real.exp_log hδ_pos] at hexp
  have hsq : ((Real.sqrt (55 / 64)) ^ K) ^ 2 = (55 / 64 : ℝ) ^ K := by
    rw [← pow_mul, mul_comm K 2, pow_mul, Real.sq_sqrt (by norm_num)]
  nlinarith [pow_nonneg (Real.sqrt_nonneg (55 / 64)) K]

private lemma picardStep_iterate_bound {n d : ℕ} (hn : 0 < n)
    {f : Fin n → SaddleSpace (Vec d) (Vec d) → ℝ} {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ : δ ≤ 1 / 4)
    (hsm : IsSmoothOp (canonicalSaddleOp (f ⟨0, hn⟩)) 2)
    (hsc : IsStronglyConvexConcave (avgObjective f) (canonicalSaddleOp (avgObjective f)) 1)
    (hss : IsSecondOrderSimilar f δ)
    {zStar : SaddleSpace (Vec d) (Vec d)} (hstat : canonicalSaddleOp (avgObjective f) zStar = 0)
    (z : SaddleSpace (Vec d) (Vec d)) :
    let K_loc : ℕ := Nat.ceil (2 * Real.log (1 / δ) / Real.log (64 / 55))
    ‖(picardStep (canonicalSaddleOp (f ⟨0, hn⟩))
        (canonicalSaddleOp (avgObjective f)) z)^[K_loc] z - zStar‖ ≤ 4 * δ * ‖z - zStar‖ := by
  intro K_loc
  set F₀ := canonicalSaddleOp (f ⟨0, hn⟩)
  set F := canonicalSaddleOp (avgObjective f)
  have hcontract := picardStep_contracting hn hδ hsm hsc hss z
  obtain ⟨uStar, hfix, -⟩ := hcontract.exists_fixedPoint 0 (edist_ne_top 0 _)
  have hF0_uStar : F₀ uStar = F₀ z - F z := by
    have hsub : (3 / 16 : ℝ) • (F₀ uStar - F₀ z + F z) = 0 := by
      have h1 : -((3 / 16 : ℝ) • (F₀ uStar - F₀ z + F z)) = 0 := by
        have hstep : uStar - (3 / 16 : ℝ) • (F₀ uStar - F₀ z + F z) = uStar := hfix.eq
        calc -((3 / 16 : ℝ) • (F₀ uStar - F₀ z + F z))
            = (uStar - (3 / 16 : ℝ) • (F₀ uStar - F₀ z + F z)) - uStar := by abel
          _ = 0 := by rw [hstep, sub_self]
      exact neg_eq_zero.mp h1
    have hz := (smul_eq_zero.mp hsub).resolve_left (by norm_num : (3 / 16 : ℝ) ≠ 0)
    calc F₀ uStar = (F₀ uStar - F₀ z + F z) + (F₀ z - F z) := by abel
      _ = F₀ z - F z := by rw [hz, zero_add]
  have huStar_zStar : ‖uStar - zStar‖ ≤ (4 * δ / 3) * ‖z - zStar‖ := by
    have hmono : (3 / 4 : ℝ) * ‖uStar - zStar‖ ^ 2 ≤
      inner ℝ (F₀ uStar - F₀ zStar) (uStar - zStar) :=
      strong_mono_node0 hn hδ hsc hss uStar zStar
    have hlip : ‖(F₀ z - F z) - (F₀ zStar - F zStar)‖ ≤ δ * ‖z - zStar‖ :=
      lipschitz_sub_avgSaddleOp_of_secondOrderSimilar hss ⟨0, hn⟩ z zStar
    have hF_zStar : F zStar = 0 := hstat
    rw [show F₀ uStar - F₀ zStar = (F₀ z - F z) - (F₀ zStar - F zStar) by
      rw [hF0_uStar, hF_zStar, sub_zero]] at hmono
    have hcs := real_inner_le_norm ((F₀ z - F z) - (F₀ zStar - F zStar)) (uStar - zStar)
    have h1 := mul_le_mul_of_nonneg_right hlip (norm_nonneg (uStar - zStar))
    by_cases h0 : ‖uStar - zStar‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖uStar - zStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      linarith [le_of_mul_le_mul_right (by nlinarith : (3 / 4 : ℝ) * ‖uStar - zStar‖ *
        ‖uStar - zStar‖ ≤ δ * ‖z - zStar‖ * ‖uStar - zStar‖) hpos]
  have hiter : ∀ k : ℕ, ‖(picardStep F₀ F z)^[k] z - uStar‖ ≤
      (Real.sqrt (55 / 64)) ^ k * ‖z - uStar‖ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc ‖(picardStep F₀ F z)^[k + 1] z - uStar‖
          = ‖picardStep F₀ F z ((picardStep F₀ F z)^[k] z) - picardStep F₀ F z uStar‖ := by
            rw [Function.iterate_succ_apply', hfix.eq]
        _ ≤ Real.sqrt (55 / 64) * ‖(picardStep F₀ F z)^[k] z - uStar‖ := by
            have hlip_mul := hcontract.2.dist_le_mul ((picardStep F₀ F z)^[k] z) uStar
            rw [dist_eq_norm] at hlip_mul
            exact hlip_mul
        _ ≤ Real.sqrt (55 / 64) * ((Real.sqrt (55 / 64)) ^ k * ‖z - uStar‖) :=
            mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg _)
        _ = (Real.sqrt (55 / 64)) ^ (k + 1) * ‖z - uStar‖ := by rw [pow_succ', mul_assoc]
  have hpow : (Real.sqrt (55 / 64)) ^ K_loc ≤ δ := pow_sqrt_55_64_le_delta hδ_pos
  have hz_uStar : ‖z - uStar‖ ≤ (4 / 3 : ℝ) * ‖z - zStar‖ := by
    have htri : ‖z - uStar‖ ≤ ‖z - zStar‖ + ‖uStar - zStar‖ := by
      rw [norm_sub_rev uStar zStar]; exact norm_sub_le_norm_sub_add_norm_sub z zStar uStar
    nlinarith [norm_nonneg (z - zStar)]
  have htri2 := norm_sub_le_norm_sub_add_norm_sub ((picardStep F₀ F z)^[K_loc] z) uStar zStar
  have h1 : ‖(picardStep F₀ F z)^[K_loc] z - uStar‖ ≤ (4 * δ / 3) * ‖z - zStar‖ :=
    calc ‖(picardStep F₀ F z)^[K_loc] z - uStar‖
        ≤ (Real.sqrt (55 / 64)) ^ K_loc * ‖z - uStar‖ := hiter K_loc
      _ ≤ δ * ((4 / 3 : ℝ) * ‖z - zStar‖) := mul_le_mul hpow hz_uStar (norm_nonneg _) hδ_pos.le
      _ = (4 * δ / 3) * ‖z - zStar‖ := by ring
  nlinarith [norm_nonneg (z - zStar)]

/-! ### Full-Batch Picard Trace Construction -/

private lemma picard_round_trace {n d R K_loc : ℕ} (hn : 2 ≤ n)
    (bs : Fin R → ℕ) (hbs : ∀ r, bs r = n)
    {f : Fin n → SaddleSpace (Vec d) (Vec d) → ℝ} (hf : ∀ i, Differentiable ℝ (f i))
    (ω : BatchDFOOutcome (by omega : 0 < n) bs) {M : DFOMemory n d} {t : ℕ}
    (ht : 2 * (t + 1) ≤ R) (z : SaddleSpace (Vec d) (Vec d))
    (htr : BatchDFOTrace (by omega : 0 < n) bs
      (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
      (fun i x y ↦ (gradient (f i) (mkZ x y)).snd) ω
      M (2 * t) (by omega) (2 * t * n) (t * (n + K_loc)))
    (hzX : z.fst ∈ M.memX ⟨0, by omega⟩) (hzY : z.snd ∈ M.memY ⟨0, by omega⟩) :
    let F₀ := canonicalSaddleOp (f ⟨0, by omega⟩)
    let F := canonicalSaddleOp (avgObjective f)
    ∃ M' : DFOMemory n d,
      BatchDFOTrace (by omega : 0 < n) bs
        (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
        (fun i x y ↦ (gradient (f i) (mkZ x y)).snd) ω
        M' (2 * (t + 1)) (by omega) (2 * (t + 1) * n) ((t + 1) * (n + K_loc)) ∧
      ((picardStep F₀ F z)^[K_loc] z).fst ∈ M'.memX ⟨0, by omega⟩ ∧
      ((picardStep F₀ F z)^[K_loc] z).snd ∈ M'.memY ⟨0, by omega⟩ := by
  intro F₀ F
  have hn0 : 0 < n := by omega
  set i₀ : Fin n := ⟨0, hn0⟩
  set gX : Fin n → Vec d → Vec d → Vec d := fun i x y ↦ (gradient (f i) (mkZ x y)).fst
  set gY : Fin n → Vec d → Vec d → Vec d := fun i x y ↦ (gradient (f i) (mkZ x y)).snd
  have hOp_fst : ∀ i w, (canonicalSaddleOp (f i) w).fst = gX i w.fst w.snd := fun i w ↦ by
    rw [← mkZ_eta w, canonicalSaddleOp_def, signFlip_apply_fst]; rfl
  have hOp_snd : ∀ i w, (canonicalSaddleOp (f i) w).snd = -gY i w.fst w.snd := fun i w ↦ by
    rw [← mkZ_eta w, canonicalSaddleOp_def, signFlip_apply_snd]; rfl
  have hfull : ∀ r : Fin R, (ω r).val = Finset.univ := fun r ↦ by
    rcases ω r with ⟨s, hs⟩
    change s = Finset.univ
    simp only [batchSampleSpace_def, hbs r, lt_irrefl, ↓reduceIte, Finset.mem_singleton] at hs
    exact hs
  have hlt1 : 2 * t < R := by omega
  set M₁ := M.commServerToClient hn0 Finset.univ
  have hM1_eq : M.commServerToClient hn0 (ω ⟨2 * t, hlt1⟩).val = M₁ := by
    rw [hfull ⟨2 * t, hlt1⟩]
  have htr1 : BatchDFOTrace hn0 bs gX gY ω M₁ (2 * t + 1) (by omega)
      (2 * t * n + n) (t * (n + K_loc)) :=
    batchDFOTrace_cast hM1_eq rfl
      (by rw [hfull ⟨2 * t, hlt1⟩, Finset.card_univ, Fintype.card_fin]) rfl
      (BatchDFOTrace.serverToClient hlt1 htr)
  have hm1_z : ∀ i : Fin n, z.fst ∈ M₁.memX i ∧ z.snd ∈ M₁.memY i := fun i ↦ by
    simp only [M₁, DFOMemory.commServerToClient_memX, DFOMemory.commServerToClient_memY,
      Finset.mem_univ, ↓reduceIte]
    exact ⟨Submodule.mem_sup_right hzX, Submodule.mem_sup_right hzY⟩
  have hphaseB : ∀ k : ℕ, k ≤ n → ∃ M₂ : DFOMemory n d,
      BatchDFOTrace hn0 bs gX gY ω M₂ (2 * t + 1) (by omega)
        (2 * t * n + n) (t * (n + K_loc) + k) ∧
      (∀ i : Fin n, z.fst ∈ M₂.memX i ∧ z.snd ∈ M₂.memY i) ∧
      (∀ i : Fin n, i.val < k → gX i z.fst z.snd ∈ M₂.memX i ∧ gY i z.fst z.snd ∈ M₂.memY i) := by
    intro k hk; induction k with
    | zero => exact ⟨M₁, htr1, hm1_z, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨M₂, htr2, hz2, hg2⟩ := ih (by omega)
      set ik : Fin n := ⟨k, by omega⟩
      refine ⟨M₂.localGradCall gX gY ik z.fst z.snd,
        BatchDFOTrace.localCall ik z.fst z.snd (hz2 ik).1 (hz2 ik).2 htr2, fun i ↦ ?_,
        fun i hi ↦ ?_⟩
      · exact ⟨memX_le_localGradCall M₂ gX gY ik z.fst z.snd i (hz2 i).1,
          memY_le_localGradCall M₂ gX gY ik z.fst z.snd i (hz2 i).2⟩
      · by_cases hik : i.val = k
        · rw [show i = ik from Fin.ext hik]
          exact ⟨memX_localGradCall_self M₂ gX gY ik z.fst z.snd,
            memY_localGradCall_self M₂ gX gY ik z.fst z.snd⟩
        · exact ⟨memX_le_localGradCall M₂ gX gY ik z.fst z.snd i (hg2 i (by omega)).1,
            memY_le_localGradCall M₂ gX gY ik z.fst z.snd i (hg2 i (by omega)).2⟩
  obtain ⟨M₂, htr2, hz2, hgrad2⟩ := hphaseB n le_rfl
  have hlt2 : 2 * t + 1 < R := by omega
  set M₃ := M₂.commClientToServer hn0 Finset.univ
  have hM3_eq : M₂.commClientToServer hn0 (ω ⟨2 * t + 1, hlt2⟩).val = M₃ := by
    rw [hfull ⟨2 * t + 1, hlt2⟩]
  have htr3 : BatchDFOTrace hn0 bs gX gY ω M₃ (2 * (t + 1)) (by omega)
      (2 * (t + 1) * n) (t * (n + K_loc) + n) :=
    batchDFOTrace_cast hM3_eq (by omega)
      (by rw [hfull ⟨2 * t + 1, hlt2⟩, Finset.card_univ, Fintype.card_fin]; ring) rfl
      (BatchDFOTrace.clientToServer hlt2 htr2)
  have hm3_all : ∀ i : Fin n, gX i z.fst z.snd ∈ M₃.memX i₀ ∧ gY i z.fst z.snd ∈ M₃.memY i₀ :=
    fun i ↦ by
      simp only [M₃, DFOMemory.commClientToServer_memX, DFOMemory.commClientToServer_memY]
      have hg := hgrad2 i i.isLt
      exact ⟨Submodule.mem_sup_right (Finset.le_sup (f := M₂.memX) (Finset.mem_univ i) hg.1),
        Submodule.mem_sup_right (Finset.le_sup (f := M₂.memY) (Finset.mem_univ i) hg.2)⟩
  have hm3_z : z.fst ∈ M₃.memX i₀ ∧ z.snd ∈ M₃.memY i₀ := by
    simp only [M₃, DFOMemory.commClientToServer_memX, DFOMemory.commClientToServer_memY]
    exact ⟨Submodule.mem_sup_left (hz2 i₀).1, Submodule.mem_sup_left (hz2 i₀).2⟩
  have hF0_mem : (F₀ z).fst ∈ M₃.memX i₀ ∧ (F₀ z).snd ∈ M₃.memY i₀ := by
    dsimp only [F₀, i₀]; rw [hOp_fst ⟨0, hn0⟩ z, hOp_snd ⟨0, hn0⟩ z]
    exact ⟨(hm3_all i₀).1, Submodule.neg_mem _ (hm3_all i₀).2⟩
  have hF_mem : (F z).fst ∈ M₃.memX i₀ ∧ (F z).snd ∈ M₃.memY i₀ := by
    have havg : F z = (n : ℝ)⁻¹ • ∑ i : Fin n, canonicalSaddleOp (f i) z := by
      dsimp only [F]; rw [canonicalSaddleOp_avgObjective hf z, avgOp_def]
    rw [show (F z).fst = (n : ℝ)⁻¹ • ∑ i : Fin n, gX i z.fst z.snd by
        rw [havg]; change (n : ℝ)⁻¹ • (∑ i : Fin n, canonicalSaddleOp (f i) z).fst = _
        rw [fst_sum]; rfl,
      show (F z).snd = (n : ℝ)⁻¹ • ∑ i : Fin n, (-gY i z.fst z.snd) by
        rw [havg]; change (n : ℝ)⁻¹ • (∑ i : Fin n, canonicalSaddleOp (f i) z).snd = _
        rw [snd_sum]; rfl]
    exact ⟨Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ (hm3_all i).1),
      Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ Submodule.neg_mem _ (hm3_all i).2)⟩
  have hphaseD : ∀ m : ℕ, ∃ N : DFOMemory n d,
      BatchDFOTrace hn0 bs gX gY ω N (2 * (t + 1)) (by omega)
        (2 * (t + 1) * n) (t * (n + K_loc) + n + m) ∧
      ((picardStep F₀ F z)^[m] z).fst ∈ N.memX i₀ ∧ ((picardStep F₀ F z)^[m] z).snd ∈ N.memY i₀ ∧
      (F₀ z).fst ∈ N.memX i₀ ∧ (F₀ z).snd ∈ N.memY i₀ ∧
      (F z).fst ∈ N.memX i₀ ∧ (F z).snd ∈ N.memY i₀ := by
    intro m; induction m with
    | zero => exact ⟨M₃, htr3, hm3_z.1, hm3_z.2, hF0_mem.1, hF0_mem.2, hF_mem.1, hF_mem.2⟩
    | succ m ih =>
      obtain ⟨N, htrN, huX, huY, hF0X, hF0Y, hFX, hFY⟩ := ih
      set u := (picardStep F₀ F z)^[m] z
      set N' := N.localGradCall gX gY i₀ u.fst u.snd
      have hmX := memX_le_localGradCall N gX gY i₀ u.fst u.snd i₀
      have hmY := memY_le_localGradCall N gX gY i₀ u.fst u.snd i₀
      have hF0uX : (F₀ u).fst ∈ N'.memX i₀ := by
        dsimp only [F₀, i₀]; rw [hOp_fst ⟨0, hn0⟩ u]
        exact memX_localGradCall_self N gX gY i₀ u.fst u.snd
      have hF0uY : (F₀ u).snd ∈ N'.memY i₀ := by
        dsimp only [F₀, i₀]; rw [hOp_snd ⟨0, hn0⟩ u]
        exact Submodule.neg_mem _ (memY_localGradCall_self N gX gY i₀ u.fst u.snd)
      rw [Function.iterate_succ_apply']
      refine ⟨N', BatchDFOTrace.localCall i₀ u.fst u.snd huX huY htrN, ?_, ?_,
        hmX hF0X, hmY hF0Y, hmX hFX, hmY hFY⟩
      · change u.fst - (3 / 16 : ℝ) • ((F₀ u).fst - (F₀ z).fst + (F z).fst) ∈ N'.memX i₀
        exact Submodule.sub_mem _ (hmX huX) (Submodule.smul_mem _ _
          (Submodule.add_mem _ (Submodule.sub_mem _ hF0uX (hmX hF0X)) (hmX hFX)))
      · change u.snd - (3 / 16 : ℝ) • ((F₀ u).snd - (F₀ z).snd + (F z).snd) ∈ N'.memY i₀
        exact Submodule.sub_mem _ (hmY huY) (Submodule.smul_mem _ _
          (Submodule.add_mem _ (Submodule.sub_mem _ hF0uY (hmY hF0Y)) (hmY hFY)))
  obtain ⟨N, htrN, huX, huY, -⟩ := hphaseD K_loc
  exact ⟨N, batchDFOTrace_cast rfl rfl rfl (by ring) htrN, huX, huY⟩

private lemma picard_multi_round_trace {n d K_loc T : ℕ} (hn : 2 ≤ n)
    (bs : Fin (2 * T) → ℕ) (hbs : ∀ r, bs r = n)
    {f : Fin n → SaddleSpace (Vec d) (Vec d) → ℝ} (hf : ∀ i, Differentiable ℝ (f i))
    (ω : BatchDFOOutcome (by omega : 0 < n) bs) :
    let F₀ := canonicalSaddleOp (f ⟨0, by omega⟩)
    let F := canonicalSaddleOp (avgObjective f)
    let outerStep : SaddleSpace (Vec d) (Vec d) → SaddleSpace (Vec d) (Vec d) :=
      fun z ↦ (picardStep F₀ F z)^[K_loc] z
    ∃ M : DFOMemory n d,
      BatchDFOTrace (by omega : 0 < n) bs
        (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
        (fun i x y ↦ (gradient (f i) (mkZ x y)).snd) ω
        M (2 * T) le_rfl (2 * T * n) (T * (n + K_loc)) ∧
      (outerStep^[T] 0).fst ∈ M.memX ⟨0, by omega⟩ ∧
      (outerStep^[T] 0).snd ∈ M.memY ⟨0, by omega⟩ := by
  intro F₀ F outerStep
  have haux : ∀ (t : ℕ) (ht : t ≤ T), ∃ M : DFOMemory n d,
      BatchDFOTrace (by omega : 0 < n) bs
        (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
        (fun i x y ↦ (gradient (f i) (mkZ x y)).snd) ω
        M (2 * t) (by omega) (2 * t * n) (t * (n + K_loc)) ∧
      (outerStep^[t] 0).fst ∈ M.memX ⟨0, by omega⟩ ∧
      (outerStep^[t] 0).snd ∈ M.memY ⟨0, by omega⟩ := by
    intro t ht; induction t with
    | zero =>
      exact ⟨DFOMemory.init n d,
        batchDFOTrace_cast rfl rfl (by ring) (by ring) BatchDFOTrace.init,
        Submodule.zero_mem _, Submodule.zero_mem _⟩
    | succ t ih =>
      obtain ⟨M, htr, hzX, hzY⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      exact picard_round_trace hn bs hbs hf ω (by omega) (outerStep^[t] 0) htr hzX hzY
  exact haux T le_rfl

/-! ### Main Counterexample: Small $\delta$ Beats $n \log(1/\varepsilon)$ -/

private lemma picard_outer_err_sq {E : Type*} [NormedAddCommGroup E]
    (outerStep : E → E) (zStar : E) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ z, ‖outerStep z - zStar‖ ≤ ρ * ‖z - zStar‖) (T : ℕ) :
    ‖outerStep^[T] 0 - zStar‖ ^ 2 ≤ ρ ^ (2 * T) * ‖zStar‖ ^ 2 := by
  have hlin : ∀ t : ℕ, ‖outerStep^[t] 0 - zStar‖ ≤ ρ ^ t * ‖zStar‖ := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact le_trans (hstep _) (mul_le_mul_of_nonneg_left ih hρ)
  calc ‖outerStep^[T] 0 - zStar‖ ^ 2
      ≤ (ρ ^ T * ‖zStar‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hlin T) 2
    _ = ρ ^ (2 * T) * ‖zStar‖ ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm T 2]

private lemma picard_rounds_log_bound {c δ A ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (hA : 1 ≤ A)
    (hlog_4δ : Real.log (1 / (4 * δ)) = 4 / c)
    (hε_le : ε ≤ (256 * A * Real.exp (8 / c))⁻¹) :
    0 < Real.log (1 / (16 * ε)) ∧
    2 * (Nat.ceil (Real.log (A / ε) / (2 * Real.log (1 / (4 * δ)))) : ℝ) <
      c * Real.log (1 / (16 * ε)) := by
  have hA_pos : 0 < A := by linarith
  have hbig : 16 * A * Real.exp (8 / c) ≤ 1 / (16 * ε) := by
    have hinv := inv_anti₀ hε hε_le; rw [inv_inv] at hinv
    calc 16 * A * Real.exp (8 / c) = (256 * A * Real.exp (8 / c)) / 16 := by ring
      _ ≤ ε⁻¹ / 16 := by linarith
      _ = 1 / (16 * ε) := by field_simp [hε.ne']
  have hprod_gt : 1 < 16 * A * Real.exp (8 / c) := by
    have hexp_gt : 1 < Real.exp (8 / c) := Real.one_lt_exp_iff.mpr (by positivity)
    nlinarith
  have hgt1 : 1 < 1 / (16 * ε) := lt_of_lt_of_le hprod_gt hbig
  have h16eps_lt : 16 * ε < 1 := (one_lt_div (by positivity : 0 < 16 * ε)).mp hgt1
  have hA_ge_eps : ε ≤ A := by linarith
  have h2log_pos : 0 < 2 * Real.log (1 / (4 * δ)) := by rw [hlog_4δ]; positivity
  have hceil_lt := Nat.ceil_lt_add_one
    (div_nonneg (Real.log_nonneg ((one_le_div hε).mpr hA_ge_eps)) h2log_pos.le)
  have hlog_split : Real.log (A / ε) = Real.log (16 * A) + Real.log (1 / (16 * ε)) := by
    rw [← Real.log_mul (mul_ne_zero (by norm_num) hA_pos.ne') (by positivity)]
    congr 1; field_simp [hε.ne']
  have hlog_big : Real.log (16 * A) + 8 / c ≤ Real.log (1 / (16 * ε)) := by
    have h := Real.log_le_log (by positivity) hbig
    rwa [Real.log_mul (mul_ne_zero (by norm_num) hA_pos.ne') (Real.exp_pos _).ne',
      Real.log_exp] at h
  have h1 : 2 * (Nat.ceil (Real.log (A / ε) / (2 * Real.log (1 / (4 * δ)))) : ℝ) <
      (c / 4) * Real.log (A / ε) + 2 := by
    have h2' := mul_lt_mul_of_pos_left hceil_lt (by norm_num : (0 : ℝ) < 2)
    have hrhs : 2 * (Real.log (A / ε) / (2 * Real.log (1 / (4 * δ))) + 1) =
        (c / 4) * Real.log (A / ε) + 2 := by
      rw [hlog_4δ]; field_simp [hc.ne']
    linarith
  have h2 : (c / 4) * Real.log (16 * A) + 2 ≤ (c / 4) * Real.log (1 / (16 * ε)) := by
    have := mul_le_mul_of_nonneg_left hlog_big (by positivity : 0 ≤ c / 4)
    rw [show (c / 4) * (Real.log (16 * A) + 8 / c) = (c / 4) * Real.log (16 * A) + 2 by
      field_simp [hc.ne']; ring] at this
    exact this
  have hlog_pos : 0 < Real.log (1 / (16 * ε)) := Real.log_pos hgt1
  have h1_rhs : (c / 4) * Real.log (A / ε) + 2 =
      (c / 4) * (Real.log (16 * A) + Real.log (1 / (16 * ε))) + 2 := by rw [hlog_split]
  exact ⟨hlog_pos, by linarith⟩

/-- **Formalization Note 7f Counterexample** (Section 5.2, `\label{thm:lowerboundKscsc}` and
`\label{thm:lowerboundGG2scsc}`): without the small-$\delta$ threshold restriction
$\delta \ge \sqrt{n}\mu$, even when $L \ge 2\mu$, for every $c > 0$ there exist fixed parameters
$n \ge 2$, $\mu = 1$, $L = 2$, and $0 < \delta < 1/4$ such that every $L$-smooth, convex-concave,
$\mu$-strongly-convex-strongly-concave, $\delta$-second-order-similar distributed minimax problem
admits a full-batch Picard `BatchDFOTrace` achieving $\varepsilon$-accuracy with both total
communication and expected local gradient calls strictly smaller than $c$ times the stated
lower-bound expressions for all sufficiently small $\varepsilon > 0$. -/
theorem erratum7f_scsc_small_delta_beats_n_log_inv_eps
    (c : ℝ) (hc : 0 < c) :
    ∃ (n : ℕ) (hn : 2 ≤ n) (μ δ L : ℝ),
      0 < μ ∧ 0 < δ ∧ 2 * μ ≤ L ∧ δ ≤ L ∧
      ∀ (d : ℕ) (f : Fin n → SaddleSpace (Vec d) (Vec d) → ℝ)
        (zStar : SaddleSpace (Vec d) (Vec d)),
        (∀ i, IsSmoothOp (canonicalSaddleOp (f i)) L) →
        (∀ i, IsConvexConcave (f i) (canonicalSaddleOp (f i))) →
        IsStronglyConvexConcave (avgObjective f) (canonicalSaddleOp (avgObjective f)) μ →
        IsSecondOrderSimilar f δ →
        canonicalSaddleOp (avgObjective f) zStar = 0 →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
          ∃ (R : ℕ) (bs : Fin R → ℕ)
            (M : BatchDFOOutcome (by omega : 0 < n) bs → DFOMemory n d)
            (comm grads : BatchDFOOutcome (by omega : 0 < n) bs → ℕ)
            (xHat yHat : BatchDFOOutcome (by omega : 0 < n) bs → Vec d),
            (∀ r, 1 ≤ bs r) ∧ (∀ r, bs r ≤ n) ∧
            (∀ ω, BatchDFOTrace (by omega : 0 < n) bs
              (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
              (fun i x y ↦ (gradient (f i) (mkZ x y)).snd) ω (M ω) R le_rfl (comm ω) (grads ω)) ∧
            (∀ ω, xHat ω ∈ (M ω).memX ⟨0, by omega⟩) ∧
            (∀ ω, yHat ω ∈ (M ω).memY ⟨0, by omega⟩) ∧
            batchDFOExp (by omega : 0 < n) bs
              (fun ω ↦ ‖mkZ (xHat ω) (yHat ω) - zStar‖ ^ 2) ≤ ε ∧
            (∑ r : Fin R, (bs r : ℝ)) <
              c * ((n : ℝ) + Real.sqrt n * δ / μ) * Real.log (1 / (16 * ε)) ∧
            batchDFOExp (by omega : 0 < n) bs (fun ω ↦ (grads ω : ℝ)) <
              c * ((n : ℝ) + (Real.sqrt n * δ + L) / μ) * Real.log (1 / (16 * ε)) := by
  set δ : ℝ := Real.exp (-(4 / c)) / 4
  have hδ_pos : 0 < δ := by positivity
  have hexp_lt : Real.exp (-(4 / c)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hδ_le_qtr : δ ≤ 1 / 4 := by dsimp [δ]; linarith
  have h4δ_pos : 0 < 4 * δ := by positivity
  have hlog_4δ : Real.log (1 / (4 * δ)) = 4 / c := by
    rw [show 1 / (4 * δ) = Real.exp (4 / c) by
      dsimp [δ]; rw [show 4 * (Real.exp (-(4 / c)) / 4) = Real.exp (-(4 / c)) by ring, one_div,
        Real.exp_neg, inv_inv], Real.log_exp]
  set K_loc : ℕ := Nat.ceil (2 * Real.log (1 / δ) / Real.log (64 / 55))
  set n : ℕ := max 2 (K_loc + 1)
  have hn : 2 ≤ n := le_max_left _ _
  have hn0 : 0 < n := by omega
  have hKn : K_loc ≤ n := by have : K_loc + 1 ≤ n := le_max_right _ _; omega
  refine ⟨n, hn, 1, δ, 2, zero_lt_one, hδ_pos, by norm_num, by linarith, ?_⟩
  intro d f zStar hsm _hcc hsc hss hstat
  set A : ℝ := ‖zStar‖ ^ 2 + 1
  have hA_ge : 1 ≤ A := by dsimp [A]; linarith [sq_nonneg ‖zStar‖]
  have hA_pos : 0 < A := by linarith
  set ε₀ : ℝ := (256 * A * Real.exp (8 / c))⁻¹
  refine ⟨ε₀, by positivity, fun ε hε hε_le ↦ ?_⟩
  set T : ℕ := Nat.ceil (Real.log (A / ε) / (2 * Real.log (1 / (4 * δ))))
  set bs : Fin (2 * T) → ℕ := fun _ ↦ n
  set F₀ := canonicalSaddleOp (f ⟨0, hn0⟩)
  set F := canonicalSaddleOp (avgObjective f)
  let outerStep : SaddleSpace (Vec d) (Vec d) → SaddleSpace (Vec d) (Vec d) :=
    fun z ↦ (picardStep F₀ F z)^[K_loc] z
  have hM_all : ∀ ω : BatchDFOOutcome hn0 bs, ∃ M : DFOMemory n d,
      BatchDFOTrace hn0 bs (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
        (fun i x y ↦ (gradient (f i) (mkZ x y)).snd) ω
        M (2 * T) le_rfl (2 * T * n) (T * (n + K_loc)) ∧
      (outerStep^[T] 0).fst ∈ M.memX ⟨0, hn0⟩ ∧
      (outerStep^[T] 0).snd ∈ M.memY ⟨0, hn0⟩ :=
    fun ω ↦ picard_multi_round_trace hn bs (fun _ ↦ rfl) hss.1 ω
  obtain ⟨hlog_pos, h2T_lt⟩ := picard_rounds_log_bound hc hε hA_ge hlog_4δ hε_le
  have hmain : 2 * (n : ℝ) * (T : ℝ) < c * (n : ℝ) * Real.log (1 / (16 * ε)) := by
    have := mul_lt_mul_of_pos_left h2T_lt (Nat.cast_pos.mpr hn0); linarith
  refine ⟨2 * T, bs, fun ω ↦ (hM_all ω).choose, fun _ ↦ 2 * T * n,
    fun _ ↦ T * (n + K_loc), fun _ ↦ (outerStep^[T] 0).fst, fun _ ↦ (outerStep^[T] 0).snd,
    fun _ ↦ by dsimp [bs]; omega, fun _ ↦ by dsimp [bs]; exact le_rfl,
    fun ω ↦ (hM_all ω).choose_spec.1, fun ω ↦ (hM_all ω).choose_spec.2.1,
    fun ω ↦ (hM_all ω).choose_spec.2.2, ?_, ?_, ?_⟩
  · have herr_sq := picard_outer_err_sq outerStep zStar h4δ_pos.le
      (fun z ↦ picardStep_iterate_bound hn0 hδ_pos hδ_le_qtr (hsm ⟨0, hn0⟩) hsc hss hstat z) T
    have hpow_le : (4 * δ) ^ (2 * T) ≤ ε / A := by
      have h2log_pos : 0 < 2 * Real.log (1 / (4 * δ)) := by rw [hlog_4δ]; positivity
      have hexp := Real.exp_le_exp.mpr
        (show Real.log (A / ε) ≤ (2 * (T : ℝ)) * Real.log (1 / (4 * δ)) by
          have hceil := (div_le_iff₀ h2log_pos).mp
            (Nat.le_ceil (Real.log (A / ε) / (2 * Real.log (1 / (4 * δ)))))
          change Real.log (A / ε) ≤ (T : ℝ) * (2 * Real.log (1 / (4 * δ))) at hceil
          linarith)
      rw [Real.exp_log (div_pos hA_pos hε),
        show (2 * (T : ℝ)) * Real.log (1 / (4 * δ)) =
            ((2 * T : ℕ) : ℝ) * Real.log (1 / (4 * δ)) by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log (by positivity), one_div, inv_pow] at hexp
      have h_le_inv := inv_anti₀ (div_pos hA_pos hε) hexp
      rwa [inv_inv, inv_div] at h_le_inv
    rw [batchDFOExp_const, mkZ_eta]
    calc ‖outerStep^[T] 0 - zStar‖ ^ 2
        ≤ (4 * δ) ^ (2 * T) * ‖zStar‖ ^ 2 := herr_sq
      _ ≤ (4 * δ) ^ (2 * T) * A := by gcongr; dsimp [A]; linarith
      _ ≤ (ε / A) * A := by gcongr
      _ = ε := div_mul_cancel₀ ε hA_pos.ne'
  · have hsum_eq : ∑ r : Fin (2 * T), (bs r : ℝ) = 2 * (n : ℝ) * (T : ℝ) := by
      simp only [bs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_ofNat]; ring
    have hnonneg : 0 ≤ c * (Real.sqrt n * δ / 1) * Real.log (1 / (16 * ε)) :=
      mul_nonneg (by positivity) hlog_pos.le
    rw [hsum_eq, show c * ((n : ℝ) + Real.sqrt n * δ / 1) * Real.log (1 / (16 * ε)) =
      c * (n : ℝ) * Real.log (1 / (16 * ε)) +
        c * (Real.sqrt n * δ / 1) * Real.log (1 / (16 * ε)) by ring]
    linarith
  · have hKn_R : (K_loc : ℝ) ≤ (n : ℝ) := by exact_mod_cast hKn
    have hgrads_le : ((T * (n + K_loc) : ℕ) : ℝ) ≤ 2 * (n : ℝ) * (T : ℝ) := by
      push_cast; have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg _; nlinarith
    have hnonneg : 0 ≤ c * ((Real.sqrt n * δ + 2) / 1) * Real.log (1 / (16 * ε)) :=
      mul_nonneg (by positivity) hlog_pos.le
    rw [batchDFOExp_const,
      show c * ((n : ℝ) + (Real.sqrt n * δ + 2) / 1) * Real.log (1 / (16 * ε)) =
        c * (n : ℝ) * Real.log (1 / (16 * ε)) +
          c * ((Real.sqrt n * δ + 2) / 1) * Real.log (1 / (16 * ε)) by ring]
    linarith

end Papers.arxiv_2405_16126
