module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio del Amo, George Datseris, Mark
   Holland, "Limitations of the Generalized Pareto Distribution-based estimators for the local
   dimension", arXiv:2411.14297 (v1), https://arxiv.org/abs/2411.14297v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14297.CantorShift

/-!
# Exact Cantor--Bernoulli Ball Measures via the Devil's Staircase

Formalizes the exact Cantor-function formula for the $(1/2, 1/2)$ Bernoulli measure of metric balls
centered in the middle-thirds Cantor set (`MAIN.tex` Section 3.1, lines 239–251, and
`Figures/Measure_cantor_ball.png`).

## Main declarations
- `cantorFunction_eq_of_Ioo_disjoint`, `cantorFunction_one_sub`: gap constancy and symmetry.
- `cantorBernoulliMeasureReal_ball_eq`, `cantorBernoulliMeasureReal_ball_one_sub`: Stieltjes ball
  formula $\mu_C(B_r(\zeta)) = C(\zeta + r) - C(\zeta - r)$ and $\zeta \mapsto 1 - \zeta$ symmetry.
- `dyadicWordVal`, `cantorFunction_cylinder_scale`: dyadic endpoints and cylinder scaling of $C$.
- `cantorSiblingEndpoint`, `cantorSiblingEndpoint_mem_cantorSet`,
  `abs_sub_cantorSiblingEndpoint_le`, `cantorSiblingEndpoint_one_sub`: sibling endpoint $x_e$.
- `cantorSet_inter_ball_eq_of_excess_le`, `cantorSet_inter_ball_eq_of_excess_gt`: ball-set regimes.
- `cantorBernoulliMeasureReal_ball_eq_cantorFunction`: exact Cantor-function ball-mass formula
  (`MAIN.tex` lines 241–242).
- `cantorBernoulliMeasureReal_ball_inv_three_pow`, `cantorBernoulliMeasureReal_ball_bounds`,
  `cantorBernoulliMeasureReal_ball_zero_div_three`,
  `cantorBernoulliMeasureReal_ball_div_three_eq_half_of_inv_three_pow`: ternary radii & ratios.

## Source correspondence
- `MAIN.tex` Section 3.1 (`Cantor Shift`, lines 239–251) and `Figures/Measure_cantor_ball.png`.

## Formalization Notes
- `MAIN.tex` line 242 writes $C(x) + 1$ when $x \ge 1$ in the inline ball-measure formula; the
  identity holds uniformly across $3^{-(N+1)} \le r < 3^{-N}$ using $C(x) = 1$ for $x \ge 1$.
- `MAIN.tex` lines 246–251 claim $\mu_C(B_{r/3}(\zeta)) / \mu_C(B_r(\zeta)) = 1/2$ for all $r$;
  this holds for $\zeta = 0$ ($0 < r \le 1$) and for all $\zeta \in \mathcal{C}$ at $r = 3^{-k}$,
  but fails at general $(\zeta, r)$ (e.g. $\zeta = 1/3, r = 1/2$).
-/

namespace Papers.arxiv_2411_14297

open Filter Function MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal Topology

public section

section CantorFunctionSymmetry

/-- If `(a, b)` with `a ≤ b` is disjoint from `cantorSet`, then `TauCeti.cantorFunction` is
constant on `[a, b]`. -/
theorem cantorFunction_eq_of_Ioo_disjoint {a b : ℝ} (hab : a ≤ b)
    (hdisj : Disjoint (Ioo a b) cantorSet) :
    TauCeti.cantorFunction a = TauCeti.cantorFunction b := by
  have hIoo : TauCeti.cantorStieltjesFunction.measure (Ioo a b) = 0 := by
    rw [← cantorMeasure_inter_cantorSet, Set.inter_comm, hdisj.inter_eq, measure_empty]
  have hsub : Ioc a b ⊆ Ioo a b ∪ {b} := fun _ ⟨hax, hxb⟩ ↦
    (eq_or_lt_of_le hxb).elim Or.inr fun h ↦ Or.inl ⟨hax, h⟩
  have hIoc : TauCeti.cantorStieltjesFunction.measure (Ioc a b) = 0 :=
    le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans (by simp [hIoo])))
      zero_le
  rw [StieltjesFunction.measure_Ioc, TauCeti.coe_cantorStieltjesFunction] at hIoc
  linarith [TauCeti.monotone_cantorFunction hab, ENNReal.ofReal_eq_zero.mp hIoc]

/-- Reflection symmetry of `TauCeti.cantorFunction` on `cantorSet`: $C(1 - y) = 1 - C(y)$. -/
theorem cantorFunction_one_sub_of_mem_cantorSet {y : ℝ} (hy : y ∈ cantorSet) :
    TauCeti.cantorFunction (1 - y) = 1 - TauCeti.cantorFunction y := by
  let s : ℕ → Bool := cantorSetEquivNatToBool ⟨y, hy⟩
  have h1y : 1 - y = cantorEmbedding (fun i ↦ !s i) := by
    rw [cantorEmbedding_not, cantorEmbedding_apply]; simp [s]
  have hf1 : TauCeti.cantorFunction (1 - y) =
      Real.ofDigits (fun i ↦ cond (!s i) (1 : Fin 2) 0) := by
    rw [h1y, cantorEmbedding_apply, TauCeti.cantorFunction_cantorSetEquivNatToBool_symm]
  have hf2 : TauCeti.cantorFunction y = Real.ofDigits (fun i ↦ cond (s i) (1 : Fin 2) 0) :=
    TauCeti.cantorFunction_of_mem_cantorSet hy
  have hadd : TauCeti.cantorFunction (1 - y) + TauCeti.cantorFunction y = 1 := by
    rw [hf1, hf2, Real.ofDigits, Real.ofDigits,
      ← Real.summable_ofDigitsTerm.tsum_add Real.summable_ofDigitsTerm]
    rw [show (fun i : ℕ ↦ Real.ofDigitsTerm (fun k ↦ cond (!s k) (1 : Fin 2) 0) i +
        Real.ofDigitsTerm (fun k ↦ cond (s k) (1 : Fin 2) 0) i) =
      fun i : ℕ ↦ Real.ofDigitsTerm (fun _ ↦ Fin.last 1) i by
        ext i; cases hsi : s i <;> simp [hsi, Real.ofDigitsTerm]]
    exact Real.ofDigits_const_last_eq_one 1
  linarith

/-- Reflection symmetry of `TauCeti.cantorFunction` on all of $\mathbb{R}$:
$C(1 - x) = 1 - C(x)$. -/
theorem cantorFunction_one_sub (x : ℝ) :
    TauCeti.cantorFunction (1 - x) = 1 - TauCeti.cantorFunction x := by
  by_cases hx0 : x ≤ 0
  · rw [TauCeti.cantorFunction_of_nonpos hx0, TauCeti.cantorFunction_of_one_le (by linarith),
      sub_zero]
  by_cases hx1 : 1 ≤ x
  · rw [TauCeti.cantorFunction_of_one_le hx1, TauCeti.cantorFunction_of_nonpos (by linarith),
      sub_self]
  push Not at hx0 hx1
  let S : Set ℝ := cantorSet ∩ Iic x
  have hS_bdd : BddAbove S := ⟨x, fun _ hy ↦ hy.2⟩
  have hy₁ : sSup S ∈ S :=
    (isClosed_cantorSet.inter isClosed_Iic).csSup_mem ⟨0, zero_mem_cantorSet, hx0.le⟩ hS_bdd
  have hy₁_le : sSup S ≤ x := hy₁.2
  have hdisj1 : Disjoint (Ioo (sSup S) x) cantorSet := Set.disjoint_left.mpr fun _ ⟨hz1, hz2⟩ hzc ↦
    not_le_of_gt hz1 (le_csSup hS_bdd ⟨hzc, hz2.le⟩)
  have hdisj2 : Disjoint (Ioo (1 - x) (1 - sSup S)) cantorSet :=
    Set.disjoint_left.mpr fun w ⟨hw1, _⟩ hwc ↦ by
      have h1w : 1 - w ≤ x := by linarith
      linarith [le_csSup hS_bdd (⟨one_sub_mem_cantorSet hwc, h1w⟩ : 1 - w ∈ S)]
  rw [← cantorFunction_eq_of_Ioo_disjoint hy₁_le hdisj1,
    cantorFunction_eq_of_Ioo_disjoint (by linarith) hdisj2]
  exact cantorFunction_one_sub_of_mem_cantorSet hy₁.1

/-- Exact formula for `cantorBernoulliMeasure.real (Metric.ball ζ r)` when `0 < r`:
$\mu_C(B_r(\zeta)) = C(\zeta + r) - C(\zeta - r)$. -/
theorem cantorBernoulliMeasureReal_ball_eq {ζ r : ℝ} (hr : 0 < r) :
    cantorBernoulliMeasure.real (Metric.ball ζ r) =
      TauCeti.cantorFunction (ζ + r) - TauCeti.cantorFunction (ζ - r) := by
  rw [Real.ball_eq_Ioo, Measure.real, cantorBernoulliMeasure_def, StieltjesFunction.measure_Ioo,
    TauCeti.coe_cantorStieltjesFunction,
    TauCeti.continuous_cantorFunction.continuousWithinAt.leftLim_eq]
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr (TauCeti.monotone_cantorFunction (by linarith)))

/-- Reflection invariance of `cantorBernoulliMeasure.real` on balls under
$\zeta \mapsto 1 - \zeta$. -/
theorem cantorBernoulliMeasureReal_ball_one_sub (ζ r : ℝ) :
    cantorBernoulliMeasure.real (Metric.ball (1 - ζ) r) =
      cantorBernoulliMeasure.real (Metric.ball ζ r) := by
  by_cases hr : 0 < r
  · rw [cantorBernoulliMeasureReal_ball_eq hr, cantorBernoulliMeasureReal_ball_eq hr,
      show 1 - ζ + r = 1 - (ζ - r) by ring, show 1 - ζ - r = 1 - (ζ + r) by ring,
      cantorFunction_one_sub, cantorFunction_one_sub]; ring
  · simp [Metric.ball_eq_empty.mpr (not_lt.mp hr)]

end CantorFunctionSymmetry

section CantorCylinderScaling

/-- Binary left endpoint $\sum_{i=0}^{n-1} w_i / 2^{i+1}$ of `w : Fin n → Bool`. -/
@[expose]
noncomputable def dyadicWordVal {n : ℕ} (w : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, (if w i then (1 : ℝ) else 0) / (2 : ℝ) ^ (i.1 + 1)

/-- Definitional unfolding of `dyadicWordVal`. -/
lemma dyadicWordVal_def {n : ℕ} (w : Fin n → Bool) :
    dyadicWordVal w = ∑ i : Fin n, (if w i then (1 : ℝ) else 0) / (2 : ℝ) ^ (i.1 + 1) := rfl

/-- `dyadicWordVal` vanishes on words of length $0$. -/
@[simp]
lemma dyadicWordVal_zero (w : Fin 0 → Bool) : dyadicWordVal w = 0 := by simp [dyadicWordVal]

private noncomputable def dyadicSeq (s : ℕ → Bool) : ℝ :=
  Real.ofDigits fun i ↦ cond (s i) (1 : Fin 2) 0

private def prependFin {n : ℕ} (w : Fin n → Bool) (t : ℕ → Bool) : ℕ → Bool :=
  fun k ↦ if h : k < n then w ⟨k, h⟩ else t (k - n)

private lemma ofDigits_prependFin {b n : ℕ} (d : Bool → Fin b) (w : Fin n → Bool) (t : ℕ → Bool) :
    Real.ofDigits (fun k ↦ d (prependFin w t k)) =
      (∑ i : Fin n, ((d (w i) : ℕ) : ℝ) / (b : ℝ) ^ (i.1 + 1)) +
        ((b : ℝ) ^ n)⁻¹ * Real.ofDigits (fun i ↦ d (t i)) := by
  rw [Real.ofDigits_eq_sum_add_ofDigits _ n]
  congr 1
  · rw [Finset.sum_fin_eq_sum_range]
    exact Finset.sum_congr rfl fun k hk ↦ by
      simp [Real.ofDigitsTerm, prependFin, Finset.mem_range.mp hk, div_eq_mul_inv]
  · exact congrArg (fun f ↦ ((b : ℝ) ^ n)⁻¹ * Real.ofDigits f)
      (funext fun i ↦ by simp [prependFin, show ¬ i + n < n by omega])

private lemma cantorEmbedding_prependFin {n : ℕ} (w : Fin n → Bool) (t : ℕ → Bool) :
    cantorEmbedding (prependFin w t) =
      cantorWordVal w + ((3 : ℝ) ^ n)⁻¹ * cantorEmbedding t := by
  rw [cantorEmbedding_apply, cantorEmbedding_apply]
  change Real.ofDigits (fun k ↦ cond (prependFin w t k) (2 : Fin 3) 0) = _
  rw [ofDigits_prependFin (fun b ↦ cond b (2 : Fin 3) 0), cantorWordVal_def]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by cases w i <;> simp

private lemma dyadicSeq_prependFin {n : ℕ} (w : Fin n → Bool) (t : ℕ → Bool) :
    dyadicSeq (prependFin w t) = dyadicWordVal w + ((2 : ℝ) ^ n)⁻¹ * dyadicSeq t := by
  rw [dyadicSeq, dyadicSeq, ofDigits_prependFin (fun b ↦ cond b (1 : Fin 2) 0), dyadicWordVal_def]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by cases w i <;> simp

private lemma cantorFunction_eq_sSup_dyadicSeq (y : ℝ) :
    TauCeti.cantorFunction y = sSup (dyadicSeq '' {s | cantorEmbedding s ≤ y}) :=
  TauCeti.cantorFunction_eq_sSup y

/-- Self-similar scaling of `TauCeti.cantorFunction` on the ternary cylinder of `w : Fin n → Bool`:
for $u \in [0, 1]$, $C(\mathrm{val}_3(w) + 3^{-n} u) = \mathrm{val}_2(w) + 2^{-n} C(u)$. -/
theorem cantorFunction_cylinder_scale {n : ℕ} (w : Fin n → Bool) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    TauCeti.cantorFunction (cantorWordVal w + ((3 : ℝ) ^ n)⁻¹ * u) =
      dyadicWordVal w + ((2 : ℝ) ^ n)⁻¹ * TauCeti.cantorFunction u := by
  let x : ℝ := cantorWordVal w + ((3 : ℝ) ^ n)⁻¹ * u
  let S : Set (ℕ → Bool) := {s | cantorEmbedding s ≤ x}
  let T : Set (ℕ → Bool) := {t | cantorEmbedding t ≤ u}
  have hfalse : cantorEmbedding (fun _ : ℕ ↦ false) = 0 := by
    rw [cantorEmbedding_apply]; exact Real.ofDigits_const_zero
  have hx0 : 0 ≤ x := add_nonneg (cantorWordVal_nonneg w) (mul_nonneg (by positivity) hu0)
  have hT_ne : (dyadicSeq '' T).Nonempty :=
    ⟨_, mem_image_of_mem _ (show cantorEmbedding (fun _ ↦ false) ≤ u by rwa [hfalse])⟩
  have hS_ne : (dyadicSeq '' S).Nonempty :=
    ⟨_, mem_image_of_mem _ (show cantorEmbedding (fun _ ↦ false) ≤ x by rwa [hfalse])⟩
  have hS_bdd : BddAbove (dyadicSeq '' S) :=
    ⟨1, forall_mem_image.2 fun _ _ ↦ Real.ofDigits_le_one _⟩
  have hT_bdd : BddAbove (dyadicSeq '' T) :=
    ⟨1, forall_mem_image.2 fun _ _ ↦ Real.ofDigits_le_one _⟩
  change TauCeti.cantorFunction x = _
  rw [cantorFunction_eq_sSup_dyadicSeq x, cantorFunction_eq_sSup_dyadicSeq u]
  refine le_antisymm (csSup_le hS_ne (forall_mem_image.2 fun s hs ↦ ?_)) ?_
  · let ws : Fin n → Bool := fun i ↦ s i.1
    let ts : ℕ → Bool := fun i ↦ s (i + n)
    have hs_eq : s = prependFin ws ts := funext fun k ↦ by
      by_cases hk : k < n
      · simp [prependFin, hk, ws]
      · simp [prependFin, hk, ts, Nat.sub_add_cancel (le_of_not_gt hk)]
    by_cases hweq : ws = w
    · have hts_mem : ts ∈ T := by
        change cantorEmbedding ts ≤ u
        have hmul : ((3 : ℝ) ^ n)⁻¹ * cantorEmbedding ts ≤ ((3 : ℝ) ^ n)⁻¹ * u := by
          have hs' : cantorEmbedding s ≤ x := hs
          rw [hs_eq, cantorEmbedding_prependFin, hweq] at hs'; dsimp only [x] at hs'; linarith
        exact le_of_mul_le_mul_left hmul (by positivity)
      rw [show dyadicSeq s = dyadicWordVal w + ((2 : ℝ) ^ n)⁻¹ * dyadicSeq ts by
        rw [hs_eq, dyadicSeq_prependFin, hweq]]
      gcongr; exact le_csSup hT_bdd (mem_image_of_mem _ hts_mem)
    · have hex : ∃ k : ℕ, ∃ hk : k < n, ws ⟨k, hk⟩ ≠ w ⟨k, hk⟩ := by
        by_contra! hall; exact hweq (funext fun i ↦ hall i.1 i.2)
      set k := Nat.find hex
      obtain ⟨hk, hkne⟩ := Nat.find_spec hex
      have hmin : ∀ i < k, ∀ hi : i < n, ws ⟨i, hi⟩ = w ⟨i, hi⟩ := fun i hik hi ↦ by
        by_contra hne'; exact Nat.find_min hex hik ⟨hi, hne'⟩
      cases hws_k : ws ⟨k, hk⟩
      · have hw_k : w ⟨k, hk⟩ = true := by
          cases hw : w ⟨k, hk⟩ <;> first | rfl | exact absurd (hws_k.trans hw.symm) hkne
        have hdyad_f : dyadicSeq (prependFin w fun _ ↦ false) = dyadicWordVal w := by
          rw [dyadicSeq_prependFin, show dyadicSeq (fun _ ↦ false) = 0 from
            Real.ofDigits_const_zero, mul_zero, add_zero]
        have hle_dyad : dyadicSeq s ≤ dyadicWordVal w := by
          rw [← hdyad_f]
          refine Real.ofDigits_le_ofDigits_of_lt (n := k) (fun i hi ↦ ?_) ?_
          · simp only [prependFin, hi.trans hk, ↓reduceDIte]
            exact congrArg (fun b ↦ cond b (1 : Fin 2) 0) (hmin i hi (hi.trans hk))
          · have hsk : s k = false := hws_k
            have hpk : prependFin w (fun _ ↦ false) k = true :=
              (dite_eq_left_of_eq_true (eq_true (show k < n from hk))).trans hw_k
            rw [hsk, hpk]; decide
        have hnn : 0 ≤ ((2 : ℝ) ^ n)⁻¹ * sSup (dyadicSeq '' T) := mul_nonneg (by positivity)
          (Real.sSup_nonneg (forall_mem_image.2 fun _ _ ↦ Real.ofDigits_nonneg _))
        linarith
      · have hw_k : w ⟨k, hk⟩ = false := by
          cases hw : w ⟨k, hk⟩ <;> first | rfl | exact absurd (hws_k.trans hw.symm) hkne
        have htrue : cantorEmbedding (prependFin w fun _ ↦ true) =
            cantorWordVal w + ((3 : ℝ) ^ n)⁻¹ := by
          have h1 : cantorEmbedding (fun _ : ℕ ↦ true) = 1 := by
            rw [cantorEmbedding_apply]; exact Real.ofDigits_const_last_eq_one 2
          rw [cantorEmbedding_prependFin, h1, mul_one]
        exfalso
        have hlt_emb : cantorWordVal w + ((3 : ℝ) ^ n)⁻¹ < cantorEmbedding s := by
          rw [← htrue, cantorEmbedding_apply, cantorEmbedding_apply]
          refine Real.ofDigits_lt_ofDigits_of_add_one_lt (n := k) (fun i hi ↦ ?_) ?_
          · simp only [prependFin, hi.trans hk, ↓reduceDIte]
            exact congrArg (fun b ↦ cond b (2 : Fin 3) 0) (hmin i hi (hi.trans hk)).symm
          · have hsk : s k = true := hws_k
            have hpk : prependFin w (fun _ ↦ true) k = false :=
              (dite_eq_left_of_eq_true (eq_true (show k < n from hk))).trans hw_k
            rw [hsk, hpk]; decide
        have hs_le : cantorEmbedding s ≤ x := hs
        have hx_le : x ≤ cantorWordVal w + ((3 : ℝ) ^ n)⁻¹ := by
          dsimp only [x]
          linarith [mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ ((3 : ℝ) ^ n)⁻¹) hu1]
        linarith
  · have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hsupT : sSup (dyadicSeq '' T) ≤
        (sSup (dyadicSeq '' S) - dyadicWordVal w) * (2 : ℝ) ^ n := by
      refine csSup_le hT_ne (forall_mem_image.2 fun t ht ↦ ?_)
      have ht' : cantorEmbedding t ≤ u := ht
      have hmem : prependFin w t ∈ S := by
        change cantorEmbedding (prependFin w t) ≤ x
        rw [cantorEmbedding_prependFin]; dsimp only [x]; gcongr
      have hdyad : dyadicWordVal w + ((2 : ℝ) ^ n)⁻¹ * dyadicSeq t ≤ sSup (dyadicSeq '' S) := by
        rw [← dyadicSeq_prependFin]; exact le_csSup hS_bdd (mem_image_of_mem _ hmem)
      calc dyadicSeq t = ((2 : ℝ) ^ n)⁻¹ * dyadicSeq t * (2 : ℝ) ^ n := by field_simp [h2pos.ne']
        _ ≤ (sSup (dyadicSeq '' S) - dyadicWordVal w) * (2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right (by linarith) h2pos.le
    have hmul := mul_le_mul_of_nonneg_left hsupT (inv_nonneg.mpr h2pos.le)
    have hcancel : ((2 : ℝ) ^ n)⁻¹ * ((sSup (dyadicSeq '' S) - dyadicWordVal w) * (2 : ℝ) ^ n) =
        sSup (dyadicSeq '' S) - dyadicWordVal w := by field_simp [h2pos.ne']
    linarith

/-- Evaluation of `TauCeti.cantorFunction` at `cantorWordVal w`. -/
theorem cantorFunction_cantorWordVal {n : ℕ} (w : Fin n → Bool) :
    TauCeti.cantorFunction (cantorWordVal w) = dyadicWordVal w := by
  simpa using cantorFunction_cylinder_scale w le_rfl zero_le_one

/-- Evaluation of `TauCeti.cantorFunction` at `cantorWordVal w + ((3 : ℝ) ^ n)⁻¹`. -/
theorem cantorFunction_cantorWordVal_add_inv_pow {n : ℕ} (w : Fin n → Bool) :
    TauCeti.cantorFunction (cantorWordVal w + ((3 : ℝ) ^ n)⁻¹) =
      dyadicWordVal w + ((2 : ℝ) ^ n)⁻¹ := by
  simpa using cantorFunction_cylinder_scale w zero_le_one le_rfl

end CantorCylinderScaling

section BallMeasureFormula

private def appendBit {n : ℕ} (w : Fin n → Bool) (b : Bool) : Fin (n + 1) → Bool :=
  fun i ↦ if h : i.1 < n then w ⟨i.1, h⟩ else b

private lemma cantorPrefix_succ {N : ℕ} {ζ : ℝ} (hζ : ζ ∈ cantorSet) :
    cantorPrefix (n := N + 1) hζ =
      appendBit (cantorPrefix (n := N) hζ) (cantorSetEquivNatToBool ⟨ζ, hζ⟩ N) := by
  ext i; by_cases hi : i.1 < N
  · simp [appendBit, hi]
  · simp [appendBit, show i.1 = N by omega]

private lemma cantorWordVal_appendBit {N : ℕ} (w : Fin N → Bool) (b : Bool) :
    cantorWordVal (appendBit w b) =
      cantorWordVal w + if b then 2 * ((3 : ℝ) ^ (N + 1))⁻¹ else 0 := by
  rw [cantorWordVal_def, Fin.sum_univ_castSucc, cantorWordVal_def]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [appendBit, i.2]
  · simp only [appendBit, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
    cases b <;> simp [div_eq_mul_inv]

private lemma dyadicWordVal_appendBit {N : ℕ} (w : Fin N → Bool) (b : Bool) :
    dyadicWordVal (appendBit w b) =
      dyadicWordVal w + if b then ((2 : ℝ) ^ (N + 1))⁻¹ else 0 := by
  rw [dyadicWordVal_def, Fin.sum_univ_castSucc, dyadicWordVal_def]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [appendBit, i.2]
  · simp only [appendBit, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
    cases b <;> simp [div_eq_mul_inv]

private lemma cantorWordVal_one_sub_prefix {N : ℕ} {ζ : ℝ} (hζ : ζ ∈ cantorSet) :
    cantorWordVal (cantorPrefix (n := N) (one_sub_mem_cantorSet hζ)) +
      cantorWordVal (cantorPrefix (n := N) hζ) = 1 - ((3 : ℝ) ^ N)⁻¹ := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [cantorPrefix_succ (N := n) (one_sub_mem_cantorSet hζ), cantorPrefix_succ (N := n) hζ,
      cantorWordVal_appendBit, cantorWordVal_appendBit, add_add_add_comm, ih,
      cantorSetEquivNatToBool_one_sub hζ n]
    have hpow : ((3 : ℝ) ^ n)⁻¹ = 3 * ((3 : ℝ) ^ (n + 1))⁻¹ := by rw [pow_succ, mul_inv]; ring
    cases cantorSetEquivNatToBool ⟨ζ, hζ⟩ n <;> simp <;> linarith

/-- The inner sibling endpoint $x_e$ of the level-$(N + 1)$ ternary cylinder containing
$\zeta \in \mathcal{C}$ at distance $3^{-(N + 1)}$ across the middle-third gap. -/
@[expose]
noncomputable def cantorSiblingEndpoint (N : ℕ) {ζ : ℝ} (hζ : ζ ∈ cantorSet) : ℝ :=
  if cantorSetEquivNatToBool ⟨ζ, hζ⟩ N = false then
    cantorWordVal (cantorPrefix (n := N) hζ) + ((3 : ℝ) ^ (N + 1))⁻¹
  else
    cantorWordVal (cantorPrefix (n := N) hζ) + 2 * ((3 : ℝ) ^ (N + 1))⁻¹

/-- Definitional unfolding of `cantorSiblingEndpoint`. -/
lemma cantorSiblingEndpoint_def (N : ℕ) {ζ : ℝ} (hζ : ζ ∈ cantorSet) :
    cantorSiblingEndpoint N hζ =
      if cantorSetEquivNatToBool ⟨ζ, hζ⟩ N = false then
        cantorWordVal (cantorPrefix (n := N) hζ) + ((3 : ℝ) ^ (N + 1))⁻¹
      else
        cantorWordVal (cantorPrefix (n := N) hζ) + 2 * ((3 : ℝ) ^ (N + 1))⁻¹ := rfl

/-- Evaluation of `cantorSiblingEndpoint` when the $N$-th binary digit of $\zeta$ is `false`. -/
@[simp]
lemma cantorSiblingEndpoint_of_false {N : ℕ} {ζ : ℝ} (hζ : ζ ∈ cantorSet)
    (hd : cantorSetEquivNatToBool ⟨ζ, hζ⟩ N = false) :
    cantorSiblingEndpoint N hζ =
      cantorWordVal (cantorPrefix (n := N) hζ) + ((3 : ℝ) ^ (N + 1))⁻¹ := by
  simp [cantorSiblingEndpoint_def, hd]

/-- Evaluation of `cantorSiblingEndpoint` when the $N$-th binary digit of $\zeta$ is `true`. -/
@[simp]
lemma cantorSiblingEndpoint_of_true {N : ℕ} {ζ : ℝ} (hζ : ζ ∈ cantorSet)
    (hd : cantorSetEquivNatToBool ⟨ζ, hζ⟩ N = true) :
    cantorSiblingEndpoint N hζ =
      cantorWordVal (cantorPrefix (n := N) hζ) + 2 * ((3 : ℝ) ^ (N + 1))⁻¹ := by
  simp [cantorSiblingEndpoint_def, hd]

/-- The sibling endpoint `cantorSiblingEndpoint N hζ` belongs to `cantorSet`. -/
theorem cantorSiblingEndpoint_mem_cantorSet (N : ℕ) {ζ : ℝ} (hζ : ζ ∈ cantorSet) :
    cantorSiblingEndpoint N hζ ∈ cantorSet := by
  let w := cantorPrefix (n := N) hζ
  cases hd : cantorSetEquivNatToBool ⟨ζ, hζ⟩ N
  · rw [cantorSiblingEndpoint_of_false hζ hd, ← add_zero (cantorWordVal w)]
    simpa [cantorWordVal_appendBit] using
      cantorWordVal_add_inv_pow_mem_cantorSet (appendBit w false)
  · rw [cantorSiblingEndpoint_of_true hζ hd]
    simpa [cantorWordVal_appendBit] using cantorWordVal_mem_cantorSet (appendBit w true)

/-- The distance $|\zeta - x_e|$ from $\zeta \in \mathcal{C}$ to its level-$(N + 1)$ sibling
endpoint is at most $3^{-(N + 1)}$. -/
theorem abs_sub_cantorSiblingEndpoint_le (N : ℕ) {ζ : ℝ} (hζ : ζ ∈ cantorSet) :
    |ζ - cantorSiblingEndpoint N hζ| ≤ ((3 : ℝ) ^ (N + 1))⁻¹ := by
  have hmem := mem_cantorCylinder_cantorPrefix hζ (N + 1)
  rw [cantorPrefix_succ, cantorCylinder_def, cantorWordVal_appendBit, mem_Icc] at hmem
  cases hd : cantorSetEquivNatToBool ⟨ζ, hζ⟩ N
  · simp only [hd, Bool.false_eq_true, ↓reduceIte, add_zero] at hmem
    rw [cantorSiblingEndpoint_of_false hζ hd]
    exact abs_sub_le_iff.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  · simp only [hd, ↓reduceIte] at hmem
    rw [cantorSiblingEndpoint_of_true hζ hd]
    exact abs_sub_le_iff.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

/-- Reflection symmetry of `cantorSiblingEndpoint`:
`cantorSiblingEndpoint N (one_sub_mem_cantorSet hζ) = 1 - cantorSiblingEndpoint N hζ`. -/
theorem cantorSiblingEndpoint_one_sub (N : ℕ) {ζ : ℝ} (hζ : ζ ∈ cantorSet) :
    cantorSiblingEndpoint N (one_sub_mem_cantorSet hζ) = 1 - cantorSiblingEndpoint N hζ := by
  have hsum := cantorWordVal_one_sub_prefix (N := N) hζ
  have hpow : ((3 : ℝ) ^ N)⁻¹ = 3 * ((3 : ℝ) ^ (N + 1))⁻¹ := by rw [pow_succ, mul_inv]; ring
  cases hd : cantorSetEquivNatToBool ⟨ζ, hζ⟩ N
  · have hd' : cantorSetEquivNatToBool ⟨1 - ζ, one_sub_mem_cantorSet hζ⟩ N = true := by
      rw [cantorSetEquivNatToBool_one_sub hζ N, hd]; rfl
    rw [cantorSiblingEndpoint_of_true _ hd', cantorSiblingEndpoint_of_false hζ hd]; linarith
  · have hd' : cantorSetEquivNatToBool ⟨1 - ζ, one_sub_mem_cantorSet hζ⟩ N = false := by
      rw [cantorSetEquivNatToBool_one_sub hζ N, hd]; rfl
    rw [cantorSiblingEndpoint_of_false _ hd', cantorSiblingEndpoint_of_true hζ hd]; linarith

private lemma disjoint_Ioo_cantorWordVal_sub_inv_pow {N : ℕ} (w : Fin N → Bool) :
    Disjoint (Ioo (cantorWordVal w - ((3 : ℝ) ^ N)⁻¹) (cantorWordVal w)) cantorSet := by
  refine Set.disjoint_left.mpr fun y ⟨_, hy2⟩ hyc ↦ ?_
  by_cases hweq : cantorPrefix (n := N) hyc = w
  · have hym := mem_cantorCylinder_cantorPrefix hyc N
    rw [hweq, cantorCylinder_def, mem_Icc] at hym; linarith [hym.1]
  · have hsep := inv_three_pow_le_abs_sub_of_mem_cantorCylinder hweq
      (mem_cantorCylinder_cantorPrefix hyc N) (cantorWordVal_mem_cantorCylinder w)
    rw [abs_of_neg (sub_neg.mpr hy2), neg_sub] at hsep; linarith

private lemma disjoint_Ioo_cantorWordVal_add_inv_pow {N : ℕ} (w : Fin N → Bool) :
    Disjoint (Ioo (cantorWordVal w + ((3 : ℝ) ^ N)⁻¹)
      (cantorWordVal w + 2 * ((3 : ℝ) ^ N)⁻¹)) cantorSet := by
  refine Set.disjoint_left.mpr fun y ⟨hy1, _⟩ hyc ↦ ?_
  by_cases hweq : cantorPrefix (n := N) hyc = w
  · have hym := mem_cantorCylinder_cantorPrefix hyc N
    rw [hweq, cantorCylinder_def, mem_Icc] at hym; linarith [hym.2]
  · have hsep := inv_three_pow_le_abs_sub_of_mem_cantorCylinder hweq
      (mem_cantorCylinder_cantorPrefix hyc N) (cantorWordVal_add_mem_cantorCylinder w)
    rw [abs_of_pos (sub_pos.mpr hy1)] at hsep; linarith

private lemma disjoint_Ioo_cantorCylinder_middle {N : ℕ} (w : Fin N → Bool) :
    Disjoint (Ioo (cantorWordVal w + ((3 : ℝ) ^ (N + 1))⁻¹)
      (cantorWordVal w + 2 * ((3 : ℝ) ^ (N + 1))⁻¹)) cantorSet := by
  refine Set.disjoint_left.mpr fun y ⟨hy1, hy2⟩ hyc ↦ ?_
  have hpow : ((3 : ℝ) ^ N)⁻¹ = 3 * ((3 : ℝ) ^ (N + 1))⁻¹ := by rw [pow_succ, mul_inv]; ring
  have hweq : cantorPrefix (n := N) hyc = w := by
    by_contra hne
    have hsep := inv_three_pow_le_abs_sub_of_mem_cantorCylinder hne
      (mem_cantorCylinder_cantorPrefix hyc N) (cantorWordVal_mem_cantorCylinder w)
    have hpos : 0 < ((3 : ℝ) ^ (N + 1))⁻¹ := by positivity
    rw [abs_of_pos (by linarith)] at hsep; linarith
  have hym := mem_cantorCylinder_cantorPrefix hyc (N + 1)
  rw [cantorPrefix_succ, hweq, cantorCylinder_def, cantorWordVal_appendBit, mem_Icc] at hym
  cases hd : cantorSetEquivNatToBool ⟨y, hyc⟩ N <;>
    simp only [hd, Bool.false_eq_true, ↓reduceIte, add_zero] at hym <;> linarith [hym.1, hym.2]

private lemma cantorSet_inter_ball_eq_of_one_sub {ζ r₁ r₂ : ℝ}
    (h : cantorSet ∩ Metric.ball (1 - ζ) r₁ = cantorSet ∩ Metric.ball (1 - ζ) r₂) :
    cantorSet ∩ Metric.ball ζ r₁ = cantorSet ∩ Metric.ball ζ r₂ := by
  ext y; have hy := Set.ext_iff.mp h (1 - y)
  simp only [mem_inter_iff, Metric.mem_ball, Real.dist_eq,
    show (1 - y) - (1 - ζ) = -(y - ζ) by ring, abs_neg] at hy ⊢
  exact ⟨fun ⟨hyc, hyb⟩ ↦ ⟨hyc, (hy.mp ⟨one_sub_mem_cantorSet hyc, hyb⟩).2⟩,
    fun ⟨hyc, hyb⟩ ↦ ⟨hyc, (hy.mpr ⟨one_sub_mem_cantorSet hyc, hyb⟩).2⟩⟩

private lemma abs_one_sub_sub_sibling {N : ℕ} {ζ : ℝ} (hζ : ζ ∈ cantorSet) :
    |(1 - ζ) - cantorSiblingEndpoint N (one_sub_mem_cantorSet hζ)| =
      |ζ - cantorSiblingEndpoint N hζ| := by
  rw [cantorSiblingEndpoint_one_sub N hζ,
    show 1 - ζ - (1 - cantorSiblingEndpoint N hζ) = -(ζ - cantorSiblingEndpoint N hζ) by ring,
    abs_neg]

private lemma digit_one_sub_eq_false {N : ℕ} {ζ : ℝ} (hζ : ζ ∈ cantorSet)
    (hd : cantorSetEquivNatToBool ⟨ζ, hζ⟩ N = true) :
    cantorSetEquivNatToBool ⟨1 - ζ, one_sub_mem_cantorSet hζ⟩ N = false := by
  rw [cantorSetEquivNatToBool_one_sub hζ N, hd]; rfl

private lemma cantorSet_inter_ball_eq_false_le {N : ℕ} {ζ r : ℝ} (hζ : ζ ∈ cantorSet)
    (hd : cantorSetEquivNatToBool ⟨ζ, hζ⟩ N = false)
    (hr_gt : ((3 : ℝ) ^ (N + 1))⁻¹ < r) (hr_lt : r < ((3 : ℝ) ^ N)⁻¹)
    (hle : r - ((3 : ℝ) ^ (N + 1))⁻¹ - |ζ - cantorSiblingEndpoint N hζ| ≤ 0) :
    cantorSet ∩ Metric.ball ζ r =
      cantorSet ∩ Set.Icc (cantorWordVal (cantorPrefix (n := N) hζ))
        (cantorWordVal (cantorPrefix (n := N) hζ) + ((3 : ℝ) ^ (N + 1))⁻¹) := by
  have hζ_cyl := mem_cantorCylinder_cantorPrefix hζ (N + 1)
  rw [cantorPrefix_succ, hd, cantorCylinder_def, cantorWordVal_appendBit, mem_Icc] at hζ_cyl
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hζ_cyl
  have habs : |ζ - cantorSiblingEndpoint N hζ| =
      cantorWordVal (cantorPrefix (n := N) hζ) + ((3 : ℝ) ^ (N + 1))⁻¹ - ζ := by
    rw [cantorSiblingEndpoint_of_false hζ hd, abs_of_nonpos (sub_nonpos.mpr hζ_cyl.2), neg_sub]
  ext y; simp only [mem_inter_iff, Metric.mem_ball, Real.dist_eq, mem_Icc]
  refine ⟨fun ⟨hyc, hyb⟩ ↦ ⟨hyc, ?_, ?_⟩, fun ⟨hyc, _, _⟩ ↦ ⟨hyc, ?_⟩⟩
  · by_contra! hlt
    exact Set.disjoint_left.mp (disjoint_Ioo_cantorWordVal_sub_inv_pow (cantorPrefix (n := N) hζ))
      ⟨by linarith [(abs_lt.mp hyb).1, hζ_cyl.1], hlt⟩ hyc
  · by_contra! hgt
    exact Set.disjoint_left.mp (disjoint_Ioo_cantorCylinder_middle (cantorPrefix (n := N) hζ))
      ⟨hgt, by linarith [(abs_lt.mp hyb).2]⟩ hyc
  · exact abs_lt.mpr ⟨by linarith [hζ_cyl.2], by linarith [hζ_cyl.1]⟩

private lemma cantorSet_inter_ball_eq_false_gt {N : ℕ} {ζ r : ℝ} (hζ : ζ ∈ cantorSet)
    (hd : cantorSetEquivNatToBool ⟨ζ, hζ⟩ N = false) (hr_lt : r < ((3 : ℝ) ^ N)⁻¹)
    (hgt : ((3 : ℝ) ^ (N + 1))⁻¹ <
      r - ((3 : ℝ) ^ (N + 1))⁻¹ - |ζ - cantorSiblingEndpoint N hζ|) :
    cantorSet ∩ Metric.ball ζ r =
      cantorSet ∩ cantorCylinder (cantorPrefix (n := N) hζ) := by
  have hζ_cyl := mem_cantorCylinder_cantorPrefix hζ (N + 1)
  rw [cantorPrefix_succ, hd, cantorCylinder_def, cantorWordVal_appendBit, mem_Icc] at hζ_cyl
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hζ_cyl
  have habs : |ζ - cantorSiblingEndpoint N hζ| =
      cantorWordVal (cantorPrefix (n := N) hζ) + ((3 : ℝ) ^ (N + 1))⁻¹ - ζ := by
    rw [cantorSiblingEndpoint_of_false hζ hd, abs_of_nonpos (sub_nonpos.mpr hζ_cyl.2), neg_sub]
  have hpow : ((3 : ℝ) ^ N)⁻¹ = 3 * ((3 : ℝ) ^ (N + 1))⁻¹ := by rw [pow_succ, mul_inv]; ring
  have hr2 : 2 * ((3 : ℝ) ^ (N + 1))⁻¹ < r := by
    linarith [abs_nonneg (ζ - cantorSiblingEndpoint N hζ)]
  ext y; simp only [mem_inter_iff, Metric.mem_ball, Real.dist_eq, cantorCylinder_def, mem_Icc]
  refine ⟨fun ⟨hyc, hyb⟩ ↦ ⟨hyc, ?_, ?_⟩, fun ⟨hyc, _, _⟩ ↦ ⟨hyc, ?_⟩⟩
  · by_contra! hlt
    exact Set.disjoint_left.mp (disjoint_Ioo_cantorWordVal_sub_inv_pow (cantorPrefix (n := N) hζ))
      ⟨by linarith [(abs_lt.mp hyb).1, hζ_cyl.1], hlt⟩ hyc
  · by_contra! hgt'
    have hpos : 0 < ((3 : ℝ) ^ (N + 1))⁻¹ := by positivity
    exact Set.disjoint_left.mp
      (disjoint_Ioo_cantorWordVal_add_inv_pow (cantorPrefix (n := N) hζ))
      ⟨hgt', by linarith [(abs_lt.mp hyb).2, hζ_cyl.2]⟩ hyc
  · exact abs_lt.mpr ⟨by linarith [hζ_cyl.2], by linarith⟩

/-- If `r₁, r₂ ∈ (3^{-(N+1)}, 3^{-N})` both give nonpositive excess
`r_i - 3^{-(N+1)} - |ζ - x_e| ≤ 0`, then `cantorSet ∩ Metric.ball ζ r₁` equals
`cantorSet ∩ Metric.ball ζ r₂`. -/
theorem cantorSet_inter_ball_eq_of_excess_le {N : ℕ} {ζ r₁ r₂ : ℝ} (hζ : ζ ∈ cantorSet)
    (hr₁_gt : ((3 : ℝ) ^ (N + 1))⁻¹ < r₁) (hr₁_lt : r₁ < ((3 : ℝ) ^ N)⁻¹)
    (hr₂_gt : ((3 : ℝ) ^ (N + 1))⁻¹ < r₂) (hr₂_lt : r₂ < ((3 : ℝ) ^ N)⁻¹)
    (hle₁ : r₁ - ((3 : ℝ) ^ (N + 1))⁻¹ - |ζ - cantorSiblingEndpoint N hζ| ≤ 0)
    (hle₂ : r₂ - ((3 : ℝ) ^ (N + 1))⁻¹ - |ζ - cantorSiblingEndpoint N hζ| ≤ 0) :
    cantorSet ∩ Metric.ball ζ r₁ = cantorSet ∩ Metric.ball ζ r₂ := by
  cases hd : cantorSetEquivNatToBool ⟨ζ, hζ⟩ N
  · exact (cantorSet_inter_ball_eq_false_le hζ hd hr₁_gt hr₁_lt hle₁).trans
      (cantorSet_inter_ball_eq_false_le hζ hd hr₂_gt hr₂_lt hle₂).symm
  · refine cantorSet_inter_ball_eq_of_one_sub ?_
    exact (cantorSet_inter_ball_eq_false_le (one_sub_mem_cantorSet hζ)
        (digit_one_sub_eq_false hζ hd) hr₁_gt hr₁_lt (by rwa [abs_one_sub_sub_sibling hζ])).trans
      (cantorSet_inter_ball_eq_false_le (one_sub_mem_cantorSet hζ)
        (digit_one_sub_eq_false hζ hd) hr₂_gt hr₂_lt
        (by rwa [abs_one_sub_sub_sibling hζ])).symm

/-- If `r₁, r₂ < 3^{-N}` both give excess strictly above `3^{-(N+1)}`, then
`cantorSet ∩ Metric.ball ζ r₁` equals `cantorSet ∩ Metric.ball ζ r₂`. -/
theorem cantorSet_inter_ball_eq_of_excess_gt {N : ℕ} {ζ r₁ r₂ : ℝ} (hζ : ζ ∈ cantorSet)
    (hr₁_lt : r₁ < ((3 : ℝ) ^ N)⁻¹) (hr₂_lt : r₂ < ((3 : ℝ) ^ N)⁻¹)
    (hgt₁ : ((3 : ℝ) ^ (N + 1))⁻¹ <
      r₁ - ((3 : ℝ) ^ (N + 1))⁻¹ - |ζ - cantorSiblingEndpoint N hζ|)
    (hgt₂ : ((3 : ℝ) ^ (N + 1))⁻¹ <
      r₂ - ((3 : ℝ) ^ (N + 1))⁻¹ - |ζ - cantorSiblingEndpoint N hζ|) :
    cantorSet ∩ Metric.ball ζ r₁ = cantorSet ∩ Metric.ball ζ r₂ := by
  cases hd : cantorSetEquivNatToBool ⟨ζ, hζ⟩ N
  · exact (cantorSet_inter_ball_eq_false_gt hζ hd hr₁_lt hgt₁).trans
      (cantorSet_inter_ball_eq_false_gt hζ hd hr₂_lt hgt₂).symm
  · refine cantorSet_inter_ball_eq_of_one_sub ?_
    exact (cantorSet_inter_ball_eq_false_gt (one_sub_mem_cantorSet hζ)
        (digit_one_sub_eq_false hζ hd) hr₁_lt (by rwa [abs_one_sub_sub_sibling hζ])).trans
      (cantorSet_inter_ball_eq_false_gt (one_sub_mem_cantorSet hζ)
        (digit_one_sub_eq_false hζ hd) hr₂_lt (by rwa [abs_one_sub_sub_sibling hζ])).symm

private lemma ball_eq_cantorFunction_of_false {N : ℕ} {ζ r : ℝ} (hζ : ζ ∈ cantorSet)
    (hd : cantorSetEquivNatToBool ⟨ζ, hζ⟩ N = false)
    (hr_lo : ((3 : ℝ) ^ (N + 1))⁻¹ ≤ r) (hr_hi : r < ((3 : ℝ) ^ N)⁻¹) :
    cantorBernoulliMeasure.real (Metric.ball ζ r) =
      ((2 : ℝ) ^ (N + 1))⁻¹ * (1 + TauCeti.cantorFunction ((3 : ℝ) ^ (N + 1) *
        (r - ((3 : ℝ) ^ (N + 1))⁻¹ - |ζ - cantorSiblingEndpoint N hζ|))) := by
  let w := cantorPrefix (n := N) hζ
  let a := cantorWordVal w
  let sN := ((3 : ℝ) ^ (N + 1))⁻¹
  have hζ_cyl := mem_cantorCylinder_cantorPrefix hζ (N + 1)
  rw [cantorPrefix_succ, hd, cantorCylinder_def, cantorWordVal_appendBit, mem_Icc] at hζ_cyl
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hζ_cyl
  have habs : |ζ - cantorSiblingEndpoint N hζ| = a + sN - ζ := by
    rw [cantorSiblingEndpoint_of_false hζ hd, abs_of_nonpos (sub_nonpos.mpr hζ_cyl.2), neg_sub]
  have hleft : TauCeti.cantorFunction (ζ - r) = dyadicWordVal w := by
    have hdisj : Disjoint (Ioo (ζ - r) a) cantorSet :=
      (disjoint_Ioo_cantorWordVal_sub_inv_pow w).mono_left
        (Ioo_subset_Ioo (by linarith [hζ_cyl.1]) le_rfl)
    rw [cantorFunction_eq_of_Ioo_disjoint (by linarith [hζ_cyl.2]) hdisj]
    exact cantorFunction_cantorWordVal w
  have hpow : ((3 : ℝ) ^ N)⁻¹ = 3 * sN := by dsimp only [sN]; rw [pow_succ, mul_inv]; ring
  have hpow2 : ((2 : ℝ) ^ N)⁻¹ = 2 * ((2 : ℝ) ^ (N + 1))⁻¹ := by rw [pow_succ, mul_inv]; ring
  let δ : ℝ := r - sN - |ζ - cantorSiblingEndpoint N hζ|
  have hζr : ζ + r = a + 2 * sN + δ := by dsimp only [δ]; rw [habs]; ring
  rw [cantorBernoulliMeasureReal_ball_eq (lt_of_lt_of_le (by positivity) hr_lo), hleft]
  change TauCeti.cantorFunction (ζ + r) - dyadicWordVal w =
    ((2 : ℝ) ^ (N + 1))⁻¹ * (1 + TauCeti.cantorFunction ((3 : ℝ) ^ (N + 1) * δ))
  by_cases hδ0 : δ ≤ 0
  · have hdisj : Disjoint (Ioo (a + sN) (ζ + r)) cantorSet :=
      (disjoint_Ioo_cantorCylinder_middle w).mono_left (Ioo_subset_Ioo le_rfl (by linarith))
    have hright : TauCeti.cantorFunction (ζ + r) = dyadicWordVal w + ((2 : ℝ) ^ (N + 1))⁻¹ := by
      rw [← cantorFunction_eq_of_Ioo_disjoint (by linarith [hζ_cyl.1]) hdisj]
      simpa [cantorWordVal_appendBit, dyadicWordVal_appendBit] using
        cantorFunction_cantorWordVal_add_inv_pow (appendBit w false)
    rw [hright, TauCeti.cantorFunction_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hδ0)]; ring
  · push Not at hδ0
    by_cases hδ1 : δ ≤ sN
    · have hu1 : (3 : ℝ) ^ (N + 1) * δ ≤ 1 :=
        (mul_le_mul_of_nonneg_left hδ1 (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))
      have harg_eq : ζ + r = cantorWordVal (appendBit w true) +
          ((3 : ℝ) ^ (N + 1))⁻¹ * ((3 : ℝ) ^ (N + 1) * δ) := by
        rw [cantorWordVal_appendBit]; simp only [↓reduceIte]
        rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]; exact hζr
      have hright := cantorFunction_cylinder_scale (appendBit w true)
        (mul_nonneg (by positivity) hδ0.le) hu1
      rw [← harg_eq, dyadicWordVal_appendBit] at hright
      simp only [↓reduceIte] at hright; rw [hright]; ring
    · push Not at hδ1
      have harg : 1 ≤ (3 : ℝ) ^ (N + 1) * δ :=
        (mul_inv_cancel₀ (by positivity)).symm.le.trans
          (mul_le_mul_of_nonneg_left hδ1.le (by positivity))
      have hsN : 0 < sN := by positivity
      have hdisj : Disjoint (Ioo (a + ((3 : ℝ) ^ N)⁻¹) (ζ + r)) cantorSet :=
        (disjoint_Ioo_cantorWordVal_add_inv_pow w).mono_left
          (Ioo_subset_Ioo le_rfl (by linarith [hζ_cyl.2, hr_hi, hpow]))
      have hright : TauCeti.cantorFunction (ζ + r) = dyadicWordVal w + ((2 : ℝ) ^ N)⁻¹ := by
        rw [← cantorFunction_eq_of_Ioo_disjoint (by linarith [hζr, hpow]) hdisj]
        exact cantorFunction_cantorWordVal_add_inv_pow w
      rw [hright, TauCeti.cantorFunction_of_one_le harg, hpow2]; ring

/-- **Exact Cantor--Bernoulli ball measure formula**: for $\zeta \in \mathcal{C}$ and
$3^{-(N+1)} \le r < 3^{-N}$,
$$\mu_C(B_r(\zeta)) = \frac{1}{2^{N+1}} \left(1 + C\!\left(3^{N+1} \left(r - \frac{1}{3^{N+1}}
  - |\zeta - x_e|\right)\right)\right).$$ -/
theorem cantorBernoulliMeasureReal_ball_eq_cantorFunction {ζ r : ℝ} (hζ : ζ ∈ cantorSet)
    {N : ℕ} (hr_lo : ((3 : ℝ) ^ (N + 1))⁻¹ ≤ r) (hr_hi : r < ((3 : ℝ) ^ N)⁻¹) :
    cantorBernoulliMeasure.real (Metric.ball ζ r) =
      ((2 : ℝ) ^ (N + 1))⁻¹ * (1 + TauCeti.cantorFunction ((3 : ℝ) ^ (N + 1) *
        (r - ((3 : ℝ) ^ (N + 1))⁻¹ - |ζ - cantorSiblingEndpoint N hζ|))) := by
  cases hd : cantorSetEquivNatToBool ⟨ζ, hζ⟩ N
  · exact ball_eq_cantorFunction_of_false hζ hd hr_lo hr_hi
  · rw [← cantorBernoulliMeasureReal_ball_one_sub,
      ball_eq_cantorFunction_of_false (one_sub_mem_cantorSet hζ)
        (digit_one_sub_eq_false hζ hd) hr_lo hr_hi, abs_one_sub_sub_sibling hζ]

/-- At ternary radius $r = 3^{-(N + 1)}$ around any $\zeta \in \mathcal{C}$,
$\mu_C(B_{3^{-(N + 1)}}(\zeta)) = 2^{-(N + 1)}$. -/
theorem cantorBernoulliMeasureReal_ball_inv_three_pow {ζ : ℝ} (hζ : ζ ∈ cantorSet) (N : ℕ) :
    cantorBernoulliMeasure.real (Metric.ball ζ (((3 : ℝ) ^ (N + 1))⁻¹)) =
      ((2 : ℝ) ^ (N + 1))⁻¹ := by
  have hr_hi : ((3 : ℝ) ^ (N + 1))⁻¹ < ((3 : ℝ) ^ N)⁻¹ :=
    inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self N))
  rw [cantorBernoulliMeasureReal_ball_eq_cantorFunction hζ le_rfl hr_hi, sub_self, zero_sub,
    mul_neg, TauCeti.cantorFunction_of_nonpos
      (neg_nonpos.mpr (mul_nonneg (by positivity) (abs_nonneg _))), add_zero, mul_one]

/-- Two-sided ball measure bounds for $\zeta \in \mathcal{C}$ and $3^{-(N + 1)} \le r < 3^{-N}$:
$2^{-(N + 1)} \le \mu_C(B_r(\zeta)) \le 2^{-N}$. -/
theorem cantorBernoulliMeasureReal_ball_bounds {ζ r : ℝ} (hζ : ζ ∈ cantorSet) {N : ℕ}
    (hr_lo : ((3 : ℝ) ^ (N + 1))⁻¹ ≤ r) (hr_hi : r < ((3 : ℝ) ^ N)⁻¹) :
    ((2 : ℝ) ^ (N + 1))⁻¹ ≤ cantorBernoulliMeasure.real (Metric.ball ζ r) ∧
      cantorBernoulliMeasure.real (Metric.ball ζ r) ≤ ((2 : ℝ) ^ N)⁻¹ := by
  rw [cantorBernoulliMeasureReal_ball_eq_cantorFunction hζ hr_lo hr_hi]
  set c := TauCeti.cantorFunction ((3 : ℝ) ^ (N + 1) *
    (r - ((3 : ℝ) ^ (N + 1))⁻¹ - |ζ - cantorSiblingEndpoint N hζ|))
  have h0 : 0 ≤ c := TauCeti.cantorFunction_nonneg _
  have h1 : c ≤ 1 := TauCeti.cantorFunction_le_one _
  have hpow : ((2 : ℝ) ^ (N + 1))⁻¹ * 2 = ((2 : ℝ) ^ N)⁻¹ := by rw [pow_succ, mul_inv]; ring
  have h2inv : (0 : ℝ) ≤ ((2 : ℝ) ^ (N + 1))⁻¹ := by positivity
  exact ⟨(mul_one _).symm.trans_le
      (mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ 1 + c) h2inv),
    (mul_le_mul_of_nonneg_left (by linarith : 1 + c ≤ 2) h2inv).trans_eq hpow⟩

/-- For any $\zeta \in \mathcal{C}$, `cantorBernoulliMeasure.real (Metric.ball ζ 1) = 1`. -/
theorem cantorBernoulliMeasureReal_ball_one {ζ : ℝ} (hζ : ζ ∈ cantorSet) :
    cantorBernoulliMeasure.real (Metric.ball ζ 1) = 1 := by
  have hI := cantorSet_subset_unitInterval hζ
  rw [cantorBernoulliMeasureReal_ball_eq one_pos,
    TauCeti.cantorFunction_of_one_le (by linarith [hI.1]),
    TauCeti.cantorFunction_of_nonpos (by linarith [hI.2]), sub_zero]

/-- For every $\zeta \in \mathcal{C}$ and $0 < r$, `cantorBernoulliMeasure.real (Metric.ball ζ r)`
is strictly positive. -/
theorem cantorBernoulliMeasureReal_ball_pos {ζ r : ℝ} (hζ : ζ ∈ cantorSet) (hr : 0 < r) :
    0 < cantorBernoulliMeasure.real (Metric.ball ζ r) := by
  by_cases hr1 : r ≤ 1
  · exact (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (Real.rpow_pos_of_pos hr cantorDim)).trans_le
      (cantorMeasureReal_ball_lower_bound hζ hr (by linarith))
  · push Not at hr1
    have hle : cantorBernoulliMeasure.real (Metric.ball ζ 1) ≤
        cantorBernoulliMeasure.real (Metric.ball ζ r) := by
      rw [Measure.real, Measure.real, cantorBernoulliMeasure_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Metric.ball_subset_ball hr1.le))
    rw [cantorBernoulliMeasureReal_ball_one hζ] at hle; linarith

/-- Exact $b = 1/3$ self-similarity at $\zeta = 0$ for every $0 < r \le 1$:
$\mu_C(B_{r/3}(0)) / \mu_C(B_r(0)) = 1/2 = (1/3)^{\dim_H \mathcal{C}}$. -/
theorem cantorBernoulliMeasureReal_ball_zero_div_three {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    cantorBernoulliMeasure.real (Metric.ball (0 : ℝ) (r / 3)) /
        cantorBernoulliMeasure.real (Metric.ball (0 : ℝ) r) = 1 / 2 ∧
      cantorBernoulliMeasure.real (Metric.ball (0 : ℝ) (r / 3)) /
        cantorBernoulliMeasure.real (Metric.ball (0 : ℝ) r) = (1 / 3 : ℝ) ^ cantorDim := by
  have hpos := cantorBernoulliMeasureReal_ball_pos zero_mem_cantorSet hr0
  have hm_r : cantorBernoulliMeasure.real (Metric.ball (0 : ℝ) r) = TauCeti.cantorFunction r := by
    rw [cantorBernoulliMeasureReal_ball_eq hr0, zero_add, zero_sub,
      TauCeti.cantorFunction_of_nonpos (neg_nonpos.mpr hr0.le), sub_zero]
  have hm_r3 : cantorBernoulliMeasure.real (Metric.ball (0 : ℝ) (r / 3)) =
      (1 / 2 : ℝ) * TauCeti.cantorFunction r := by
    rw [cantorBernoulliMeasureReal_ball_eq (div_pos hr0 (by norm_num)), zero_add, zero_sub,
      TauCeti.cantorFunction_of_nonpos (neg_nonpos.mpr (div_nonneg hr0.le (by norm_num))), sub_zero]
    let w0 : Fin 1 → Bool := fun _ ↦ false
    have hsc := cantorFunction_cylinder_scale w0 hr0.le hr1
    have hw0 : cantorWordVal w0 = 0 := by simp [cantorWordVal_def, w0]
    have hdw0 : dyadicWordVal w0 = 0 := by simp [dyadicWordVal_def, w0]
    rw [hw0, hdw0, zero_add, zero_add, pow_one, pow_one] at hsc; rw [div_eq_inv_mul, hsc, one_div]
  have hhalf : cantorBernoulliMeasure.real (Metric.ball (0 : ℝ) (r / 3)) /
      cantorBernoulliMeasure.real (Metric.ball (0 : ℝ) r) = 1 / 2 := by
    have hne : TauCeti.cantorFunction r ≠ 0 := by rw [← hm_r]; exact hpos.ne'
    rw [hm_r3, hm_r]; field_simp [hne]
  exact ⟨hhalf, hhalf.trans
    (by rw [one_div, one_div, Real.inv_rpow (by norm_num), three_rpow_cantorDim])⟩

/-- Exact $b = 1/3$ self-similarity for every $\zeta \in \mathcal{C}$ at every ternary radius
$r = 3^{-k}$: $\mu_C(B_{3^{-1} \cdot 3^{-k}}(\zeta)) / \mu_C(B_{3^{-k}}(\zeta)) = 1/2$. -/
theorem cantorBernoulliMeasureReal_ball_div_three_eq_half_of_inv_three_pow
    {ζ : ℝ} (hζ : ζ ∈ cantorSet) (k : ℕ) :
    cantorBernoulliMeasure.real (Metric.ball ζ ((3⁻¹ : ℝ) * ((3 : ℝ) ^ k)⁻¹)) /
        cantorBernoulliMeasure.real (Metric.ball ζ (((3 : ℝ) ^ k)⁻¹)) = 1 / 2 := by
  have hmul : (3⁻¹ : ℝ) * ((3 : ℝ) ^ k)⁻¹ = ((3 : ℝ) ^ (k + 1))⁻¹ := by rw [pow_succ', mul_inv]
  rw [hmul, cantorBernoulliMeasureReal_ball_inv_three_pow hζ k]
  cases k with
  | zero => rw [pow_zero, inv_one, cantorBernoulliMeasureReal_ball_one hζ, pow_one]; norm_num
  | succ m =>
    rw [cantorBernoulliMeasureReal_ball_inv_three_pow hζ m, pow_succ (2 : ℝ) (m + 1), mul_inv]
    have h2 : ((2 : ℝ) ^ (m + 1))⁻¹ ≠ 0 := by positivity
    field_simp [h2]

end BallMeasureFormula

end

end Papers.arxiv_2411_14297
