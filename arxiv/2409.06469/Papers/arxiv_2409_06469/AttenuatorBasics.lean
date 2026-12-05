module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Salzmann, "Quantitative Quantum Zeno
   and Strong Damping Limits in Strong Topology", arXiv:2409.06469 (v1),
   https://arxiv.org/abs/2409.06469v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.PartialTrace
public import Papers.arxiv_2409_06469.CoherentState

import Mathlib.Data.Nat.Choose.Sum

/-!
# Bosonic Quantum Limited Attenuator Channel, Stinespring Dilation, and Kraus Sum

This module formalizes the Kraus operators, trace-norm Kraus decomposition, Stinespring isometry
dilation and its uniqueness up to an environment linear isometry, coherent-state uniqueness,
multiplicative semigroup law, and lack of uniform continuity in `η` of the single-mode bosonic
quantum limited attenuator channel studied in Robert Salzmann,
*Quantitative Quantum Zeno and Strong Damping Limits in Strong Topology* (`arXiv:2409.06469v1`),
stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- `Papers.arxiv_2409_06469.attenuatorKraus`,
  `Papers.arxiv_2409_06469.hasSum_adjoint_comp_attenuatorKraus_apply`:
  Kraus operators `K_l(η)` and strong operator convergence `∑_l K_l(η)^* K_l(η) ψ = ψ`.
- `Papers.arxiv_2409_06469.attenuatorChannel`, `Papers.arxiv_2409_06469.hasSum_attenuatorKraus`,
  `Papers.arxiv_2409_06469.isTraceClassCPTP_attenuatorChannel`,
  `Papers.arxiv_2409_06469.attenuatorChannel_coherentState`,
  `Papers.arxiv_2409_06469.existsUnique_attenuatorChannel`:
  trace-norm Kraus channel `Φ_η`, complete positivity and trace preservation, coherent-state action
  `Φ_η(|α⟩⟨α|) = |η α⟩⟨η α|`, and uniqueness.
- `Papers.arxiv_2409_06469.attenuatorStinespring`,
  `Papers.arxiv_2409_06469.attenuatorStinespring_coherentVec`,
  `Papers.arxiv_2409_06469.partialTraceSnd_attenuatorStinespring`,
  `Papers.arxiv_2409_06469.exists_tmul_of_partialTraceSnd_eq_rankOne`,
  `Papers.arxiv_2409_06469.existsUnique_envIsometry_attenuatorStinespring_of_coherentState`,
  `Papers.arxiv_2409_06469.existsUnique_envIsometry_attenuatorStinespring`,
  `existsUnique_envIsometry_attenuatorStinespring_of_norm_eq_one_of_coherentState`,
  `Papers.arxiv_2409_06469.existsUnique_envIsometry_attenuatorStinespring_of_norm_eq_one`:
  pure-state partial-trace factorization, canonical Stinespring dilation `V_η`, and uniqueness up
  to a unique environment linear isometry for `‖η‖ < 1` and `‖η‖ = 1` (in
  `Papers.arxiv_2409_06469`).
- `Papers.arxiv_2409_06469.attenuatorChannel_mul`,
  `Papers.arxiv_2409_06469.norm_attenuatorChannel_sub_eq_two`:
  semigroup law `Φ_{η₁ η₂} = Φ_{η₁} ∘ Φ_{η₂}` and exact diamond/trace-norm jump
  `‖Φ_{η₁} - Φ_{η₂}‖ = 2` for `η₁ ≠ η₂`.

## Source correspondence

- `General_Bino_Formel_and_Application.tex` (, Lemma 5.4
  , `\eqref{eq:AttStinespring}`):
  `attenuatorKraus`, `attenuatorChannel` (`\eqref{eq:CoherentAtt}`), `attenuatorStinespring`
  (`\eqref{eq:AttStinespring}`), `isTraceClassCPTP_attenuatorChannel`,
  `attenuatorChannel_coherentState`, `existsUnique_attenuatorChannel`,
  `exists_tmul_of_partialTraceSnd_eq_rankOne`,
  `existsUnique_envIsometry_attenuatorStinespring_of_coherentState`,
  `existsUnique_envIsometry_attenuatorStinespring`,
  `existsUnique_envIsometry_attenuatorStinespring_of_norm_eq_one_of_coherentState`,
  `existsUnique_envIsometry_attenuatorStinespring_of_norm_eq_one`,
  `attenuatorChannel_mul` (`\eqref{eq:AttSemigroup}`), `hasSum_attenuatorKraus`
  (`\eqref{eq:AttKraus}`), and `norm_attenuatorChannel_sub_eq_two`
  (`\eqref{eq:AttNotUniformCont}`).
-/

public section
noncomputable section

open ContinuousLinearMap Filter InnerProductSpace Set Topology PaperLib.OperatorIdeal
open scoped ENNReal InnerProductSpace NNReal TensorProduct Topology lp

namespace Papers.arxiv_2409_06469

universe u

private lemma memℓp_two_iff_summable_norm_sq (f : ℕ → ℂ) :
    Memℓp f 2 ↔ Summable fun n : ℕ ↦ ‖f n‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]; simp

private def antidiagonalEquiv : (Σ k : ℕ, Finset.range (k + 1)) ≃ ℕ × ℕ where
  toFun p := (p.2.1, p.1 - p.2.1)
  invFun q := ⟨q.1 + q.2, ⟨q.1, Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_add_right q.1 q.2))⟩⟩
  left_inv p := by
    rcases p with ⟨k, ⟨m, hm⟩⟩
    ext <;> simp [Nat.add_sub_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))]
  right_inv q := by rcases q with ⟨a, b⟩; ext <;> simp

private lemma isPositive_of_tendsto {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} {l : Filter ι} [l.NeBot] {S : ι → H →L[ℂ] H} {T : H →L[ℂ] H}
    (hS_tend : Tendsto S l (𝓝 T)) (hS_pos : ∀ᶠ n in l, (S n).IsPositive) :
    T.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have hin : Tendsto (fun n ↦ ⟪S n x, x⟫_ℂ) l (𝓝 ⟪T x, x⟫_ℂ) :=
    (((ContinuousLinearMap.apply ℂ H x).continuous.tendsto T).comp hS_tend).inner
      tendsto_const_nhds
  have hre : Tendsto (fun n ↦ RCLike.re ⟪S n x, x⟫_ℂ) l (𝓝 (RCLike.re ⟪T x, x⟫_ℂ)) :=
    Complex.continuous_re.continuousAt.tendsto.comp hin
  refine ⟨tendsto_nhds_unique (Complex.continuous_ofReal.continuousAt.tendsto.comp hre) ?_,
    ge_of_tendsto hre (hS_pos.mono fun n hn ↦
      ((ContinuousLinearMap.isPositive_iff_complex _).1 hn x).2)⟩
  exact hin.congr' (hS_pos.mono fun n hn ↦
    (((ContinuousLinearMap.isPositive_iff_complex _).1 hn x).1).symm)

section AttenuatorChannel

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma choose_mul_pow_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n l : ℕ) :
    ((n + l).choose n : ℝ) * (1 - x) ^ l * x ^ n ≤ 1 := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.2 hx1
  have hbinom : ∑ k ∈ Finset.range (n + l + 1),
      ((n + l).choose k : ℝ) * x ^ k * (1 - x) ^ (n + l - k) = 1 := by
    have h := add_pow x (1 - x) (n + l)
    rw [show x + (1 - x) = 1 by ring, one_pow] at h
    exact (Finset.sum_congr rfl fun k _ ↦ by ring).trans h.symm
  calc ((n + l).choose n : ℝ) * (1 - x) ^ l * x ^ n
      = ((n + l).choose n : ℝ) * x ^ n * (1 - x) ^ (n + l - n) := by
          rw [Nat.add_sub_cancel_left]; ring
    _ ≤ ∑ k ∈ Finset.range (n + l + 1),
          ((n + l).choose k : ℝ) * x ^ k * (1 - x) ^ (n + l - k) :=
        Finset.single_le_sum
          (f := fun k ↦ ((n + l).choose k : ℝ) * x ^ k * (1 - x) ^ (n + l - k))
          (fun _ _ ↦ by positivity) (Finset.mem_range.2 (by omega))
    _ = 1 := hbinom

private lemma attenuatorKraus_coeff_norm_sq {η : ℂ} (hη : ‖η‖ ≤ 1) (n l : ℕ) :
    ‖(Real.sqrt (((n + l).choose n : ℝ) * (1 - ‖η‖ ^ 2) ^ l) : ℂ) * η ^ n‖ ^ 2 =
      ((n + l).choose n : ℝ) * (1 - ‖η‖ ^ 2) ^ l * (‖η‖ ^ 2) ^ n := by
  have h1η : 0 ≤ 1 - ‖η‖ ^ 2 := by nlinarith [norm_nonneg η]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_pow, mul_pow,
    Real.sq_sqrt (by positivity), ← pow_mul, mul_comm n 2, pow_mul]

private lemma memℓp_attenuatorKraus (b : HilbertBasis ℕ ℂ H) (η : ℂ) (l : ℕ) (ψ : H) :
    Memℓp (fun n : ℕ ↦ if ‖η‖ ≤ 1 then
      (Real.sqrt (((n + l).choose n : ℝ) * (1 - ‖η‖ ^ 2) ^ l) : ℂ) * η ^ n * b.repr ψ (n + l)
      else 0) 2 := by
  rw [memℓp_two_iff_summable_norm_sq]
  by_cases hη : ‖η‖ ≤ 1
  · simp only [hη, ↓reduceIte]
    have hshift : Summable fun n : ℕ ↦ ‖b.repr ψ (n + l)‖ ^ 2 :=
      ((memℓp_two_iff_summable_norm_sq _).1 (b.repr ψ).2).comp_injective
        (fun _ _ (h : _ + l = _ + l) ↦ by omega)
    refine hshift.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ ?_
    rw [norm_mul, mul_pow, attenuatorKraus_coeff_norm_sq hη]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (choose_mul_pow_le_one (sq_nonneg _) (by nlinarith [norm_nonneg η]) n l)
  · simp [hη]

private lemma sum_norm_sq_repr (b : HilbertBasis ℕ ℂ H) (ψ : H) :
    (∑' m : ℕ, ‖b.repr ψ m‖ ^ 2) = ‖ψ‖ ^ 2 := by
  have h1 : (⟪ψ, ψ⟫_ℂ).re = ∑' m : ℕ, (⟪ψ, b m⟫_ℂ * ⟪b m, ψ⟫_ℂ).re := by
    rw [← b.tsum_inner_mul_inner ψ ψ]
    exact (Complex.reCLM.hasSum (b.summable_inner_mul_inner ψ ψ).hasSum).tsum_eq.symm
  have hre : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := by simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) ψ).symm
  rw [hre] at h1; rw [h1]; refine tsum_congr fun m ↦ ?_
  rw [← inner_conj_symm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, b.repr_apply_apply]

/-- The `l`-th Kraus operator
`K_l(η) = ∑_{n=0}^∞ √((n+l).choose n * (1 - ‖η‖^2)^l) η^n |n⟩⟨n+l|` of the bosonic quantum limited
attenuator channel (defined as `0` for `‖η‖ > 1`). -/
def attenuatorKraus (b : HilbertBasis ℕ ℂ H) (η : ℂ) (l : ℕ) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ b.repr.symm ⟨_, memℓp_attenuatorKraus b η l ψ⟩
      map_add' := fun ψ φ ↦ by
        apply b.repr.injective; ext n
        simp only [map_add, LinearIsometryEquiv.apply_symm_apply, lp.coeFn_add, Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c ψ ↦ by
        apply b.repr.injective; ext n
        simp only [map_smul, LinearIsometryEquiv.apply_symm_apply, RingHom.id_apply,
          lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring }
    1
    (fun ψ ↦ by
      rw [one_mul]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hη : ‖η‖ ≤ 1
      · have hsq : ‖b.repr.symm ⟨_, memℓp_attenuatorKraus b η l ψ⟩‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
          rw [← sum_norm_sq_repr b, ← sum_norm_sq_repr b ψ]
          have h1 : Summable fun m : ℕ ↦ ‖b.repr ψ m‖ ^ 2 :=
            (memℓp_two_iff_summable_norm_sq _).1 (b.repr ψ).2
          have hshift : Summable fun n : ℕ ↦ ‖b.repr ψ (n + l)‖ ^ 2 :=
            h1.comp_injective (fun _ _ (h : _ + l = _ + l) ↦ by omega)
          have hle1 : (∑' n : ℕ, ‖b.repr (b.repr.symm
                ⟨_, memℓp_attenuatorKraus b η l ψ⟩) n‖ ^ 2) ≤
              ∑' n : ℕ, ‖b.repr ψ (n + l)‖ ^ 2 := by
            simp_rw [LinearIsometryEquiv.apply_symm_apply]
            refine ((memℓp_two_iff_summable_norm_sq _).1
              (memℓp_attenuatorKraus b η l ψ)).tsum_le_tsum (fun n ↦ ?_) hshift
            change ‖if ‖η‖ ≤ 1 then
              (Real.sqrt (((n + l).choose n : ℝ) * (1 - ‖η‖ ^ 2) ^ l) : ℂ) * η ^ n *
                b.repr ψ (n + l) else 0‖ ^ 2 ≤ ‖b.repr ψ (n + l)‖ ^ 2
            rw [ite_eq_left_iff.mpr fun h ↦ (h hη).elim, norm_mul, mul_pow,
              attenuatorKraus_coeff_norm_sq hη]
            exact mul_le_of_le_one_left (sq_nonneg _)
              (choose_mul_pow_le_one (sq_nonneg _) (by nlinarith [norm_nonneg η]) n l)
          have hle2 : (∑' n : ℕ, ‖b.repr ψ (n + l)‖ ^ 2) ≤ ∑' m : ℕ, ‖b.repr ψ m‖ ^ 2 := by
            linarith [h1.sum_add_tsum_nat_add l,
              Finset.sum_nonneg fun i (_ : i ∈ Finset.range l) ↦ sq_nonneg ‖b.repr ψ i‖]
          exact hle1.trans hle2
        nlinarith [norm_nonneg ψ, norm_nonneg (b.repr.symm ⟨_, memℓp_attenuatorKraus b η l ψ⟩)]
      · have h0 : (⟨_, memℓp_attenuatorKraus b η l ψ⟩ : lp (fun _ : ℕ ↦ ℂ) 2) = 0 := by
          ext n; simp [hη]
        rw [h0, map_zero, norm_zero]; exact norm_nonneg ψ)

@[simp]
theorem inner_basis_attenuatorKraus (b : HilbertBasis ℕ ℂ H) {η : ℂ} (hη : ‖η‖ ≤ 1)
    (l n : ℕ) (ψ : H) :
    ⟪b n, attenuatorKraus b η l ψ⟫_ℂ =
      (Real.sqrt (((n + l).choose n : ℝ) * (1 - ‖η‖ ^ 2) ^ l) : ℂ) * η ^ n * ⟪b (n + l), ψ⟫_ℂ := by
  rw [← b.repr_apply_apply, ← b.repr_apply_apply]
  change (b.repr (b.repr.symm ⟨_, memℓp_attenuatorKraus b η l ψ⟩)) n = _
  simp [hη]

theorem norm_attenuatorKraus_le_one (b : HilbertBasis ℕ ℂ H) (η : ℂ) (l : ℕ) :
    ‖attenuatorKraus b η l‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem attenuatorKraus_basis_eq_zero_of_lt (b : HilbertBasis ℕ ℂ H) (η : ℂ) {l m : ℕ} (h : m < l) :
    attenuatorKraus b η l (b m) = 0 := by
  apply b.repr.injective; ext n; rw [map_zero, lp.coeFn_zero, Pi.zero_apply]
  by_cases hη : ‖η‖ ≤ 1
  · rw [b.repr_apply_apply, inner_basis_attenuatorKraus b hη, b.orthonormal.2 (by omega), mul_zero]
  · change (b.repr (b.repr.symm ⟨_, memℓp_attenuatorKraus b η l (b m)⟩)) n = 0; simp [hη]

theorem attenuatorKraus_basis (b : HilbertBasis ℕ ℂ H) {η : ℂ} (hη : ‖η‖ ≤ 1) (l m : ℕ) :
    attenuatorKraus b η l (b m) =
      if l ≤ m then
        ((Real.sqrt ((m.choose (m - l) : ℝ) * (1 - ‖η‖ ^ 2) ^ l) : ℂ) * η ^ (m - l)) • b (m - l)
      else 0 := by
  by_cases hlm : l ≤ m
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hlm).elim]
    apply b.repr.injective; ext n
    rw [b.repr_apply_apply, inner_basis_attenuatorKraus b hη, b.repr_apply_apply, inner_smul_right]
    by_cases hnm : n + l = m
    · have hn : n = m - l := by omega
      subst hn
      rw [hnm, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
        b.orthonormal.1, b.orthonormal.1]
    · rw [b.orthonormal.2 hnm, b.orthonormal.2 (by omega), mul_zero, mul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hlm h).elim]
    exact attenuatorKraus_basis_eq_zero_of_lt b η (Nat.lt_of_not_ge hlm)

theorem attenuatorKraus_coherentVec (b : HilbertBasis ℕ ℂ H) {η : ℂ} (hη : ‖η‖ ≤ 1)
    (l : ℕ) (α : ℂ) :
    attenuatorKraus b η l (coherentVec b α) =
      ⟪b l, coherentVec b ((Real.sqrt (1 - ‖η‖ ^ 2) : ℂ) * α)⟫_ℂ • coherentVec b (η * α) := by
  have h1η : 0 ≤ 1 - ‖η‖ ^ 2 := by nlinarith [norm_nonneg η]
  apply b.repr.injective; ext n
  rw [b.repr_apply_apply, inner_basis_attenuatorKraus b hη, b.repr_apply_apply, inner_smul_right,
    inner_basis_coherentVec, inner_basis_coherentVec, inner_basis_coherentVec]
  have hnorm_s : ‖(Real.sqrt (1 - ‖η‖ ^ 2) : ℂ) * α‖ ^ 2 = (1 - ‖η‖ ^ 2) * ‖α‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt h1η]
  have hexp : (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) =
      (Real.exp (-‖(Real.sqrt (1 - ‖η‖ ^ 2) : ℂ) * α‖ ^ 2 / 2) : ℂ) *
        (Real.exp (-‖η * α‖ ^ 2 / 2) : ℂ) := by
    rw [hnorm_s, norm_mul, mul_pow, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  have hpow_s : (Real.sqrt (1 - ‖η‖ ^ 2) : ℂ) ^ l = (Real.sqrt ((1 - ‖η‖ ^ 2) ^ l) : ℂ) := by
    have hr : Real.sqrt (1 - ‖η‖ ^ 2) ^ l = Real.sqrt ((1 - ‖η‖ ^ 2) ^ l) := by
      induction l with
      | zero => simp
      | succ l ih => rw [pow_succ _ l, pow_succ _ l, Real.sqrt_mul (pow_nonneg h1η l), ih]
    exact_mod_cast hr
  have hfac : ((n + l).choose n : ℝ) * (n.factorial : ℝ) * (l.factorial : ℝ) =
      ((n + l).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n l)
    rw [Nat.add_sub_cancel_left] at h; exact_mod_cast h
  have hsqrt_choose : (Real.sqrt (((n + l).choose n : ℝ) * (1 - ‖η‖ ^ 2) ^ l) : ℂ) /
        (Real.sqrt ((n + l).factorial : ℝ) : ℂ) =
      (Real.sqrt ((1 - ‖η‖ ^ 2) ^ l) : ℂ) /
        ((Real.sqrt (l.factorial : ℝ) : ℂ) * (Real.sqrt (n.factorial : ℝ) : ℂ)) := by
    have hnf : (Real.sqrt (n.factorial : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))).ne'
    have hlf : (Real.sqrt (l.factorial : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))).ne'
    have hnlf : (Real.sqrt ((n + l).factorial : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))).ne'
    rw [div_eq_div_iff hnlf (mul_ne_zero hlf hnf)]
    have hreal : Real.sqrt (((n + l).choose n : ℝ) * (1 - ‖η‖ ^ 2) ^ l) *
        (Real.sqrt (l.factorial : ℝ) * Real.sqrt (n.factorial : ℝ)) =
        Real.sqrt ((1 - ‖η‖ ^ 2) ^ l) * Real.sqrt ((n + l).factorial : ℝ) := by
      rw [← hfac, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity)]
      ring
    exact_mod_cast hreal
  rw [hexp, mul_pow, mul_pow, hpow_s, pow_add α n l]
  calc (Real.sqrt (((n + l).choose n : ℝ) * (1 - ‖η‖ ^ 2) ^ l) : ℂ) * η ^ n *
        ((Real.exp (-‖(Real.sqrt (1 - ‖η‖ ^ 2) : ℂ) * α‖ ^ 2 / 2) : ℂ) *
          (Real.exp (-‖η * α‖ ^ 2 / 2) : ℂ) *
            (α ^ n * α ^ l / (Real.sqrt ((n + l).factorial : ℝ) : ℂ)))
      = (Real.exp (-‖(Real.sqrt (1 - ‖η‖ ^ 2) : ℂ) * α‖ ^ 2 / 2) : ℂ) *
          (Real.exp (-‖η * α‖ ^ 2 / 2) : ℂ) * η ^ n * α ^ n * α ^ l *
            ((Real.sqrt (((n + l).choose n : ℝ) * (1 - ‖η‖ ^ 2) ^ l) : ℂ) /
              (Real.sqrt ((n + l).factorial : ℝ) : ℂ)) := by ring
    _ = _ := by rw [hsqrt_choose]; ring

theorem hasSum_norm_attenuatorKraus_sq (b : HilbertBasis ℕ ℂ H) {η : ℂ} (hη : ‖η‖ ≤ 1) (ψ : H) :
    HasSum (fun l : ℕ ↦ ‖attenuatorKraus b η l ψ‖ ^ 2) (‖ψ‖ ^ 2) := by
  let g : ℕ × ℕ → ℝ := fun p ↦ ((p.1 + p.2).choose p.1 : ℝ) *
    (1 - ‖η‖ ^ 2) ^ p.2 * (‖η‖ ^ 2) ^ p.1 * ‖b.repr ψ (p.1 + p.2)‖ ^ 2
  have hg_nn (p : ℕ × ℕ) : 0 ≤ g p := by
    have h1η : 0 ≤ 1 - ‖η‖ ^ 2 := by nlinarith [norm_nonneg η]
    positivity
  have hdiag (k : ℕ) : (∑ n ∈ Finset.range (k + 1), g (n, k - n)) = ‖b.repr ψ k‖ ^ 2 := by
    have hbinom : ∑ n ∈ Finset.range (k + 1),
        ((k.choose n : ℝ) * (1 - ‖η‖ ^ 2) ^ (k - n) * (‖η‖ ^ 2) ^ n) = 1 := by
      have h := add_pow (‖η‖ ^ 2) (1 - ‖η‖ ^ 2) k
      rw [show ‖η‖ ^ 2 + (1 - ‖η‖ ^ 2) = 1 by ring, one_pow] at h
      exact (Finset.sum_congr rfl fun n _ ↦ by ring).trans h.symm
    have hterm : ∀ n ∈ Finset.range (k + 1), g (n, k - n) =
        ((k.choose n : ℝ) * (1 - ‖η‖ ^ 2) ^ (k - n) * (‖η‖ ^ 2) ^ n) * ‖b.repr ψ k‖ ^ 2 := by
      intro n hn
      simp only [g, Nat.add_sub_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hbinom, one_mul]
  have hrow (l : ℕ) : HasSum (fun n : ℕ ↦ g (n, l)) (‖attenuatorKraus b η l ψ‖ ^ 2) := by
    rw [← sum_norm_sq_repr b (attenuatorKraus b η l ψ)]
    refine (((memℓp_two_iff_summable_norm_sq _).1
      (b.repr (attenuatorKraus b η l ψ)).2).hasSum).congr_fun fun n ↦ ?_
    rw [b.repr_apply_apply, inner_basis_attenuatorKraus b hη, norm_mul, mul_pow,
      attenuatorKraus_coeff_norm_sq hη, ← b.repr_apply_apply]
  have hdiag_sum : HasSum (fun k : ℕ ↦ ∑ n ∈ Finset.range (k + 1), g (n, k - n)) (‖ψ‖ ^ 2) := by
    simp_rw [hdiag]; rw [← sum_norm_sq_repr b ψ]
    exact ((memℓp_two_iff_summable_norm_sq _).1 (b.repr ψ).2).hasSum
  have hg_summ : Summable g := by
    refine antidiagonalEquiv.summable_iff.1 ?_
    refine summable_of_sum_le (c := ‖ψ‖ ^ 2) (fun p ↦ hg_nn _) fun u ↦ ?_
    let S : Finset ℕ := u.image Sigma.fst
    have hle_S : ∑ p ∈ u, g (antidiagonalEquiv p) ≤
        ∑ k ∈ S, ∑ n ∈ Finset.range (k + 1), g (n, k - n) := by
      have hu_sub : u ⊆ S.sigma fun k ↦ (Finset.range (k + 1)).attach := by
        intro ⟨k, m⟩ hkm
        exact Finset.mem_sigma.2 ⟨Finset.mem_image_of_mem _ hkm, Finset.mem_attach _ _⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hu_sub fun p _ _ ↦ hg_nn _).trans_eq ?_
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact Finset.sum_attach (Finset.range (k + 1)) fun n ↦ g (n, k - n)
    exact hle_S.trans (hdiag_sum.summable.sum_le_tsum S (fun k _ ↦ by
      rw [hdiag]; exact sq_nonneg _) |>.trans_eq hdiag_sum.tsum_eq)
  have hg_hasSum : HasSum g (‖ψ‖ ^ 2) := by
    refine antidiagonalEquiv.hasSum_iff.1 ?_
    refine HasSum.sigma_of_hasSum hdiag_sum (fun k ↦ ?_) (antidiagonalEquiv.summable_iff.2 hg_summ)
    have hfint := hasSum_fintype (fun m : Finset.range (k + 1) ↦ g (antidiagonalEquiv ⟨k, m⟩))
    rw [Finset.univ_eq_attach] at hfint
    have hsum_att : (∑ m ∈ (Finset.range (k + 1)).attach, g (antidiagonalEquiv ⟨k, m⟩)) =
        ∑ n ∈ Finset.range (k + 1), g (n, k - n) :=
      Finset.sum_attach (Finset.range (k + 1)) fun n ↦ g (n, k - n)
    rwa [hsum_att] at hfint
  exact HasSum.sigma
    ((Equiv.sigmaEquivProd ℕ ℕ).hasSum_iff.2 ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 hg_hasSum)) hrow

private lemma sum_norm_attenuatorKraus_sq_le (b : HilbertBasis ℕ ℂ H) (η : ℂ) (ψ : H)
    (s : Finset ℕ) : (∑ l ∈ s, ‖attenuatorKraus b η l ψ‖ ^ 2) ≤ ‖ψ‖ ^ 2 := by
  by_cases hη : ‖η‖ ≤ 1
  · exact ((hasSum_norm_attenuatorKraus_sq b hη ψ).summable.sum_le_tsum s
      (fun _ _ ↦ sq_nonneg _)).trans_eq (hasSum_norm_attenuatorKraus_sq b hη ψ).tsum_eq
  · have h0 (l : ℕ) : attenuatorKraus b η l ψ = 0 := by
      apply b.repr.injective; ext n; rw [map_zero, lp.coeFn_zero, Pi.zero_apply]
      change (b.repr (b.repr.symm ⟨_, memℓp_attenuatorKraus b η l ψ⟩)) n = 0; simp [hη]
    simp [h0]

section CompleteAttenuator

variable [CompleteSpace H]

theorem adjoint_attenuatorKraus_basis (b : HilbertBasis ℕ ℂ H) {η : ℂ} (hη : ‖η‖ ≤ 1) (l n : ℕ) :
    (ContinuousLinearMap.adjoint (attenuatorKraus b η l)) (b n) =
      ((Real.sqrt (((n + l).choose n : ℝ) * (1 - ‖η‖ ^ 2) ^ l) : ℂ) * star η ^ n) • b (n + l) := by
  apply b.repr.injective; ext m
  rw [b.repr_apply_apply, b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_smul_right, attenuatorKraus_basis b hη l m]
  by_cases hm : m = n + l
  · subst hm
    have hle : l ≤ n + l := Nat.le_add_left l n
    rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim, Nat.add_sub_cancel_right, inner_smul_left,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
      b.orthonormal.1, b.orthonormal.1]
    simp [RCLike.star_def]
  · split_ifs with hlm
    · rw [inner_smul_left, b.orthonormal.2 (by omega), b.orthonormal.2 hm]
      simp
    · rw [inner_zero_left, b.orthonormal.2 hm, mul_zero]

/-- Strong operator convergence `∑_{l=0}^∞ K_l(η)^* K_l(η) ψ = ψ` for `‖η‖ ≤ 1`. -/
theorem hasSum_adjoint_comp_attenuatorKraus_apply (b : HilbertBasis ℕ ℂ H) {η : ℂ} (hη : ‖η‖ ≤ 1)
    (ψ : H) :
    HasSum (fun l : ℕ ↦
      (ContinuousLinearMap.adjoint (attenuatorKraus b η l) ∘L attenuatorKraus b η l) ψ) ψ := by
  have h1η : 0 ≤ 1 - ‖η‖ ^ 2 := by nlinarith [norm_nonneg η]
  have hcoord (l m : ℕ) :
      ⟪b m, (ContinuousLinearMap.adjoint (attenuatorKraus b η l) ∘L attenuatorKraus b η l) ψ⟫_ℂ =
        if l ≤ m then (((m.choose (m - l) : ℝ) * (1 - ‖η‖ ^ 2) ^ l * (‖η‖ ^ 2) ^ (m - l) : ℝ) : ℂ) *
          b.repr ψ m else 0 := by
    rw [comp_apply, ContinuousLinearMap.adjoint_inner_right, attenuatorKraus_basis b hη l m]
    split_ifs with hlm
    · rw [inner_smul_left, inner_basis_attenuatorKraus b hη, Nat.sub_add_cancel hlm,
        b.repr_apply_apply]
      have hmul : starRingEnd ℂ ((Real.sqrt ((m.choose (m - l) : ℝ) * (1 - ‖η‖ ^ 2) ^ l) : ℂ) *
          η ^ (m - l)) * ((Real.sqrt ((m.choose (m - l) : ℝ) * (1 - ‖η‖ ^ 2) ^ l) : ℂ) *
          η ^ (m - l)) = (((m.choose (m - l) : ℝ) * (1 - ‖η‖ ^ 2) ^ l *
            (‖η‖ ^ 2) ^ (m - l) : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
          show ‖(Real.sqrt ((m.choose (m - l) : ℝ) * (1 - ‖η‖ ^ 2) ^ l) : ℂ) * η ^ (m - l)‖ ^ 2 =
            (m.choose (m - l) : ℝ) * (1 - ‖η‖ ^ 2) ^ l * (‖η‖ ^ 2) ^ (m - l) by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_pow,
              mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (m - l) 2, pow_mul]]
      rw [← mul_assoc, hmul]
    · simp
  rw [HasSum, Metric.tendsto_nhds]; intro ε hε
  have h1 : Summable fun m : ℕ ↦ ‖b.repr ψ m‖ ^ 2 :=
    (memℓp_two_iff_summable_norm_sq _).1 (b.repr ψ).2
  have htail : Tendsto (fun M : ℕ ↦ ∑' m : ℕ, ‖b.repr ψ (m + M)‖ ^ 2) atTop (𝓝 0) := by
    have h := (h1.hasSum.tendsto_sum_nat.const_sub (∑' m : ℕ, ‖b.repr ψ m‖ ^ 2))
    rw [sub_self] at h
    exact h.congr fun M ↦ by linarith [h1.sum_add_tsum_nat_add M]
  obtain ⟨M, hM⟩ := (Metric.tendsto_nhds.1 htail (ε ^ 2) (sq_pos_of_pos hε)).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)] at hM
  refine Filter.eventually_atTop.2 ⟨Finset.range M, fun s hs ↦ ?_⟩
  rw [dist_eq_norm]
  have hdiff_sq : ‖(∑ l ∈ s, (ContinuousLinearMap.adjoint (attenuatorKraus b η l) ∘L
      attenuatorKraus b η l) ψ) - ψ‖ ^ 2 ≤ ∑' m : ℕ, ‖b.repr ψ (m + M)‖ ^ 2 := by
    rw [← sum_norm_sq_repr b]
    have hterm_le (m : ℕ) :
        ‖b.repr ((∑ l ∈ s, (ContinuousLinearMap.adjoint (attenuatorKraus b η l) ∘L
          attenuatorKraus b η l) ψ) - ψ) m‖ ^ 2 ≤ if m < M then 0 else ‖b.repr ψ m‖ ^ 2 := by
      have hrep : b.repr ((∑ l ∈ s, (ContinuousLinearMap.adjoint (attenuatorKraus b η l) ∘L
          attenuatorKraus b η l) ψ) - ψ) m =
          (((∑ l ∈ s.filter (· ≤ m),
            (m.choose (m - l) : ℝ) * (1 - ‖η‖ ^ 2) ^ l * (‖η‖ ^ 2) ^ (m - l)) - 1 : ℝ) : ℂ) *
            b.repr ψ m := by
        rw [b.repr_apply_apply, inner_sub_right, inner_sum]
        simp_rw [hcoord, ← Finset.sum_filter, ← Finset.sum_mul, ← Complex.ofReal_sum,
          b.repr_apply_apply]
        rw [Complex.ofReal_sub, Complex.ofReal_one]; ring
      have hfull : (∑ l ∈ Finset.range (m + 1),
          (m.choose (m - l) : ℝ) * (1 - ‖η‖ ^ 2) ^ l * (‖η‖ ^ 2) ^ (m - l)) = 1 := by
        have h := add_pow (1 - ‖η‖ ^ 2) (‖η‖ ^ 2) m
        rw [sub_add_cancel, one_pow] at h
        refine (Finset.sum_congr rfl fun l hl ↦ ?_).trans h.symm
        rw [Nat.choose_symm (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]; ring
      rw [hrep, norm_mul, Complex.norm_real, mul_pow]
      split_ifs with hm
      · have hsub : s.filter (· ≤ m) = Finset.range (m + 1) := by
          ext l; simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨fun h ↦ by omega, fun h ↦ ⟨hs (Finset.mem_range.2 (by omega)), by omega⟩⟩
        rw [hsub, hfull, sub_self, norm_zero, zero_pow two_ne_zero, zero_mul]
      · have hle1 : (∑ l ∈ s.filter (· ≤ m),
            (m.choose (m - l) : ℝ) * (1 - ‖η‖ ^ 2) ^ l * (‖η‖ ^ 2) ^ (m - l)) ≤ 1 :=
          (Finset.sum_le_sum_of_subset_of_nonneg
            (fun l hl ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hl).2))
            fun _ _ _ ↦ by positivity).trans_eq hfull
        have hnn : 0 ≤ ∑ l ∈ s.filter (· ≤ m),
            (m.choose (m - l) : ℝ) * (1 - ‖η‖ ^ 2) ^ l * (‖η‖ ^ 2) ^ (m - l) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        have habs : ‖(∑ l ∈ s.filter (· ≤ m),
            (m.choose (m - l) : ℝ) * (1 - ‖η‖ ^ 2) ^ l * (‖η‖ ^ 2) ^ (m - l)) - 1‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
        exact mul_le_of_le_one_left (sq_nonneg _) (by
          nlinarith [norm_nonneg ((∑ l ∈ s.filter (· ≤ m),
            (m.choose (m - l) : ℝ) * (1 - ‖η‖ ^ 2) ^ l * (‖η‖ ^ 2) ^ (m - l)) - 1)])
    have hif_sum : Summable fun m : ℕ ↦ if m < M then (0 : ℝ) else ‖b.repr ψ m‖ ^ 2 :=
      h1.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun m ↦ by by_cases hm : m < M <;> simp [hm])
    refine (((memℓp_two_iff_summable_norm_sq _).1
      (b.repr _).2).tsum_le_tsum hterm_le hif_sum).trans_eq ?_
    rw [← hif_sum.sum_add_tsum_nat_add M, Finset.sum_eq_zero fun i hi ↦ by
      simp [Finset.mem_range.1 hi], zero_add]
    exact tsum_congr fun m ↦ by simp [show ¬(m + M < M) by omega]
  nlinarith [norm_nonneg ((∑ l ∈ s, (ContinuousLinearMap.adjoint (attenuatorKraus b η l) ∘L
    attenuatorKraus b η l) ψ) - ψ)]

private lemma sum_norm_unitaryConjCLM_attenuatorKraus_le (b : HilbertBasis ℕ ℂ H) (η : ℂ)
    (x : TraceClassEnd H) (s : Finset ℕ) :
    (∑ l ∈ s, ‖unitaryConjCLM (attenuatorKraus b η l) x‖) ≤ ‖x‖ := by
  obtain ⟨ι, e, f, σ, he, hf, hσ₀, hσ_sum, hσ_tsum, hhas⟩ := exists_schmidt_traceClass x
  have hmaj (l : ℕ) : Summable fun i : ι ↦ σ i * ((‖attenuatorKraus b η l (f i)‖ ^ 2 +
      ‖attenuatorKraus b η l (e i)‖ ^ 2) / 2) := by
    refine hσ_sum.of_nonneg_of_le (fun i ↦ mul_nonneg (hσ₀ i) (by positivity)) fun i ↦ ?_
    have hf1 : ‖attenuatorKraus b η l (f i)‖ ≤ 1 :=
      ((attenuatorKraus b η l).le_opNorm _).trans (by
        rw [hf.1 i, mul_one]; exact norm_attenuatorKraus_le_one b η l)
    have he1 : ‖attenuatorKraus b η l (e i)‖ ≤ 1 :=
      ((attenuatorKraus b η l).le_opNorm _).trans (by
        rw [he.1 i, mul_one]; exact norm_attenuatorKraus_le_one b η l)
    have hf_sq : ‖attenuatorKraus b η l (f i)‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (attenuatorKraus b η l (f i))]
    have he_sq : ‖attenuatorKraus b η l (e i)‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (attenuatorKraus b η l (e i))]
    exact mul_le_of_le_one_right (hσ₀ i) (by linarith)
  have hterm (l : ℕ) : ‖unitaryConjCLM (attenuatorKraus b η l) x‖ ≤
      ∑' i : ι, σ i * ((‖attenuatorKraus b η l (f i)‖ ^ 2 +
        ‖attenuatorKraus b η l (e i)‖ ^ 2) / 2) := by
    refine ((unitaryConjCLM (attenuatorKraus b η l)).hasSum hhas).norm_le_of_bounded
      (hmaj l).hasSum fun i ↦ ?_
    have hrk : unitaryConjCLM (attenuatorKraus b η l)
        (traceClassRankOne (f i) (e i)) =
        traceClassRankOne (attenuatorKraus b η l (f i)) (attenuatorKraus b η l (e i)) := by
      apply TauCeti.OperatorGauge.Carrier.ext; ext v
      simp [toContinuousLinearMap_unitaryConjCLM,
        toContinuousLinearMap_traceClassRankOne, rankOne_apply,
        ContinuousLinearMap.adjoint_inner_right]
    rw [map_smul, hrk, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hσ₀ i),
      norm_traceClassRankOne]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖attenuatorKraus b η l (f i)‖ -
      ‖attenuatorKraus b η l (e i)‖)]) (hσ₀ i)
  have hsum_maj : Summable fun i : ι ↦ ∑ l ∈ s, σ i * ((‖attenuatorKraus b η l (f i)‖ ^ 2 +
      ‖attenuatorKraus b η l (e i)‖ ^ 2) / 2) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      simp_rw [Finset.sum_insert hat]
      exact (hmaj a).add ih
  calc (∑ l ∈ s, ‖unitaryConjCLM (attenuatorKraus b η l) x‖)
      ≤ ∑ l ∈ s, ∑' i : ι, σ i * ((‖attenuatorKraus b η l (f i)‖ ^ 2 +
          ‖attenuatorKraus b η l (e i)‖ ^ 2) / 2) := Finset.sum_le_sum fun l _ ↦ hterm l
    _ = ∑' i : ι, ∑ l ∈ s, σ i * ((‖attenuatorKraus b η l (f i)‖ ^ 2 +
          ‖attenuatorKraus b η l (e i)‖ ^ 2) / 2) := (Summable.tsum_finsetSum fun l _ ↦ hmaj l).symm
    _ ≤ ∑' i : ι, σ i := by
        refine hsum_maj.tsum_le_tsum (fun i ↦ ?_) hσ_sum
        rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
        have hf_s := (sum_norm_attenuatorKraus_sq_le b η (f i) s).trans_eq (by rw [hf.1 i, one_pow])
        have he_s := (sum_norm_attenuatorKraus_sq_le b η (e i) s).trans_eq (by rw [he.1 i, one_pow])
        exact mul_le_of_le_one_right (hσ₀ i) (by linarith)
    _ = ‖x‖ := hσ_tsum

private lemma summable_norm_unitaryConjCLM_attenuatorKraus (b : HilbertBasis ℕ ℂ H) (η : ℂ)
    (x : TraceClassEnd H) :
    Summable fun l : ℕ ↦ ‖unitaryConjCLM (attenuatorKraus b η l) x‖ :=
  summable_of_sum_le (fun _ ↦ norm_nonneg _) (sum_norm_unitaryConjCLM_attenuatorKraus_le b η x)

/-- The single-mode bosonic quantum limited attenuator channel
`Φ_η(x) = ∑_{l=0}^∞ K_l(η) x K_l(η)^*` on `TraceClassEnd H` (defined as `0` for
`‖η‖ > 1`). -/
def attenuatorChannel (b : HilbertBasis ℕ ℂ H) (η : ℂ) :
    TraceClassEnd H →L[ℂ] TraceClassEnd H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑' l : ℕ, unitaryConjCLM (attenuatorKraus b η l) x
      map_add' := fun x y ↦ by
        have hx := (summable_norm_unitaryConjCLM_attenuatorKraus b η x).of_norm
        have hy := (summable_norm_unitaryConjCLM_attenuatorKraus b η y).of_norm
        simpa [map_add] using hx.tsum_add hy
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, map_smul]
        exact (((summable_norm_unitaryConjCLM_attenuatorKraus b η x).of_norm.hasSum).const_smul
          c).tsum_eq }
    1
    (fun x ↦ by
      rw [one_mul]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hnorm := summable_norm_unitaryConjCLM_attenuatorKraus b η x
      exact (norm_tsum_le_tsum_norm hnorm).trans
        (hnorm.tsum_le_of_sum_le (sum_norm_unitaryConjCLM_attenuatorKraus_le b η x)))

theorem attenuatorChannel_apply (b : HilbertBasis ℕ ℂ H) (η : ℂ) (x : TraceClassEnd H) :
    attenuatorChannel b η x = ∑' l : ℕ, unitaryConjCLM (attenuatorKraus b η l) x := by rfl

/-- Trace-norm Kraus decomposition `∑_{l=0}^∞ K_l(η) x K_l(η)^* = Φ_η(x)`. -/
theorem hasSum_attenuatorKraus (b : HilbertBasis ℕ ℂ H) (η : ℂ) (x : TraceClassEnd H) :
    HasSum (fun l : ℕ ↦ unitaryConjCLM (attenuatorKraus b η l) x)
      (attenuatorChannel b η x) :=
  (summable_norm_unitaryConjCLM_attenuatorKraus b η x).of_norm.hasSum

theorem norm_attenuatorChannel_le_one (b : HilbertBasis ℕ ℂ H) (η : ℂ) :
    ‖attenuatorChannel b η‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp]
theorem attenuatorChannel_coherentState (b : HilbertBasis ℕ ℂ H) {η : ℂ} (hη : ‖η‖ ≤ 1) (α : ℂ) :
    attenuatorChannel b η (coherentState b α) = coherentState b (η * α) := by
  let β : ℂ := (Real.sqrt (1 - ‖η‖ ^ 2) : ℂ) * α
  have hterm (l : ℕ) : unitaryConjCLM (attenuatorKraus b η l) (coherentState b α) =
      (((‖⟪b l, coherentVec b β⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) • coherentState b (η * α) := by
    apply TauCeti.OperatorGauge.Carrier.ext; ext v
    simp only [toContinuousLinearMap_unitaryConjCLM,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      toContinuousLinearMap_coherentState, comp_apply, smul_apply, rankOne_apply,
      ContinuousLinearMap.adjoint_inner_right, map_smul, attenuatorKraus_coherentVec b hη l α,
      inner_smul_left, smul_smul]
    dsimp only [β]
    congr 1
    rw [show starRingEnd ℂ ⟪b l, coherentVec b ((Real.sqrt (1 - ‖η‖ ^ 2) : ℂ) * α)⟫_ℂ *
        ⟪coherentVec b (η * α), v⟫_ℂ *
          ⟪b l, coherentVec b ((Real.sqrt (1 - ‖η‖ ^ 2) : ℂ) * α)⟫_ℂ =
        (starRingEnd ℂ ⟪b l, coherentVec b ((Real.sqrt (1 - ‖η‖ ^ 2) : ℂ) * α)⟫_ℂ *
          ⟪b l, coherentVec b ((Real.sqrt (1 - ‖η‖ ^ 2) : ℂ) * α)⟫_ℂ) *
            ⟪coherentVec b (η * α), v⟫_ℂ by ring,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have hsum_norm : HasSum (fun l : ℕ ↦ ((‖⟪b l, coherentVec b β⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) 1 := by
    have h1 := ((memℓp_two_iff_summable_norm_sq _).1 (b.repr (coherentVec b β)).2).hasSum
    rw [sum_norm_sq_repr b (coherentVec b β), norm_coherentVec, one_pow] at h1
    simpa [b.repr_apply_apply] using (Complex.ofRealCLM.hasSum h1)
  have hhas : HasSum (fun l : ℕ ↦ unitaryConjCLM (attenuatorKraus b η l)
      (coherentState b α)) (coherentState b (η * α)) := by
    simp_rw [hterm]
    simpa [one_smul] using hsum_norm.smul_const (coherentState b (η * α))
  exact (hasSum_attenuatorKraus b η (coherentState b α)).unique hhas

private lemma tendsto_finset_sum_atTop {α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset α) {f : α → ℕ → E} {g : α → E}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (g a))) :
    Tendsto (fun N : ℕ ↦ ∑ a ∈ s, f a N) atTop (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Complete positivity of the attenuator channel `attenuatorChannel b η`. -/
theorem isTraceClassCP_attenuatorChannel (b : HilbertBasis ℕ ℂ H) (η : ℂ) :
    IsTraceClassCP (attenuatorChannel b η) := by
  rw [isTraceClassCP_iff]; intro n X hX
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro v
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  let S : ℕ → H →L[ℂ] H := fun N ↦ ∑ i : Fin n, ∑ j : Fin n,
    star (v i) * (∑ l ∈ Finset.range N,
      unitaryConjCLM (attenuatorKraus b η l) (X i j)).toContinuousLinearMap * v j
  have hS_pos (N : ℕ) : (S N).IsPositive := by
    have hcp : IsTraceClassCP
        (∑ l ∈ Finset.range N, unitaryConjCLM (attenuatorKraus b η l)) :=
      isTraceClassCP_sum _ fun l _ ↦ isTraceClassCP_unitaryConjCLM _
    have hmat := (isTraceClassCP_iff.1 hcp) n X hX
    have hv := (CStarMatrix.nonneg_iff_forall_sum_nonneg.1 hmat) v
    rw [ContinuousLinearMap.nonneg_iff_isPositive] at hv
    simpa [S, Matrix.map_apply, sum_apply] using hv
  have hS_tend : Tendsto S atTop (𝓝 (∑ i : Fin n, ∑ j : Fin n,
      star (v i) * ((X.map ⇑(attenuatorChannel b η)).map
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMap i j) * v j)) := by
    refine tendsto_finset_sum_atTop _ fun i _ ↦ tendsto_finset_sum_atTop _ fun j _ ↦ ?_
    have hcont : Continuous (fun y : TraceClassEnd H ↦
        star (v i) * y.toContinuousLinearMap * v j) :=
      ((continuous_const.mul
        ((TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _).continuous.congr fun y ↦
          TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply y)).mul continuous_const)
    exact ((hcont.tendsto (attenuatorChannel b η (X i j))).comp
      (hasSum_attenuatorKraus b η (X i j)).tendsto_sum_nat).congr fun _ ↦ rfl
  exact isPositive_of_tendsto hS_tend (Eventually.of_forall hS_pos)

/-- Trace preservation of the attenuator channel `attenuatorChannel b η` for `‖η‖ ≤ 1`. -/
theorem isTracePreserving_attenuatorChannel (b : HilbertBasis ℕ ℂ H) {η : ℂ} (hη : ‖η‖ ≤ 1) :
    IsTracePreserving (attenuatorChannel b η) := by
  rw [isTracePreserving_iff]
  have hclm : (TauCeti.traceClassTraceCLM ℂ H).comp (attenuatorChannel b η) =
      TauCeti.traceClassTraceCLM ℂ H :=
    ext_of_coherentState b fun α ↦ by
      rw [comp_apply, attenuatorChannel_coherentState b hη, traceClassTraceCLM_coherentState,
        traceClassTraceCLM_coherentState]
  exact fun x ↦ congrArg (fun f : TraceClassEnd H →L[ℂ] ℂ ↦ f x) hclm

/-- For `‖η‖ ≤ 1`, `attenuatorChannel b η` is a completely positive trace-preserving quantum
channel on `TraceClassEnd H`. -/
theorem isTraceClassCPTP_attenuatorChannel (b : HilbertBasis ℕ ℂ H) {η : ℂ} (hη : ‖η‖ ≤ 1) :
    IsTraceClassCPTP (attenuatorChannel b η) :=
  isTraceClassCPTP_iff.2
    ⟨isTraceClassCP_attenuatorChannel b η, isTracePreserving_attenuatorChannel b hη⟩

/-- Any bounded superoperator mapping every coherent state `|α⟩⟨α|` to `|η α⟩⟨η α|` equals
`attenuatorChannel b η`. -/
theorem eq_attenuatorChannel_of_coherentState (b : HilbertBasis ℕ ℂ H) {η : ℂ} (hη : ‖η‖ ≤ 1)
    {Φ : TraceClassEnd H →L[ℂ] TraceClassEnd H}
    (hΦ : ∀ α : ℂ, Φ (coherentState b α) = coherentState b (η * α)) :
    Φ = attenuatorChannel b η :=
  ext_of_coherentState b fun α ↦ (hΦ α).trans (attenuatorChannel_coherentState b hη α).symm

/-- Existence and uniqueness of the quantum channel mapping `|α⟩⟨α| ↦ |η α⟩⟨η α|` for `‖η‖ ≤ 1`. -/
theorem existsUnique_attenuatorChannel (b : HilbertBasis ℕ ℂ H) {η : ℂ} (hη : ‖η‖ ≤ 1) :
    ∃! Φ : TraceClassEnd H →L[ℂ] TraceClassEnd H,
      IsTraceClassCPTP Φ ∧ ∀ α : ℂ, Φ (coherentState b α) = coherentState b (η * α) :=
  ⟨attenuatorChannel b η,
    ⟨isTraceClassCPTP_attenuatorChannel b hη, attenuatorChannel_coherentState b hη⟩,
    fun _ h ↦ eq_attenuatorChannel_of_coherentState b hη h.2⟩

/-- Semigroup property `Φ_{η₁ η₂} = Φ_{η₁} ∘ Φ_{η₂}` for `‖η₁‖ ≤ 1` and `‖η₂‖ ≤ 1`. -/
theorem attenuatorChannel_mul (b : HilbertBasis ℕ ℂ H) {η₁ η₂ : ℂ}
    (hη₁ : ‖η₁‖ ≤ 1) (hη₂ : ‖η₂‖ ≤ 1) :
    attenuatorChannel b (η₁ * η₂) = (attenuatorChannel b η₁).comp (attenuatorChannel b η₂) := by
  have h12 : ‖η₁ * η₂‖ ≤ 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hη₂).trans hη₁
  exact ext_of_coherentState b fun α ↦ by
    rw [comp_apply, attenuatorChannel_coherentState b h12, attenuatorChannel_coherentState b hη₂,
      attenuatorChannel_coherentState b hη₁, mul_assoc]

@[simp]
theorem attenuatorChannel_one (b : HilbertBasis ℕ ℂ H) :
    attenuatorChannel b 1 = ContinuousLinearMap.id ℂ (TraceClassEnd H) :=
  ext_of_coherentState b fun α ↦ by
    rw [attenuatorChannel_coherentState b (by simp), one_mul, id_apply]

@[simp]
theorem attenuatorChannel_zero (b : HilbertBasis ℕ ℂ H) :
    attenuatorChannel b 0 = vacuumProj b :=
  ext_of_coherentState b fun α ↦ by
    rw [attenuatorChannel_coherentState b (by simp), zero_mul, coherentState_zero, vacuumProj_apply,
      traceClassTraceCLM_coherentState, one_smul]

theorem isTraceClassCPTP_vacuumProj (b : HilbertBasis ℕ ℂ H) :
    IsTraceClassCPTP (vacuumProj b) := by
  rw [← attenuatorChannel_zero b]; exact isTraceClassCPTP_attenuatorChannel b (by simp)

theorem norm_vacuumProj_le_one (b : HilbertBasis ℕ ℂ H) : ‖vacuumProj b‖ ≤ 1 :=
  (isTraceClassCPTP_vacuumProj b).norm_le_one

/-! #### Stinespring dilation and uniqueness up to environment isometry -/

omit [CompleteSpace H] in
private lemma attenuatorStinespring_hasSum (b : HilbertBasis ℕ ℂ H) {η : ℂ} (hη : ‖η‖ ≤ 1)
    (ψ : H) :
    ∃ Ψ : UniformSpace.Completion (H ⊗[ℂ] H),
      HasSum (fun l : ℕ ↦
        ((attenuatorKraus b η l ψ ⊗ₜ[ℂ] b l : H ⊗[ℂ] H) : UniformSpace.Completion (H ⊗[ℂ] H))) Ψ ∧
      ‖Ψ‖ = ‖ψ‖ := by
  let f : ℕ → UniformSpace.Completion (H ⊗[ℂ] H) :=
    fun l ↦ ((attenuatorKraus b η l ψ ⊗ₜ[ℂ] b l : H ⊗[ℂ] H) : UniformSpace.Completion (H ⊗[ℂ] H))
  have horth {l₁ l₂ : ℕ} (h : l₁ ≠ l₂) : ⟪f l₁, f l₂⟫_ℂ = 0 := by
    simp [f, UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul, b.orthonormal.2 h]
  have hnorm_sq (t : Finset ℕ) :
      ‖∑ l ∈ t, f l‖ ^ 2 = ∑ l ∈ t, ‖attenuatorKraus b η l ψ‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) (∑ l ∈ t, f l)]
    have hinner (l : ℕ) (hl : l ∈ t) : ⟪f l, ∑ j ∈ t, f j⟫_ℂ =
        ((‖attenuatorKraus b η l ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_sum, Finset.sum_eq_single l (fun j _ hjl ↦ horth (Ne.symm hjl))
        (fun hlt ↦ (hlt hl).elim)]
      dsimp only [f]
      rw [UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul,
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
        b.orthonormal.1 l]
      simp
    rw [sum_inner, Finset.sum_congr rfl hinner]
    simp only [map_sum, RCLike.re_to_complex, Complex.ofReal_re]
  have hcauchy : CauchySeq fun s : Finset ℕ ↦ ∑ l ∈ s, f l := by
    rw [cauchySeq_finset_iff_vanishing_norm]; intro ε hε
    obtain ⟨s, hs⟩ := cauchySeq_finset_iff_vanishing_norm.1
      (hasSum_norm_attenuatorKraus_sq b hη ψ).summable.hasSum.cauchySeq (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨s, fun t ht ↦ ?_⟩
    have hlt := hs t ht
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← hnorm_sq t] at hlt
    nlinarith [norm_nonneg (∑ l ∈ t, f l)]
  obtain ⟨Ψ, hΨ⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hΨ_norm : ‖Ψ‖ = ‖ψ‖ := by
    have ht1 : Tendsto (fun s : Finset ℕ ↦ ‖∑ l ∈ s, f l‖ ^ 2) atTop (𝓝 (‖Ψ‖ ^ 2)) :=
      (continuous_norm.pow 2).continuousAt.tendsto.comp hΨ
    have ht2 : Tendsto (fun s : Finset ℕ ↦ ∑ l ∈ s, ‖attenuatorKraus b η l ψ‖ ^ 2)
        atTop (𝓝 (‖ψ‖ ^ 2)) := hasSum_norm_attenuatorKraus_sq b hη ψ
    have hsq : ‖Ψ‖ ^ 2 = ‖ψ‖ ^ 2 := tendsto_nhds_unique (ht1.congr fun s ↦ hnorm_sq s) ht2
    nlinarith [norm_nonneg Ψ, norm_nonneg ψ]
  exact ⟨Ψ, hΨ, hΨ_norm⟩

/-- The canonical Stinespring isometry
`V_η : H →ₗᵢ[ℂ] UniformSpace.Completion (H ⊗[ℂ] H)` of the attenuator channel for `‖η‖ ≤ 1`,
acting on coherent vectors by `V_η |α⟩ = |η α⟩ ⊗ |√(1 - ‖η‖^2) α⟩`. -/
def attenuatorStinespring (b : HilbertBasis ℕ ℂ H) (η : ℂ) (hη : ‖η‖ ≤ 1) :
    H →ₗᵢ[ℂ] UniformSpace.Completion (H ⊗[ℂ] H) where
  toLinearMap :=
    { toFun := fun ψ ↦ ∑' l : ℕ,
        ((attenuatorKraus b η l ψ ⊗ₜ[ℂ] b l : H ⊗[ℂ] H) : UniformSpace.Completion (H ⊗[ℂ] H))
      map_add' := fun ψ φ ↦ by
        obtain ⟨Ψ₁, h₁, _⟩ := attenuatorStinespring_hasSum b hη ψ
        obtain ⟨Ψ₂, h₂, _⟩ := attenuatorStinespring_hasSum b hη φ
        have hadd : HasSum (fun l : ℕ ↦ ((attenuatorKraus b η l (ψ + φ) ⊗ₜ[ℂ] b l : H ⊗[ℂ] H) :
            UniformSpace.Completion (H ⊗[ℂ] H))) (Ψ₁ + Ψ₂) :=
          (h₁.add h₂).congr_fun fun l ↦ by
            simp [map_add, TensorProduct.add_tmul, UniformSpace.Completion.coe_add]
        rw [hadd.tsum_eq, h₁.tsum_eq, h₂.tsum_eq]
      map_smul' := fun c ψ ↦ by
        obtain ⟨Ψ, hΨ, _⟩ := attenuatorStinespring_hasSum b hη ψ
        have hsm : HasSum (fun l : ℕ ↦ ((attenuatorKraus b η l (c • ψ) ⊗ₜ[ℂ] b l : H ⊗[ℂ] H) :
            UniformSpace.Completion (H ⊗[ℂ] H))) (c • Ψ) :=
          (hΨ.const_smul c).congr_fun fun l ↦ by
            rw [map_smul, ← TensorProduct.smul_tmul', UniformSpace.Completion.coe_smul]
        rw [RingHom.id_apply, hsm.tsum_eq, hΨ.tsum_eq] }
  norm_map' ψ := by
    obtain ⟨Ψ, hΨ, hnorm⟩ := attenuatorStinespring_hasSum b hη ψ
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [hΨ.tsum_eq, hnorm]

omit [CompleteSpace H] in
theorem attenuatorStinespring_apply (b : HilbertBasis ℕ ℂ H) {η : ℂ} (hη : ‖η‖ ≤ 1) (ψ : H) :
    attenuatorStinespring b η hη ψ = ∑' l : ℕ,
      ((attenuatorKraus b η l ψ ⊗ₜ[ℂ] b l : H ⊗[ℂ] H) :
        UniformSpace.Completion (H ⊗[ℂ] H)) := by rfl

omit [CompleteSpace H] in
/-- Action of the attenuator Stinespring isometry on coherent vectors:
`V_η |α⟩ = |η α⟩ ⊗ |√(1 - ‖η‖^2) α⟩`. -/
theorem attenuatorStinespring_coherentVec (b : HilbertBasis ℕ ℂ H) {η : ℂ} (hη : ‖η‖ ≤ 1)
    (α : ℂ) :
    attenuatorStinespring b η hη (coherentVec b α) =
      ((coherentVec b (η * α) ⊗ₜ[ℂ]
        coherentVec b ((Real.sqrt (1 - ‖η‖ ^ 2) : ℂ) * α) : H ⊗[ℂ] H) :
          UniformSpace.Completion (H ⊗[ℂ] H)) := by
  let β : ℂ := (Real.sqrt (1 - ‖η‖ ^ 2) : ℂ) * α
  let L : H →L[ℂ] UniformSpace.Completion (H ⊗[ℂ] H) :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ ((coherentVec b (η * α) ⊗ₜ[ℂ] v : H ⊗[ℂ] H) :
          UniformSpace.Completion (H ⊗[ℂ] H))
        map_add' := fun u v ↦ by
          simp [TensorProduct.tmul_add, UniformSpace.Completion.coe_add]
        map_smul' := fun c v ↦ by
          simp [TensorProduct.tmul_smul, UniformSpace.Completion.coe_smul] }
      1
      (fun v ↦ by
        rw [one_mul]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hsq_c : ⟪((coherentVec b (η * α) ⊗ₜ[ℂ] v : H ⊗[ℂ] H) :
            UniformSpace.Completion (H ⊗[ℂ] H)),
            ((coherentVec b (η * α) ⊗ₜ[ℂ] v : H ⊗[ℂ] H) :
            UniformSpace.Completion (H ⊗[ℂ] H))⟫_ℂ = ⟪v, v⟫_ℂ := by
          rw [UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul,
            inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_coherentVec]
          simp
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hsq_c
        have hsq : ‖((coherentVec b (η * α) ⊗ₜ[ℂ] v : H ⊗[ℂ] H) :
            UniformSpace.Completion (H ⊗[ℂ] H))‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast hsq_c
        nlinarith [norm_nonneg v, norm_nonneg ((coherentVec b (η * α) ⊗ₜ[ℂ] v : H ⊗[ℂ] H) :
          UniformSpace.Completion (H ⊗[ℂ] H))])
  have hL (v : H) : L v = ((coherentVec b (η * α) ⊗ₜ[ℂ] v : H ⊗[ℂ] H) :
      UniformSpace.Completion (H ⊗[ℂ] H)) := rfl
  have hhas : HasSum (fun l : ℕ ↦ ((attenuatorKraus b η l (coherentVec b α) ⊗ₜ[ℂ] b l : H ⊗[ℂ] H) :
      UniformSpace.Completion (H ⊗[ℂ] H))) (L (coherentVec b β)) :=
    (L.hasSum (b.hasSum_repr (coherentVec b β))).congr_fun fun l ↦ by
      rw [map_smul, hL, b.repr_apply_apply, attenuatorKraus_coherentVec b hη l α,
        ← TensorProduct.smul_tmul', UniformSpace.Completion.coe_smul]
  rw [attenuatorStinespring_apply, hhas.tsum_eq, hL]

private lemma eq_of_coherentVec_linear {E : Type*} [AddZeroClass E] [SMul ℂ E]
    [TopologicalSpace E] [T2Space E] (b : HilbertBasis ℕ ℂ H) {f₁ f₂ : H → E}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hcoh : ∀ α : ℂ, f₁ (coherentVec b α) = f₂ (coherentVec b α))
    (h0 : f₁ 0 = f₂ 0)
    (hadd₁ : ∀ u₁ u₂, f₁ (u₁ + u₂) = f₁ u₁ + f₁ u₂)
    (hadd₂ : ∀ u₁ u₂, f₂ (u₁ + u₂) = f₂ u₁ + f₂ u₂)
    (hsm₁ : ∀ (c : ℂ) u, f₁ (c • u) = c • f₁ u)
    (hsm₂ : ∀ (c : ℂ) u, f₂ (c • u) = c • f₂ u) (x : H) :
    f₁ x = f₂ x := by
  have hclosed : IsClosed {u : H | f₁ u = f₂ u} := isClosed_eq hf₁ hf₂
  have hspan : (Submodule.span ℂ (Set.range (coherentVec b)) : Set H) ⊆ {u : H | f₁ u = f₂ u} := by
    intro u hu
    exact Submodule.span_induction (p := fun u _ ↦ f₁ u = f₂ u)
      (fun u₀ hu₀ ↦ by rcases hu₀ with ⟨α, rfl⟩; exact hcoh α) h0
      (fun u₁ u₂ _ _ ih₁ ih₂ ↦ by rw [hadd₁, hadd₂, ih₁, ih₂])
      (fun c u₀ _ ih ↦ by rw [hsm₁, hsm₂, ih]) hu
  exact (closure_minimal hspan hclosed) ((dense_span_range_coherentVec b).closure_eq ▸
    Set.mem_univ x)

private lemma eq_of_coherentVec_antilinear {E : Type*} [AddZeroClass E] [SMul ℂ E]
    [TopologicalSpace E] [T2Space E] (b : HilbertBasis ℕ ℂ H) {g₁ g₂ : H → E}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hcoh : ∀ β : ℂ, g₁ (coherentVec b β) = g₂ (coherentVec b β))
    (h0 : g₁ 0 = g₂ 0)
    (hadd₁ : ∀ v₁ v₂, g₁ (v₁ + v₂) = g₁ v₁ + g₁ v₂)
    (hadd₂ : ∀ v₁ v₂, g₂ (v₁ + v₂) = g₂ v₁ + g₂ v₂)
    (hsm₁ : ∀ (c : ℂ) v, g₁ (c • v) = starRingEnd ℂ c • g₁ v)
    (hsm₂ : ∀ (c : ℂ) v, g₂ (c • v) = starRingEnd ℂ c • g₂ v) (x : H) :
    g₁ x = g₂ x := by
  have hclosed : IsClosed {v : H | g₁ v = g₂ v} := isClosed_eq hg₁ hg₂
  have hspan : (Submodule.span ℂ (Set.range (coherentVec b)) : Set H) ⊆ {v : H | g₁ v = g₂ v} := by
    intro v hv
    exact Submodule.span_induction (p := fun v _ ↦ g₁ v = g₂ v)
      (fun v₀ hv₀ ↦ by rcases hv₀ with ⟨β, rfl⟩; exact hcoh β) h0
      (fun v₁ v₂ _ _ ih₁ ih₂ ↦ by rw [hadd₁, hadd₂, ih₁, ih₂])
      (fun c v₀ _ ih ↦ by rw [hsm₁, hsm₂, ih]) hv
  exact (closure_minimal hspan hclosed) ((dense_span_range_coherentVec b).closure_eq ▸
    Set.mem_univ x)

/-- Partial-trace dilation: `Tr_E(V_η |ψ⟩⟨φ| V_η^*) = Φ_η(|ψ⟩⟨φ|)` for all `ψ, φ ∈ H`. -/
theorem partialTraceSnd_attenuatorStinespring (b : HilbertBasis ℕ ℂ H) {η : ℂ} (hη : ‖η‖ ≤ 1)
    (ψ φ : H) :
    (⟨ContinuousLinearMap.partialTraceSnd (attenuatorStinespring b η hη ψ)
        (attenuatorStinespring b η hη φ),
      ContinuousLinearMap.partialTraceSnd_mem_traceClass _ _⟩ : TraceClassEnd H) =
      attenuatorChannel b η (traceClassRankOne ψ φ) := by
  apply TauCeti.OperatorGauge.Carrier.ext
  have hrk_cont_left (v₀ : H) : Continuous fun u : H ↦ traceClassRankOne u v₀ :=
    (LipschitzWith.of_dist_le_mul (K := ⟨‖v₀‖, norm_nonneg v₀⟩) fun u₁ u₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : traceClassRankOne u₁ v₀ - traceClassRankOne u₂ v₀ =
          traceClassRankOne (u₁ - u₂) v₀ := by
        apply TauCeti.OperatorGauge.Carrier.ext; ext x
        simp [toContinuousLinearMap_traceClassRankOne, rankOne_apply]
      rw [hsub, norm_traceClassRankOne, mul_comm]; exact le_rfl).continuous
  have hrk_cont_right (u₀ : H) : Continuous fun v : H ↦ traceClassRankOne u₀ v :=
    (LipschitzWith.of_dist_le_mul (K := ⟨‖u₀‖, norm_nonneg u₀⟩) fun v₁ v₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : traceClassRankOne u₀ v₁ - traceClassRankOne u₀ v₂ =
          traceClassRankOne u₀ (v₁ - v₂) := by
        apply TauCeti.OperatorGauge.Carrier.ext; ext x
        simp [toContinuousLinearMap_traceClassRankOne, rankOne_apply]
      rw [hsub, norm_traceClassRankOne]; exact le_rfl).continuous
  have hcoh (α β : ℂ) : ContinuousLinearMap.partialTraceSnd
      (attenuatorStinespring b η hη (coherentVec b α))
      (attenuatorStinespring b η hη (coherentVec b β)) =
      (attenuatorChannel b η (traceClassRankOne (coherentVec b α)
        (coherentVec b β))).toContinuousLinearMap := by
    rw [attenuatorStinespring_coherentVec, attenuatorStinespring_coherentVec,
      ContinuousLinearMap.partialTraceSnd_coe_tmul]
    have hhas := (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _).hasSum
      (hasSum_attenuatorKraus b η (traceClassRankOne (coherentVec b α) (coherentVec b β)))
    simp_rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] at hhas
    let sα : ℂ := (Real.sqrt (1 - ‖η‖ ^ 2) : ℂ) * α
    let sβ : ℂ := (Real.sqrt (1 - ‖η‖ ^ 2) : ℂ) * β
    have hterm (l : ℕ) : (unitaryConjCLM (attenuatorKraus b η l)
        (traceClassRankOne (coherentVec b α) (coherentVec b β))).toContinuousLinearMap =
        (⟪coherentVec b sβ, b l⟫_ℂ * ⟪b l, coherentVec b sα⟫_ℂ) •
          rankOne ℂ (coherentVec b (η * α)) (coherentVec b (η * β)) := by
      ext v
      simp only [toContinuousLinearMap_unitaryConjCLM,
        toContinuousLinearMap_traceClassRankOne, comp_apply, smul_apply, rankOne_apply,
        ContinuousLinearMap.adjoint_inner_right, map_smul, attenuatorKraus_coherentVec b hη l α,
        attenuatorKraus_coherentVec b hη l β, inner_smul_left, smul_smul]
      dsimp only [sα, sβ]
      rw [inner_conj_symm (coherentVec b ((Real.sqrt (1 - ‖η‖ ^ 2) : ℂ) * β)) (b l)]
      congr 1; ring
    have hhas_s : HasSum (fun l : ℕ ↦ ⟪coherentVec b sβ, b l⟫_ℂ * ⟪b l, coherentVec b sα⟫_ℂ)
        ⟪coherentVec b sβ, coherentVec b sα⟫_ℂ := by
      rw [← b.tsum_inner_mul_inner (coherentVec b sβ) (coherentVec b sα)]
      exact (b.summable_inner_mul_inner _ _).hasSum
    have hhas2 : HasSum (fun l : ℕ ↦ (unitaryConjCLM (attenuatorKraus b η l)
        (traceClassRankOne (coherentVec b α) (coherentVec b β))).toContinuousLinearMap)
        (⟪coherentVec b sβ, coherentVec b sα⟫_ℂ •
          rankOne ℂ (coherentVec b (η * α)) (coherentVec b (η * β))) := by
      simp_rw [hterm]; exact hhas_s.smul_const _
    exact (hhas.unique hhas2).symm
  have hrk_zero_left (v : H) : traceClassRankOne (0 : H) v = 0 := by
    apply TauCeti.OperatorGauge.Carrier.ext; ext x
    simp [toContinuousLinearMap_traceClassRankOne]
  have hrk_zero_right (u : H) : traceClassRankOne u (0 : H) = 0 := by
    apply TauCeti.OperatorGauge.Carrier.ext; ext x
    simp [toContinuousLinearMap_traceClassRankOne]
  have hrk_add_left (u₁ u₂ v : H) : traceClassRankOne (u₁ + u₂) v =
      traceClassRankOne u₁ v + traceClassRankOne u₂ v := by
    apply TauCeti.OperatorGauge.Carrier.ext; ext x
    simp [toContinuousLinearMap_traceClassRankOne, rankOne_apply]
  have hrk_smul_left (c : ℂ) (u v : H) : traceClassRankOne (c • u) v =
      c • traceClassRankOne u v := by
    apply TauCeti.OperatorGauge.Carrier.ext; ext x
    simp [toContinuousLinearMap_traceClassRankOne, rankOne_apply, smul_smul]
  have hrk_add_right (u v₁ v₂ : H) : traceClassRankOne u (v₁ + v₂) =
      traceClassRankOne u v₁ + traceClassRankOne u v₂ := by
    apply TauCeti.OperatorGauge.Carrier.ext; ext x
    simp [toContinuousLinearMap_traceClassRankOne, rankOne_apply]
  have hrk_smul_right (c : ℂ) (u v : H) : traceClassRankOne u (c • v) =
      starRingEnd ℂ c • traceClassRankOne u v := by
    apply TauCeti.OperatorGauge.Carrier.ext; ext x
    simp [toContinuousLinearMap_traceClassRankOne, rankOne_apply, smul_smul]
  let bhs : ContinuousLinearMap.HilbertDual ℂ H →L[ℂ] H :=
    ContinuousLinearMap.bipartiteToHS (𝕜 := ℂ) (attenuatorStinespring b η hη ψ)
  have hleft (ψ' : H) (β : ℂ) : ContinuousLinearMap.partialTraceSnd
      (attenuatorStinespring b η hη ψ') (attenuatorStinespring b η hη (coherentVec b β)) =
      (attenuatorChannel b η (traceClassRankOne ψ'
        (coherentVec b β))).toContinuousLinearMap := by
    have hpt_left : Continuous fun u : H ↦ ContinuousLinearMap.partialTraceSnd
        (attenuatorStinespring b η hη u) (attenuatorStinespring b η hη (coherentVec b β)) := by
      simp_rw [ContinuousLinearMap.partialTraceSnd_def]
      let R : H →L[ℂ] ContinuousLinearMap.HilbertDual ℂ H :=
        ContinuousLinearMap.adjoint (ContinuousLinearMap.bipartiteToHS (𝕜 := ℂ)
          (attenuatorStinespring b η hη (coherentVec b β)))
      have hcompR : Continuous fun T : ContinuousLinearMap.HilbertDual ℂ H →L[ℂ] H ↦
          T ∘L R :=
        ((ContinuousLinearMap.compL ℂ H (ContinuousLinearMap.HilbertDual ℂ H) H).flip R).continuous
      exact hcompR.comp ((ContinuousLinearMap.bipartiteToHS (𝕜 := ℂ)).continuous.comp
        (attenuatorStinespring b η hη).toContinuousLinearMap.continuous)
    have hch_left : Continuous fun u : H ↦ (attenuatorChannel b η
        (traceClassRankOne u (coherentVec b β))).toContinuousLinearMap :=
      ((TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _).continuous.comp
        ((attenuatorChannel b η).continuous.comp
          (hrk_cont_left (coherentVec b β)))).congr fun u ↦
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply _
    exact eq_of_coherentVec_linear b hpt_left hch_left (fun α ↦ hcoh α β)
      (by simp [hrk_zero_left, ContinuousLinearMap.partialTraceSnd_def])
      (fun u₁ u₂ ↦ by rw [map_add, ContinuousLinearMap.partialTraceSnd_add_left])
      (fun u₁ u₂ ↦ by rw [hrk_add_left, map_add,
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add])
      (fun c u ↦ by rw [map_smul, ContinuousLinearMap.partialTraceSnd_smul_left])
      (fun c u ↦ by rw [hrk_smul_left, map_smul,
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul])
      ψ'
  have hpt_right : Continuous fun v : H ↦ ContinuousLinearMap.partialTraceSnd
      (attenuatorStinespring b η hη ψ) (attenuatorStinespring b η hη v) := by
    simp_rw [ContinuousLinearMap.partialTraceSnd_def]
    have hcompL : Continuous fun T : H →L[ℂ] ContinuousLinearMap.HilbertDual ℂ H ↦
        bhs ∘L T :=
      (ContinuousLinearMap.compL ℂ H (ContinuousLinearMap.HilbertDual ℂ H) H bhs).continuous
    exact hcompL.comp (ContinuousLinearMap.adjoint.continuous.comp
      ((ContinuousLinearMap.bipartiteToHS (𝕜 := ℂ)).continuous.comp
        (attenuatorStinespring b η hη).toContinuousLinearMap.continuous))
  have hch_right : Continuous fun v : H ↦ (attenuatorChannel b η
      (traceClassRankOne ψ v)).toContinuousLinearMap :=
    ((TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _).continuous.comp
      ((attenuatorChannel b η).continuous.comp (hrk_cont_right ψ))).congr fun v ↦
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply _
  exact eq_of_coherentVec_antilinear b hpt_right hch_right (fun β ↦ hleft ψ β)
    (by simp [hrk_zero_right, ContinuousLinearMap.partialTraceSnd_def])
    (fun v₁ v₂ ↦ by rw [map_add, ContinuousLinearMap.partialTraceSnd_add_right])
    (fun v₁ v₂ ↦ by rw [hrk_add_right, map_add,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add])
    (fun c v ↦ by rw [map_smul, ContinuousLinearMap.partialTraceSnd_smul_right])
    (fun c v ↦ by rw [hrk_smul_right, map_smul,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul])
    φ

/-- Pure-state partial-trace factorization: if `Tr_E(|Ψ⟩⟨Ψ|) = |u⟩⟨u|` for a unit vector
`u : H₁`, then `Ψ = u ⊗ φ` for some unit vector `φ : H₂`. -/
theorem exists_tmul_of_partialTraceSnd_eq_rankOne
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {Ψ : UniformSpace.Completion (H₁ ⊗[ℂ] H₂)} {u : H₁} (hu : ‖u‖ = 1)
    (hpt : ContinuousLinearMap.partialTraceSnd Ψ Ψ = rankOne ℂ u u) :
    ∃ φ : H₂, ‖φ‖ = 1 ∧
      Ψ = ((u ⊗ₜ[ℂ] φ : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) := by
  let B : ContinuousLinearMap.HilbertDual ℂ H₂ →L[ℂ] H₁ :=
    ContinuousLinearMap.bipartiteToHS (𝕜 := ℂ) Ψ
  have hBB : B ∘L ContinuousLinearMap.adjoint B = rankOne ℂ u u := by
    rw [← ContinuousLinearMap.partialTraceSnd_def, hpt]
  have hu_self : ⟪u, u⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hu]; simp
  have horth {w : H₁} (hw : ⟪u, w⟫_ℂ = 0) : ContinuousLinearMap.adjoint B w = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ)]
    calc ⟪ContinuousLinearMap.adjoint B w, ContinuousLinearMap.adjoint B w⟫_ℂ
        = ⟪(B ∘L ContinuousLinearMap.adjoint B) w, w⟫_ℂ := by
            rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪rankOne ℂ u u w, w⟫_ℂ := by rw [hBB]
      _ = 0 := by rw [rankOne_apply, hw, zero_smul, inner_zero_left]
  have hadj_apply (x : H₁) :
      ContinuousLinearMap.adjoint B x = ⟪u, x⟫_ℂ • ContinuousLinearMap.adjoint B u := by
    have hsplit : x = (x - ⟪u, x⟫_ℂ • u) + ⟪u, x⟫_ℂ • u := by abel
    have hw : ⟪u, x - ⟪u, x⟫_ℂ • u⟫_ℂ = 0 := by
      rw [inner_sub_right, inner_smul_right, hu_self, mul_one, sub_self]
    conv_lhs => rw [hsplit]
    rw [map_add, horth hw, zero_add, map_smul]
  let φ : H₂ := (ContinuousLinearMap.HilbertDual.toDualEquiv ℂ H₂).symm
    (ContinuousLinearMap.adjoint B u)
  have hφ_dual : ContinuousLinearMap.HilbertDual.toDualEquiv ℂ H₂ φ =
      ContinuousLinearMap.adjoint B u :=
    LinearIsometryEquiv.apply_symm_apply _ _
  have hadj_eq :
      ContinuousLinearMap.adjoint (ContinuousLinearMap.bipartiteToHS (𝕜 := ℂ)
        ((u ⊗ₜ[ℂ] φ : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) =
        ContinuousLinearMap.adjoint B := by
    rw [ContinuousLinearMap.adjoint_bipartiteToHS_coe_tmul, hφ_dual]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [rankOne_apply, (hadj_apply x).symm]
  let Δ : UniformSpace.Completion (H₁ ⊗[ℂ] H₂) :=
    Ψ - ((u ⊗ₜ[ℂ] φ : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))
  have hadj_Δ :
      ContinuousLinearMap.adjoint (ContinuousLinearMap.bipartiteToHS (𝕜 := ℂ) Δ) = 0 := by
    change ContinuousLinearMap.adjoint (ContinuousLinearMap.bipartiteToHS (𝕜 := ℂ)
      (Ψ - ((u ⊗ₜ[ℂ] φ : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂)))) = 0
    rw [map_sub, map_sub, hadj_eq, sub_self]
  have hpt_Δ : ContinuousLinearMap.partialTraceSnd Δ Δ = 0 := by
    rw [ContinuousLinearMap.partialTraceSnd_def, hadj_Δ, ContinuousLinearMap.comp_zero]
  have hΔ : Δ = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), ← ContinuousLinearMap.operatorTrace_partialTraceSnd Δ Δ,
      hpt_Δ, ContinuousLinearMap.operatorTrace_zero]
  have hΨ : Ψ = ((u ⊗ₜ[ℂ] φ : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) :=
    sub_eq_zero.1 hΔ
  refine ⟨φ, ?_, hΨ⟩
  have hrank : ⟪φ, φ⟫_ℂ • rankOne ℂ u u = rankOne ℂ u u := by
    rw [← ContinuousLinearMap.partialTraceSnd_coe_tmul, ← hΨ, hpt]
  have hφ_self : ⟪φ, φ⟫_ℂ = 1 := by
    have h1 := congrArg (fun T : H₁ →L[ℂ] H₁ ↦ ⟪u, T u⟫_ℂ) hrank
    rw [smul_apply, rankOne_apply, hu_self, one_smul, inner_smul_right, hu_self, mul_one] at h1
    exact h1
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hφ_self
  have hr : ‖φ‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using hφ_self)
  nlinarith [norm_nonneg φ]

omit [CompleteSpace H] in
private lemma inner_env_of_stinespring_coherentVec (b : HilbertBasis ℕ ℂ H) {η : ℂ} (hη : ‖η‖ ≤ 1)
    {H_E : Type*} [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E]
    (V' : H →ₗᵢ[ℂ] UniformSpace.Completion (H ⊗[ℂ] H_E)) (φ : ℂ → H_E)
    (hV' : ∀ α : ℂ, V' (coherentVec b α) =
      ((coherentVec b (η * α) ⊗ₜ[ℂ] φ α : H ⊗[ℂ] H_E) : UniformSpace.Completion (H ⊗[ℂ] H_E)))
    (α β : ℂ) :
    ⟪φ α, φ β⟫_ℂ = ⟪coherentVec b ((Real.sqrt (1 - ‖η‖ ^ 2) : ℂ) * α),
      coherentVec b ((Real.sqrt (1 - ‖η‖ ^ 2) : ℂ) * β)⟫_ℂ := by
  have h1 : ⟪V' (coherentVec b α), V' (coherentVec b β)⟫_ℂ =
      ⟪coherentVec b α, coherentVec b β⟫_ℂ := V'.inner_map_map _ _
  have h2 : ⟪attenuatorStinespring b η hη (coherentVec b α),
      attenuatorStinespring b η hη (coherentVec b β)⟫_ℂ =
      ⟪coherentVec b α, coherentVec b β⟫_ℂ := (attenuatorStinespring b η hη).inner_map_map _ _
  rw [hV', hV', UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul] at h1
  rw [attenuatorStinespring_coherentVec, attenuatorStinespring_coherentVec,
    UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul] at h2
  have hne : ⟪coherentVec b (η * α), coherentVec b (η * β)⟫_ℂ ≠ 0 := by
    rw [inner_coherentVec]; exact Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

/-- Uniqueness of the attenuator Stinespring dilation on coherent states (`‖η‖ < 1`): any linear
isometry `V' : H →ₗᵢ[ℂ] H ⊗ H_E` satisfying `Tr_E(V' |α⟩⟨α| V'^*) = |η α⟩⟨η α|` for all `α : ℂ`
factors uniquely through `attenuatorStinespring b η` as `(1_H ⊗ W) V_η = V'` for an environment
linear isometry `W : H →ₗᵢ[ℂ] H_E`. -/
theorem existsUnique_envIsometry_attenuatorStinespring_of_coherentState
    (b : HilbertBasis ℕ ℂ H) {η : ℂ} (hη : ‖η‖ < 1)
    {H_E : Type*} [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [CompleteSpace H_E]
    (V' : H →ₗᵢ[ℂ] UniformSpace.Completion (H ⊗[ℂ] H_E))
    (hV' : ∀ α : ℂ, ContinuousLinearMap.partialTraceSnd (V' (coherentVec b α))
      (V' (coherentVec b α)) = (coherentState b (η * α)).toContinuousLinearMap) :
    ∃! W : H →ₗᵢ[ℂ] H_E,
      ∀ ψ : H, (W.lTensor H).completion (attenuatorStinespring b η hη.le ψ) = V' ψ := by
  have hex (α : ℂ) : ∃ φ : H_E, ‖φ‖ = 1 ∧
      V' (coherentVec b α) =
        ((coherentVec b (η * α) ⊗ₜ[ℂ] φ : H ⊗[ℂ] H_E) :
          UniformSpace.Completion (H ⊗[ℂ] H_E)) :=
    exists_tmul_of_partialTraceSnd_eq_rankOne (norm_coherentVec b (η * α))
      ((hV' α).trans (toContinuousLinearMap_coherentState b (η * α)))
  let φ : ℂ → H_E := fun α ↦ Classical.choose (hex α)
  have hV'_coh (α : ℂ) : V' (coherentVec b α) =
      ((coherentVec b (η * α) ⊗ₜ[ℂ] φ α : H ⊗[ℂ] H_E) :
        UniformSpace.Completion (H ⊗[ℂ] H_E)) :=
    (Classical.choose_spec (hex α)).2
  have hs_pos : 0 < Real.sqrt (1 - ‖η‖ ^ 2) :=
    Real.sqrt_pos.2 (by nlinarith [norm_nonneg η])
  have hs_ne : (Real.sqrt (1 - ‖η‖ ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs_pos.ne'
  let ψ : ℂ → H_E := fun γ ↦ φ ((Real.sqrt (1 - ‖η‖ ^ 2) : ℂ)⁻¹ * γ)
  have hgram (γ₁ γ₂ : ℂ) : ⟪ψ γ₁, ψ γ₂⟫_ℂ = ⟪coherentVec b γ₁, coherentVec b γ₂⟫_ℂ := by
    have h := inner_env_of_stinespring_coherentVec b hη.le V' φ hV'_coh
      ((Real.sqrt (1 - ‖η‖ ^ 2) : ℂ)⁻¹ * γ₁) ((Real.sqrt (1 - ‖η‖ ^ 2) : ℂ)⁻¹ * γ₂)
    simpa [ψ, ← mul_assoc, mul_inv_cancel₀ hs_ne] using h
  let L₁ : (ℂ →₀ ℂ) →ₗ[ℂ] H := Finsupp.linearCombination ℂ (coherentVec b)
  let L₂ : (ℂ →₀ ℂ) →ₗ[ℂ] H_E := Finsupp.linearCombination ℂ ψ
  have hnorm_eq (c : ℂ →₀ ℂ) : ‖L₂ c‖ = ‖L₁ c‖ := by
    have hinner : ⟪L₂ c, L₂ c⟫_ℂ = ⟪L₁ c, L₁ c⟫_ℂ := by
      simp only [L₁, L₂, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, hgram]
    have hsq : ‖L₂ c‖ ^ 2 = ‖L₁ c‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hinner]
    nlinarith [norm_nonneg (L₂ c), norm_nonneg (L₁ c)]
  have hker : LinearMap.ker L₁ ≤ LinearMap.ker L₂ := fun c hc ↦ by
    rw [LinearMap.mem_ker] at hc ⊢
    exact norm_eq_zero.1 ((hnorm_eq c).trans (by rw [hc, norm_zero]))
  let S : Submodule ℂ H := Submodule.span ℂ (Set.range (coherentVec b))
  have hrange : LinearMap.range L₁ = S := Finsupp.range_linearCombination ℂ
  let T₀ : S →ₗ[ℂ] H_E := (LinearMap.ker L₁).liftQ L₂ hker ∘ₗ
    (LinearMap.quotKerEquivRange L₁).symm.toLinearMap ∘ₗ
    (LinearEquiv.ofEq _ _ hrange.symm).toLinearMap
  have hT₀_norm (x : S) : ‖T₀ x‖ = ‖x‖ := by
    have hx : x.1 ∈ LinearMap.range L₁ := hrange.symm ▸ x.2
    obtain ⟨c, hc⟩ := hx
    have hmk : (LinearMap.quotKerEquivRange L₁).symm ⟨x.1, hrange.symm ▸ x.2⟩ =
        Submodule.Quotient.mk c := by
      apply (LinearMap.quotKerEquivRange L₁).injective
      rw [LinearEquiv.apply_symm_apply]; ext; exact hc.symm
    have hval : T₀ x = L₂ c := by
      change (LinearMap.ker L₁).liftQ L₂ hker
        ((LinearMap.quotKerEquivRange L₁).symm ⟨x.1, hrange.symm ▸ x.2⟩) = L₂ c
      rw [hmk, Submodule.liftQ_apply]
    rw [hval, hnorm_eq c, hc]; rfl
  let T₀c : S →L[ℂ] H_E := T₀.mkContinuous 1 fun x ↦ by rw [one_mul, hT₀_norm]
  have hdense : DenseRange (S.subtypeL : S → H) := by
    simpa [DenseRange, Submodule.coe_subtypeL, Subtype.range_coe] using
      dense_span_range_coherentVec b
  have hind : IsUniformInducing (S.subtypeL : S → H) := S.subtypeₗᵢ.isometry.isUniformInducing
  let Wc : H →L[ℂ] H_E := T₀c.extend S.subtypeL
  have hWc_norm (x : H) : ‖Wc x‖ = ‖x‖ := by
    have hclosed : IsClosed {y : H | ‖Wc y‖ = ‖y‖} :=
      isClosed_eq (continuous_norm.comp Wc.continuous) continuous_norm
    have hsub : Set.range (S.subtypeL : S → H) ⊆ {y : H | ‖Wc y‖ = ‖y‖} := by
      rintro _ ⟨y, rfl⟩
      change ‖Wc (S.subtypeL y)‖ = ‖S.subtypeL y‖
      rw [ContinuousLinearMap.extend_eq T₀c hdense hind y]
      exact hT₀_norm y
    exact (closure_minimal hsub hclosed) (hdense.closure_eq ▸ Set.mem_univ x)
  let W : H →ₗᵢ[ℂ] H_E := ⟨Wc.toLinearMap, hWc_norm⟩
  have hW_coh (γ : ℂ) : W (coherentVec b γ) = ψ γ := by
    let y : S := ⟨coherentVec b γ, Submodule.subset_span ⟨γ, rfl⟩⟩
    change Wc (S.subtypeL y) = ψ γ
    rw [ContinuousLinearMap.extend_eq T₀c hdense hind y]
    have hc : L₁ (Finsupp.single γ 1) = y.1 := by simp [L₁, y]
    have hmk : (LinearMap.quotKerEquivRange L₁).symm ⟨y.1, hrange.symm ▸ y.2⟩ =
        Submodule.Quotient.mk (Finsupp.single γ 1) := by
      apply (LinearMap.quotKerEquivRange L₁).injective
      rw [LinearEquiv.apply_symm_apply]; ext; exact hc.symm
    change (LinearMap.ker L₁).liftQ L₂ hker
      ((LinearMap.quotKerEquivRange L₁).symm ⟨y.1, hrange.symm ▸ y.2⟩) = ψ γ
    rw [hmk, Submodule.liftQ_apply]; simp [L₂]
  have hlt_coh (W₀ : H →ₗᵢ[ℂ] H_E) (α : ℂ) :
      (W₀.lTensor H).completion (attenuatorStinespring b η hη.le (coherentVec b α)) =
        ((coherentVec b (η * α) ⊗ₜ[ℂ]
          W₀ (coherentVec b ((Real.sqrt (1 - ‖η‖ ^ 2) : ℂ) * α)) : H ⊗[ℂ] H_E) :
          UniformSpace.Completion (H ⊗[ℂ] H_E)) := by
    rw [attenuatorStinespring_coherentVec, LinearIsometry.coe_completion,
      UniformSpace.Completion.map_coe (W₀.lTensor H).isometry.uniformContinuous,
      LinearIsometry.lTensor_apply, LinearMap.lTensor_tmul]; rfl
  have hW_all : ∀ u : H,
      (W.lTensor H).completion (attenuatorStinespring b η hη.le u) = V' u := by
    have hclm : ((W.lTensor H).completion.toContinuousLinearMap.comp
        (attenuatorStinespring b η hη.le).toContinuousLinearMap) =
        V'.toContinuousLinearMap := by
      refine ContinuousLinearMap.ext_on (dense_span_range_coherentVec b) fun _ ⟨α, hα⟩ ↦ ?_
      subst hα
      change (W.lTensor H).completion (attenuatorStinespring b η hη.le (coherentVec b α)) =
        V' (coherentVec b α)
      rw [hlt_coh W α, hW_coh, show ψ ((Real.sqrt (1 - ‖η‖ ^ 2) : ℂ) * α) = φ α by
        dsimp only [ψ]; rw [← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul], hV'_coh]
    exact fun u ↦ congrArg
      (fun f : H →L[ℂ] UniformSpace.Completion (H ⊗[ℂ] H_E) ↦ f u) hclm
  refine ⟨W, hW_all, fun W' hW' ↦ ?_⟩
  apply LinearIsometry.ext; intro x
  have hclm : W'.toContinuousLinearMap = W.toContinuousLinearMap :=
    ContinuousLinearMap.ext_on (dense_span_range_coherentVec b) fun _ ⟨γ, hγ⟩ ↦ by
      subst hγ
      let α : ℂ := (Real.sqrt (1 - ‖η‖ ^ 2) : ℂ)⁻¹ * γ
      have harg : (Real.sqrt (1 - ‖η‖ ^ 2) : ℂ) * α = γ := by
        dsimp only [α]; rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
      have heq := (hW' (coherentVec b α)).trans (hW_all (coherentVec b α)).symm
      rw [hlt_coh W' α, hlt_coh W α, harg] at heq
      have hdiff : ((coherentVec b (η * α) ⊗ₜ[ℂ]
          (W' (coherentVec b γ) - W (coherentVec b γ)) : H ⊗[ℂ] H_E) :
          UniformSpace.Completion (H ⊗[ℂ] H_E)) = 0 := by
        rw [TensorProduct.tmul_sub, UniformSpace.Completion.coe_sub, sub_eq_zero]
        exact heq
      have hnorm : ‖W' (coherentVec b γ) - W (coherentVec b γ)‖ = 0 := by
        have h0 := congrArg norm hdiff
        rw [UniformSpace.Completion.norm_coe, TensorProduct.norm_tmul, norm_coherentVec,
          one_mul, norm_zero] at h0
        exact h0
      exact sub_eq_zero.1 (norm_eq_zero.1 hnorm)
  exact congrArg (fun f : H →L[ℂ] H_E ↦ f x) hclm

/-- Uniqueness of the attenuator Stinespring dilation (`‖η‖ < 1`): any linear isometry
`V' : H →ₗᵢ[ℂ] H ⊗ H_E` dilating `attenuatorChannel b η` via
`Tr_E(V' |ψ⟩⟨ψ| V'^*) = Φ_η(|ψ⟩⟨ψ|)` for all `ψ : H` factors uniquely through
`attenuatorStinespring b η` as `(1_H ⊗ W) V_η = V'` for an environment linear isometry
`W : H →ₗᵢ[ℂ] H_E`. -/
theorem existsUnique_envIsometry_attenuatorStinespring
    (b : HilbertBasis ℕ ℂ H) {η : ℂ} (hη : ‖η‖ < 1)
    {H_E : Type*} [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [CompleteSpace H_E]
    (V' : H →ₗᵢ[ℂ] UniformSpace.Completion (H ⊗[ℂ] H_E))
    (hV' : ∀ ψ : H, ContinuousLinearMap.partialTraceSnd (V' ψ) (V' ψ) =
      (attenuatorChannel b η (traceClassRankOne ψ ψ)).toContinuousLinearMap) :
    ∃! W : H →ₗᵢ[ℂ] H_E,
      ∀ ψ : H, (W.lTensor H).completion (attenuatorStinespring b η hη.le ψ) = V' ψ := by
  refine existsUnique_envIsometry_attenuatorStinespring_of_coherentState b hη V' fun α ↦ ?_
  rw [hV' (coherentVec b α), ← coherentState_def, attenuatorChannel_coherentState b hη.le]

/-- Environment-isometry uniqueness on coherent states when `‖η‖ = 1` over the minimal
1-dimensional environment space `ℂ ∙ b 0`: any isometry `V' : H →ₗᵢ[ℂ] H ⊗ H_E` satisfying
`Tr_E(V' |α⟩⟨α| V'^*) = |η α⟩⟨η α|` factors uniquely through `attenuatorStinespring b η` as
`(1_H ⊗ (W ∘ P_0)) V_η = V'` for a linear isometry `W : (ℂ ∙ b 0) →ₗᵢ[ℂ] H_E`. -/
theorem existsUnique_envIsometry_attenuatorStinespring_of_norm_eq_one_of_coherentState
    (b : HilbertBasis ℕ ℂ H) {η : ℂ} (hη : ‖η‖ = 1)
    {H_E : Type*} [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [CompleteSpace H_E]
    (V' : H →ₗᵢ[ℂ] UniformSpace.Completion (H ⊗[ℂ] H_E))
    (hV' : ∀ α : ℂ, ContinuousLinearMap.partialTraceSnd (V' (coherentVec b α))
      (V' (coherentVec b α)) = (coherentState b (η * α)).toContinuousLinearMap) :
    ∃! W : (ℂ ∙ b 0) →ₗᵢ[ℂ] H_E,
      ∀ ψ : H,
        ((W.toContinuousLinearMap.comp (Submodule.orthogonalProjectionOnto (ℂ ∙ b 0))).lTensor
          H).completion (attenuatorStinespring b η hη.le ψ) = V' ψ := by
  have hex (α : ℂ) : ∃ φ : H_E, ‖φ‖ = 1 ∧
      V' (coherentVec b α) =
        ((coherentVec b (η * α) ⊗ₜ[ℂ] φ : H ⊗[ℂ] H_E) :
          UniformSpace.Completion (H ⊗[ℂ] H_E)) :=
    exists_tmul_of_partialTraceSnd_eq_rankOne (norm_coherentVec b (η * α))
      ((hV' α).trans (toContinuousLinearMap_coherentState b (η * α)))
  let φ : ℂ → H_E := fun α ↦ Classical.choose (hex α)
  have hV'_coh (α : ℂ) : V' (coherentVec b α) =
      ((coherentVec b (η * α) ⊗ₜ[ℂ] φ α : H ⊗[ℂ] H_E) :
        UniformSpace.Completion (H ⊗[ℂ] H_E)) :=
    (Classical.choose_spec (hex α)).2
  have hs0 : Real.sqrt (1 - ‖η‖ ^ 2) = 0 := by rw [hη, one_pow, sub_self, Real.sqrt_zero]
  have hgram (α β : ℂ) : ⟪φ α, φ β⟫_ℂ = 1 := by
    have h := inner_env_of_stinespring_coherentVec b hη.le V' φ hV'_coh α β
    simpa [hs0, inner_self_eq_norm_sq_to_K, b.orthonormal.1 0] using h
  have hφ_const (α : ℂ) : φ α = φ 0 := by
    rw [← sub_eq_zero, ← norm_eq_zero]
    have hsq : ⟪φ α - φ 0, φ α - φ 0⟫_ℂ = 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        hgram α α, hgram α 0, hgram 0 α, hgram 0 0]
      ring
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hsq
    have hr : ‖φ α - φ 0‖ ^ 2 = 0 := Complex.ofReal_injective (by simpa using hsq)
    exact sq_eq_zero_iff.1 hr
  have hnorm0 : ‖φ 0‖ = 1 := by
    have hsq : ⟪φ 0, φ 0⟫_ℂ = 1 := hgram 0 0
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hsq
    have hr : ‖φ 0‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using hsq)
    nlinarith [norm_nonneg (φ 0)]
  let f : (ℂ ∙ b 0) →ₗᵢ[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun x ↦ ⟪b 0, x.1⟫_ℂ
          map_add' := fun x y ↦ by simp
          map_smul' := fun c x ↦ by simp }
      norm_map' := fun x ↦ by
        rcases Submodule.mem_span_singleton.1 x.2 with ⟨c, hc⟩
        change ‖⟪b 0, x.1⟫_ℂ‖ = ‖x.1‖
        rw [← hc, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), b.orthonormal.1 0,
          norm_smul, b.orthonormal.1 0, mul_one]
        simp }
  let W : (ℂ ∙ b 0) →ₗᵢ[ℂ] H_E :=
    { toLinearMap := (LinearMap.toSpanSingleton ℂ H_E (φ 0)).comp f.toLinearMap
      norm_map' := fun x ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.toSpanSingleton_apply,
          norm_smul, hnorm0, mul_one]
        exact f.norm_map x }
  have hst_coh (α : ℂ) :
      attenuatorStinespring b η hη.le (coherentVec b α) =
        ((coherentVec b (η * α) ⊗ₜ[ℂ] b 0 : H ⊗[ℂ] H) :
          UniformSpace.Completion (H ⊗[ℂ] H)) := by
    rw [attenuatorStinespring_coherentVec, hs0, Complex.ofReal_zero, zero_mul, coherentVec_zero]
  let proj : H →L[ℂ] (ℂ ∙ b 0) := Submodule.orthogonalProjectionOnto (ℂ ∙ b 0)
  have hlt_coh (W₀ : (ℂ ∙ b 0) →ₗᵢ[ℂ] H_E) (α : ℂ) :
      ((W₀.toContinuousLinearMap.comp proj).lTensor H).completion
        (attenuatorStinespring b η hη.le (coherentVec b α)) =
        ((coherentVec b (η * α) ⊗ₜ[ℂ]
          W₀ ⟨b 0, Submodule.mem_span_singleton_self (b 0)⟩ : H ⊗[ℂ] H_E) :
          UniformSpace.Completion (H ⊗[ℂ] H_E)) := by
    rw [hst_coh α, ContinuousLinearMap.coe_completion,
      UniformSpace.Completion.map_coe
        ((W₀.toContinuousLinearMap.comp proj).lTensor H).uniformContinuous,
      ContinuousLinearMap.lTensor_tmul, comp_apply]
    have hproj : proj (b 0) = ⟨b 0, Submodule.mem_span_singleton_self (b 0)⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
        ⟨b 0, Submodule.mem_span_singleton_self (b 0)⟩
    rw [hproj]; rfl
  have hW0 : W ⟨b 0, Submodule.mem_span_singleton_self (b 0)⟩ = φ 0 := by
    simp [W, f, b.orthonormal.1 0]
  have hW_all : ∀ u : H,
      ((W.toContinuousLinearMap.comp proj).lTensor H).completion
        (attenuatorStinespring b η hη.le u) = V' u := by
    have hclm : (((W.toContinuousLinearMap.comp proj).lTensor H).completion.comp
        (attenuatorStinespring b η hη.le).toContinuousLinearMap) =
        V'.toContinuousLinearMap := by
      refine ContinuousLinearMap.ext_on (dense_span_range_coherentVec b) fun _ ⟨α, hα⟩ ↦ ?_
      subst hα
      change ((W.toContinuousLinearMap.comp proj).lTensor H).completion
        (attenuatorStinespring b η hη.le (coherentVec b α)) = V' (coherentVec b α)
      rw [hlt_coh W α, hW0, ← hφ_const α, hV'_coh]
    exact fun u ↦ congrArg
      (fun g : H →L[ℂ] UniformSpace.Completion (H ⊗[ℂ] H_E) ↦ g u) hclm
  refine ⟨W, hW_all, fun W' hW' ↦ ?_⟩
  have hW'0 : W' ⟨b 0, Submodule.mem_span_singleton_self (b 0)⟩ =
      W ⟨b 0, Submodule.mem_span_singleton_self (b 0)⟩ := by
    have heq := (hW' (coherentVec b 0)).trans (hW_all (coherentVec b 0)).symm
    change ((W'.toContinuousLinearMap.comp proj).lTensor H).completion
        (attenuatorStinespring b η hη.le (coherentVec b 0)) =
      ((W.toContinuousLinearMap.comp proj).lTensor H).completion
        (attenuatorStinespring b η hη.le (coherentVec b 0)) at heq
    rw [hlt_coh W' 0, hlt_coh W 0, mul_zero, coherentVec_zero] at heq
    have hdiff : ((b 0 ⊗ₜ[ℂ] (W' ⟨b 0, Submodule.mem_span_singleton_self (b 0)⟩ -
        W ⟨b 0, Submodule.mem_span_singleton_self (b 0)⟩) : H ⊗[ℂ] H_E) :
        UniformSpace.Completion (H ⊗[ℂ] H_E)) = 0 := by
      rw [TensorProduct.tmul_sub, UniformSpace.Completion.coe_sub, sub_eq_zero]
      exact heq
    have hnorm : ‖W' ⟨b 0, Submodule.mem_span_singleton_self (b 0)⟩ -
        W ⟨b 0, Submodule.mem_span_singleton_self (b 0)⟩‖ = 0 := by
      have h0 := congrArg norm hdiff
      rw [UniformSpace.Completion.norm_coe, TensorProduct.norm_tmul, b.orthonormal.1 0,
        one_mul, norm_zero] at h0
      exact h0
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm)
  apply LinearIsometry.ext; intro x
  rcases Submodule.mem_span_singleton.1 x.2 with ⟨c, hc⟩
  have hx : x = c • ⟨b 0, Submodule.mem_span_singleton_self (b 0)⟩ := by
    ext; exact hc.symm
  rw [hx, map_smul, map_smul, hW'0]

/-- Environment-isometry uniqueness when `‖η‖ = 1` over the minimal 1-dimensional environment
space `ℂ ∙ b 0`: any linear isometry `V' : H →ₗᵢ[ℂ] H ⊗ H_E` dilating `attenuatorChannel b η`
via `Tr_E(V' |ψ⟩⟨ψ| V'^*) = Φ_η(|ψ⟩⟨ψ|)` for all `ψ : H` factors uniquely through
`attenuatorStinespring b η` as `(1_H ⊗ (W ∘ P_0)) V_η = V'` for
`W : (ℂ ∙ b 0) →ₗᵢ[ℂ] H_E`. -/
theorem existsUnique_envIsometry_attenuatorStinespring_of_norm_eq_one
    (b : HilbertBasis ℕ ℂ H) {η : ℂ} (hη : ‖η‖ = 1)
    {H_E : Type*} [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [CompleteSpace H_E]
    (V' : H →ₗᵢ[ℂ] UniformSpace.Completion (H ⊗[ℂ] H_E))
    (hV' : ∀ ψ : H, ContinuousLinearMap.partialTraceSnd (V' ψ) (V' ψ) =
      (attenuatorChannel b η (traceClassRankOne ψ ψ)).toContinuousLinearMap) :
    ∃! W : (ℂ ∙ b 0) →ₗᵢ[ℂ] H_E,
      ∀ ψ : H,
        ((W.toContinuousLinearMap.comp (Submodule.orthogonalProjectionOnto (ℂ ∙ b 0))).lTensor
          H).completion (attenuatorStinespring b η hη.le ψ) = V' ψ := by
  refine existsUnique_envIsometry_attenuatorStinespring_of_norm_eq_one_of_coherentState
    b hη V' fun α ↦ ?_
  rw [hV' (coherentVec b α), ← coherentState_def, attenuatorChannel_coherentState b hη.le]

/-! #### Lack of uniform continuity in `η` -/

/-- For any distinct `η₁, η₂` in the closed unit disk, the trace-norm operator distance between
`attenuatorChannel b η₁` and `attenuatorChannel b η₂` equals `2`. -/
theorem norm_attenuatorChannel_sub_eq_two (b : HilbertBasis ℕ ℂ H) {η₁ η₂ : ℂ}
    (hη₁ : ‖η₁‖ ≤ 1) (hη₂ : ‖η₂‖ ≤ 1) (hne : η₁ ≠ η₂) :
    ‖attenuatorChannel b η₁ - attenuatorChannel b η₂‖ = 2 := by
  refine le_antisymm ?_ ?_
  · calc ‖attenuatorChannel b η₁ - attenuatorChannel b η₂‖
        ≤ ‖attenuatorChannel b η₁‖ + ‖attenuatorChannel b η₂‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_attenuatorChannel_le_one b η₁)
          (norm_attenuatorChannel_le_one b η₂)
      _ = 2 := by norm_num
  · have hd_pos : 0 < ‖η₁ - η₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
    have hlower (r : ℝ) : 2 * Real.sqrt (1 - Real.exp (-(r ^ 2 * ‖η₁ - η₂‖ ^ 2))) ≤
        ‖attenuatorChannel b η₁ - attenuatorChannel b η₂‖ := by
      have h1 := (attenuatorChannel b η₁ - attenuatorChannel b η₂).le_opNorm
        (coherentState b (r : ℂ))
      rw [norm_coherentState, mul_one, sub_apply, attenuatorChannel_coherentState b hη₁,
        attenuatorChannel_coherentState b hη₂, coherentState_def, coherentState_def,
        norm_traceClassRankOne_self_sub_self (norm_coherentVec b _) (norm_coherentVec b _)] at h1
      have hov : ‖⟪coherentVec b (η₂ * (r : ℂ)), coherentVec b (η₁ * (r : ℂ))⟫_ℂ‖ ^ 2 =
          Real.exp (-(r ^ 2 * ‖η₁ - η₂‖ ^ 2)) := by
        rw [inner_coherentVec, Complex.norm_exp, ← Real.exp_nat_mul, Nat.cast_ofNat]
        congr 1
        simp only [← Complex.normSq_eq_norm_sq, RCLike.star_def, Complex.normSq_apply,
          Complex.div_ofNat_re, Complex.neg_re, Complex.sub_re, Complex.ofReal_re,
          Complex.mul_re, Complex.mul_im, Complex.sub_im, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
        ring
      rwa [hov] at h1
    have htend : Tendsto (fun n : ℕ ↦ 2 * Real.sqrt (1 - Real.exp (-((n : ℝ) ^ 2 * ‖η₁ - η₂‖ ^ 2))))
        atTop (𝓝 2) := by
      have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) ^ 2 * ‖η₁ - η₂‖ ^ 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          ((tendsto_pow_atTop two_ne_zero).atTop_mul_const hd_pos |>.comp
            tendsto_natCast_atTop_atTop))
      have hcont : Continuous (fun x : ℝ ↦ 2 * Real.sqrt (1 - x)) :=
        continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))
      have hcomp := (hcont.tendsto 0).comp hexp
      rw [sub_zero, Real.sqrt_one, mul_one] at hcomp
      exact hcomp.congr fun _ ↦ rfl
    exact le_of_tendsto htend (Eventually.of_forall fun n ↦ hlower (n : ℝ))

end CompleteAttenuator

end AttenuatorChannel

end Papers.arxiv_2409_06469
