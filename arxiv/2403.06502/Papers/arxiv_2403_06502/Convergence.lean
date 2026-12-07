module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kananart Kuwaranancharoen, Lei Xin, Shreyas
   Sundaram, "Scalable Distributed Optimization of Multi-Dimensional Functions Despite Byzantine
   Adversaries", arXiv:2403.06502 (v2), https://arxiv.org/abs/2403.06502v2, DOI:
   https://doi.org/10.1109/TSIPN.2024.3379844. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06502.AuxAndConsensus
public import Papers.arxiv_2403_06502.GradientStep

/-!
# Envelope Bounds, Finite-Time Convergence, and Main Convergence Theorems

Formalizes the convergence-region proofs of Kuwaranancharoen, Xin, and Sundaram
(`arXiv:2403.06502v2`) for `alg: DMM_filter` (`((2d + 1)F + 1)`-robustness) and `alg: D_filter`
(`(2F + 1)`-robustness): bounding sequence `φ[k]` (`phiInit`, `phiBound`, `nuCoeff`,
`lem: two bounds`), sequence contradiction (`not_exists_sq_update_seq`, `lem: update imp`),
finite-time ball convergence (`prop: finite time`), asymptotic convergence (`dmm_convergence`,
`df_convergence`, `thm: convergence`), and exact-init hyper-rectangle containment
(`yInf_mem_hyperrect_of_exact_init`).

## Source correspondence

- `contents/sec-result.tex`: `thm: convergence`, `\eqref{eqn: phi[k0]}`, `\eqref{eqn: phi k+1}`,
  `lem: two bounds`, `lem: update imp`, `prop: finite time`.
- `contents/sec-supp_proof_conv.tex`: Sections 2 and 3 (`sec: proof_main_2`, `sec: proof_main_3`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2403_06502

open Filter

/-! ### Bounding sequence `φ[k]` and `lem: update imp` -/

section SequenceDefs

/-- Bounding sequence `φ[k]` (`\eqref{eqn: phi[k0]}` and `\eqref{eqn: phi k+1}`), constant `φ₀` on
`[0, k₀]` and evolving by `φ[k+1]^2 = max((s*)^2, (φ[k] + 2β e^{-αk})^2 - ν η[k])` for `k ≥ k₀`. -/
noncomputable def phiBound (k₀ : ℕ) (φ₀ sStar α β ν : ℝ) (η : ℕ → ℝ) : ℕ → ℝ
  | 0 => φ₀
  | k + 1 =>
    if k < k₀ then φ₀
    else Real.sqrt (max (sStar ^ 2)
      ((phiBound k₀ φ₀ sStar α β ν η k + 2 * β * Real.exp (-α * (k : ℝ))) ^ 2 - ν * η k))

lemma phiBound_of_le {k₀ : ℕ} {φ₀ sStar α β ν : ℝ} {η : ℕ → ℝ} {k : ℕ} (hk : k ≤ k₀) :
    phiBound k₀ φ₀ sStar α β ν η k = φ₀ := by
  cases k with | zero => rfl | succ k => simp [phiBound, Nat.lt_of_succ_le hk]

lemma phiBound_succ {k₀ : ℕ} {φ₀ sStar α β ν : ℝ} {η : ℕ → ℝ} {k : ℕ} (hk : k₀ ≤ k) :
    phiBound k₀ φ₀ sStar α β ν η (k + 1) = Real.sqrt (max (sStar ^ 2)
      ((phiBound k₀ φ₀ sStar α β ν η k + 2 * β * Real.exp (-α * (k : ℝ))) ^ 2 - ν * η k)) := by
  simp [phiBound, Nat.not_lt.mpr hk]

lemma phiBound_sq_succ {k₀ : ℕ} {φ₀ sStar α β ν : ℝ} {η : ℕ → ℝ} {k : ℕ} (hk : k₀ ≤ k) :
    phiBound k₀ φ₀ sStar α β ν η (k + 1) ^ 2 = max (sStar ^ 2)
      ((phiBound k₀ φ₀ sStar α β ν η k + 2 * β * Real.exp (-α * (k : ℝ))) ^ 2 - ν * η k) := by
  rw [phiBound_succ hk, Real.sq_sqrt (le_max_of_le_left (sq_nonneg sStar))]

lemma phiBound_nonneg {k₀ : ℕ} {φ₀ sStar α β ν : ℝ} {η : ℕ → ℝ} (hφ : 0 ≤ φ₀) (k : ℕ) :
    0 ≤ phiBound k₀ φ₀ sStar α β ν η k := by
  cases k with
  | zero => exact hφ
  | succ k => by_cases hk : k < k₀ <;> simp [phiBound, hk, hφ, Real.sqrt_nonneg]

lemma le_phiBound_succ {k₀ : ℕ} {φ₀ sStar α β ν : ℝ} {η : ℕ → ℝ} {k : ℕ} (hk : k₀ ≤ k) :
    sStar ≤ phiBound k₀ φ₀ sStar α β ν η (k + 1) := by
  rw [phiBound_succ hk]; exact Real.le_sqrt_of_sq_le (le_max_left _ _)

private lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ∑ ℓ ∈ Finset.range k, r ^ ℓ ≤ 1 / (1 - r) := by
  have hmul : (1 - r) * ∑ ℓ ∈ Finset.range k, r ^ ℓ = 1 - r ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  rw [le_div_iff₀' (sub_pos.mpr hr1), hmul]; linarith [pow_nonneg hr0 k]

private lemma exists_step_le_of_harmonic {η : ℕ → ℝ} (hη : IsHarmonicStepSize η) {c : ℝ}
    (hc : 0 < c) : ∃ kStar : ℕ, η kStar ≤ c := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hη.tendsto_zero) c hc
  have hd := hN N le_rfl
  exact ⟨N, by simpa [Real.dist_eq, abs_of_pos (hη.pos N)] using hd.le⟩

/-- For any nonnegative, non-summable sequence `ηHat`, `γ₁ ≥ 0`, `γ₂ > 0`, and `|lam| < 1`, there
is no nonnegative sequence `u` satisfying
`u(k + 1)^2 = (u k + γ₁ * lam^k)^2 - γ₂ * ηHat k`. -/
theorem not_exists_sq_update_seq {ηHat : ℕ → ℝ} (hη_nn : ∀ k : ℕ, 0 ≤ ηHat k)
    (hη_nsum : ¬ Summable ηHat) {γ₁ γ₂ lam : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 < γ₂)
    (hlam : |lam| < 1) :
    ¬ ∃ u : ℕ → ℝ, (∀ k : ℕ, 0 ≤ u k) ∧
      ∀ k : ℕ, u (k + 1) ^ 2 = (u k + γ₁ * lam ^ k) ^ 2 - γ₂ * ηHat k := by
  rintro ⟨u, hu_nn, hrec⟩
  have h1lam : 0 < 1 - |lam| := sub_pos.mpr hlam
  have hlam2_lt : lam ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg lam]
  have hstep_lin : ∀ k : ℕ, u (k + 1) ≤ u k + γ₁ * |lam| ^ k := fun k ↦ by
    have hsq : u (k + 1) ^ 2 ≤ (u k + γ₁ * lam ^ k) ^ 2 := by
      have := mul_nonneg hγ₂.le (hη_nn k); linarith [hrec k]
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (hu_nn (k + 1)), Real.sqrt_sq_eq_abs] at hsqrt
    refine hsqrt.trans ((abs_add_le _ _).trans_eq ?_)
    rw [abs_of_nonneg (hu_nn k), abs_mul, abs_of_nonneg hγ₁, abs_pow]
  set uBar := u 0 + γ₁ / (1 - |lam|)
  have hu_ub : ∀ k : ℕ, u k ≤ uBar := fun k ↦ by
    have hlin : ∀ n : ℕ, u n ≤ u 0 + γ₁ * ∑ ℓ ∈ Finset.range n, |lam| ^ ℓ := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, mul_add]; linarith [hstep_lin n]
    have hgeom := mul_le_mul_of_nonneg_left (geom_sum_le_inv (abs_nonneg lam) hlam k) hγ₁
    dsimp only [uBar]; linarith [hlin k, show γ₁ * (1 / (1 - |lam|)) = γ₁ / (1 - |lam|) by ring]
  have huBar_nn : 0 ≤ uBar := (hu_nn 0).trans (hu_ub 0)
  have hsq_rec : ∀ k : ℕ, u k ^ 2 ≤ u 0 ^ 2 +
      2 * γ₁ * uBar * ∑ ℓ ∈ Finset.range k, |lam| ^ ℓ +
      γ₁ ^ 2 * ∑ ℓ ∈ Finset.range k, (lam ^ 2) ^ ℓ - γ₂ * ∑ ℓ ∈ Finset.range k, ηHat ℓ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hcross : lam ^ k * u k ≤ |lam| ^ k * uBar :=
        (mul_le_mul_of_nonneg_right (by rw [← abs_pow]; exact le_abs_self _) (hu_nn k)).trans
          (mul_le_mul_of_nonneg_left (hu_ub k) (pow_nonneg (abs_nonneg lam) k))
      have hmul_c := mul_le_mul_of_nonneg_left hcross (by positivity : 0 ≤ 2 * γ₁)
      have hpow2 : (lam ^ k) ^ 2 = (lam ^ 2) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]
      have hup : u (k + 1) ^ 2 = u k ^ 2 + 2 * γ₁ * (lam ^ k * u k) +
          γ₁ ^ 2 * (lam ^ 2) ^ k - γ₂ * ηHat k := by rw [hrec k, ← hpow2]; ring
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]; linarith
  have hbound : ∀ k : ℕ, ∑ ℓ ∈ Finset.range k, ηHat ℓ ≤
      (u 0 ^ 2 + 2 * γ₁ * uBar / (1 - |lam|) + γ₁ ^ 2 / (1 - lam ^ 2)) / γ₂ := fun k ↦ by
    have hm1 := (mul_le_mul_of_nonneg_left (geom_sum_le_inv (abs_nonneg lam) hlam k)
      (by positivity : 0 ≤ 2 * γ₁ * uBar)).trans_eq
      (by ring : 2 * γ₁ * uBar * (1 / (1 - |lam|)) = 2 * γ₁ * uBar / (1 - |lam|))
    have hm2 := (mul_le_mul_of_nonneg_left (geom_sum_le_inv (sq_nonneg lam) hlam2_lt k)
      (sq_nonneg γ₁)).trans_eq (by ring : γ₁ ^ 2 * (1 / (1 - lam ^ 2)) = γ₁ ^ 2 / (1 - lam ^ 2))
    exact (le_div_iff₀ hγ₂).mpr (by linarith [hsq_rec k, sq_nonneg (u k)])
  exact hη_nsum (summable_of_sum_range_le hη_nn hbound)

private lemma exists_k4_exp_le_step {η : ℕ → ℝ} (hη : IsHarmonicStepSize η)
    {α β ν φBar : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hν : 0 < ν) (hφBar : 0 ≤ φBar) :
    ∃ k₄ : ℕ, ∀ k ≥ k₄,
      (4 * β / ν) * (φBar * Real.exp (-α * (k : ℝ)) + β * Real.exp (-2 * α * (k : ℝ))) ≤ η k := by
  rcases isHarmonicStepSize_iff.mp hη with ⟨c₁, hc₁, c₂, hc₂, hform⟩
  set C := (4 * β / ν) * (φBar + β)
  have hC_nn : 0 ≤ C := by positivity
  obtain ⟨k₄, hk₄⟩ := exists_nat_gt (max 1 (max c₂ (8 * C / (c₁ * α ^ 2))))
  refine ⟨k₄, fun k hk ↦ ?_⟩
  have hk_real : (k₄ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) :=
    zero_lt_one.trans (lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hk₄) hk_real)
  have hc₂_lt : c₂ < (k : ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hk₄) hk_real
  have hk_bd : 8 * C / (c₁ * α ^ 2) < (k : ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hk₄) hk_real
  have hexp_2 : Real.exp (-2 * α * (k : ℝ)) ≤ Real.exp (-α * (k : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hquad_exp : ((α / 2) * (k : ℝ)) ^ 2 ≤ Real.exp (α * (k : ℝ)) := by
    have hadd := Real.add_one_le_exp ((α / 2) * (k : ℝ))
    have hsq := pow_le_pow_left₀ (by positivity)
      (show (α / 2) * (k : ℝ) ≤ Real.exp ((α / 2) * (k : ℝ)) by linarith) 2
    rwa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * ((α / 2) * (k : ℝ)) = α * (k : ℝ) by ring] at hsq
  have hexp_inv : Real.exp (-α * (k : ℝ)) ≤ 4 / (α ^ 2 * (k : ℝ) ^ 2) := by
    rw [show -α * (k : ℝ) = -(α * (k : ℝ)) by ring, Real.exp_neg, ← one_div]
    refine (div_le_div_of_nonneg_left zero_le_one (by positivity) hquad_exp).trans_eq ?_
    field_simp [hα.ne', hk_pos.ne']; norm_num
  have hC_bd : ((k : ℝ) + c₂) * (C * Real.exp (-α * (k : ℝ))) ≤ c₁ := by
    have h8 : 8 * C ≤ c₁ * (α ^ 2 * (k : ℝ)) := by linarith [(div_lt_iff₀ (by positivity)).mp hk_bd]
    calc ((k : ℝ) + c₂) * (C * Real.exp (-α * (k : ℝ)))
        ≤ (2 * (k : ℝ)) * (C * (4 / (α ^ 2 * (k : ℝ) ^ 2))) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hexp_inv hC_nn)
            (by positivity) (by positivity)
      _ = (8 * C) / (α ^ 2 * (k : ℝ)) := by field_simp [hα.ne', hk_pos.ne']; ring
      _ ≤ c₁ := (div_le_iff₀ (by positivity)).mpr h8
  have hinner : φBar * Real.exp (-α * (k : ℝ)) + β * Real.exp (-2 * α * (k : ℝ)) ≤
      (φBar + β) * Real.exp (-α * (k : ℝ)) := by linarith [mul_le_mul_of_nonneg_left hexp_2 hβ]
  have hlhs_le : (4 * β / ν) * (φBar * Real.exp (-α * (k : ℝ)) +
      β * Real.exp (-2 * α * (k : ℝ))) ≤ C * Real.exp (-α * (k : ℝ)) :=
    (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq (by dsimp only [C]; ring)
  rw [hform k]
  exact hlhs_le.trans ((le_div_iff₀' (by positivity : (0 : ℝ) < (k : ℝ) + c₂)).mpr hC_bd)

end SequenceDefs

/-! ### Envelope bounds (`lem: two bounds`), finite-time ball convergence, and main theorems -/

section EnvelopeAndConvergence

variable {V : Type*}

/-- Initial envelope value `φ[k₀]` (`\eqref{eqn: phi[k0]}`). -/
noncomputable def phiInit {d : ℕ} (A : Set V)
    (x : ℕ → V → EuclideanSpace ℝ (Fin d)) (yInf : EuclideanSpace ℝ (Fin d))
    (α β L : ℝ) (η : ℕ → ℝ) (k₀ : ℕ) : ℝ :=
  sSup ((fun i : V ↦ ‖x 0 i - yInf‖) '' Aᶜ) +
    2 * β * ∑ k ∈ Finset.range k₀, Real.exp (-α * (k : ℝ)) + L * ∑ k ∈ Finset.range k₀, η k

lemma phiInit_def {d : ℕ} (A : Set V)
    (x : ℕ → V → EuclideanSpace ℝ (Fin d)) (yInf : EuclideanSpace ℝ (Fin d))
    (α β L : ℝ) (η : ℕ → ℝ) (k₀ : ℕ) :
    phiInit A x yInf α β L η k₀ = sSup ((fun i : V ↦ ‖x 0 i - yInf‖) '' Aᶜ) +
      2 * β * ∑ k ∈ Finset.range k₀, Real.exp (-α * (k : ℝ)) +
      L * ∑ k ∈ Finset.range k₀, η k := by rfl

private lemma phiInit_nonneg {d : ℕ} (A : Set V)
    (x : ℕ → V → EuclideanSpace ℝ (Fin d)) (yInf : EuclideanSpace ℝ (Fin d))
    {α β L : ℝ} {η : ℕ → ℝ} (hβ : 0 ≤ β) (hL : 0 ≤ L) (hStep : IsHarmonicStepSize η)
    (k₀ : ℕ) : 0 ≤ phiInit A x yInf α β L η k₀ := by
  rw [phiInit_def]
  exact add_nonneg (add_nonneg (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _)
    (mul_nonneg (mul_nonneg zero_le_two hβ) (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)))
    (mul_nonneg hL (Finset.sum_nonneg fun k _ ↦ (hStep.pos k).le))

/-- Descent rate coefficient `ν := (1 / 2) * inf_{i ∈ ℛ} b_i * L̲_i`. -/
noncomputable def nuCoeff {d : ℕ} (A : Set V)
    (xStar : V → EuclideanSpace ℝ (Fin d)) (yInf : EuclideanSpace ℝ (Fin d))
    (δ θ : V → ℝ → ℝ) (ξ ε : ℝ) : ℝ :=
  (1 / 2 : ℝ) * sInf ((fun i : V ↦
    linearMargin (tildeR (xStar i) yInf) (θ i ε) (convRadius A xStar yInf δ θ ξ ε) *
      underL ε (δ i ε)) '' Aᶜ)

lemma nuCoeff_def {d : ℕ} (A : Set V)
    (xStar : V → EuclideanSpace ℝ (Fin d)) (yInf : EuclideanSpace ℝ (Fin d))
    (δ θ : V → ℝ → ℝ) (ξ ε : ℝ) :
    nuCoeff A xStar yInf δ θ ξ ε = (1 / 2 : ℝ) * sInf ((fun i : V ↦
      linearMargin (tildeR (xStar i) yInf) (θ i ε) (convRadius A xStar yInf δ θ ξ ε) *
        underL ε (δ i ε)) '' Aᶜ) := by rfl

private lemma finite_nonempty_sInf_pos [Finite V] {A : Set V} (hR : Aᶜ.Nonempty)
    {g : V → ℝ} (hg : ∀ i ∈ Aᶜ, 0 < g i) :
    0 < sInf (g '' Aᶜ) ∧ ∀ i ∈ Aᶜ, sInf (g '' Aᶜ) ≤ g i := by
  have hfin : Aᶜ.Finite := Set.toFinite Aᶜ
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image hfin.toFinset g (hfin.toFinset_nonempty.mpr hR)
  have hle : g i₀ ≤ sInf (g '' Aᶜ) :=
    le_csInf (hR.image g) fun _ ⟨j, hj, h⟩ ↦ h ▸ hmin j (hfin.mem_toFinset.mpr hj)
  exact ⟨lt_of_lt_of_le (hg i₀ (hfin.mem_toFinset.mp hi₀)) hle,
    fun i hi ↦ csInf_le (Set.Finite.image g hfin).bddBelow ⟨i, hi, rfl⟩⟩

private lemma convRadius_margins_pos [Finite V] {d : ℕ} {A : Set V} (hR : Aᶜ.Nonempty)
    (xStar : V → EuclideanSpace ℝ (Fin d)) (yInf : EuclideanSpace ℝ (Fin d))
    (δ θ : V → ℝ → ℝ) {ξ ε : ℝ} (hδ : ∀ i ∈ Aᶜ, 0 < δ i ε)
    (hθ : ∀ i ∈ Aᶜ, θ i ε ∈ Set.Ico 0 (Real.pi / 2)) (hξ : 0 < ξ) :
    let sStar := convRadius A xStar yInf δ θ ξ ε
    0 < sStar ∧ (∀ i ∈ Aᶜ, tildeR (xStar i) yInf + δ i ε + ξ ≤ sStar) ∧
      (∀ i ∈ Aᶜ, tildeR (xStar i) yInf < sStar) ∧
      (∀ i ∈ Aᶜ, 0 < quadCoeffPlus (tildeR (xStar i) yInf) (θ i ε) sStar) ∧
      (∀ i ∈ Aᶜ, 0 < linearMargin (tildeR (xStar i) yInf) (θ i ε) sStar) := by
  dsimp only; set sStar := convRadius A xStar yInf δ θ ξ ε
  have hbdd : BddAbove ((fun i : V ↦ max (tildeR (xStar i) yInf / Real.cos (θ i ε))
      (tildeR (xStar i) yInf + δ i ε)) '' Aᶜ) := (Set.Finite.image _ (Set.toFinite Aᶜ)).bddAbove
  have hRcos : ∀ i ∈ Aᶜ, tildeR (xStar i) yInf / Real.cos (θ i ε) + ξ ≤ sStar := fun i hi ↦ by
    have hsup := (le_max_left _ _).trans (le_csSup hbdd ⟨i, hi, rfl⟩)
    dsimp only [sStar]; rw [convRadius_def]; linarith
  have hRδ : ∀ i ∈ Aᶜ, tildeR (xStar i) yInf + δ i ε + ξ ≤ sStar := fun i hi ↦ by
    have hsup := (le_max_right _ _).trans (le_csSup hbdd ⟨i, hi, rfl⟩)
    dsimp only [sStar]; rw [convRadius_def]; linarith
  have hs_pos : 0 < sStar := by
    rcases hR with ⟨i₀, hi₀⟩; linarith [hRδ i₀ hi₀, tildeR_nonneg (xStar i₀) yInf, hδ i₀ hi₀]
  have hR_lt : ∀ i ∈ Aᶜ, tildeR (xStar i) yInf < sStar := fun i hi ↦ by linarith [hRδ i hi, hδ i hi]
  refine ⟨hs_pos, hRδ, hR_lt,
    fun i hi ↦ quadCoeffPlus_pos (hθ i hi) (tildeR_nonneg _ _) (hR_lt i hi),
    fun i hi ↦ linearMargin_pos (hθ i hi) (tildeR_nonneg _ _) (by linarith [hRcos i hi])⟩

/-- Shared proof of `lem: two bounds` (`sec-result.tex:366-373`) factored over any trajectory
satisfying `IsAuxTrajectory`, `prop: aux inexact`, and the gradient descent step. -/
theorem two_bounds_shared [Fintype V] {d F : ℕ} {G : Digraph V} {A : Set V}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {η : ℕ → ℝ} {ω L : ℝ}
    {x z g y : ℕ → V → EuclideanSpace ℝ (Fin d)} {yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)}
    {xStar : V → EuclideanSpace ℝ (Fin d)} (δ θ : V → ℝ → ℝ) {ξ ε : ℝ} (hd : 0 < d)
    (hcard : 2 ≤ Fintype.card V) (hFpos : 0 < F) (hf : ∀ i ∈ Aᶜ, ConvexOn ℝ Set.univ (f i))
    (hGrad : HasBoundedSubgradients f L) (hStep : IsHarmonicStepSize η) (hFLoc : IsFLocal G A F)
    (hRob : IsRRobust G (2 * F + 1)) (hR : Aᶜ.Nonempty)
    (hδ : ∀ i ∈ Aᶜ, ∀ ε' > 0, IsSublevelRadius (f i) (xStar i) ε' (δ i ε'))
    (hθ : ∀ i ∈ Aᶜ, ∀ ε' > 0, IsSubgradAngleBound (f i) (xStar i) ε' (θ i ε'))
    (hξ : 0 < ξ) (hε : 0 < ε) (hAux : IsAuxTrajectory G A F ω y yAdv)
    (hz_inexact : ∀ k : ℕ, ∀ i ∈ Aᶜ, ‖z k i - auxLimit A y‖ ≤
      sSup ((fun j : V ↦ ‖x k j - auxLimit A y‖) '' Aᶜ) + 2 * ‖y k i - auxLimit A y‖)
    (hGradStep : ∀ k : ℕ, ∀ i ∈ Aᶜ,
      g k i ∈ euclideanSubdiff (f i) (z k i) ∧ x (k + 1) i = z k i - η k • g k i) :
    let yInf := auxLimit A y; let sStar := convRadius A xStar yInf δ θ ξ ε
    let α := auxRate A ω; let β := auxPrefactor A y ω; let ν := nuCoeff A xStar yInf δ θ ξ ε
    0 < ν ∧ ∃ k₀ : ℕ, (∀ k ≥ k₀, ∀ i ∈ Aᶜ,
        ‖x k i - yInf‖ ≤ phiBound k₀ (phiInit A x yInf α β L η k₀) sStar α β ν η k) ∧
      ∃ φBar ≥ 0, ∀ k ≥ k₀, phiBound k₀ (phiInit A x yInf α β L η k₀) sStar α β ν η k < φBar := by
  dsimp only
  set yInf := auxLimit A y; set sStar := convRadius A xStar yInf δ θ ξ ε
  set α := auxRate A ω; set β := auxPrefactor A y ω; set ν := nuCoeff A xStar yInf δ θ ξ ε
  obtain ⟨hL_pos, hL_ub⟩ := hasBoundedSubgradients_iff.mp hGrad
  obtain ⟨hα_pos, _, hy_exp, _, _⟩ := auxLimit_spec hd hcard hFpos hFLoc hRob hR hAux
  have hγ_pos : 0 < auxContraction A ω := by
    linarith [(auxContraction_mem_Ico (A := A) (isAuxTrajectory_iff.mp hAux).1
      (omega_le_one_of_isAuxTrajectory hd hR hAux)).1]
  have hβ_nn : 0 ≤ β := by dsimp only [β]; rw [auxPrefactor_def]; positivity
  obtain ⟨hs_pos, hRδ_le, _, ha_pos, hb_pos⟩ := convRadius_margins_pos hR xStar yInf δ θ
    (fun i hi ↦ (isSublevelRadius_iff.mp (hδ i hi ε hε)).1)
    (fun i hi ↦ (isSubgradAngleBound_iff.mp (hθ i hi ε hε)).1) hξ
  obtain ⟨hmAB_pos, hmAB_le⟩ := finite_nonempty_sInf_pos hR (g := fun i ↦
    min (quadCoeffPlus (tildeR (xStar i) yInf) (θ i ε) sStar)
      (linearMargin (tildeR (xStar i) yInf) (θ i ε) sStar))
    (fun i hi ↦ lt_min (ha_pos i hi) (hb_pos i hi))
  obtain ⟨hmB_pos, hmB_le⟩ := finite_nonempty_sInf_pos hR
    (g := fun i ↦ linearMargin (tildeR (xStar i) yInf) (θ i ε) sStar) hb_pos
  obtain ⟨hmBL_pos, hmBL_le⟩ := finite_nonempty_sInf_pos hR (g := fun i ↦
    linearMargin (tildeR (xStar i) yInf) (θ i ε) sStar * underL ε (δ i ε))
    (fun i hi ↦ mul_pos (hb_pos i hi) (underL_pos hε (isSublevelRadius_iff.mp (hδ i hi ε hε)).1))
  have hν_pos : 0 < ν := by dsimp only [ν]; rw [nuCoeff_def]; exact mul_pos (by norm_num) hmBL_pos
  have hν_le : ∀ i ∈ Aᶜ,
      ν ≤ (1 / 2 : ℝ) * linearMargin (tildeR (xStar i) yInf) (θ i ε) sStar * underL ε (δ i ε) :=
    fun i hi ↦ by
      dsimp only [ν]; rw [nuCoeff_def, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hmBL_le i hi) (by norm_num)
  obtain ⟨k₁, hk₁⟩ := exists_step_le_of_harmonic hStep (div_pos hξ hL_pos)
  obtain ⟨k₂, hk₂⟩ := exists_step_le_of_harmonic hStep (div_pos hmAB_pos hL_pos)
  obtain ⟨k₃, hk₃⟩ := exists_step_le_of_harmonic hStep (div_pos hmB_pos (by positivity : 0 < 2 * L))
  set k₀ := max k₁ (max k₂ k₃)
  have hk₂_mul := (le_div_iff₀ hL_pos).mp hk₂
  have hk₃_mul : η k₃ * L ≤ sInf ((fun i : V ↦
      linearMargin (tildeR (xStar i) yInf) (θ i ε) sStar) '' Aᶜ) / 2 := by
    rw [le_div_iff₀ (mul_pos zero_lt_two hL_pos)] at hk₃; linarith
  set φ₀ := phiInit A x yInf α β L η k₀
  have hφ₀_nn : 0 ≤ φ₀ := phiInit_nonneg A x yInf hβ_nn hL_pos.le hStep k₀
  have hinit_le : ∀ k : ℕ, sSup ((fun i : V ↦ ‖x k i - yInf‖) '' Aᶜ) ≤
      sSup ((fun i : V ↦ ‖x 0 i - yInf‖) '' Aᶜ) +
        2 * β * ∑ r ∈ Finset.range k, Real.exp (-α * (r : ℝ)) + L * ∑ r ∈ Finset.range k, η r := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      refine csSup_le (hR.image _) ?_; rintro _ ⟨i, hi, rfl⟩
      obtain ⟨hgi, hxi⟩ := hGradStep k i hi
      have htri : ‖x (k + 1) i - yInf‖ ≤ ‖z k i - yInf‖ + η k * L := by
        rw [hxi, sub_right_comm]
        exact (norm_sub_le _ _).trans (add_le_add le_rfl (by
          rw [norm_smul, Real.norm_of_nonneg (hStep.pos k).le]
          exact mul_le_mul_of_nonneg_left (hL_ub i (z k i) (g k i) hgi) (hStep.pos k).le))
      rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith [hz_inexact k i hi, hy_exp k i hi]
  set Rmax := sSup ((fun j : V ↦ tildeR (xStar j) yInf + δ j ε) '' Aᶜ)
  have hRmax_le : Rmax + ξ ≤ sStar := by
    have hsup : Rmax ≤ sStar - ξ :=
      csSup_le (hR.image _) fun _ ⟨j, hj, h⟩ ↦ by rw [← h]; linarith [hRδ_le j hj]
    linarith
  have h_env : ∀ k ≥ k₀, ∀ i ∈ Aᶜ, ‖x k i - yInf‖ ≤ phiBound k₀ φ₀ sStar α β ν η k := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base =>
      intro i hi; rw [phiBound_of_le le_rfl]
      exact (le_csSup (Set.Finite.image _ (Set.toFinite Aᶜ)).bddAbove ⟨i, hi, rfl⟩).trans
        ((hinit_le k₀).trans_eq (phiInit_def A x yInf α β L η k₀).symm)
    | succ k hk ih =>
      intro i hi; obtain ⟨hgi, hxi⟩ := hGradStep k i hi
      have hs_le_next : sStar ≤ phiBound k₀ φ₀ sStar α β ν η (k + 1) := le_phiBound_succ hk
      by_cases h1 : ‖z k i - yInf‖ ≤ Rmax
      · exact (grad_update_case_one hStep hL_pos (hL_ub i (z k i) (g k i) hgi) hk₁
          ((le_max_left _ _).trans hk) h1 hxi hRmax_le).trans hs_le_next
      · push Not at h1
        have hRi_le : tildeR (xStar i) yInf + δ i ε ≤ Rmax :=
          le_csSup (Set.Finite.image _ (Set.toFinite Aᶜ)).bddAbove ⟨i, hi, rfl⟩
        by_cases h2 : ‖z k i - yInf‖ ≤ sStar
        · exact (grad_update_case_two hStep (((le_max_left _ _).trans (le_max_right _ _)).trans hk)
            h2 (lt_of_le_of_lt hRi_le h1) hgi (hL_ub i (z k i) (g k i) hgi) (hδ i hi ε hε)
            (hθ i hi ε hε) (hk₂_mul.trans (hmAB_le i hi)) hxi).trans hs_le_next
        · push Not at h2
          have hdec := grad_update_decrease_sq (yInf := yInf) hxi (hStep.pos k).le hgi
            (hδ i hi ε hε) (hθ i hi ε hε) (by rw [← tildeR_def]; exact lt_of_le_of_lt hRi_le h1)
          have hlb := deltaAux_lower_bound (hf i hi) hStep
            (((le_max_right _ _).trans (le_max_right _ _)).trans hk) h2
            (by linarith [hRδ_le i hi]) hε (hδ i hi ε hε) (hθ i hi ε hε) hgi
            (hL_ub i (z k i) (g k i) hgi)
            (hk₃_mul.trans (div_le_div_of_nonneg_right (hmB_le i hi) zero_le_two))
          have hν_step := (mul_le_mul_of_nonneg_right (hν_le i hi) (hStep.pos k).le).trans_lt hlb
          have hx_sup : sSup ((fun j ↦ ‖x k j - yInf‖) '' Aᶜ) ≤ phiBound k₀ φ₀ sStar α β ν η k :=
            csSup_le (hR.image _) fun _ ⟨j, hj, h⟩ ↦ h ▸ ih j hj
          have hz_sq_ub := sq_le_sq'
            ((neg_nonpos.mpr (add_nonneg (phiBound_nonneg hφ₀_nn k) (mul_nonneg
              (mul_nonneg zero_le_two hβ_nn) (Real.exp_pos _).le))).trans (norm_nonneg _))
            (by linarith [hz_inexact k i hi, hy_exp k i hi] :
              ‖z k i - yInf‖ ≤ phiBound k₀ φ₀ sStar α β ν η k + 2 * β * Real.exp (-α * (k : ℝ)))
          have hsq_le : ‖x (k + 1) i - yInf‖ ^ 2 ≤ phiBound k₀ φ₀ sStar α β ν η (k + 1) ^ 2 := by
            rw [phiBound_sq_succ hk]; exact le_trans (by linarith) (le_max_right _ _)
          have hsq_abs := sq_le_sq.mp hsq_le
          rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (phiBound_nonneg hφ₀_nn _)] at hsq_abs
  have hexp_lt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα_pos)
  set φBar := max sStar φ₀ + 2 * β / (1 - Real.exp (-α)) + 1
  have hφBar_nn : 0 ≤ φBar := add_nonneg (add_nonneg (le_max_of_le_left hs_pos.le)
    (div_nonneg (by positivity) (sub_pos.mpr hexp_lt).le)) zero_le_one
  have hφ_rec : ∀ k ≥ k₀, phiBound k₀ φ₀ sStar α β ν η k ≤
      max sStar φ₀ + 2 * β * ∑ r ∈ Finset.range k, Real.exp (-α * (r : ℝ)) := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base =>
      rw [phiBound_of_le le_rfl]
      exact (le_max_right sStar φ₀).trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)))
    | succ k hk ih =>
      set M := max sStar (phiBound k₀ φ₀ sStar α β ν η k) + 2 * β * Real.exp (-α * (k : ℝ))
      have hexp_nn : 0 ≤ 2 * β * Real.exp (-α * (k : ℝ)) :=
        mul_nonneg (mul_nonneg zero_le_two hβ_nn) (Real.exp_pos _).le
      have hM_nn : 0 ≤ M := add_nonneg (le_max_of_le_left hs_pos.le) hexp_nn
      have hstep_sq : phiBound k₀ φ₀ sStar α β ν η (k + 1) ^ 2 ≤ M ^ 2 := by
        rw [phiBound_sq_succ hk]
        exact max_le (sq_le_sq' ((neg_nonpos.mpr hM_nn).trans hs_pos.le)
            (le_trans (le_max_left _ _) (le_add_of_nonneg_right hexp_nn)))
          ((sub_le_self _ (mul_nonneg hν_pos.le (hStep.pos k).le)).trans (sq_le_sq'
            ((neg_nonpos.mpr hM_nn).trans (add_nonneg (phiBound_nonneg hφ₀_nn k) hexp_nn))
            (add_le_add (le_max_right _ _) le_rfl)))
      have hnext_le : phiBound k₀ φ₀ sStar α β ν η (k + 1) ≤ M := by
        have hsq := sq_le_sq.mp hstep_sq
        rwa [abs_of_nonneg (phiBound_nonneg hφ₀_nn (k + 1)), abs_of_nonneg hM_nn] at hsq
      have hmax_le : max sStar (phiBound k₀ φ₀ sStar α β ν η k) ≤
          max sStar φ₀ + 2 * β * ∑ r ∈ Finset.range k, Real.exp (-α * (r : ℝ)) :=
        max_le ((le_max_left sStar φ₀).trans (le_add_of_nonneg_right
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)))) ih
      rw [Finset.sum_range_succ, mul_add]; linarith
  have hφ_lt : ∀ k ≥ k₀, phiBound k₀ φ₀ sStar α β ν η k < φBar := fun k hk ↦ by
    have hsum_le : ∑ r ∈ Finset.range k, Real.exp (-α * (r : ℝ)) ≤ 1 / (1 - Real.exp (-α)) :=
      (Finset.sum_congr rfl fun r _ ↦ by rw [← Real.exp_nat_mul, mul_comm]).le.trans
        (geom_sum_le_inv (Real.exp_pos (-α)).le hexp_lt k)
    have hmul_le := (mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 2 * β)).trans_eq
      (by ring : 2 * β * (1 / (1 - Real.exp (-α))) = 2 * β / (1 - Real.exp (-α)))
    linarith [hφ_rec k hk]
  exact ⟨hν_pos, k₀, h_env, φBar, hφBar_nn, hφ_lt⟩

/-- Bounding-sequence envelope for Simultaneous Distance-MinMax Filtering Dynamics
under `((2d + 1)F + 1)`-robustness. -/
theorem two_bounds_of_isDMMTrajectory [Fintype V] {d F : ℕ} {G : Digraph V} {A : Set V}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {η : ℕ → ℝ} {ω L : ℝ}
    {x z g y : ℕ → V → EuclideanSpace ℝ (Fin d)} {xAdv yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)}
    {xStar : V → EuclideanSpace ℝ (Fin d)} (δ θ : V → ℝ → ℝ) {ξ ε : ℝ} (hd : 0 < d)
    (hcard : 2 ≤ Fintype.card V) (hFpos : 0 < F) (hf : ∀ i ∈ Aᶜ, ConvexOn ℝ Set.univ (f i))
    (hGrad : HasBoundedSubgradients f L) (hStep : IsHarmonicStepSize η) (hFLoc : IsFLocal G A F)
    (hRob : IsRRobust G ((2 * d + 1) * F + 1)) (hR : Aᶜ.Nonempty)
    (hδ : ∀ i ∈ Aᶜ, ∀ ε' > 0, IsSublevelRadius (f i) (xStar i) ε' (δ i ε'))
    (hθ : ∀ i ∈ Aᶜ, ∀ ε' > 0, IsSubgradAngleBound (f i) (xStar i) ε' (θ i ε'))
    (hξ : 0 < ξ) (hε : 0 < ε) (hTraj : IsDMMTrajectory G A f η F ω x z g y xAdv yAdv) :
    let yInf := auxLimit A y; let sStar := convRadius A xStar yInf δ θ ξ ε
    let α := auxRate A ω; let β := auxPrefactor A y ω; let ν := nuCoeff A xStar yInf δ θ ξ ε
    0 < ν ∧ ∃ k₀ : ℕ, (∀ k ≥ k₀, ∀ i ∈ Aᶜ,
        ‖x k i - yInf‖ ≤ phiBound k₀ (phiInit A x yInf α β L η k₀) sStar α β ν η k) ∧
      ∃ φBar ≥ 0, ∀ k ≥ k₀, phiBound k₀ (phiInit A x yInf α β L η k₀) sStar α β ν η k < φBar :=
  two_bounds_shared δ θ hd hcard hFpos hf hGrad hStep hFLoc
    (hRob.mono (Nat.succ_le_succ (Nat.mul_le_mul_right F (by omega)))) hR hδ hθ hξ hε
    hTraj.isAuxTrajectory
    (fun k _ hi ↦ norm_z_sub_yInf_le_of_isDMMStep hFLoc ((isDMMTrajectory_iff.mp hTraj).2 k) hi _)
    (fun k i hi ↦ ((isDMMStep_iff.mp ((isDMMTrajectory_iff.mp hTraj).2 k)).2 i hi).2)

/-- Bounding-sequence envelope for Simultaneous Distance Filtering Dynamics under
`(2F + 1)`-robustness. -/
theorem two_bounds_of_isDFTrajectory [Fintype V] {d F : ℕ} {G : Digraph V} {A : Set V}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {η : ℕ → ℝ} {ω L : ℝ}
    {x z g y : ℕ → V → EuclideanSpace ℝ (Fin d)} {xAdv yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)}
    {xStar : V → EuclideanSpace ℝ (Fin d)} (δ θ : V → ℝ → ℝ) {ξ ε : ℝ} (hd : 0 < d)
    (hcard : 2 ≤ Fintype.card V) (hFpos : 0 < F) (hf : ∀ i ∈ Aᶜ, ConvexOn ℝ Set.univ (f i))
    (hGrad : HasBoundedSubgradients f L) (hStep : IsHarmonicStepSize η) (hFLoc : IsFLocal G A F)
    (hRob : IsRRobust G (2 * F + 1)) (hR : Aᶜ.Nonempty)
    (hδ : ∀ i ∈ Aᶜ, ∀ ε' > 0, IsSublevelRadius (f i) (xStar i) ε' (δ i ε'))
    (hθ : ∀ i ∈ Aᶜ, ∀ ε' > 0, IsSubgradAngleBound (f i) (xStar i) ε' (θ i ε'))
    (hξ : 0 < ξ) (hε : 0 < ε) (hTraj : IsDFTrajectory G A f η F ω x z g y xAdv yAdv) :
    let yInf := auxLimit A y; let sStar := convRadius A xStar yInf δ θ ξ ε
    let α := auxRate A ω; let β := auxPrefactor A y ω; let ν := nuCoeff A xStar yInf δ θ ξ ε
    0 < ν ∧ ∃ k₀ : ℕ, (∀ k ≥ k₀, ∀ i ∈ Aᶜ,
        ‖x k i - yInf‖ ≤ phiBound k₀ (phiInit A x yInf α β L η k₀) sStar α β ν η k) ∧
      ∃ φBar ≥ 0, ∀ k ≥ k₀, phiBound k₀ (phiInit A x yInf α β L η k₀) sStar α β ν η k < φBar :=
  two_bounds_shared δ θ hd hcard hFpos hf hGrad hStep hFLoc hRob hR hδ hθ hξ hε
    hTraj.isAuxTrajectory
    (fun k _ hi ↦ norm_z_sub_yInf_le_of_isDFStep hFLoc ((isDFTrajectory_iff.mp hTraj).2 k) hi _)
    (fun k i hi ↦ ((isDFStep_iff.mp ((isDFTrajectory_iff.mp hTraj).2 k)).2 i hi).2)

/-- Shared finite-time ball convergence engine for both resilient filtering dynamics. -/
theorem finite_time_shared [Fintype V] {d F : ℕ} {G : Digraph V} {A : Set V}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {η : ℕ → ℝ} {ω L : ℝ}
    {x z g y : ℕ → V → EuclideanSpace ℝ (Fin d)} {yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)}
    {xStar : V → EuclideanSpace ℝ (Fin d)} (δ θ : V → ℝ → ℝ) {ξ ε : ℝ} (hd : 0 < d)
    (hcard : 2 ≤ Fintype.card V) (hFpos : 0 < F) (hf : ∀ i ∈ Aᶜ, ConvexOn ℝ Set.univ (f i))
    (hGrad : HasBoundedSubgradients f L) (hStep : IsHarmonicStepSize η) (hFLoc : IsFLocal G A F)
    (hRob : IsRRobust G (2 * F + 1)) (hR : Aᶜ.Nonempty)
    (hδ : ∀ i ∈ Aᶜ, ∀ ε' > 0, IsSublevelRadius (f i) (xStar i) ε' (δ i ε'))
    (hθ : ∀ i ∈ Aᶜ, ∀ ε' > 0, IsSubgradAngleBound (f i) (xStar i) ε' (θ i ε'))
    (hξ : 0 < ξ) (hε : 0 < ε) (hAux : IsAuxTrajectory G A F ω y yAdv)
    (hz_inexact : ∀ k : ℕ, ∀ i ∈ Aᶜ, ‖z k i - auxLimit A y‖ ≤
      sSup ((fun j : V ↦ ‖x k j - auxLimit A y‖) '' Aᶜ) + 2 * ‖y k i - auxLimit A y‖)
    (hGradStep : ∀ k : ℕ, ∀ i ∈ Aᶜ,
      g k i ∈ euclideanSubdiff (f i) (z k i) ∧ x (k + 1) i = z k i - η k • g k i) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ i ∈ Aᶜ,
      x k i ∈ Metric.closedBall (auxLimit A y) (convRadius A xStar (auxLimit A y) δ θ ξ ε) := by
  set yInf := auxLimit A y; set sStar := convRadius A xStar yInf δ θ ξ ε
  set α := auxRate A ω; set β := auxPrefactor A y ω; set ν := nuCoeff A xStar yInf δ θ ξ ε
  obtain ⟨hν_pos, k₀, h_env, φBar, hφBar_nn, hφBar_lt⟩ :=
    two_bounds_shared δ θ hd hcard hFpos hf hGrad hStep hFLoc hRob hR hδ hθ hξ hε hAux
      hz_inexact hGradStep
  obtain ⟨hL_pos, _⟩ := hasBoundedSubgradients_iff.mp hGrad
  obtain ⟨hα_pos, _, _, _, _⟩ := auxLimit_spec hd hcard hFpos hFLoc hRob hR hAux
  have hγ_pos : 0 < auxContraction A ω := by
    linarith [(auxContraction_mem_Ico (A := A) (isAuxTrajectory_iff.mp hAux).1
      (omega_le_one_of_isAuxTrajectory hd hR hAux)).1]
  have hβ_nn : 0 ≤ β := by dsimp only [β]; rw [auxPrefactor_def]; positivity
  have hs_pos : 0 < sStar := (convRadius_margins_pos hR xStar yInf δ θ
    (fun i hi ↦ (isSublevelRadius_iff.mp (hδ i hi ε hε)).1)
    (fun i hi ↦ (isSubgradAngleBound_iff.mp (hθ i hi ε hε)).1) hξ).1
  set φ₀ := phiInit A x yInf α β L η k₀
  have hφ₀_nn : 0 ≤ φ₀ := phiInit_nonneg A x yInf hβ_nn hL_pos.le hStep k₀
  let φ := phiBound k₀ φ₀ sStar α β ν η
  obtain ⟨k₄, hk₄⟩ := exists_k4_exp_le_step hStep hα_pos hβ_nn hν_pos hφBar_nn
  set K₀ := max k₀ k₄
  have hdec : ∀ k ≥ K₀, (φ k + 2 * β * Real.exp (-α * (k : ℝ))) ^ 2 - ν * η k > sStar ^ 2 →
      φ (k + 1) < φ k := fun k hk hgt ↦ by
    have hk_k₀ : k₀ ≤ k := (le_max_left _ _).trans hk
    have hk_k₄ : k₄ ≤ k := (le_max_right _ _).trans hk
    have hφ_next_sq : φ (k + 1) ^ 2 = (φ k + 2 * β * Real.exp (-α * (k : ℝ))) ^ 2 - ν * η k := by
      dsimp only [φ]; rw [phiBound_sq_succ hk_k₀, max_eq_right hgt.le]
    have hdiff_neg : (φ k + 2 * β * Real.exp (-α * (k : ℝ))) ^ 2 - ν * η k < φ k ^ 2 := by
      rcases eq_or_lt_of_le hβ_nn with hβ0 | hβ_pos
      · have : 0 < ν * η k := mul_pos hν_pos (hStep.pos k)
        rw [← hβ0]; linarith
      · have hexp2 : Real.exp (-α * (k : ℝ)) ^ 2 = Real.exp (-2 * α * (k : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have hid : (φ k + 2 * β * Real.exp (-α * (k : ℝ))) ^ 2 - ν * η k - φ k ^ 2 =
            4 * β * (φ k * Real.exp (-α * (k : ℝ)) + β * Real.exp (-2 * α * (k : ℝ))) -
              ν * η k := by rw [← hexp2]; ring
        have h1 : 4 * β * (φ k * Real.exp (-α * (k : ℝ)) + β * Real.exp (-2 * α * (k : ℝ))) <
            4 * β * (φBar * Real.exp (-α * (k : ℝ)) + β * Real.exp (-2 * α * (k : ℝ))) :=
          mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right
            (hφBar_lt k hk_k₀) (Real.exp_pos _)) le_rfl) (by positivity : 0 < 4 * β)
        have h2 : 4 * β * (φBar * Real.exp (-α * (k : ℝ)) + β * Real.exp (-2 * α * (k : ℝ))) ≤
            ν * η k := by
          have hmul := mul_le_mul_of_nonneg_left (hk₄ k hk_k₄) hν_pos.le
          rwa [← mul_assoc, (mul_comm ν _).trans (div_mul_cancel₀ _ hν_pos.ne')] at hmul
        linarith
    have hφk_nn : 0 ≤ φ k := phiBound_nonneg hφ₀_nn k
    have hφ1_nn : 0 ≤ φ (k + 1) := phiBound_nonneg hφ₀_nn (k + 1)
    by_contra hle; push Not at hle; nlinarith
  have hex_hit : ∃ k' ≥ K₀,
      (φ k' + 2 * β * Real.exp (-α * (k' : ℝ))) ^ 2 - ν * η k' ≤ sStar ^ 2 := by
    by_contra hnone; push Not at hnone
    have hη_nsum : ¬ Summable (fun n : ℕ ↦ η (K₀ + n)) := fun hs ↦
      hStep.not_summable ((summable_nat_add_iff K₀).mp (hs.congr fun n ↦ by rw [Nat.add_comm]))
    apply not_exists_sq_update_seq (fun n ↦ (hStep.pos (K₀ + n)).le) hη_nsum
      (by positivity : 0 ≤ 2 * β * Real.exp (-α * (K₀ : ℝ))) hν_pos
      (by rw [abs_of_pos (Real.exp_pos (-α))]
          exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα_pos))
    refine ⟨fun n ↦ φ (K₀ + n), fun n ↦ phiBound_nonneg hφ₀_nn (K₀ + n), fun n ↦ ?_⟩
    have hn_ge : k₀ ≤ K₀ + n := (le_max_left _ _).trans (Nat.le_add_right K₀ n)
    have hgt := hnone (K₀ + n) (Nat.le_add_right K₀ n)
    have hexp_mul : Real.exp (-α * (K₀ : ℝ)) * (Real.exp (-α)) ^ n =
        Real.exp (-α * ((K₀ + n : ℕ) : ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    change φ (K₀ + n + 1) ^ 2 = (φ (K₀ + n) +
      2 * β * Real.exp (-α * (K₀ : ℝ)) * Real.exp (-α) ^ n) ^ 2 - ν * η (K₀ + n)
    dsimp only [φ]
    rw [phiBound_sq_succ hn_ge, max_eq_right hgt.le, mul_assoc (2 * β), hexp_mul]
  obtain ⟨k', hk'_ge, hk'_le⟩ := hex_hit
  set K := k' + 1
  have hK_ge : K₀ ≤ K := hk'_ge.trans (Nat.le_succ k')
  have h_stay : ∀ k ≥ K, φ k = sStar := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base =>
      dsimp only [φ]; rw [phiBound_succ ((le_max_left _ _).trans hk'_ge),
        max_eq_left hk'_le, Real.sqrt_sq hs_pos.le]
    | succ k hk _ =>
      have hk_K₀ : K₀ ≤ k := hK_ge.trans hk; have hk_k₀ : k₀ ≤ k := (le_max_left _ _).trans hk_K₀
      have hle_s : (φ k + 2 * β * Real.exp (-α * (k : ℝ))) ^ 2 - ν * η k ≤ sStar ^ 2 := by
        by_contra hgt; push Not at hgt
        have h1 := hdec k hk_K₀ hgt; have h2 : sStar ≤ φ (k + 1) := le_phiBound_succ hk_k₀; linarith
      dsimp only [φ]; rw [phiBound_succ hk_k₀, max_eq_left hle_s, Real.sqrt_sq hs_pos.le]
  refine ⟨K, fun k hk i hi ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (h_env k ((le_max_left _ _).trans (hK_ge.trans hk)) i hi).trans_eq (h_stay k hk)

/-- Finite-time ball convergence for Simultaneous Distance-MinMax Filtering Dynamics under
`((2d + 1)F + 1)`-robustness. -/
theorem finite_time_of_isDMMTrajectory [Fintype V] {d F : ℕ} {G : Digraph V} {A : Set V}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {η : ℕ → ℝ} {ω L : ℝ}
    {x z g y : ℕ → V → EuclideanSpace ℝ (Fin d)} {xAdv yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)}
    {xStar : V → EuclideanSpace ℝ (Fin d)} (δ θ : V → ℝ → ℝ) {ξ ε : ℝ} (hd : 0 < d)
    (hcard : 2 ≤ Fintype.card V) (hFpos : 0 < F) (hf : ∀ i ∈ Aᶜ, ConvexOn ℝ Set.univ (f i))
    (hGrad : HasBoundedSubgradients f L) (hStep : IsHarmonicStepSize η) (hFLoc : IsFLocal G A F)
    (hRob : IsRRobust G ((2 * d + 1) * F + 1)) (hR : Aᶜ.Nonempty)
    (hδ : ∀ i ∈ Aᶜ, ∀ ε' > 0, IsSublevelRadius (f i) (xStar i) ε' (δ i ε'))
    (hθ : ∀ i ∈ Aᶜ, ∀ ε' > 0, IsSubgradAngleBound (f i) (xStar i) ε' (θ i ε'))
    (hξ : 0 < ξ) (hε : 0 < ε) (hTraj : IsDMMTrajectory G A f η F ω x z g y xAdv yAdv) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ i ∈ Aᶜ,
      x k i ∈ Metric.closedBall (auxLimit A y) (convRadius A xStar (auxLimit A y) δ θ ξ ε) :=
  finite_time_shared δ θ hd hcard hFpos hf hGrad hStep hFLoc
    (hRob.mono (Nat.succ_le_succ (Nat.mul_le_mul_right F (by omega)))) hR hδ hθ hξ hε
    hTraj.isAuxTrajectory
    (fun k _ hi ↦ norm_z_sub_yInf_le_of_isDMMStep hFLoc ((isDMMTrajectory_iff.mp hTraj).2 k) hi _)
    (fun k i hi ↦ ((isDMMStep_iff.mp ((isDMMTrajectory_iff.mp hTraj).2 k)).2 i hi).2)

/-- Finite-time ball convergence for Simultaneous Distance Filtering Dynamics under
`(2F + 1)`-robustness. -/
theorem finite_time_of_isDFTrajectory [Fintype V] {d F : ℕ} {G : Digraph V} {A : Set V}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {η : ℕ → ℝ} {ω L : ℝ}
    {x z g y : ℕ → V → EuclideanSpace ℝ (Fin d)} {xAdv yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)}
    {xStar : V → EuclideanSpace ℝ (Fin d)} (δ θ : V → ℝ → ℝ) {ξ ε : ℝ} (hd : 0 < d)
    (hcard : 2 ≤ Fintype.card V) (hFpos : 0 < F) (hf : ∀ i ∈ Aᶜ, ConvexOn ℝ Set.univ (f i))
    (hGrad : HasBoundedSubgradients f L) (hStep : IsHarmonicStepSize η) (hFLoc : IsFLocal G A F)
    (hRob : IsRRobust G (2 * F + 1)) (hR : Aᶜ.Nonempty)
    (hδ : ∀ i ∈ Aᶜ, ∀ ε' > 0, IsSublevelRadius (f i) (xStar i) ε' (δ i ε'))
    (hθ : ∀ i ∈ Aᶜ, ∀ ε' > 0, IsSubgradAngleBound (f i) (xStar i) ε' (θ i ε'))
    (hξ : 0 < ξ) (hε : 0 < ε) (hTraj : IsDFTrajectory G A f η F ω x z g y xAdv yAdv) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ i ∈ Aᶜ,
      x k i ∈ Metric.closedBall (auxLimit A y) (convRadius A xStar (auxLimit A y) δ θ ξ ε) :=
  finite_time_shared δ θ hd hcard hFpos hf hGrad hStep hFLoc hRob hR hδ hθ hξ hε
    hTraj.isAuxTrajectory
    (fun k _ hi ↦ norm_z_sub_yInf_le_of_isDFStep hFLoc ((isDFTrajectory_iff.mp hTraj).2 k) hi _)
    (fun k i hi ↦ ((isDFStep_iff.mp ((isDFTrajectory_iff.mp hTraj).2 k)).2 i hi).2)

private theorem convergence_of_finite_time [Finite V] {d : ℕ} {A : Set V}
    (hR : Aᶜ.Nonempty) (x : ℕ → V → EuclideanSpace ℝ (Fin d)) (yInf : EuclideanSpace ℝ (Fin d))
    (xStar : V → EuclideanSpace ℝ (Fin d)) (δ θ : V → ℝ → ℝ)
    (hδ : ∀ i ∈ Aᶜ, ∀ ε > 0, 0 < δ i ε)
    (hfin : ∀ ξ > 0, ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ i ∈ Aᶜ,
      x k i ∈ Metric.closedBall yInf (convRadius A xStar yInf δ θ ξ ε)) :
    ∀ i ∈ Aᶜ, Filter.limsup (fun k : ℕ ↦ ‖x k i - yInf‖) Filter.atTop ≤
      sInf ((fun ε : ℝ ↦ convRadius A xStar yInf δ θ 0 ε) '' Set.Ioi 0) := by
  intro i hi; rw [← sInf_convRadius_pos_xi_eq hR xStar yInf δ θ hδ]
  refine le_csInf ⟨_, 1, one_pos, 1, one_pos, rfl⟩ ?_
  rintro _ ⟨ξ, hξ, ε, hε, rfl⟩; obtain ⟨K, hK⟩ := hfin ξ hξ ε hε
  refine Filter.limsup_le_of_le
    (Filter.isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩).isCoboundedUnder_le
    (Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hK k hk i hi⟩)

/-- Asymptotic convergence ball theorem (general `(δ, θ)` form) for Simultaneous Distance-MinMax
Filtering Dynamics under `((2d + 1)F + 1)`-robustness. -/
theorem dmm_convergence_of_radius_angle [Fintype V] {d F : ℕ} {G : Digraph V} {A : Set V}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {η : ℕ → ℝ} {ω L : ℝ}
    {x z g y : ℕ → V → EuclideanSpace ℝ (Fin d)} {xAdv yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)}
    {xStar : V → EuclideanSpace ℝ (Fin d)} (δ θ : V → ℝ → ℝ) (hd : 0 < d)
    (hcard : 2 ≤ Fintype.card V) (hFpos : 0 < F) (hf : ∀ i ∈ Aᶜ, ConvexOn ℝ Set.univ (f i))
    (hGrad : HasBoundedSubgradients f L) (hStep : IsHarmonicStepSize η) (hFLoc : IsFLocal G A F)
    (hRob : IsRRobust G ((2 * d + 1) * F + 1)) (hR : Aᶜ.Nonempty)
    (hδ : ∀ i ∈ Aᶜ, ∀ ε > 0, IsSublevelRadius (f i) (xStar i) ε (δ i ε))
    (hθ : ∀ i ∈ Aᶜ, ∀ ε > 0, IsSubgradAngleBound (f i) (xStar i) ε (θ i ε))
    (hTraj : IsDMMTrajectory G A f η F ω x z g y xAdv yAdv) :
    ∀ i ∈ Aᶜ, Filter.limsup (fun k : ℕ ↦ ‖x k i - auxLimit A y‖) Filter.atTop ≤
      sInf ((fun ε : ℝ ↦ convRadius A xStar (auxLimit A y) δ θ 0 ε) '' Set.Ioi 0) :=
  convergence_of_finite_time hR x (auxLimit A y) xStar δ θ
    (fun i hi ε hε ↦ (isSublevelRadius_iff.mp (hδ i hi ε hε)).1)
    (fun _ hξ _ hε ↦ finite_time_of_isDMMTrajectory δ θ hd hcard hFpos hf hGrad hStep hFLoc
      hRob hR hδ hθ hξ hε hTraj)

/-- Asymptotic convergence ball theorem (general `(δ, θ)` form) for Simultaneous Distance
Filtering Dynamics under `(2F + 1)`-robustness. -/
theorem df_convergence_of_radius_angle [Fintype V] {d F : ℕ} {G : Digraph V} {A : Set V}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {η : ℕ → ℝ} {ω L : ℝ}
    {x z g y : ℕ → V → EuclideanSpace ℝ (Fin d)} {xAdv yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)}
    {xStar : V → EuclideanSpace ℝ (Fin d)} (δ θ : V → ℝ → ℝ) (hd : 0 < d)
    (hcard : 2 ≤ Fintype.card V) (hFpos : 0 < F) (hf : ∀ i ∈ Aᶜ, ConvexOn ℝ Set.univ (f i))
    (hGrad : HasBoundedSubgradients f L) (hStep : IsHarmonicStepSize η) (hFLoc : IsFLocal G A F)
    (hRob : IsRRobust G (2 * F + 1)) (hR : Aᶜ.Nonempty)
    (hδ : ∀ i ∈ Aᶜ, ∀ ε > 0, IsSublevelRadius (f i) (xStar i) ε (δ i ε))
    (hθ : ∀ i ∈ Aᶜ, ∀ ε > 0, IsSubgradAngleBound (f i) (xStar i) ε (θ i ε))
    (hTraj : IsDFTrajectory G A f η F ω x z g y xAdv yAdv) :
    ∀ i ∈ Aᶜ, Filter.limsup (fun k : ℕ ↦ ‖x k i - auxLimit A y‖) Filter.atTop ≤
      sInf ((fun ε : ℝ ↦ convRadius A xStar (auxLimit A y) δ θ 0 ε) '' Set.Ioi 0) :=
  convergence_of_finite_time hR x (auxLimit A y) xStar δ θ
    (fun i hi ε hε ↦ (isSublevelRadius_iff.mp (hδ i hi ε hε)).1)
    (fun _ hξ _ hε ↦ finite_time_of_isDFTrajectory δ θ hd hcard hFpos hf hGrad hStep hFLoc
      hRob hR hδ hθ hξ hε hTraj)

private theorem convergence_of_canonical {d : ℕ} {A : Set V}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} {x : ℕ → V → EuclideanSpace ℝ (Fin d)}
    {yInf : EuclideanSpace ℝ (Fin d)} {xStar : V → EuclideanSpace ℝ (Fin d)} (hd : 0 < d)
    (hConv : HasConvexBoundedArgmin f) (hGrad : HasBoundedSubgradients f L)
    (hxStar : ∀ i ∈ Aᶜ, IsMinOn (f i) Set.univ (xStar i))
    (hgen : ∀ (δ θ : V → ℝ → ℝ), (∀ i ∈ Aᶜ, ConvexOn ℝ Set.univ (f i)) →
      (∀ i ∈ Aᶜ, ∀ ε > 0, IsSublevelRadius (f i) (xStar i) ε (δ i ε)) →
      (∀ i ∈ Aᶜ, ∀ ε > 0, IsSubgradAngleBound (f i) (xStar i) ε (θ i ε)) →
      ∀ i ∈ Aᶜ, Filter.limsup (fun k : ℕ ↦ ‖x k i - yInf‖) Filter.atTop ≤
        sInf ((fun ε : ℝ ↦ convRadius A xStar yInf δ θ 0 ε) '' Set.Ioi 0)) :
    ∀ i ∈ Aᶜ, Filter.limsup (fun k : ℕ ↦ ‖x k i - yInf‖) Filter.atTop ≤
      sInf ((fun ε : ℝ ↦ canonicalConvRadius A f xStar yInf 0 ε) '' Set.Ioi 0) := by
  rw [hasConvexBoundedArgmin_iff] at hConv; rw [hasBoundedSubgradients_iff] at hGrad
  simp_rw [canonicalConvRadius_def]
  exact hgen (fun i ε' ↦ sublevelRadius (f i) (xStar i) ε')
    (fun i ε' ↦ subgradAngleBound (f i) (xStar i) ε') (fun i _ ↦ (hConv i).1)
    (fun i hi ε hε ↦ isSublevelRadius_sublevelRadius hd (hConv i).1 (hxStar i hi) (hConv i).2.2 hε)
    (fun i hi ε hε ↦ isSubgradAngleBound_subgradAngleBound (hConv i).1 (hxStar i hi)
      (hConv i).2.2 hGrad.1 (hGrad.2 i) hε)

/-- Main asymptotic convergence theorem (canonical form) for Simultaneous Distance-MinMax
Filtering Dynamics under `((2d + 1)F + 1)`-robustness. -/
theorem dmm_convergence [Fintype V] {d F : ℕ} {G : Digraph V} {A : Set V}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {η : ℕ → ℝ} {ω L : ℝ}
    {x z g y : ℕ → V → EuclideanSpace ℝ (Fin d)} {xAdv yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)}
    {xStar : V → EuclideanSpace ℝ (Fin d)} (hd : 0 < d) (hcard : 2 ≤ Fintype.card V)
    (hFpos : 0 < F) (hConv : HasConvexBoundedArgmin f) (hGrad : HasBoundedSubgradients f L)
    (hStep : IsHarmonicStepSize η) (hFLoc : IsFLocal G A F)
    (hRob : IsRRobust G ((2 * d + 1) * F + 1)) (hR : Aᶜ.Nonempty)
    (hxStar : ∀ i ∈ Aᶜ, IsMinOn (f i) Set.univ (xStar i))
    (hTraj : IsDMMTrajectory G A f η F ω x z g y xAdv yAdv) :
    ∀ i ∈ Aᶜ, Filter.limsup (fun k : ℕ ↦ ‖x k i - auxLimit A y‖) Filter.atTop ≤
      sInf ((fun ε : ℝ ↦ canonicalConvRadius A f xStar (auxLimit A y) 0 ε) '' Set.Ioi 0) :=
  convergence_of_canonical hd hConv hGrad hxStar fun δ θ hf hδ hθ ↦
    dmm_convergence_of_radius_angle δ θ hd hcard hFpos hf hGrad hStep hFLoc hRob hR hδ hθ hTraj

/-- Main asymptotic convergence theorem (canonical form) for Simultaneous Distance Filtering
Dynamics under `(2F + 1)`-robustness. -/
theorem df_convergence [Fintype V] {d F : ℕ} {G : Digraph V} {A : Set V}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {η : ℕ → ℝ} {ω L : ℝ}
    {x z g y : ℕ → V → EuclideanSpace ℝ (Fin d)} {xAdv yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)}
    {xStar : V → EuclideanSpace ℝ (Fin d)} (hd : 0 < d) (hcard : 2 ≤ Fintype.card V)
    (hFpos : 0 < F) (hConv : HasConvexBoundedArgmin f) (hGrad : HasBoundedSubgradients f L)
    (hStep : IsHarmonicStepSize η) (hFLoc : IsFLocal G A F) (hRob : IsRRobust G (2 * F + 1))
    (hR : Aᶜ.Nonempty) (hxStar : ∀ i ∈ Aᶜ, IsMinOn (f i) Set.univ (xStar i))
    (hTraj : IsDFTrajectory G A f η F ω x z g y xAdv yAdv) :
    ∀ i ∈ Aᶜ, Filter.limsup (fun k : ℕ ↦ ‖x k i - auxLimit A y‖) Filter.atTop ≤
      sInf ((fun ε : ℝ ↦ canonicalConvRadius A f xStar (auxLimit A y) 0 ε) '' Set.Ioi 0) :=
  convergence_of_canonical hd hConv hGrad hxStar fun δ θ hf hδ hθ ↦
    df_convergence_of_radius_angle δ θ hd hcard hFpos hf hGrad hStep hFLoc hRob hR hδ hθ hTraj

/-- Under exact minimizer initialization (`ε* = 0`), the common auxiliary limit `auxLimit A y`
lies inside the coordinate-wise hyper-rectangle spanned by `{x_i^* : i ∈ Aᶜ}`. -/
theorem yInf_mem_hyperrect_of_exact_init [Fintype V] {d F : ℕ} {G : Digraph V} {A : Set V}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {ω : ℝ} {xStar xHat : V → EuclideanSpace ℝ (Fin d)}
    {x y : ℕ → V → EuclideanSpace ℝ (Fin d)} {yAdv : ℕ → V → V → EuclideanSpace ℝ (Fin d)}
    (hd : 0 < d) (hcard : 2 ≤ Fintype.card V) (hFpos : 0 < F) (hFLoc : IsFLocal G A F)
    (hRob : IsRRobust G (2 * F + 1)) (hR : Aᶜ.Nonempty) (hAux : IsAuxTrajectory G A F ω y yAdv)
    (hInit : IsApproxMinInit A f xStar xHat 0 (x 0) (y 0)) :
    ∀ ℓ : Fin d, (auxLimit A y).ofLp ℓ ∈
      Set.Icc (sInf ((fun i : V ↦ (xStar i).ofLp ℓ) '' Aᶜ))
        (sSup ((fun i : V ↦ (xStar i).ofLp ℓ) '' Aᶜ)) := by
  intro ℓ
  obtain ⟨_, hIcc, _, _, _⟩ := auxLimit_spec hd hcard hFpos hFLoc hRob hR hAux
  have himg : (fun i : V ↦ (y 0 i).ofLp ℓ) '' Aᶜ = (fun i : V ↦ (xStar i).ofLp ℓ) '' Aᶜ :=
    Set.image_congr fun i hi ↦ by
      obtain ⟨_, hnorm, _, hy0⟩ := (isApproxMinInit_iff.mp hInit).2 i hi
      rw [hy0, sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _)))]
  simpa only [auxMin_apply, auxMax_apply, himg] using hIcc 0 ℓ

end EnvelopeAndConvergence

end Papers.arxiv_2403_06502
