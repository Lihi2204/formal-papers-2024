module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rose, "Gaussian upper heat kernel
   bounds and Faber-Krahn inequalities on graphs", arXiv:2410.11715,
   https://arxiv.org/abs/2410.11715v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11715.FaberKrahnConverse

/-!
# Variable-Dimension and Local-Regularity Converse Faber-Krahn Theorems

This module formalizes the variable-dimension and local-regularity converse Faber-Krahn
theorems from Section 7 of Christian Rose's characterization of Gaussian upper heat kernel bounds
and relative Faber-Krahn inequalities on weighted graphs (`arXiv:2410.11715v2`), under standard
Lean axioms. Building on `FaberKrahnConverse`, we introduce the repaired crossover scale
`varScaleThreshold`, inner scale `innerScale`, and logarithmic decay rate `iotaScale`, prove
uniform space-time cylinder bounds on degree-dependent correction terms, and establish the
variable-dimension and local-regularity converse Faber-Krahn theorems together with the
counterexample refuting the un-repaired crossover threshold.

## Main declarations

- **Variable-dimension scales & bounds**: `Papers.arxiv_2410_11715.varScaleThreshold`,
  `Papers.arxiv_2410_11715.varScaleThreshold_def`, `Papers.arxiv_2410_11715.innerScale`,
  `Papers.arxiv_2410_11715.innerScale_def`, `Papers.arxiv_2410_11715.iotaScale`,
  `Papers.arxiv_2410_11715.iotaScale_def`, `Papers.arxiv_2410_11715.innerTimeCyl`,
  `Papers.arxiv_2410_11715.varDimExpP`, `Papers.arxiv_2410_11715.varDimExpP_const`,
  `Papers.arxiv_2410_11715.bddAbove_image_innerTimeCyl_of_Icc`,
  `Papers.arxiv_2410_11715.unrepaired_innerScale_counterexample`,
  `Papers.arxiv_2410_11715.innerScale_and_iotaScale_bounds`.
- **Cylinder bounds & converse theorems**:
  `Papers.arxiv_2410_11715.faberKrahn_variableDimension_of_onDiagonal_volumeDoubling`,
  `Papers.arxiv_2410_11715.nuTerm_le_on_spaceTimeCyl`,
  `Papers.arxiv_2410_11715.phiLarge_le_on_spaceTimeCyl`,
  `Papers.arxiv_2410_11715.psiTerm_diag_le_on_spaceTimeCyl`,
  `Papers.arxiv_2410_11715.faberKrahn_of_onDiagonal_volumeDoubling_localRegularity`.

## Source correspondence & errata (`arXiv:2410.11715v2`, `main.tex:2651–2863`)

- Theorems 7.7–7.8.
- **Errata**: (1) `main.tex:2690` claims $(\ln r)^p \le r$, failing at $r = e^2, p = 4$
  (`unrepaired_innerScale_counterexample`); repaired via `varScaleThreshold`. (2)
  `main.tex:2670–2671, 2764–2779` restrict $C, n$ to $Q(r) = B_o(r) \times [(\ln r)/8, r]$
  rather than `[r'/8, 2 A r]`, refuted when $C(x, s)$ grows with $s$ in
  `FaberKrahnCounterexamples`; repaired using `innerTimeCyl`, $\theta$ at $r'/16$, and the
  one-hop scale/growth conditions preserving the exact $2^{18 n_Q} C_Q^{13}$ prefactor.
-/

public section
open scoped ENNReal
namespace Papers.arxiv_2410_11715
open WeightedGraph

/-! ### Variable-Dimension Scales, Space-Time Cylinder Bounds, and Regularity Theorem -/

section VariableDimensionAndCylinders

/-- Repaired crossover radius $R'(R_1, p) = \exp\bigl(\max(\max(4, 8 R_1), 4 p^2)\bigr)$. -/
noncomputable def varScaleThreshold (R₁ p : ℝ) : ℝ :=
  Real.exp (max (max 4 (8 * R₁)) (4 * p ^ 2))

lemma varScaleThreshold_def (R₁ p : ℝ) :
    varScaleThreshold R₁ p = Real.exp (max (max 4 (8 * R₁)) (4 * p ^ 2)) := by
  unfold varScaleThreshold; rfl

/-- Variable-dimension inner comparison scale $r'(R_1, p, r)$. -/
noncomputable def innerScale (R₁ p r : ℝ) : ℝ :=
  if r < varScaleThreshold R₁ p then r else (Real.log r) ^ p

lemma innerScale_def (R₁ p r : ℝ) :
    innerScale R₁ p r = if r < varScaleThreshold R₁ p then r else (Real.log r) ^ p := by
  unfold innerScale; rfl

/-- Asymptotic logarithmic decay rate $\iota(R_1, p, r)$. -/
noncomputable def iotaScale (R₁ p r : ℝ) : ℝ :=
  if r < varScaleThreshold R₁ p then 1 / 4 else 1 / (2 * Real.log (r / (Real.log r) ^ p))

lemma iotaScale_def (R₁ p r : ℝ) :
    iotaScale R₁ p r = if r < varScaleThreshold R₁ p then 1 / 4
      else 1 / (2 * Real.log (r / (Real.log r) ^ p)) := by unfold iotaScale; rfl

/-- Concrete arithmetic counterexample to the un-repaired crossover threshold
$\exp(\max(1, 8 R_1))$ at $R_1 = 1 / 4$, $r = e^2$, and $p = 4$: $(\ln r)^p = 16 > e^2 = r$ and
$\iota < 0$. -/
theorem unrepaired_innerScale_counterexample :
    let R₁ : ℝ := 1 / 4; let r : ℝ := Real.exp 2; let p : ℝ := 4
    Real.exp (max 1 (8 * R₁)) ≤ r ∧ r < (Real.log r) ^ p ∧
      1 / (2 * Real.log (r / (Real.log r) ^ p)) < 0 := by
  dsimp only
  have hmax : max (1 : ℝ) (8 * (1 / 4)) = 2 := by norm_num
  have hlog : (Real.log (Real.exp 2)) ^ (4 : ℝ) = 16 := by rw [Real.log_exp]; norm_num
  have hexp2_lt_16 : Real.exp 2 < 16 := by
    have h23 : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3) := by linarith [Real.add_one_le_exp (-1 / 3 : ℝ)]
    have hpow6 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2 / 3) h23 6
    rw [← Real.exp_nat_mul] at hpow6; norm_num at hpow6
    have hmul : (64 / 729 : ℝ) * Real.exp 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_right hpow6 (Real.exp_pos 2).le).trans_eq
        (by rw [← Real.exp_add]; norm_num)
    linarith
  refine ⟨by rw [hmax], by linarith, ?_⟩; rw [hlog]
  exact div_neg_of_pos_of_neg one_pos (mul_neg_of_pos_of_neg two_pos
    (Real.log_neg (div_pos (Real.exp_pos 2) (by norm_num))
      ((div_lt_one (by norm_num)).mpr hexp2_lt_16)))

private lemma log_le_sqrt_of_pos {t : ℝ} (ht : 0 < t) : Real.log t ≤ Real.sqrt t := by
  let u := Real.sqrt t; have hu_pos : 0 < u := Real.sqrt_pos.mpr ht
  have hlog_le : ∀ z : ℝ, 0 < z → Real.log z ≤ z - 1 := fun z hz ↦ by
    have h := Real.add_one_le_exp (Real.log z); rw [Real.exp_log hz] at h; linarith
  have hlog_u2 : Real.log u - Real.log 2 ≤ u / 2 - 1 :=
    (Real.log_div hu_pos.ne' two_ne_zero).symm ▸ hlog_le (u / 2) (half_pos hu_pos)
  have hlog_t : Real.log t = 2 * Real.log u := by
    rw [← Real.mul_self_sqrt ht.le, Real.log_mul hu_pos.ne' hu_pos.ne']; ring
  linarith [hlog_le 2 two_pos]

private lemma two_lt_log_eight : 2 < Real.log 8 := by
  have h15 : (15 / 16 : ℝ) ≤ Real.exp (-1 / 16) := by linarith [Real.add_one_le_exp (-1 / 16 : ℝ)]
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 15 / 16) h15 32
  rw [← Real.exp_nat_mul, show (32 : ℕ) * (-1 / 16 : ℝ) = -2 by norm_num] at hpow
  have hmul : (15 / 16 : ℝ) ^ 32 * Real.exp 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right hpow (Real.exp_pos 2).le).trans_eq
      (by rw [← Real.exp_add]; norm_num)
  have hlog := Real.log_lt_log (Real.exp_pos 2) (by norm_num at hmul; linarith : Real.exp 2 < 8)
  rwa [Real.log_exp] at hlog

/-- Uniform scale and logarithmic-decay bounds for `innerScale` and `iotaScale` when $8 R_1 \le r$
and $1 \le p$. -/
lemma innerScale_and_iotaScale_bounds {R₁ p r : ℝ} (hr_pos : 0 < r)
    (hR₁r : 8 * R₁ ≤ r) (hp : 1 ≤ p) :
    0 < innerScale R₁ p r ∧ R₁ ≤ innerScale R₁ p r / 8 ∧ innerScale R₁ p r ≤ r ∧
      0 < iotaScale R₁ p r ∧ iotaScale R₁ p r ≤ 1 / 4 ∧
      1 / Real.log (8 * r / innerScale R₁ p r) ≤ 2 * iotaScale R₁ p r := by
  by_cases hlt : r < varScaleThreshold R₁ p
  · simp only [innerScale_def, iotaScale_def, hlt, ↓reduceIte]
    refine ⟨hr_pos, by linarith, le_rfl, by norm_num, le_rfl, ?_⟩
    rw [mul_div_cancel_right₀ 8 hr_pos.ne', show (2 : ℝ) * (1 / 4) = 1 / 2 by ring]
    exact one_div_le_one_div_of_le two_pos two_lt_log_eight.le
  · simp only [innerScale_def, iotaScale_def, hlt, ↓reduceIte]
    push Not at hlt; rw [varScaleThreshold_def] at hlt
    have ht_ge : max (max 4 (8 * R₁)) (4 * p ^ 2) ≤ Real.log r := by
      have h := Real.log_le_log (Real.exp_pos _) hlt; rwa [Real.log_exp] at h
    have ht_ge_4 : 4 ≤ Real.log r := ((le_max_left 4 _).trans (le_max_left _ _)).trans ht_ge
    have ht_ge_8R₁ : 8 * R₁ ≤ Real.log r :=
      ((le_max_right 4 _).trans (le_max_left _ _)).trans ht_ge
    have ht_ge_4p2 : 4 * p ^ 2 ≤ Real.log r := (le_max_right _ _).trans ht_ge
    have ht_pos : 0 < Real.log r := by linarith only [ht_ge_4]
    have hr'_pos : 0 < (Real.log r) ^ p := Real.rpow_pos_of_pos ht_pos p
    have hr'_ge_t : Real.log r ≤ (Real.log r) ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le
        (by linarith only [ht_ge_4] : 1 ≤ Real.log r) hp
    have hp_le_sqrt : p ≤ Real.sqrt (Real.log r) / 2 := by
      have h2p : 2 * p ≤ Real.sqrt (Real.log r) :=
        (Real.sqrt_sq (by linarith only [hp] : 0 ≤ 2 * p)).symm.trans_le
          (Real.sqrt_le_sqrt (by linarith only [ht_ge_4p2] : (2 * p) ^ 2 ≤ Real.log r))
      linarith only [h2p]
    have hplog_le : p * Real.log (Real.log r) ≤ Real.log r / 2 := by
      rcases le_or_gt 0 (Real.log (Real.log r)) with hlog_nn | hlog_neg
      · exact (mul_le_mul hp_le_sqrt (log_le_sqrt_of_pos ht_pos) hlog_nn (by positivity)).trans_eq
          (by rw [div_mul_eq_mul_div, Real.mul_self_sqrt ht_pos.le])
      · linarith [mul_neg_of_pos_of_neg (zero_lt_one.trans_le hp) hlog_neg]
    have hr'_le_r : (Real.log r) ^ p ≤ r := by
      rw [Real.rpow_def_of_pos ht_pos]
      exact (Real.exp_le_exp.mpr (by linarith only [hplog_le, ht_pos] :
        Real.log (Real.log r) * p ≤ Real.log r)).trans_eq (Real.exp_log hr_pos)
    have hlog_div_ge_2 : 2 ≤ Real.log (r / (Real.log r) ^ p) := by
      rw [Real.log_div hr_pos.ne' hr'_pos.ne', Real.log_rpow ht_pos]
      linarith only [hplog_le, ht_ge_4]
    refine ⟨hr'_pos, by linarith only [ht_ge_8R₁, hr'_ge_t], hr'_le_r,
      div_pos one_pos (by linarith only [hlog_div_ge_2]),
      one_div_le_one_div_of_le (by norm_num) (by linarith only [hlog_div_ge_2]), ?_⟩
    rw [show 2 * (1 / (2 * Real.log (r / (Real.log r) ^ p))) =
      1 / Real.log (r / (Real.log r) ^ p) by
      field_simp [(by linarith only [hlog_div_ge_2] : Real.log (r / (Real.log r) ^ p) ≠ 0)]]
    exact one_div_le_one_div_of_le (by linarith only [hlog_div_ge_2])
      (Real.log_le_log (div_pos hr_pos hr'_pos)
        (div_le_div_of_nonneg_right (by linarith only [hr_pos]) hr'_pos.le))

/-! #### Inner Space-Time Cylinders, $p(r)$, and Local Boundedness Helper -/

variable {X : Type*}

/-- Inner spatial ball paired with a time/scale interval:
`innerTimeCyl ρ o r s₁ s₂ = intrinsicBall ρ o r ×ˢ Set.Icc s₁ s₂`. -/
def innerTimeCyl (ρ : X → X → ℝ) (o : X) (r s₁ s₂ : ℝ) : Set (X × ℝ) :=
  intrinsicBall ρ o r ×ˢ Set.Icc s₁ s₂

lemma innerTimeCyl_def (ρ : X → X → ℝ) (o : X) (r s₁ s₂ : ℝ) :
    innerTimeCyl ρ o r s₁ s₂ = intrinsicBall ρ o r ×ˢ Set.Icc s₁ s₂ := by
  unfold innerTimeCyl; rfl

@[simp]
lemma mem_innerTimeCyl {ρ : X → X → ℝ} {o : X} {r s₁ s₂ : ℝ} {q : X × ℝ} :
    q ∈ innerTimeCyl ρ o r s₁ s₂ ↔ ρ o q.1 ≤ r ∧ s₁ ≤ q.2 ∧ q.2 ≤ s₂ := by
  simp only [innerTimeCyl_def, Set.mem_prod, mem_intrinsicBall, Set.mem_Icc]

/-- Variable-dimension exponent parameter $p(r) = \|n\|_{Q_o((\ln r)/8, r)} + 3$
(`main.tex:2651, 2774`). -/
noncomputable def varDimExpP (ρ : X → X → ℝ) (n : X → ℝ → ℝ) (o : X) (r : ℝ) : ℝ :=
  setSup (fun q : X × ℝ ↦ n q.1 q.2) (spaceTimeCyl ρ o (Real.log r / 8) r) + 3

lemma varDimExpP_def (ρ : X → X → ℝ) (n : X → ℝ → ℝ) (o : X) (r : ℝ) :
    varDimExpP ρ n o r =
      setSup (fun q : X × ℝ ↦ n q.1 q.2) (spaceTimeCyl ρ o (Real.log r / 8) r) + 3 := by
  unfold varDimExpP; rfl

lemma three_le_varDimExpP (ρ : X → X → ℝ) (n : X → ℝ → ℝ) (o : X) (r : ℝ) :
    3 ≤ varDimExpP ρ n o r := by
  rw [varDimExpP_def]
  linarith [setSup_nonneg (fun q : X × ℝ ↦ n q.1 q.2) (spaceTimeCyl ρ o (Real.log r / 8) r)]

lemma one_le_varDimExpP (ρ : X → X → ℝ) (n : X → ℝ → ℝ) (o : X) (r : ℝ) :
    1 ≤ varDimExpP ρ n o r :=
  (by norm_num : (1 : ℝ) ≤ 3).trans (three_le_varDimExpP ρ n o r)

/-- Specialization of `varDimExpP` to a spatially and scale-constant dimension $c \ge 0$ for any
$r > 0$. -/
lemma varDimExpP_const {ρ : X → X → ℝ} (hρ : IsPseudometric ρ) (o : X) {c r : ℝ}
    (hc : 0 ≤ c) (hr : 0 < r) :
    varDimExpP ρ (fun _ _ ↦ c) o r = c + 3 := by
  have hlog_le : Real.log r / 8 ≤ r := by
    have h1 := Real.log_le_sub_one_of_pos hr
    linarith only [hr, h1]
  have heq : (fun _ : X × ℝ ↦ |c|) '' spaceTimeCyl ρ o (Real.log r / 8) r = {c} := by
    ext z
    simp only [abs_of_nonneg hc, Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hz⟩ ↦ hz.symm,
      fun hz ↦ ⟨(o, r), ⟨self_mem_intrinsicBall hρ o hr.le, hlog_le, le_rfl⟩, hz.symm⟩⟩
  rw [varDimExpP_def, setSup_def, heq, csSup_singleton]

/-- Finiteness of intrinsic balls lifts interval boundedness in time to boundedness on
`innerTimeCyl ρ o r s₁ s₂`. -/
lemma bddAbove_image_innerTimeCyl_of_Icc {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (o : X) {r s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂)
    {f : X → ℝ → ℝ}
    (hf_bdd : ∀ x a c, 0 < a → a ≤ c → BddAbove ((fun s ↦ |f x s|) '' Set.Icc a c)) :
    BddAbove ((fun q : X × ℝ ↦ |f q.1 q.2|) '' innerTimeCyl ρ o r s₁ s₂) := by
  let Bfin : Finset X := (hG.hballs o r).toFinset
  have hBfin : (Bfin : Set X) = intrinsicBall ρ o r := (hG.hballs o r).coe_toFinset
  rcases Bfin.eq_empty_or_nonempty with hEmp | hNe
  · have hBallEmp : intrinsicBall ρ o r = ∅ := by
      rw [← hBfin, hEmp, Finset.coe_empty]
    have hCylEmp : innerTimeCyl ρ o r s₁ s₂ = ∅ := by
      rw [innerTimeCyl_def, hBallEmp, Set.empty_prod]
    rw [hCylEmp, Set.image_empty]
    exact bddAbove_empty
  · let M := Bfin.sup' hNe fun x ↦ setSup (fun s ↦ f x s) (Set.Icc s₁ s₂)
    refine ⟨M, ?_⟩
    rintro _ ⟨⟨x, s⟩, hmem, rfl⟩
    rw [mem_innerTimeCyl] at hmem
    have hxB : x ∈ Bfin := by
      rw [← Finset.mem_coe, hBfin, mem_intrinsicBall]
      exact hmem.1
    have hsIcc : s ∈ Set.Icc s₁ s₂ := ⟨hmem.2.1, hmem.2.2⟩
    have hpt : |f x s| ≤ setSup (fun t ↦ f x t) (Set.Icc s₁ s₂) :=
      abs_le_setSup (hf_bdd x s₁ s₂ hs₁ hs₁₂) hsIcc
    exact hpt.trans (Finset.le_sup' (fun z ↦ setSup (fun t ↦ f z t) (Set.Icc s₁ s₂)) hxB)

variable {X : Type*}

/-- Repaired variable-dimension converse Faber-Krahn inequality (`thm:FKvariable`,
`main.tex:2656–2675`) using the one-hop double-ball estimate: requires $O$, $V$, and $\|1/m\|$
spatially only on $B_o(r)$, $A \ge \exp(2^{n_Q + 2} e C_Q^2 \Phi_Q \Psi_Q)$, and volume growth
$m(B_o(r)) \le \frac{2}{\gamma \ln A} m(B_o(A r))$. -/
theorem faberKrahn_variableDimension_of_onDiagonal_volumeDoubling {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X) {R₁ R₂ r A γ : ℝ}
    {C Ψ : X → ℝ → ℝ} {Φ : X → ℝ → ℝ → ℝ} {n : X → ℝ → ℝ}
    (hS : 32 * jumpSize b ρ ≤ 8 * R₁) (_hR₁₂ : 8 * R₁ ≤ R₂)
    (hr : r ∈ Set.Icc (8 * R₁) R₂) (hA_ge_1 : 1 ≤ A) (hγ : 1 ≤ γ)
    {n_Q C_Q Φ_Q Ψ_Q n' : ℝ}
    (hn_Q_pos : 0 < n_Q) (hC_Q_ge : 1 ≤ C_Q) (hΦ_Q_ge : 1 ≤ Φ_Q) (hΨ_Q_ge : 1 ≤ Ψ_Q)
    (hA_exp : Real.exp ((2 : ℝ) ^ (n_Q + 2) * Real.exp 1 * C_Q ^ 2 * Φ_Q * Ψ_Q) ≤ A)
    (hgrowth : subsetMeasure m (intrinsicBall ρ o r) ≤
      (2 / (γ * Real.log A)) * subsetMeasure m (intrinsicBall ρ o (A * r)))
    (h2Ar : 2 * A * r ≤ R₂)
    (hn_le : ∀ x ∈ intrinsicBall ρ o r,
      ∀ R ∈ Set.Icc (innerScale R₁ (varDimExpP ρ n o r) r / 8) (2 * A * r), n x R ≤ n_Q)
    (hC_nn : ∀ x ∈ intrinsicBall ρ o r,
      ∀ s ∈ Set.Icc (innerScale R₁ (varDimExpP ρ n o r) r / 8) (2 * A * r), 0 ≤ C x s)
    (hC_le : ∀ x ∈ intrinsicBall ρ o r,
      ∀ s ∈ Set.Icc (innerScale R₁ (varDimExpP ρ n o r) r / 8) (2 * A * r), C x s ≤ C_Q)
    (hΦ_le : ∀ x ∈ intrinsicBall ρ o r,
      ∀ s R : ℝ, innerScale R₁ (varDimExpP ρ n o r) r / 8 ≤ s → s ≤ R → R ≤ 2 * A * r →
        Φ x s R ≤ Φ_Q)
    (hΨ_le : ∀ x ∈ intrinsicBall ρ o r,
      ∀ s ∈ Set.Icc (innerScale R₁ (varDimExpP ρ n o r) r / 8) (2 * A * r), Ψ x s ≤ Ψ_Q)
    (hn' : max n_Q (2 * iotaScale R₁ (varDimExpP ρ n o r) r * Real.log (max 1
      (γ⁻¹ * setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o r) *
        subsetMeasure m (intrinsicBall ρ o (A * r))))) ≤ n')
    (hOD : OnDiagonalBound b m ρ R₁ R₂ (fun x s ↦ C x s * Ψ x s) (intrinsicBall ρ o R₂))
    (hVD : VolumeDoubling m ρ R₁ R₂ (fun x s R ↦ C x R * Φ x s R) n (intrinsicBall ρ o R₂)) :
    let a := (1 / (γ * C_Q ^ 11 * Real.log A)) ^ (2 / n_Q) * (1 / A ^ 2)
    FaberKrahn b m ρ r r (fun _ _ ↦ a) (fun _ _ ↦ n') {o} := by
  rcases eq_or_lt_of_le (by linarith [jumpSize_nonneg b ρ, hr.1] : 0 ≤ r) with rfl | hr_pos
  · intro a; exact faberKrahn_zero_radius hG o _ _
  · intro a
    let p := varDimExpP ρ n o r
    have hp : 1 ≤ p := one_le_varDimExpP ρ n o r
    obtain ⟨hr'_pos, hR₁_le_r'8, hr'_le_r, _, _, hlog_inv_le⟩ :=
      innerScale_and_iotaScale_bounds hr_pos hr.1 hp
    let r_hat := innerScale R₁ p r / 8
    have hr_hat_pos : 0 < r_hat := by dsimp only [r_hat]; positivity
    have hr_hat_le : r_hat ≤ r := by dsimp only [r_hat]; linarith only [hr'_le_r, hr'_pos]
    have h2Ar_pos : 0 ≤ 2 * A * r := by nlinarith only [hA_ge_1, hr_pos]
    have hr_le_Ar : r ≤ A * r := le_mul_of_one_le_left hr_pos.le hA_ge_1
    have hAr_le_2Ar : A * r ≤ 2 * A * r := by nlinarith only [hr_pos, hA_ge_1]
    have hsub_r_R₂ : intrinsicBall ρ o r ⊆ intrinsicBall ρ o R₂ := intrinsicBall_mono hr.2
    have hOD_sub : OnDiagonalBound b m ρ r_hat (A * r) (fun _ _ ↦ C_Q * Ψ_Q)
        (intrinsicBall ρ o r) := fun x hx t ht htIcc ↦ by
      have hst_Icc : Real.sqrt t ∈ Set.Icc r_hat (2 * A * r) :=
        ⟨(Real.sqrt_sq hr_hat_pos.le).symm.trans_le (Real.sqrt_le_sqrt htIcc.1),
          (Real.sqrt_le_sqrt htIcc.2).trans_eq (Real.sqrt_sq (by nlinarith only [hr_pos, hA_ge_1]))
            |>.trans hAr_le_2Ar⟩
      have hp_le := hOD x (hsub_r_R₂ hx) t ht
        ⟨(pow_le_pow_left₀ (by linarith [jumpSize_nonneg b ρ, hS]) hR₁_le_r'8 2).trans htIcc.1,
          htIcc.2.trans (pow_le_pow_left₀ (by nlinarith only [hr_pos, hA_ge_1])
            (hAr_le_2Ar.trans h2Ar) 2)⟩
      have hprod_le : C x (Real.sqrt t) * Ψ x (Real.sqrt t) ≤ C_Q * Ψ_Q := by
        rcases le_or_gt 0 (Ψ x (Real.sqrt t)) with hΨ0 | hΨ_neg
        · exact mul_le_mul (hC_le x hx _ hst_Icc) (hΨ_le x hx _ hst_Icc) hΨ0
            (zero_le_one.trans hC_Q_ge)
        · exact (mul_nonpos_of_nonneg_of_nonpos (hC_nn x hx _ hst_Icc) hΨ_neg.le).trans
            (mul_nonneg (zero_le_one.trans hC_Q_ge) (zero_le_one.trans hΨ_Q_ge))
      exact hp_le.trans (div_le_div_of_nonneg_right hprod_le
        (subsetMeasure_intrinsicBall_pos hG x (Real.sqrt_nonneg t)).le)
    have hVD_sub : VolumeDoubling m ρ r_hat (2 * A * r) (fun _ _ _ ↦ C_Q * Φ_Q)
        (fun _ _ ↦ n_Q) (intrinsicBall ρ o r) := fun x hx s R hs hR hRmax ↦ by
      have hv := hVD x (hsub_r_R₂ hx) s R (hR₁_le_r'8.trans hs) hR (hRmax.trans h2Ar)
      have hRs_ge_1 : 1 ≤ R / s := (one_le_div (hr_hat_pos.trans_le hs)).mpr hR
      have hCQ0 : 0 ≤ C_Q * Φ_Q :=
        mul_nonneg (zero_le_one.trans hC_Q_ge) (zero_le_one.trans hΦ_Q_ge)
      have hR_Icc : R ∈ Set.Icc r_hat (2 * A * r) := ⟨hs.trans hR, hRmax⟩
      have hprod_CF : C x R * Φ x s R ≤ C_Q * Φ_Q := by
        rcases le_or_gt 0 (Φ x s R) with hΦ0 | hΦ_neg
        · exact mul_le_mul (hC_le x hx R hR_Icc) (hΦ_le x hx s R hs hR hRmax) hΦ0
            (zero_le_one.trans hC_Q_ge)
        · exact (mul_nonpos_of_nonneg_of_nonpos (hC_nn x hx R hR_Icc) hΦ_neg.le).trans hCQ0
      exact hv.trans (mul_le_mul hprod_CF
        (Real.rpow_le_rpow_of_exponent_le hRs_ge_1 (hn_le x hx R hR_Icc))
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le hRs_ge_1) _).le hCQ0)
    have hnn' : n_Q ≤ n' := (le_max_left _ _).trans hn'
    have hmeas : subsetMeasure m (intrinsicBall ρ o (A * r)) *
        setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o r) ≤ γ * (r / r_hat) ^ n' := by
      let M := γ⁻¹ * setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o r) *
        subsetMeasure m (intrinsicBall ρ o (A * r))
      have hlog_div : Real.log (max 1 M) / Real.log (r / r_hat) ≤ n' := by
        have hstep : Real.log (max 1 M) * (1 / Real.log (r / r_hat)) ≤
            Real.log (max 1 M) * (2 * iotaScale R₁ p r) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (le_max_left 1 _))
          rw [show r / r_hat = 8 * r / innerScale R₁ p r by dsimp only [r_hat]; ring]
          exact hlog_inv_le
        rw [mul_one_div] at hstep
        have hrhs : Real.log (max 1 M) * (2 * iotaScale R₁ p r) ≤ n' := by
          rw [mul_comm]
          exact (le_max_right n_Q _).trans hn'
        exact hstep.trans hrhs
      have hratio_ge : 8 ≤ r / r_hat := by
        rw [show r / r_hat = 8 * r / innerScale R₁ p r by dsimp only [r_hat]; ring]
        rw [le_div_iff₀ hr'_pos]; linarith only [hr'_le_r]
      have hlog_rat_pos : 0 < Real.log (r / r_hat) :=
        Real.log_pos (by linarith only [hratio_ge])
      have hlog_le : Real.log (max 1 M) ≤ Real.log (r / r_hat) * n' := by
        rw [mul_comm]; exact (div_le_iff₀ hlog_rat_pos).mp hlog_div
      have hexp := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log (zero_lt_one.trans_le (le_max_left 1 _)),
        ← Real.rpow_def_of_pos (by linarith only [hratio_ge] : 0 < r / r_hat)] at hexp
      have hM_le := (le_max_right 1 M).trans hexp
      have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
      calc subsetMeasure m (intrinsicBall ρ o (A * r)) *
            setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o r)
          = γ * M := by dsimp only [M]; field_simp [hγ_pos.ne']
        _ ≤ γ * (r / r_hat) ^ n' := mul_le_mul_of_nonneg_left hM_le hγ_pos.le
    have hA_exp' : Real.exp ((2 : ℝ) ^ (n_Q + 2) * Real.exp 1 * C_Q * C_Q * Φ_Q * Ψ_Q) ≤ A := by
      refine le_of_eq_of_le ?_ hA_exp; congr 1; ring
    have hfk_strong := faberKrahn_of_onDiagonal_volumeDoubling_growth hG o hr_hat_pos hr_hat_le
      hA_ge_1 hn_Q_pos hnn' hγ hC_Q_ge hC_Q_ge hΦ_Q_ge hΨ_Q_ge hA_exp' hmeas hgrowth hOD_sub
      hVD_sub
    have hA_gt_1 : 1 < A :=
      lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by positivity)) hA_exp'
    have hlogA_pos : 0 < Real.log A := Real.log_pos hA_gt_1
    have ha_le : a ≤ (1 / (γ * Real.log A)) ^ (2 / n_Q) * (1 / A ^ 2) := by
      dsimp only [a]
      refine mul_le_mul_of_nonneg_right ?_ (one_div_nonneg.mpr (sq_nonneg A))
      refine Real.rpow_le_rpow (by positivity)
        (one_div_le_one_div_of_le (mul_pos (zero_lt_one.trans_le hγ) hlogA_pos) ?_)
        (div_nonneg zero_le_two hn_Q_pos.le)
      have hC11 : 1 ≤ C_Q ^ 11 := one_le_pow₀ hC_Q_ge
      calc γ * Real.log A = γ * 1 * Real.log A := by ring
        _ ≤ γ * C_Q ^ 11 * Real.log A :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC11 (zero_le_one.trans hγ))
            hlogA_pos.le
    intro x hx r₀ hr₀ U hU hUsub
    have hmU := subsetMeasure_nonneg hG.hm.nonneg U
    have hmB := subsetMeasure_nonneg hG.hm.nonneg (intrinsicBall ρ x r₀)
    have hpow0 : 0 ≤ (subsetMeasure m (intrinsicBall ρ x r₀) / subsetMeasure m U) ^ (2 / n') :=
      Real.rpow_nonneg (div_nonneg hmB hmU) _
    exact (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ha_le (sq_nonneg r₀)) hpow0).trans
      (hfk_strong x hx r₀ hr₀ U hU hUsub)

/-! #### Uniform Space-Time Cylinder Bounds on Degree-Dependent Correction Functions -/

private lemma half_mul_theta_le {S m M t₀ t : ℝ} (hS : 0 ≤ S) (hm : 0 < m) (hmM : m ≤ M)
    (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    (m / 2) * theta S m t ≤ (M / 2) * theta S M t₀ := by
  have hM : 0 < M := hm.trans_le hmM
  refine (mul_le_mul_of_nonneg_left (theta_anti_right hS hm ht₀ ht) (by positivity)).trans ?_
  have hform : ∀ x : ℝ, 0 < x →
      (x / 2) * theta S x t₀ = ((x + 2) / 2) * min 1 ((288 * S / t₀) ^ (1 / (x + 2))) := by
    intro x hx; rw [theta_def, ← mul_assoc]; congr 1; field_simp [hx.ne']
  rw [hform m hm, hform M hM]
  let u := 288 * S / t₀; have hu_nn : 0 ≤ u := div_nonneg (by linarith only [hS]) ht₀.le
  rcases le_or_gt 1 u with hu1 | hu_lt1
  · rw [min_eq_left (Real.one_le_rpow hu1 (by positivity)),
      min_eq_left (Real.one_le_rpow hu1 (by positivity))]; linarith only [hmM]
  · rcases eq_or_lt_of_le hu_nn with h0 | hu_pos
    · dsimp only [u] at h0; rw [← h0, Real.zero_rpow (by positivity),
        Real.zero_rpow (by positivity), min_eq_right zero_le_one, mul_zero, mul_zero]
    · rw [min_eq_right (Real.rpow_le_one hu_pos.le hu_lt1.le (by positivity)),
        min_eq_right (Real.rpow_le_one hu_pos.le hu_lt1.le (by positivity))]
      exact mul_le_mul (by linarith only [hmM])
        (Real.rpow_le_rpow_of_exponent_ge hu_pos hu_lt1.le
          (one_div_le_one_div_of_le (by linarith only [hm]) (by linarith only [hmM])))
        (Real.rpow_pos_of_pos hu_pos _).le (by positivity)

/-- Space-time cylinder upper bound on `nuTerm`. -/
theorem nuTerm_le_on_spaceTimeCyl {b : X → X → ℝ} {m : X → ℝ} {B B' : Set X}
    (hB : B.Finite) (hBB' : B ⊆ B') {r₁ r₂ : ℝ} {n : X → ℝ → ℝ}
    (hn_pos : ∀ x ∈ B, ∀ s ∈ Set.Icc r₁ r₂, 0 < n x s)
    (hn_bdd : BddAbove ((fun q : X × ℝ ↦ |n q.1 q.2|) '' (B' ×ˢ Set.Icc r₁ r₂)))
    {x : X} (hx : x ∈ B) {s : ℝ} (hs : s ∈ Set.Icc r₁ r₂) :
    nuTerm b m x (n x s) ≤ (max 1 (setSup (normWeightedDegree b m) B)) ^
      (setSup (fun q : X × ℝ ↦ n q.1 q.2) (B' ×ˢ Set.Icc r₁ r₂) / 2) := by
  have hn_x_pos : 0 < n x s := hn_pos x hx s hs
  have hn_le : n x s ≤ setSup (fun q : X × ℝ ↦ n q.1 q.2) (B' ×ˢ Set.Icc r₁ r₂) := by
    have habs := abs_le_setSup hn_bdd (f := fun q : X × ℝ ↦ n q.1 q.2) (z := (x, s)) ⟨hBB' hx, hs⟩
    rwa [abs_of_pos hn_x_pos] at habs
  have hdeg_le : max 1 (normWeightedDegree b m x) ≤ max 1 (setSup (normWeightedDegree b m) B) :=
    max_le_max_left 1 ((le_abs_self _).trans (abs_le_setSup_of_finite hB hx))
  rw [nuTerm_def]
  exact (Real.rpow_le_rpow (zero_lt_one.trans_le (le_max_left 1 _)).le hdeg_le
    (by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 _) (by linarith only [hn_le]))

/-- Space-time cylinder upper bound on `phiLarge`. -/
theorem phiLarge_le_on_spaceTimeCyl {b : X → X → ℝ} {m : X → ℝ} {S : ℝ} (hS : 0 ≤ S)
    {B B' : Set X} (hB : B.Finite) (hBB' : B ⊆ B') {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    {n : X → ℝ → ℝ} (hn_pos : ∀ x ∈ B, ∀ s ∈ Set.Icc r₁ r₂, 0 < n x s)
    (hn_bdd : BddAbove ((fun q : X × ℝ ↦ |n q.1 q.2|) '' (B' ×ˢ Set.Icc r₁ r₂)))
    {x : X} (hx : x ∈ B) {s R : ℝ} (hs : r₁ ≤ s) (hR : s ≤ R) (hRr₂ : R ≤ r₂) :
    let n_Q := setSup (fun q : X × ℝ ↦ n q.1 q.2) (B' ×ˢ Set.Icc r₁ r₂)
    phiLarge b m S n x s R ≤
      (max 1 (setSup (normWeightedDegree b m) B)) ^ ((n_Q / 2) * theta S n_Q (r₁ / 2)) := by
  intro n_Q; have hR_Icc : R ∈ Set.Icc r₁ r₂ := ⟨hs.trans hR, hRr₂⟩
  have hn_x_pos : 0 < n x R := hn_pos x hx R hR_Icc
  have hn_le : n x R ≤ n_Q := by
    have habs := abs_le_setSup hn_bdd (f := fun q : X × ℝ ↦ n q.1 q.2)
      (z := (x, R)) ⟨hBB' hx, hR_Icc⟩
    rwa [abs_of_pos hn_x_pos] at habs
  have hdeg_le : max 1 (normWeightedDegree b m x) ≤ max 1 (setSup (normWeightedDegree b m) B) :=
    max_le_max_left 1 ((le_abs_self _).trans (abs_le_setSup_of_finite hB hx))
  have hexp_le := half_mul_theta_le (t := s) hS hn_x_pos hn_le (half_pos hr₁)
    (by linarith only [hr₁, hs])
  rw [phiLarge_def, nuTerm_def, ← Real.rpow_mul (zero_lt_one.trans_le (le_max_left 1 _)).le]
  exact (Real.rpow_le_rpow (zero_lt_one.trans_le (le_max_left 1 _)).le hdeg_le
    (mul_nonneg (by positivity) (theta_nonneg hS hn_x_pos (hr₁.le.trans hs)))).trans
    (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 _) hexp_le)

/-- Space-time cylinder upper bound on the diagonal Gaussian prefactor `psiTerm`. -/
theorem psiTerm_diag_le_on_spaceTimeCyl {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hρ : IsPseudometric ρ) {S : ℝ} (hS : 0 ≤ S) {B B' : Set X} (hB : B.Finite)
    (hBB' : B ⊆ B') {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) {n : X → ℝ → ℝ}
    (hn_pos : ∀ x ∈ B, ∀ s ∈ Set.Icc r₁ r₂, 0 < n x s)
    (hn_bdd : BddAbove ((fun q : X × ℝ ↦ |n q.1 q.2|) '' (B' ×ˢ Set.Icc r₁ r₂)))
    {x : X} (hx : x ∈ B) {s : ℝ} (hs : s ∈ Set.Icc r₁ r₂) :
    let n_Q := setSup (fun q : X × ℝ ↦ n q.1 q.2) (B' ×ˢ Set.Icc r₁ r₂)
    psiTerm b m ρ S n x x s ≤
      (max 1 (setSup (normWeightedDegree b m) B)) ^ ((n_Q / 2) * theta S n_Q (r₁ / 2)) := by
  intro n_Q; have hn_x_pos : 0 < n x s := hn_pos x hx s hs
  have hn_le : n x s ≤ n_Q := by
    have habs := abs_le_setSup hn_bdd (f := fun q : X × ℝ ↦ n q.1 q.2) (z := (x, s)) ⟨hBB' hx, hs⟩
    rwa [abs_of_pos hn_x_pos] at habs
  have hsqrt_ge : r₁ / 2 ≤ Real.sqrt (s ^ 2 / 2) := (Real.sqrt_sq (half_pos hr₁).le).symm.trans_le
    (Real.sqrt_le_sqrt (by have := pow_le_pow_left₀ hr₁.le hs.1 2; nlinarith))
  have hexp_le := half_mul_theta_le hS hn_x_pos hn_le (half_pos hr₁) hsqrt_ge
  have hdeg_le : max 1 (normWeightedDegree b m x) ≤ max 1 (setSup (normWeightedDegree b m) B) :=
    max_le_max_left 1 ((le_abs_self _).trans (abs_le_setSup_of_finite hB hx))
  rw [psiTerm_def, hρ.self x, tauRho_zero_dist,
    Real.sqrt_mul_self (phiLarge_pos _ _ _ _ _ _ _).le, phiLarge_def, nuTerm_def,
    ← Real.rpow_mul (zero_lt_one.trans_le (le_max_left 1 _)).le]
  exact (Real.rpow_le_rpow (zero_lt_one.trans_le (le_max_left 1 _)).le hdeg_le
    (mul_nonneg (by positivity) (theta_nonneg hS hn_x_pos (Real.sqrt_nonneg _)))).trans
    (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 _) hexp_le)

/-- Repaired degree-regularized variable-dimension converse Faber-Krahn theorem
(`thm:FKlocalregclean`, `main.tex:2760–2783`) incorporating local regularity
$L(R_1, R_2, C \nu, n)$: evaluates `normWeightedDegree` and spatial domains only on $B_o(r)$,
uses exact exponent $p = \mathrm{varDimExpP}\,\rho\,n\,o\,r$, concludes exact $n'$ without an outer
$10 \theta$ term, and achieves exact prefactor $2^{18 n_Q} C_Q^{13}$ (`main.tex:2779, 442`) for all
$C > 0$. -/
theorem faberKrahn_of_onDiagonal_volumeDoubling_localRegularity {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X) {R₁ R₂ r A : ℝ}
    {C n : X → ℝ → ℝ} (hS : 32 * jumpSize b ρ ≤ 8 * R₁) (_hR₁₂ : 8 * R₁ ≤ R₂)
    (hr : r ∈ Set.Icc (8 * R₁) R₂) (hA_ge_1 : 1 ≤ A) (h2Ar : 2 * A * r ≤ R₂)
    (hn_pos : ∀ x ∈ intrinsicBall ρ o r,
      ∀ s ∈ Set.Icc (innerScale R₁ (varDimExpP ρ n o r) r / 8) (2 * A * r), 0 < n x s)
    (hn_bdd : BddAbove ((fun q : X × ℝ ↦ |n q.1 q.2|) ''
      innerTimeCyl ρ o r (innerScale R₁ (varDimExpP ρ n o r) r / 8) (2 * A * r)))
    (hC_pos : ∀ x ∈ intrinsicBall ρ o r,
      ∀ s ∈ Set.Icc (innerScale R₁ (varDimExpP ρ n o r) r / 8) (2 * A * r), 0 < C x s)
    (hC_bdd : BddAbove ((fun q : X × ℝ ↦ |C q.1 q.2|) ''
      innerTimeCyl ρ o r (innerScale R₁ (varDimExpP ρ n o r) r / 8) (2 * A * r)))
    (hA_exp :
      let S := jumpSize b ρ; let p := varDimExpP ρ n o r; let r' := innerScale R₁ p r
      let Q_in := innerTimeCyl ρ o r (r' / 8) (2 * A * r)
      let n_Q := setSup (fun q : X × ℝ ↦ n q.1 q.2) Q_in
      let C_Q := max 1 (setSup (fun q : X × ℝ ↦ C q.1 q.2) Q_in)
      let φ_r := max 1 (setSup (normWeightedDegree b m) (intrinsicBall ρ o r))
      let Φ_r := φ_r ^ ((n_Q / 2) * theta S n_Q (r' / 16))
      Real.exp ((2 : ℝ) ^ (n_Q + 2) * Real.exp 1 * C_Q ^ 2 * Φ_r ^ 2) ≤ A)
    (hgrowth :
      let p := varDimExpP ρ n o r; let r' := innerScale R₁ p r
      let Q_in := innerTimeCyl ρ o r (r' / 8) (2 * A * r)
      let C_Q := max 1 (setSup (fun q : X × ℝ ↦ C q.1 q.2) Q_in)
      subsetMeasure m (intrinsicBall ρ o r) ≤
        (2 / (C_Q * Real.log A)) * subsetMeasure m (intrinsicBall ρ o (A * r)))
    (hOD : OnDiagonalBound b m ρ R₁ R₂
      (fun x s ↦ C x s * psiTerm b m ρ (jumpSize b ρ) n x x s) (intrinsicBall ρ o R₂))
    (hVD : VolumeDoubling m ρ R₁ R₂
      (fun x s R ↦ C x R * phiLarge b m (jumpSize b ρ) n x s R) n (intrinsicBall ρ o R₂))
    (hLR : LocalRegularity m ρ R₁ R₂
      (fun x s ↦ C x s * nuTerm b m x (n x s)) n (intrinsicBall ρ o R₂)) :
    let p := varDimExpP ρ n o r; let r' := innerScale R₁ p r; let ι := iotaScale R₁ p r
    let Q_in := innerTimeCyl ρ o r (r' / 8) (2 * A * r)
    let n_Q := setSup (fun q : X × ℝ ↦ n q.1 q.2) Q_in
    let C_Q := max 1 (setSup (fun q : X × ℝ ↦ C q.1 q.2) Q_in)
    let φ_r := max 1 (setSup (normWeightedDegree b m) (intrinsicBall ρ o r))
    let a := (1 / ((2 : ℝ) ^ (18 * n_Q) * C_Q ^ 13 * Real.log A)) ^ (2 / n_Q) * (1 / A ^ 2)
    let n' := max n_Q (Real.log ((max 1 ((2 * A * r) ^ 2) * φ_r) ^ (n_Q * ι)))
    FaberKrahn b m ρ r r (fun _ _ ↦ a) (fun _ _ ↦ n') {o} := by
  rcases eq_or_lt_of_le (by linarith [jumpSize_nonneg b ρ, hr.1] : 0 ≤ r) with rfl | hr_pos
  · intro _ _ _ _ _ _ _ a n'; exact faberKrahn_zero_radius hG o _ _
  · intro p r' ι Q_in n_Q C_Q φ_r a n'
    let S := jumpSize b ρ
    let Φ_r := φ_r ^ ((n_Q / 2) * theta S n_Q (r' / 16))
    have hS_nn : 0 ≤ S := jumpSize_nonneg b ρ
    have hp : 1 ≤ p := one_le_varDimExpP ρ n o r
    obtain ⟨hr'_pos, hR₁_le_r'8, hr'_le_r, hι_pos, _, _⟩ :=
      innerScale_and_iotaScale_bounds hr_pos hr.1 hp
    have hφ_ge_1 : 1 ≤ φ_r := le_max_left 1 _
    have hφ_pos : 0 < φ_r := zero_lt_one.trans_le hφ_ge_1
    have hAr_pos : 0 < A * r := mul_pos (zero_lt_one.trans_le hA_ge_1) hr_pos
    have hAr_le_2Ar : A * r ≤ 2 * A * r := by linarith only [hAr_pos]
    have hr_le_2Ar : r ≤ 2 * A * r := (le_mul_of_one_le_left hr_pos.le hA_ge_1).trans hAr_le_2Ar
    have ho_mem : (o, r' / 8) ∈ Q_in :=
      ⟨self_mem_intrinsicBall hG.isPseudometric o hr_pos.le,
        le_rfl, by dsimp only [r']; nlinarith only [hr'_le_r, hr_pos, hA_ge_1]⟩
    have hn_Q_pos : 0 < n_Q := by
      have hm_in := mem_innerTimeCyl.mp ho_mem
      have hn0 := hn_pos o (mem_intrinsicBall.mpr hm_in.1) (r' / 8) hm_in.2
      have habs := abs_le_setSup hn_bdd (f := fun q : X × ℝ ↦ n q.1 q.2) ho_mem
      rw [abs_of_pos hn0] at habs; exact hn0.trans_le habs
    have hC_Q_ge : 1 ≤ C_Q := le_max_left 1 _
    have hθ_nn : 0 ≤ theta S n_Q (r' / 16) :=
      theta_nonneg hS_nn hn_Q_pos (div_nonneg hr'_pos.le (by norm_num))
    have hΦ_r_ge : 1 ≤ Φ_r := Real.one_le_rpow hφ_ge_1 (mul_nonneg (by positivity) hθ_nn)
    have hB_r_R₂ : intrinsicBall ρ o r ⊆ intrinsicBall ρ o R₂ := intrinsicBall_mono hr.2
    have hn_le_cyl : ∀ x ∈ intrinsicBall ρ o r,
        ∀ R ∈ Set.Icc (r' / 8) (2 * A * r), n x R ≤ n_Q := fun x hx R hR ↦ by
      have habs := abs_le_setSup hn_bdd (f := fun q : X × ℝ ↦ n q.1 q.2)
        (z := (x, R)) (mem_innerTimeCyl.mpr ⟨mem_intrinsicBall.mp hx, hR.1, hR.2⟩)
      rwa [abs_of_pos (hn_pos x hx R hR)] at habs
    have hC_nn_cyl : ∀ x ∈ intrinsicBall ρ o r,
        ∀ s ∈ Set.Icc (r' / 8) (2 * A * r), 0 ≤ C x s :=
      fun x hx s hs ↦ (hC_pos x hx s hs).le
    have hC_le_cyl : ∀ x ∈ intrinsicBall ρ o r,
        ∀ s ∈ Set.Icc (r' / 8) (2 * A * r), C x s ≤ C_Q := fun x hx s hs ↦ by
      have habs := abs_le_setSup hC_bdd (f := fun q : X × ℝ ↦ C q.1 q.2)
        (z := (x, s)) (mem_innerTimeCyl.mpr ⟨mem_intrinsicBall.mp hx, hs.1, hs.2⟩)
      rw [abs_of_pos (hC_pos x hx s hs)] at habs
      exact habs.trans (le_max_right 1 _)
    have hn_bdd' : BddAbove ((fun q : X × ℝ ↦ |n q.1 q.2|) ''
        (intrinsicBall ρ o r ×ˢ Set.Icc (r' / 8) (2 * A * r))) := by
      rwa [← innerTimeCyl_def]
    have hΦ_le_cyl : ∀ x ∈ intrinsicBall ρ o r,
        ∀ s R : ℝ, r' / 8 ≤ s → s ≤ R → R ≤ 2 * A * r →
          phiLarge b m S n x s R ≤ Φ_r := fun x hx s R hs hR hRmax ↦ by
      have h := phiLarge_le_on_spaceTimeCyl (b := b) (m := m) hS_nn (hG.hballs o r)
        Set.Subset.rfl (div_pos hr'_pos (by norm_num)) hn_pos hn_bdd' hx hs hR hRmax
      dsimp only [Φ_r, φ_r, n_Q, Q_in, r', p]
      rwa [innerTimeCyl_def, ← show innerScale R₁ (varDimExpP ρ n o r) r / 8 / 2 =
        innerScale R₁ (varDimExpP ρ n o r) r / 16 by ring]
    have hΨ_le_cyl : ∀ x ∈ intrinsicBall ρ o r,
        ∀ s ∈ Set.Icc (r' / 8) (2 * A * r), psiTerm b m ρ S n x x s ≤ Φ_r := fun x hx s hs ↦ by
      have h := psiTerm_diag_le_on_spaceTimeCyl (b := b) (m := m) hG.isPseudometric hS_nn
        (hG.hballs o r) Set.Subset.rfl (div_pos hr'_pos (by norm_num)) hn_pos hn_bdd' hx hs
      dsimp only [Φ_r, φ_r, n_Q, Q_in, r', p]
      rwa [innerTimeCyl_def, ← show innerScale R₁ (varDimExpP ρ n o r) r / 8 / 2 =
        innerScale R₁ (varDimExpP ρ n o r) r / 16 by ring]
    obtain ⟨x_star, hx_star, hsup_eq⟩ := exists_mem_eq_setSup_of_finite (fun x ↦ 1 / m x)
      (hG.hballs o r) ⟨o, self_mem_intrinsicBall hG.isPseudometric o hr_pos.le⟩
    have hball_sub_2Ar : intrinsicBall ρ o (A * r) ⊆ intrinsicBall ρ x_star (2 * A * r) := by
      intro y hy
      rw [mem_intrinsicBall] at hx_star hy ⊢
      calc ρ x_star y ≤ ρ x_star o + ρ o y := hG.isPseudometric.triangle x_star o y
        _ = ρ o x_star + ρ o y := by rw [hG.isPseudometric.symm x_star o]
        _ ≤ r + A * r := add_le_add hx_star hy
        _ ≤ 2 * A * r := by nlinarith only [hr_pos, hA_ge_1]
    have hmeas_tri : subsetMeasure m (intrinsicBall ρ o (A * r)) ≤
        subsetMeasure m (intrinsicBall ρ x_star (2 * A * r)) :=
      subsetMeasure_mono_of_finite hG.hm.nonneg (hG.hballs x_star (2 * A * r)) hball_sub_2Ar
    have h2Ar_Icc : 2 * A * r ∈ Set.Icc (r' / 8) (2 * A * r) :=
      ⟨by dsimp only [r']; nlinarith only [hr'_le_r, hr_pos, hA_ge_1], le_rfl⟩
    have hlr_x := hLR x_star (hB_r_R₂ hx_star) (2 * A * r)
      ⟨hR₁_le_r'8.trans h2Ar_Icc.1, h2Ar⟩
    have hnu_le : nuTerm b m x_star (n x_star (2 * A * r)) ≤ φ_r ^ (n_Q / 2) := by
      have h := nuTerm_le_on_spaceTimeCyl (b := b) (m := m) (hG.hballs o r) Set.Subset.rfl
        hn_pos hn_bdd' hx_star h2Ar_Icc
      dsimp only [φ_r, n_Q, Q_in, r', p]; rwa [innerTimeCyl_def]
    have h2Ar_rpow_le : (2 * A * r) ^ (n x_star (2 * A * r)) ≤
        (max 1 ((2 * A * r) ^ 2)) ^ (n_Q / 2) := by
      have h2Ar_pos : 0 < 2 * A * r := by nlinarith only [hr_pos, hA_ge_1]
      have hn_x_pos := hn_pos x_star hx_star (2 * A * r) h2Ar_Icc
      have h2Ar_le_sqrt : 2 * A * r ≤ (max 1 ((2 * A * r) ^ 2)) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.sqrt_sq h2Ar_pos.le).symm.trans_le (Real.sqrt_le_sqrt (le_max_right 1 _))
      exact ((Real.rpow_le_rpow h2Ar_pos.le h2Ar_le_sqrt hn_x_pos.le).trans_eq
        (by rw [← Real.rpow_mul (zero_lt_one.trans_le (le_max_left 1 _)).le,
          show (1 / 2 : ℝ) * n x_star (2 * A * r) = n x_star (2 * A * r) / 2 by ring])).trans
        (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 _)
          (by have := hn_le_cyl x_star hx_star (2 * A * r) h2Ar_Icc; linarith only [this]))
    have hnu_nn : 0 ≤ nuTerm b m x_star (n x_star (2 * A * r)) := by rw [nuTerm_def]; positivity
    have hlr_comb : subsetMeasure m (intrinsicBall ρ x_star (2 * A * r)) / m x_star ≤
        C_Q * ((max 1 ((2 * A * r) ^ 2)) ^ (n_Q / 2) * φ_r ^ (n_Q / 2)) := by
      refine hlr_x.trans ?_
      have h1 := mul_le_mul
        (mul_le_mul (hC_le_cyl x_star hx_star (2 * A * r) h2Ar_Icc) hnu_le hnu_nn
          (zero_le_one.trans hC_Q_ge))
        h2Ar_rpow_le (Real.rpow_pos_of_pos (by nlinarith only [hr_pos, hA_ge_1]) _).le
        (mul_nonneg (zero_le_one.trans hC_Q_ge) (Real.rpow_pos_of_pos hφ_pos _).le)
      exact h1.trans_eq (by ring)
    have hT_inner : C_Q⁻¹ * setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o r) *
        subsetMeasure m (intrinsicBall ρ o (A * r)) ≤
        (max 1 ((2 * A * r) ^ 2) * φ_r) ^ (n_Q / 2) := by
      rw [hsup_eq, abs_of_pos (one_div_pos.mpr (hG.hm x_star))]
      have hCQ_pos : 0 < C_Q := zero_lt_one.trans_le hC_Q_ge
      have hprod_le : subsetMeasure m (intrinsicBall ρ o (A * r)) * (1 / m x_star) ≤
          C_Q * (max 1 ((2 * A * r) ^ 2) * φ_r) ^ (n_Q / 2) := by
        rw [Real.mul_rpow (zero_le_one.trans (le_max_left 1 _)) hφ_pos.le]
        exact ((mul_le_mul_of_nonneg_right hmeas_tri
          (one_div_nonneg.mpr (hG.hm.nonneg x_star))).trans_eq (by rw [mul_one_div])).trans
          hlr_comb
      calc C_Q⁻¹ * (1 / m x_star) * subsetMeasure m (intrinsicBall ρ o (A * r))
          = C_Q⁻¹ * (subsetMeasure m (intrinsicBall ρ o (A * r)) * (1 / m x_star)) := by ring
        _ ≤ C_Q⁻¹ * (C_Q * (max 1 ((2 * A * r) ^ 2) * φ_r) ^ (n_Q / 2)) :=
          mul_le_mul_of_nonneg_left hprod_le (inv_nonneg.mpr hCQ_pos.le)
        _ = (max 1 ((2 * A * r) ^ 2) * φ_r) ^ (n_Q / 2) := inv_mul_cancel_left₀ hCQ_pos.ne' _
    have hn'_var : max n_Q (2 * ι * Real.log (max 1
        (C_Q⁻¹ * setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o r) *
          subsetMeasure m (intrinsicBall ρ o (A * r))))) ≤ n' := by
      dsimp only [n']
      refine max_le_max_left n_Q ?_
      let P_term := max 1 ((2 * A * r) ^ 2) * φ_r
      have hP_ge_1 : 1 ≤ P_term := one_le_mul_of_one_le_of_one_le (le_max_left 1 _) hφ_ge_1
      have hP_pos : 0 < P_term := zero_lt_one.trans_le hP_ge_1
      have hmax_le : max 1 (C_Q⁻¹ * setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o r) *
          subsetMeasure m (intrinsicBall ρ o (A * r))) ≤ P_term ^ (n_Q / 2) :=
        max_le (Real.one_le_rpow hP_ge_1 (by positivity)) hT_inner
      have hlog_step := mul_le_mul_of_nonneg_left
        (Real.log_le_log (zero_lt_one.trans_le (le_max_left 1 _)) hmax_le)
        (mul_nonneg zero_le_two hι_pos.le)
      rw [Real.log_rpow hP_pos] at hlog_step
      rw [Real.log_rpow hP_pos]
      linarith only [hlog_step]
    have hA_exp' : Real.exp ((2 : ℝ) ^ (n_Q + 2) * Real.exp 1 * C_Q ^ 2 * Φ_r * Φ_r) ≤ A := by
      refine le_of_eq_of_le ?_ hA_exp; congr 1; ring
    have hfk := faberKrahn_variableDimension_of_onDiagonal_volumeDoubling hG o hS _hR₁₂
      hr hA_ge_1 hC_Q_ge hn_Q_pos hC_Q_ge hΦ_r_ge hΦ_r_ge hA_exp' hgrowth h2Ar
      hn_le_cyl hC_nn_cyl hC_le_cyl hΦ_le_cyl hΨ_le_cyl hn'_var hOD hVD
    have hA_gt_1 : 1 < A := by
      have he := Real.one_lt_exp_iff.mpr (by positivity :
        0 < (2 : ℝ) ^ (n_Q + 2) * Real.exp 1 * C_Q ^ 2 * Φ_r * Φ_r)
      exact lt_of_lt_of_le he hA_exp'
    have hlogA_pos : 0 < Real.log A := Real.log_pos hA_gt_1
    have ha_le : a ≤ (1 / (C_Q * C_Q ^ 11 * Real.log A)) ^ (2 / n_Q) * (1 / A ^ 2) := by
      dsimp only [a]
      refine mul_le_mul_of_nonneg_right ?_ (one_div_nonneg.mpr (sq_nonneg A))
      refine Real.rpow_le_rpow (by positivity)
        (one_div_le_one_div_of_le (by positivity) ?_)
        (div_nonneg zero_le_two hn_Q_pos.le)
      have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (18 * n_Q) :=
        Real.one_le_rpow one_le_two (by linarith only [hn_Q_pos])
      calc C_Q * C_Q ^ 11 * Real.log A
          = 1 * (C_Q ^ 12 * 1) * Real.log A := by ring
        _ ≤ (2 : ℝ) ^ (18 * n_Q) * (C_Q ^ 12 * C_Q) * Real.log A :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h2_ge (mul_le_mul_of_nonneg_left hC_Q_ge (by positivity))
              (by positivity) (by positivity)) hlogA_pos.le
        _ = (2 : ℝ) ^ (18 * n_Q) * C_Q ^ 13 * Real.log A := by ring
    intro x hx r₀ hr₀ U hU hUsub
    have hmU := subsetMeasure_nonneg hG.hm.nonneg U
    have hmB := subsetMeasure_nonneg hG.hm.nonneg (intrinsicBall ρ x r₀)
    have hpow0 : 0 ≤ (subsetMeasure m (intrinsicBall ρ x r₀) / subsetMeasure m U) ^ (2 / n') :=
      Real.rpow_nonneg (div_nonneg hmB hmU) _
    exact (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ha_le (sq_nonneg r₀)) hpow0).trans
      (hfk x hx r₀ hr₀ U hU hUsub)

end VariableDimensionAndCylinders

end Papers.arxiv_2410_11715
