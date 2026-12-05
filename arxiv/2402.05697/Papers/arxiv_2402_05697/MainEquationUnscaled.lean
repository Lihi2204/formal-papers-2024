module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.MainEquationGlobalPhi

/-!
# Unscaled Kernel Product Summability and Eq. (3.6) Bilinear Identities

This module establishes the asymptotic bounds on `mapQ0Left`/`mapQ1Left` and the unscaled kernel
`kernelBLeft`, proves `summable_unscaled_kernelB_product`, and derives the unscaled Green-kernel
bilinear identities `unscaled_mainEq_3_6_left` and `unscaled_mainEq_3_6_swap` on `[0, b]`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2402_05697

open Complex Filter MeasureTheory Metric Set
open scoped Topology

public section
noncomputable section

private lemma mapQ_offSpectrum_bounds_left {L₁ L₂ : JumpSturmLiouville}
    [IsRegularJumpSL L₁] [IsRegularJumpSL L₂]
    (hb : L₁.b = L₂.b) (ha₁ : L₁.a₁ = L₂.a₁)
    (F₁ : HasBirkhoffSectorFSS L₁) (F₂ : HasBirkhoffSectorFSS L₂)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ₀ ≥ (1 : ℝ), ∃ D₀ > (0 : ℝ), ∃ D₁ > (0 : ℝ),
      ∀ ρ ∈ offSpectrumGDelta L₁ δ ∩ offSpectrumGDelta L₂ δ, ρ₀ ≤ ‖ρ‖ → ∀ x ∈ Icc 0 L₁.b,
        ‖mapQ0Left L₁ L₂ (ρ ^ 2) x‖ ≤ D₀ ∧ ‖mapQ1Left L₁ L₂ (ρ ^ 2) x‖ ≤ D₁ * ‖ρ‖ := by
  have hx_eq : ∀ x ∈ Icc 0 L₁.b, x ∈ Icc 0 L₂.b := fun x hx ↦ hb ▸ hx
  rcases phi_expGrowth_bound_left L₂ F₂ with ⟨C2p, _, h2p⟩
  rcases phiDeriv_expGrowth_bound_left L₁ F₁ with ⟨C1p', _, h1p'⟩
  rcases phiDeriv_expGrowth_bound_left L₂ F₂ with ⟨C2p', _, h2p'⟩
  rcases weylPhi_expGrowth_bound_left L₂ F₂ hδ with ⟨ρw2, _, C2w, _, h2w⟩
  rcases weylPhiDeriv_expGrowth_bound_left L₁ F₁ hδ with ⟨ρw1', _, C1w', _, h1w'⟩
  rcases weylPhiDeriv_expGrowth_bound_left L₂ F₂ hδ with ⟨ρw2', _, C2w', _, h2w'⟩
  refine ⟨max 1 (max ρw2 (max ρw1' ρw2')), le_max_left _ _,
    C1w' * C2p + C1p' * C2w, by positivity,
    C1p' * C2w' + C1w' * C2p', by positivity, fun ρ hρ hnorm x hx ↦ ?_⟩
  have h1 : 1 ≤ ‖ρ‖ := le_trans (le_max_left _ _) hnorm
  have hρw2 : ρw2 ≤ ‖ρ‖ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnorm
  have hρw1' : ρw1' ≤ ‖ρ‖ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hnorm
  have hρw2' : ρw2' ≤ ‖ρ‖ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hnorm
  have hE_eq : ‖expGrowthE L₁.a₁ ρ x‖ = ‖expGrowthE L₂.a₁ ρ x‖ := by rw [ha₁]
  have hE_pos : 0 < ‖expGrowthE L₁.a₁ ρ x‖ := by rw [norm_expGrowthE]; positivity
  have hρ_pos : 0 < ‖ρ‖ := lt_of_lt_of_le zero_lt_one h1
  have b1p' := h1p' ρ h1 x hx
  have b2p := h2p ρ x (hx_eq x hx)
  have b2p' := h2p' ρ h1 x (hx_eq x hx)
  have b1w' := h1w' ρ hρ.1 hρw1' x hx
  have b2w := h2w ρ hρ.2 hρw2 x (hx_eq x hx)
  have b2w' := h2w' ρ hρ.2 hρw2' x (hx_eq x hx)
  rw [← hE_eq] at b2p b2p' b2w b2w'
  refine ⟨?_, ?_⟩
  · rw [mapQ0Left_apply]
    calc
      ‖L₁.weylPhiDerivLeft (ρ ^ 2) x * L₂.phiLeft (ρ ^ 2) x -
          L₁.phiDerivLeft (ρ ^ 2) x * L₂.weylPhiLeft (ρ ^ 2) x‖
        ≤ ‖L₁.weylPhiDerivLeft (ρ ^ 2) x * L₂.phiLeft (ρ ^ 2) x‖ +
            ‖L₁.phiDerivLeft (ρ ^ 2) x * L₂.weylPhiLeft (ρ ^ 2) x‖ := norm_sub_le _ _
      _ = ‖L₁.weylPhiDerivLeft (ρ ^ 2) x‖ * ‖L₂.phiLeft (ρ ^ 2) x‖ +
            ‖L₁.phiDerivLeft (ρ ^ 2) x‖ * ‖L₂.weylPhiLeft (ρ ^ 2) x‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ (C1w' / ‖expGrowthE L₁.a₁ ρ x‖) * (C2p * ‖expGrowthE L₁.a₁ ρ x‖) +
            (C1p' * ‖ρ‖ * ‖expGrowthE L₁.a₁ ρ x‖) * (C2w / (‖ρ‖ * ‖expGrowthE L₁.a₁ ρ x‖)) := by
          gcongr
      _ = C1w' * C2p + C1p' * C2w := by field_simp [ne_of_gt hE_pos, ne_of_gt hρ_pos]
  · rw [mapQ1Left_apply]
    calc
      ‖L₁.phiDerivLeft (ρ ^ 2) x * L₂.weylPhiDerivLeft (ρ ^ 2) x -
          L₁.weylPhiDerivLeft (ρ ^ 2) x * L₂.phiDerivLeft (ρ ^ 2) x‖
        ≤ ‖L₁.phiDerivLeft (ρ ^ 2) x * L₂.weylPhiDerivLeft (ρ ^ 2) x‖ +
            ‖L₁.weylPhiDerivLeft (ρ ^ 2) x * L₂.phiDerivLeft (ρ ^ 2) x‖ := norm_sub_le _ _
      _ = ‖L₁.phiDerivLeft (ρ ^ 2) x‖ * ‖L₂.weylPhiDerivLeft (ρ ^ 2) x‖ +
            ‖L₁.weylPhiDerivLeft (ρ ^ 2) x‖ * ‖L₂.phiDerivLeft (ρ ^ 2) x‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ (C1p' * ‖ρ‖ * ‖expGrowthE L₁.a₁ ρ x‖) * (C2w' / ‖expGrowthE L₁.a₁ ρ x‖) +
            (C1w' / ‖expGrowthE L₁.a₁ ρ x‖) * (C2p' * ‖ρ‖ * ‖expGrowthE L₁.a₁ ρ x‖) := by
          gcongr
      _ = (C1p' * C2w' + C1w' * C2p') * ‖ρ‖ := by field_simp [ne_of_gt hE_pos]

/-- Vanishing of the contour-circle remainder in `spectralMapping_greenKernelD_circle_left`. -/
theorem tendsto_greenKernelD_circle_rem_zero {L Ltilde L₁ L₂ : JumpSturmLiouville}
    [IsRegularJumpSL L₁] [IsRegularJumpSL L₂]
    (hT : L₁.T = L₂.T) (hb : L₁.b = L₂.b) (ha₁ : L₁.a₁ = L₂.a₁)
    (ha₂ : L₁.a₂ = L₂.a₂) (hd₁ : L₁.d₁ = L₂.d₁)
    (P : SpectralPairing L Ltilde)
    (hoff_eq : ∀ N : ℕ, ∀ ρ : ℂ, ‖ρ‖ = P.rSeq N →
      ρ ∈ offSpectrumGDelta L₁ P.delta ∩ offSpectrumGDelta L₂ P.delta)
    (lam nu : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L₁.b) :
    Tendsto
      (fun N : ℕ ↦ (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ μ in C(0, P.rSeq N ^ 2),
        (-L₂.phiLeft lam x * L₁.phiDerivLeft nu x * mapP1Left L₁ L₂ μ x -
          L₂.phiDerivLeft lam x * L₁.phiDerivLeft nu x * mapP0Left L₁ L₂ μ x +
          L₂.phiLeft lam x * L₁.phiLeft nu x * mapQ1Left L₁ L₂ μ x +
          L₂.phiDerivLeft lam x * L₁.phiLeft nu x * mapQ0Left L₁ L₂ μ x) /
            ((lam - μ) * (μ - nu)))
      atTop (𝓝 0) := by
  obtain ⟨F₁⟩ := exists_hasBirkhoffSectorFSS L₁
  obtain ⟨F₂⟩ := exists_hasBirkhoffSectorFSS L₂
  rcases mapP_offSpectrum_bounds_left L₁ L₂ hT hb ha₁ ha₂ hd₁ P.delta_pos with
    ⟨ρ₁, _, C_P, hCP, hbdP⟩
  rcases mapQ_offSpectrum_bounds_left hb ha₁ F₁ F₂ P.delta_pos with
    ⟨ρ₂, _, D₀, _, D₁, _, hbdQ⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set A := ‖L₂.phiLeft lam x‖ * ‖L₁.phiDerivLeft nu x‖ * (1 + C_P) +
    ‖L₂.phiDerivLeft lam x‖ * ‖L₁.phiDerivLeft nu x‖ * C_P +
    ‖L₂.phiDerivLeft lam x‖ * ‖L₁.phiLeft nu x‖ * D₀
  set B := ‖L₂.phiLeft lam x‖ * ‖L₁.phiLeft nu x‖ * D₁
  have hmaj : Tendsto
      (fun N : ℕ ↦
        A * (P.rSeq N ^ 2 / ((P.rSeq N ^ 2 - ‖lam‖) * (P.rSeq N ^ 2 - ‖nu‖))) +
        B * (P.rSeq N ^ 2 / ((P.rSeq N ^ 2 - ‖lam‖) * (P.rSeq N ^ 2 - ‖nu‖)) * P.rSeq N))
      atTop (𝓝 0) := by
    have h1 := (tendsto_sq_div_sub_mul_sub_atTop ‖lam‖ ‖nu‖).comp P.rSeq_tendsto
    have h2 := (tendsto_sq_mul_r_div_sub_mul_sub_atTop ‖lam‖ ‖nu‖).comp P.rSeq_tendsto
    simpa using (tendsto_const_nhds.mul h1).add (tendsto_const_nhds.mul h2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
  filter_upwards [P.rSeq_tendsto.eventually_ge_atTop (max ρ₁ ρ₂),
    P.rSeq_tendsto.eventually_ge_atTop (max ‖lam‖ ‖nu‖ + 1)] with N hN1 hN2
  have hr1 : 1 ≤ P.rSeq N := P.rSeq_ge_one N
  have hR : 0 < P.rSeq N ^ 2 := by positivity
  have hsq : P.rSeq N ≤ P.rSeq N ^ 2 := le_self_pow₀ hr1 (by norm_num)
  have hlam : lam ∈ ball (0 : ℂ) (P.rSeq N ^ 2) := by
    rw [mem_ball_zero_iff]; linarith [le_max_left ‖lam‖ ‖nu‖]
  have hnu : nu ∈ ball (0 : ℂ) (P.rSeq N ^ 2) := by
    rw [mem_ball_zero_iff]; linarith [le_max_right ‖lam‖ ‖nu‖]
  have hPQ : ∀ μ ∈ sphere (0 : ℂ) (P.rSeq N ^ 2),
      ‖mapP1Left L₁ L₂ μ x‖ ≤ 1 + C_P ∧ ‖mapP0Left L₁ L₂ μ x‖ ≤ C_P ∧
      ‖mapQ1Left L₁ L₂ μ x‖ ≤ D₁ * P.rSeq N ∧ ‖mapQ0Left L₁ L₂ μ x‖ ≤ D₀ := by
    intro μ hμ
    rcases exists_sq_eq μ with ⟨ρ, hρsq⟩
    have hμnorm : ‖μ‖ = P.rSeq N ^ 2 := by simpa [mem_sphere_zero_iff_norm] using hμ
    have hρnorm : ‖ρ‖ = P.rSeq N :=
      norm_eq_of_sq_eq_of_nonneg (le_trans zero_le_one hr1) hρsq hμnorm
    have hoff := hoff_eq N ρ hρnorm
    have hp := hbdP ρ hoff (hρnorm.symm ▸ le_trans (le_max_left _ _) hN1) x hx
    have hq := hbdQ ρ hoff (hρnorm.symm ▸ le_trans (le_max_right _ _) hN1) x hx
    rw [hρsq, hρnorm] at hp hq
    have h1_le : C_P / P.rSeq N ≤ C_P := div_le_self hCP.le hr1
    have hP1 : ‖mapP1Left L₁ L₂ μ x‖ ≤ 1 + C_P := by
      calc
        ‖mapP1Left L₁ L₂ μ x‖ = ‖(mapP1Left L₁ L₂ μ x - 1) + 1‖ := by ring_nf
        _ ≤ ‖mapP1Left L₁ L₂ μ x - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ C_P / P.rSeq N + 1 := by rw [norm_one]; linarith [hp.2]
        _ ≤ 1 + C_P := by linarith
    exact ⟨hP1, le_trans hp.1 h1_le, hq.2, hq.1⟩
  have hrem := norm_circleIntegral_greenKernelD_rem_le
    (a := L₂.phiLeft lam x) (a' := L₂.phiDerivLeft lam x)
    (b := L₁.phiLeft nu x) (b' := L₁.phiDerivLeft nu x)
    hR hlam hnu hPQ
  calc
    ‖(2 * (Real.pi : ℂ) * I)⁻¹ * ∮ μ in C(0, P.rSeq N ^ 2), _‖
      ≤ P.rSeq N ^ 2 / ((P.rSeq N ^ 2 - ‖lam‖) * (P.rSeq N ^ 2 - ‖nu‖)) *
          (‖L₂.phiLeft lam x‖ * ‖L₁.phiDerivLeft nu x‖ * (1 + C_P) +
            ‖L₂.phiDerivLeft lam x‖ * ‖L₁.phiDerivLeft nu x‖ * C_P +
            ‖L₂.phiLeft lam x‖ * ‖L₁.phiLeft nu x‖ * (D₁ * P.rSeq N) +
            ‖L₂.phiDerivLeft lam x‖ * ‖L₁.phiLeft nu x‖ * D₀) := hrem
    _ = A * (P.rSeq N ^ 2 / ((P.rSeq N ^ 2 - ‖lam‖) * (P.rSeq N ^ 2 - ‖nu‖))) +
          B * (P.rSeq N ^ 2 / ((P.rSeq N ^ 2 - ‖lam‖) * (P.rSeq N ^ 2 - ‖nu‖)) * P.rSeq N) := by
        dsimp [A, B]; ring

private lemma unscaled_B_diff_bound {L Ltilde L₁ : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde] [IsRegularJumpSL L₁]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (hb₁ : L₁.b = L.b) (ha₁₁ : L₁.a₁ = L.a₁)
    (P : SpectralPairing L Ltilde) (n : ℕ) (i : Fin 2) {x : ℝ} (hx : x ∈ Icc 0 L.b) :
    ∃ C ≥ 0, ∀ k : ℕ,
      ‖kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n i k 0 x -
          kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n i k 1 x‖ ≤
        C * xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta k / P.theta k / (|(n : ℝ) - (k : ℝ)| +
          1) := by
  let xi := xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta
  have hx₁ : x ∈ Icc 0 L₁.b := hb₁.symm ▸ hx
  rcases scaledALeft_kernel_bound (L := L) (Ltilde := Ltilde) (L₀ := L₁)
    hT hb ha₁ ha₂ hd₁ hb₁ ha₁₁ P with ⟨C_A, hCA, hbdA⟩
  have h1 : ∀ k : ℕ,
      ‖kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n 1 k 0 x -
          kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n 1 k 1 x‖ ≤
        (P.theta n * C_A) * xi k / P.theta k / (|(n : ℝ) - (k : ℝ)| + 1) := by
    intro k
    have hA := hbdA (n, 1) (k, 1) x hx₁
    have hthn : 0 < P.theta n := P.theta_pos n
    have hthk : 0 < P.theta k := P.theta_pos k
    have h_eq :
        kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n 1 k 0 x -
          kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n 1 k 1 x =
        ((P.theta n : ℂ) / (P.theta k : ℂ)) *
          scaledALeft L₁ P.lam P.lamt P.Mseq P.Mtseq xi P.theta (n, 1) (k, 1) x := by
      rw [scaledALeft_one_one]
      have hk0 : (P.theta k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hthk)
      have hn0 : (P.theta n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hthn)
      field_simp [hk0, hn0]
    rw [h_eq, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hthn.le, Real.norm_of_nonneg hthk.le]
    calc
      (P.theta n / P.theta k) *
          ‖scaledALeft L₁ P.lam P.lamt P.Mseq P.Mtseq xi P.theta (n, 1) (k, 1) x‖
        ≤ (P.theta n / P.theta k) * (C_A * xi k / (|(n : ℝ) - (k : ℝ)| + 1)) := by gcongr
      _ = (P.theta n * C_A) * xi k / P.theta k / (|(n : ℝ) - (k : ℝ)| + 1) := by ring
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · by_cases hxi : xi n = 0
    · refine ⟨P.theta n * C_A, mul_nonneg (P.theta_pos n).le hCA, fun k ↦ ?_⟩
      have heq := eq_of_xiSeq_eq_zero (P.theta_pos n) hxi
      have hz : zPair P.lam P.lamt n 0 = zPair P.lam P.lamt n 1 := by
        simp only [zPair_zero, zPair_one]
        rw [← P.rho_sq n, ← P.rhot_sq n, heq.1]
      simpa only [kernelBLeft_apply, hz] using h1 k
    · have hxi_nonneg : 0 ≤ xi n := xiSeq_nonneg _ _ _ _ _ _
      have hthn_nonneg : 0 ≤ P.theta n := (P.theta_pos n).le
      refine ⟨(xi n * P.theta n + P.theta n) * C_A,
        mul_nonneg (add_nonneg (mul_nonneg hxi_nonneg hthn_nonneg) hthn_nonneg) hCA, fun k ↦ ?_⟩
      have hA0 := hbdA (n, 0) (k, 1) x hx₁
      have hthn : 0 < P.theta n := P.theta_pos n
      have hthk : 0 < P.theta k := P.theta_pos k
      have h_eq :
          (kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n 0 k 0 x -
              kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n 0 k 1 x) -
            (kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n 1 k 0 x -
              kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n 1 k 1 x) =
          (((xi n : ℂ) * (P.theta n : ℂ)) / (P.theta k : ℂ)) *
            scaledALeft L₁ P.lam P.lamt P.Mseq P.Mtseq xi P.theta (n, 0) (k, 1) x := by
        rw [scaledALeft_zero_one]
        have hk0 : (P.theta k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hthk)
        have hn0 : (P.theta n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hthn)
        have hxi0 : (xi n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxi
        field_simp [hk0, hn0, hxi0]; ring
      have hsplit :
          kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n 0 k 0 x -
            kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n 0 k 1 x =
          (((xi n : ℂ) * (P.theta n : ℂ)) / (P.theta k : ℂ)) *
              scaledALeft L₁ P.lam P.lamt P.Mseq P.Mtseq xi P.theta (n, 0) (k, 1) x +
            (kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n 1 k 0 x -
              kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n 1 k 1 x) := by
        rw [← h_eq]; ring
      calc
        ‖kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n 0 k 0 x -
            kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n 0 k 1 x‖
          ≤ (xi n * P.theta n / P.theta k) *
                ‖scaledALeft L₁ P.lam P.lamt P.Mseq P.Mtseq xi P.theta (n, 0) (k, 1) x‖ +
              ‖kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n 1 k 0 x -
                kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n 1 k 1 x‖ := by
            rw [hsplit]
            refine le_trans (norm_add_le _ _) ?_
            rw [norm_mul, norm_div, Complex.norm_mul, Complex.norm_real, Complex.norm_real,
              Complex.norm_real, Real.norm_of_nonneg hxi_nonneg, Real.norm_of_nonneg hthn.le,
              Real.norm_of_nonneg hthk.le]
        _ ≤ (xi n * P.theta n / P.theta k) * (C_A * xi k / (|(n : ℝ) - (k : ℝ)| + 1)) +
              (P.theta n * C_A) * xi k / P.theta k / (|(n : ℝ) - (k : ℝ)| + 1) :=
            add_le_add (mul_le_mul_of_nonneg_left hA0 (by positivity)) (h1 k)
        _ = ((xi n * P.theta n + P.theta n) * C_A) * xi k / P.theta k /
              (|(n : ℝ) - (k : ℝ)| + 1) := by ring
  · exact ⟨P.theta n * C_A, mul_nonneg (P.theta_pos n).le hCA, h1⟩

private lemma unscaled_B_col_tail_bound {L Ltilde L₂ : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde] [IsRegularJumpSL L₂]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (hb₂ : L₂.b = L.b) (ha₁₂ : L₂.a₁ = L.a₁)
    (P : SpectralPairing L Ltilde) (m : ℕ) (s : Fin 2) {x : ℝ} (hx : x ∈ Icc 0 L.b) :
    ∃ K_s : ℕ, ∃ C ≥ 0, ∀ k ≥ K_s,
      ‖kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 1 m s x‖ ≤ C * P.theta k ∧
      ‖kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 0 m s x -
          kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 1 m s x‖ ≤
        C * P.theta k * xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta k := by
  let xi := xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta
  have hx₂ : x ∈ Icc 0 L₂.b := hb₂.symm ▸ hx
  rcases rho_tail_closedBall hT hb ha₁ ha₂ hd₁ P with ⟨K_tail, hK_tail⟩
  set K_s := max K_tail (m + 1)
  rcases greenKernelDEvalLeft_ball_bound (L := L) (Ltilde := Ltilde) (L₀ := L₂)
    hT hb ha₁ ha₂ hd₁ hb₂ ha₁₂ P with ⟨C_D, hCD, hbdD⟩
  rcases greenKernelDEvalLeft_rho_pref_ball_bound (L := L) (Ltilde := Ltilde) (L₀ := L₂)
    hT hb ha₁ ha₂ hd₁ hb₂ ha₁₂ P K_s with ⟨C_pref, hCpref, hbdPref⟩
  set β := ‖betaPair P.Mseq P.Mtseq m s‖
  have hth_m : 0 ≤ P.theta m := (P.theta_pos m).le
  set C := max ((C_D * P.theta m + C_pref) * β) (4 * (C_D * P.theta m + C_pref) * β)
  have hC : 0 ≤ C := le_max_of_le_left
    (mul_nonneg (add_nonneg (mul_nonneg hCD hth_m) hCpref) (norm_nonneg _))
  refine ⟨K_s, C, hC, fun k hk ↦ ?_⟩
  have hkm : (1 : ℝ) ≤ |(k : ℝ) - (m : ℝ)| + 1 := by
    linarith [abs_nonneg ((k : ℝ) - (m : ℝ))]
  have hmk : (1 : ℝ) ≤ |(m : ℝ) - (k : ℝ)| + 1 := by
    linarith [abs_nonneg ((m : ℝ) - (k : ℝ))]
  have hk_tail : P.rho k ∈ closedBall (P.rhot k) (1 / 4) :=
    hK_tail k (le_trans (le_max_left _ _) hk)
  have hk_ball : P.rhot k ∈ closedBall (P.rhot k) (1 / 2) := mem_closedBall_self (by norm_num)
  have hth_k : 0 ≤ P.theta k := (P.theta_pos k).le
  have hxi_k : 0 ≤ xi k := xiSeq_nonneg _ _ _ _ _ _
  obtain rfl | rfl : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  · have hm_lt : m < K_s := lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _)
    have hD_bnd : ∀ z ∈ closedBall (P.rhot k) (1 / 2),
        ‖greenKernelDEvalLeft L₂ (z ^ 2) (P.rho m ^ 2) x‖ ≤ C_pref * P.theta k := by
      intro z hz
      rw [greenKernelDEvalLeft_symm]
      exact le_trans (hbdPref m hm_lt k hz x hx₂) (div_le_self (mul_nonneg hCpref hth_k) hmk)
    have hb1 : ‖kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 1 m 0 x‖ ≤ C * P.theta k := by
      have h0 : 0 ≤ C_D * P.theta m * β := mul_nonneg (mul_nonneg hCD hth_m) (norm_nonneg _)
      have hle : C_pref * β ≤ C := le_trans (by linarith) (le_max_left _ _)
      calc
        ‖kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 1 m 0 x‖
          = ‖greenKernelDEvalLeft L₂ (P.rhot k ^ 2) (P.rho m ^ 2) x‖ * β := by
            simp only [kernelBLeft_apply, zPair_one, zPair_zero, P.rho_sq, P.rhot_sq, norm_mul, β]
        _ ≤ (C_pref * P.theta k) * β :=
            mul_le_mul_of_nonneg_right (hD_bnd (P.rhot k) hk_ball) (norm_nonneg _)
        _ ≤ C * P.theta k := by nlinarith [hle, hth_k]
    have hb2 :
        ‖kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 0 m 0 x -
            kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 1 m 0 x‖ ≤
          C * P.theta k * xi k := by
      let g : ℂ → ℂ := fun z ↦ greenKernelDEvalLeft L₂ (z ^ 2) (P.rho m ^ 2) x
      have hg : Differentiable ℂ g :=
        (differentiable_greenKernelDEvalLeft_fst L₂ (P.rho m ^ 2) hx₂).comp (differentiable_pow 2)
      have hsub := norm_sub_le_of_ball_bound hg (show (0 : ℝ) < 1 / 2 by norm_num)
        (mul_nonneg hCpref hth_k) (closedBall_subset_closedBall (by norm_num) hk_tail) hD_bnd
      have hrho_xi : ‖P.rho k - P.rhot k‖ ≤ xi k := by
        have hnn : 0 ≤ ‖P.Mseq k - P.Mtseq k‖ * P.theta k ^ 2 :=
          mul_nonneg (norm_nonneg _) (sq_nonneg _)
        change _ ≤ xiSeq _ _ _ _ _ _; rw [xiSeq_apply]; linarith
      have h0 : 0 ≤ 4 * C_D * P.theta m * β :=
        mul_nonneg (mul_nonneg (by positivity) hth_m) (norm_nonneg _)
      have hle : 4 * C_pref * β ≤ C := le_trans (by linarith) (le_max_right _ _)
      calc
        ‖kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 0 m 0 x -
            kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 1 m 0 x‖
          = ‖g (P.rho k) - g (P.rhot k)‖ * β := by
            simp only [kernelBLeft_apply, zPair_zero, zPair_one, P.rho_sq, P.rhot_sq, ← sub_mul,
              norm_mul, g, β]
        _ ≤ (2 * (C_pref * P.theta k) / (1 / 2) * ‖P.rho k - P.rhot k‖) * β :=
            mul_le_mul_of_nonneg_right hsub (norm_nonneg _)
        _ ≤ (4 * C_pref * P.theta k * xi k) * β := by
            have h4 : 2 * (C_pref * P.theta k) / (1 / 2) = 4 * C_pref * P.theta k := by ring
            rw [h4]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrho_xi
              (mul_nonneg (by positivity) hth_k)) (norm_nonneg _)
        _ = (4 * C_pref * β) * (P.theta k * xi k) := by ring
        _ ≤ C * (P.theta k * xi k) := mul_le_mul_of_nonneg_right hle (mul_nonneg hth_k hxi_k)
        _ = C * P.theta k * xi k := by ring
    exact ⟨hb1, hb2⟩
  · have hm_ball : P.rhot m ∈ closedBall (P.rhot m) (1 / 2) := mem_closedBall_self (by norm_num)
    have hb1 : ‖kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 1 m 1 x‖ ≤ C * P.theta k := by
      have hd := hbdD k m hk_ball hm_ball x hx₂
      have hd_nn : 0 ≤ C_D * P.theta k * P.theta m := mul_nonneg (mul_nonneg hCD hth_k) hth_m
      have hd' : ‖greenKernelDEvalLeft L₂ (P.rhot k ^ 2) (P.rhot m ^ 2) x‖ ≤
          C_D * P.theta m * P.theta k := by
        calc
          ‖greenKernelDEvalLeft L₂ (P.rhot k ^ 2) (P.rhot m ^ 2) x‖
            ≤ C_D * P.theta k * P.theta m / (|(k : ℝ) - (m : ℝ)| + 1) := hd
          _ ≤ C_D * P.theta k * P.theta m := div_le_self hd_nn hkm
          _ = C_D * P.theta m * P.theta k := by ring
      have h0 : 0 ≤ C_pref * β := mul_nonneg hCpref (norm_nonneg _)
      have hle : C_D * P.theta m * β ≤ C := le_trans (by linarith) (le_max_left _ _)
      calc
        ‖kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 1 m 1 x‖
          = ‖greenKernelDEvalLeft L₂ (P.rhot k ^ 2) (P.rhot m ^ 2) x‖ * β := by
            simp only [kernelBLeft_apply, zPair_one, P.rhot_sq, norm_mul, β]
        _ ≤ (C_D * P.theta m * P.theta k) * β :=
            mul_le_mul_of_nonneg_right hd' (norm_nonneg _)
        _ ≤ C * P.theta k := by nlinarith [hle, hth_k]
    have hb2 :
        ‖kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 0 m 1 x -
            kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 1 m 1 x‖ ≤
          C * P.theta k * xi k := by
      have hdiff := greenKernelDEvalLeft_diff_fst (L := L) (Ltilde := Ltilde) (L₀ := L₂)
        hCD hbdD hk_tail hm_ball hx₂
      have hd4_nn : 0 ≤ 4 * C_D * P.theta k * P.theta m :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCD) hth_k) hth_m
      have hd' : ‖greenKernelDEvalLeft L₂ (P.rho k ^ 2) (P.rhot m ^ 2) x -
          greenKernelDEvalLeft L₂ (P.rhot k ^ 2) (P.rhot m ^ 2) x‖ ≤
          4 * C_D * P.theta m * P.theta k * xi k := by
        calc
          ‖greenKernelDEvalLeft L₂ (P.rho k ^ 2) (P.rhot m ^ 2) x -
              greenKernelDEvalLeft L₂ (P.rhot k ^ 2) (P.rhot m ^ 2) x‖
            ≤ 4 * C_D * P.theta k * P.theta m / (|(k : ℝ) - (m : ℝ)| + 1) * xi k := hdiff
          _ ≤ 4 * C_D * P.theta k * P.theta m * xi k :=
              mul_le_mul_of_nonneg_right (div_le_self hd4_nn hkm) hxi_k
          _ = 4 * C_D * P.theta m * P.theta k * xi k := by ring
      have h0 : 0 ≤ 4 * C_pref * β := mul_nonneg (mul_nonneg (by norm_num) hCpref) (norm_nonneg _)
      have hle : 4 * C_D * P.theta m * β ≤ C := le_trans (by linarith) (le_max_right _ _)
      calc
        ‖kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 0 m 1 x -
            kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 1 m 1 x‖
          = ‖greenKernelDEvalLeft L₂ (P.rho k ^ 2) (P.rhot m ^ 2) x -
              greenKernelDEvalLeft L₂ (P.rhot k ^ 2) (P.rhot m ^ 2) x‖ * β := by
            simp only [kernelBLeft_apply, zPair_zero, zPair_one, P.rho_sq, P.rhot_sq, ← sub_mul,
              norm_mul, β]
        _ ≤ (4 * C_D * P.theta m * P.theta k * xi k) * β :=
            mul_le_mul_of_nonneg_right hd' (norm_nonneg _)
        _ = (4 * C_D * P.theta m * β) * (P.theta k * xi k) := by ring
        _ ≤ C * (P.theta k * xi k) := mul_le_mul_of_nonneg_right hle (mul_nonneg hth_k hxi_k)
        _ = C * P.theta k * xi k := by ring
    exact ⟨hb1, hb2⟩

private lemma unscaled_B_row_tail_bound {L Ltilde L₁ : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde] [IsRegularJumpSL L₁]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (hb₁ : L₁.b = L.b) (ha₁₁ : L₁.a₁ = L.a₁)
    (P : SpectralPairing L Ltilde) (n : ℕ) (i : Fin 2) {x : ℝ} (hx : x ∈ Icc 0 L.b) :
    ∃ K_n : ℕ, ∃ C ≥ 0, ∀ k ≥ K_n,
      ‖kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n i k 0 x‖ ≤
        C / (P.theta k * (|(n : ℝ) - (k : ℝ)| + 1)) := by
  have hx₁ : x ∈ Icc 0 L₁.b := hb₁.symm ▸ hx
  rcases rho_tail_closedBall hT hb ha₁ ha₂ hd₁ P with ⟨K_tail, hK_tail⟩
  set K_n := max K_tail (n + 1)
  rcases greenKernelDEvalLeft_ball_bound (L := L) (Ltilde := Ltilde) (L₀ := L₁)
    hT hb ha₁ ha₂ hd₁ hb₁ ha₁₁ P with ⟨C_D, hCD, hbdD⟩
  rcases greenKernelDEvalLeft_rho_pref_ball_bound (L := L) (Ltilde := Ltilde) (L₀ := L₁)
    hT hb ha₁ ha₂ hd₁ hb₁ ha₁₁ P K_n with ⟨C_pref, hCpref, hbdPref⟩
  rcases Mseq_mul_theta_sq_bound hT hb ha₁ ha₂ hd₁ P with ⟨C_M, hCM, hbdM⟩
  set C := (C_D * P.theta n + C_pref) * C_M
  have hC : 0 ≤ C := mul_nonneg (add_nonneg (mul_nonneg hCD (P.theta_pos n).le) hCpref) hCM
  refine ⟨K_n, C, hC, fun k hk ↦ ?_⟩
  have hk_tail : P.rho k ∈ closedBall (P.rhot k) (1 / 4) :=
    hK_tail k (le_trans (le_max_left _ _) hk)
  have hk_half : P.rho k ∈ closedBall (P.rhot k) (1 / 2) :=
    closedBall_subset_closedBall (by norm_num) hk_tail
  have hth_k : 0 < P.theta k := P.theta_pos k
  have hMk : ‖P.Mseq k‖ * P.theta k ^ 2 ≤ C_M := (hbdM k).1
  have hMk' : ‖P.Mseq k‖ ≤ C_M / P.theta k ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hth_k)]; exact hMk
  have hD : ‖greenKernelDEvalLeft L₁ (zPair P.lam P.lamt n i) (P.rho k ^ 2) x‖ ≤
      (C_D * P.theta n + C_pref) * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1) := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · have hn_lt : n < K_n := lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _)
      calc
        ‖greenKernelDEvalLeft L₁ (zPair P.lam P.lamt n 0) (P.rho k ^ 2) x‖
          = ‖greenKernelDEvalLeft L₁ (P.rho n ^ 2) (P.rho k ^ 2) x‖ := by
            simp only [zPair_zero, P.rho_sq]
        _ ≤ C_pref * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1) := hbdPref n hn_lt k hk_half x hx₁
        _ ≤ (C_D * P.theta n + C_pref) * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1) := by
            have h0 : 0 ≤ C_D * P.theta n := mul_nonneg hCD (P.theta_pos n).le
            gcongr; linarith
    · have hn_ball : P.rhot n ∈ closedBall (P.rhot n) (1 / 2) := mem_closedBall_self (by norm_num)
      calc
        ‖greenKernelDEvalLeft L₁ (zPair P.lam P.lamt n 1) (P.rho k ^ 2) x‖
          = ‖greenKernelDEvalLeft L₁ (P.rhot n ^ 2) (P.rho k ^ 2) x‖ := by
            simp only [zPair_one, P.rhot_sq]
        _ ≤ C_D * P.theta n * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1) :=
            hbdD n k hn_ball hk_half x hx₁
        _ ≤ (C_D * P.theta n + C_pref) * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1) := by
            gcongr; linarith
  have hden : 0 < |(n : ℝ) - (k : ℝ)| + 1 := by positivity
  have hD_nn : 0 ≤ (C_D * P.theta n + C_pref) * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1) :=
    div_nonneg (mul_nonneg (add_nonneg (mul_nonneg hCD (P.theta_pos n).le) hCpref) hth_k.le) hden.le
  calc
    ‖kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n i k 0 x‖
      = ‖greenKernelDEvalLeft L₁ (zPair P.lam P.lamt n i) (P.rho k ^ 2) x‖ * ‖P.Mseq k‖ := by
        simp only [kernelBLeft_apply, zPair_zero, betaPair_zero, P.rho_sq, norm_mul]
    _ ≤ ((C_D * P.theta n + C_pref) * P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) *
          (C_M / P.theta k ^ 2) := mul_le_mul hD hMk' (norm_nonneg _) hD_nn
    _ = C / (P.theta k * (|(n : ℝ) - (k : ℝ)| + 1)) := by
        have hthk0 : P.theta k ≠ 0 := ne_of_gt hth_k
        dsimp only [C]; field_simp [hthk0]

/-- Summability of the unscaled kernel product series on `[0, b]`. -/
theorem summable_unscaled_kernelB_product {L Ltilde L₁ L₂ : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde] [IsRegularJumpSL L₁] [IsRegularJumpSL L₂]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (hb₁ : L₁.b = L.b) (ha₁₁ : L₁.a₁ = L.a₁) (hb₂ : L₂.b = L.b) (ha₁₂ : L₂.a₁ = L.a₁)
    (P : SpectralPairing L Ltilde) (n : ℕ) (i : Fin 2) (m : ℕ) (s : Fin 2)
    {x : ℝ} (hx : x ∈ Icc 0 L.b) :
    Summable (fun k : ℕ ↦
      kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
          kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 0 m s x -
        kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n i k 1 x *
          kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 1 m s x) := by
  let xi := xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta
  rcases xiSeq_asymp_bound hT hb ha₁ ha₂ hd₁ P with ⟨C_ξ, _, hbdξ⟩
  rcases unscaled_B_diff_bound hT hb ha₁ ha₂ hd₁ hb₁ ha₁₁ P n i hx with ⟨C₁, hC₁, hbd1⟩
  rcases unscaled_B_col_tail_bound hT hb ha₁ ha₂ hd₁ hb₂ ha₁₂ P m s hx with ⟨K_s, C₂, _, hbd2⟩
  rcases unscaled_B_row_tail_bound hT hb ha₁ ha₂ hd₁ hb₁ ha₁₁ P n i hx with ⟨K_n, C₃, hC₃, hbd3⟩
  set K₀ := max K_s K_n
  rw [← summable_nat_add_iff K₀]
  have hbase : Summable (fun j : ℕ ↦
      ((C₁ * C₂ + C₃ * C₂) * C_ξ) *
        ((((j + K₀ : ℕ) : ℝ) + 1) * (|(n : ℝ) - ((j + K₀ : ℕ) : ℝ)| + 1))⁻¹) :=
    ((summable_inv_add_one_mul_abs_sub_add_one n).comp_injective
      (fun _ _ hab ↦ Nat.add_right_cancel hab)).mul_left _
  refine (hbase.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_).of_norm
  set k := j + K₀
  have hb1 := hbd1 k
  have hb2 := hbd2 k (le_trans (le_max_left _ _) (Nat.le_add_left _ _))
  have hb3 := hbd3 k (le_trans (le_max_right _ _) (Nat.le_add_left _ _))
  have hthk : 0 < P.theta k := P.theta_pos k
  have hthk0 : P.theta k ≠ 0 := ne_of_gt hthk
  have hden : 0 < |(n : ℝ) - (k : ℝ)| + 1 := by positivity
  have hxi_k : 0 ≤ xi k := xiSeq_nonneg _ _ _ _ _ _
  have hsplit :
      kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
          kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 0 m s x -
        kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n i k 1 x *
          kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 1 m s x =
      (kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n i k 0 x -
          kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n i k 1 x) *
        kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 1 m s x +
      kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
        (kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 0 m s x -
          kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 1 m s x) := by ring
  have hp1 :
      ‖(kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n i k 0 x -
            kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n i k 1 x) *
          kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 1 m s x‖ ≤
        (C₁ * C₂) * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
    rw [norm_mul]
    calc
      ‖kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n i k 0 x -
            kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n i k 1 x‖ *
          ‖kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 1 m s x‖
        ≤ (C₁ * xi k / P.theta k / (|(n : ℝ) - (k : ℝ)| + 1)) * (C₂ * P.theta k) :=
          mul_le_mul hb1 hb2.1 (norm_nonneg _)
            (div_nonneg (div_nonneg (mul_nonneg hC₁ hxi_k) hthk.le) hden.le)
      _ = (C₁ * C₂) * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by field_simp [hthk0]
  have hp2 :
      ‖kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
          (kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 0 m s x -
            kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 1 m s x)‖ ≤
        (C₃ * C₂) * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
    rw [norm_mul]
    calc
      ‖kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n i k 0 x‖ *
          ‖kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 0 m s x -
            kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 1 m s x‖
        ≤ (C₃ / (P.theta k * (|(n : ℝ) - (k : ℝ)| + 1))) * (C₂ * P.theta k * xi k) :=
          mul_le_mul hb3 hb2.2 (norm_nonneg _) (div_nonneg hC₃ (mul_nonneg hthk.le hden.le))
      _ = (C₃ * C₂) * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by field_simp [hthk0]
  have hmul_inv : ((k : ℝ) + 1)⁻¹ * (|(n : ℝ) - (k : ℝ)| + 1)⁻¹ =
      (((k : ℝ) + 1) * (|(n : ℝ) - (k : ℝ)| + 1))⁻¹ := (mul_inv _ _).symm
  calc
    ‖kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
          kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 0 m s x -
        kernelBLeft L₁ P.lam P.lamt P.Mseq P.Mtseq n i k 1 x *
          kernelBLeft L₂ P.lam P.lamt P.Mseq P.Mtseq k 1 m s x‖
      ≤ (C₁ * C₂) * xi k / (|(n : ℝ) - (k : ℝ)| + 1) +
          (C₃ * C₂) * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by
        rw [hsplit]; exact le_trans (norm_add_le _ _) (add_le_add hp1 hp2)
    _ = (C₁ * C₂ + C₃ * C₂) * xi k / (|(n : ℝ) - (k : ℝ)| + 1) := by ring
    _ ≤ (C₁ * C₂ + C₃ * C₂) * (C_ξ / ((k : ℝ) + 1)) / (|(n : ℝ) - (k : ℝ)| + 1) := by
        gcongr; exact hbdξ k
    _ = ((C₁ * C₂ + C₃ * C₂) * C_ξ) * (((k : ℝ) + 1)⁻¹ * (|(n : ℝ) - (k : ℝ)| + 1)⁻¹) := by
        simp only [div_eq_mul_inv]; ring
    _ = ((C₁ * C₂ + C₃ * C₂) * C_ξ) * (((k : ℝ) + 1) * (|(n : ℝ) - (k : ℝ)| + 1))⁻¹ := by
        rw [hmul_inv]

/-- Unscaled Green-kernel bilinear identity on `[0, b]` for `(Ltilde, L)`. -/
theorem unscaled_mainEq_3_6_left {L Ltilde : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (hsimple : ∀ z : ℂ, L.charDelta z = 0 → deriv L.charDelta z ≠ 0)
    (hsimple_tilde : ∀ z : ℂ, Ltilde.charDelta z = 0 → deriv Ltilde.charDelta z ≠ 0)
    (P : SpectralPairing L Ltilde) (n : ℕ) (i : Fin 2) (m : ℕ) (s : Fin 2)
    {x : ℝ} (hx : x ∈ Icc 0 L.b) :
    kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq n i m s x -
        kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i m s x +
      ∑' k : ℕ,
        (kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
            kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq k 0 m s x -
          kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 1 x *
            kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq k 1 m s x) = 0 := by
  set lam₀ := zPair P.lam P.lamt n i
  set nu₀ := zPair P.lam P.lamt m s
  have hx' : x ∈ Icc 0 Ltilde.b := hb ▸ hx
  have hsum := summable_unscaled_kernelB_product (L₁ := Ltilde) (L₂ := L)
    hT hb ha₁ ha₂ hd₁ hb.symm ha₁.symm rfl rfl P n i m s hx
  let err : ℕ → ℂ := fun N ↦ (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ μ in C(0, P.rSeq N ^ 2),
    (-Ltilde.phiLeft lam₀ x * L.phiDerivLeft nu₀ x * mapP1Left L Ltilde μ x -
      Ltilde.phiDerivLeft lam₀ x * L.phiDerivLeft nu₀ x * mapP0Left L Ltilde μ x +
      Ltilde.phiLeft lam₀ x * L.phiLeft nu₀ x * mapQ1Left L Ltilde μ x +
      Ltilde.phiDerivLeft lam₀ x * L.phiLeft nu₀ x * mapQ0Left L Ltilde μ x) /
        ((lam₀ - μ) * (μ - nu₀))
  have hrem : Tendsto err atTop (𝓝 0) := tendsto_greenKernelD_circle_rem_zero (L₁ := L)
    (L₂ := Ltilde) hT hb ha₁ ha₂ hd₁ P (fun N ρ hρ ↦ P.rSeq_offSpectrum N ρ hρ) lam₀ nu₀ hx
  have herr : Tendsto (fun N : ℕ ↦ betaPair P.Mseq P.Mtseq m s * err N) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hrem
  have heq : ∀ᶠ N in atTop,
      kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq n i m s x -
          kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i m s x +
        ∑ k ∈ P.pairFinset N,
          (kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
              kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq k 0 m s x -
            kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 1 x *
              kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq k 1 m s x) =
        betaPair P.Mseq P.Mtseq m s * err N := by
    filter_upwards [eventually_ge_atTop P.N₀,
      P.rSeq_tendsto.eventually_ge_atTop (max ‖lam₀‖ ‖nu₀‖ + 1)] with N hN hN2
    rcases rSeq_circle_hyps hsimple hsimple_tilde P N with
      ⟨hR, hsph, hspht, hS, hSt, hs1, hs2⟩
    have hsq : P.rSeq N ≤ P.rSeq N ^ 2 := le_self_pow₀ (P.rSeq_ge_one N) (by norm_num)
    have hlam : lam₀ ∈ ball (0 : ℂ) (P.rSeq N ^ 2) := by
      rw [mem_ball_zero_iff]; linarith [le_max_left ‖lam₀‖ ‖nu₀‖]
    have hnu : nu₀ ∈ ball (0 : ℂ) (P.rSeq N ^ 2) := by
      rw [mem_ball_zero_iff]; linarith [le_max_right ‖lam₀‖ ‖nu₀‖]
    have hmap := congrArg (betaPair P.Mseq P.Mtseq m s * ·)
      (spectralMapping_greenKernelD_circle_left L Ltilde hR hsph hspht
        (charDeltaZeroFinset L (P.rSeq N ^ 2)) (charDeltaZeroFinset Ltilde (P.rSeq N ^ 2))
        hS hSt hs1 hs2 hlam hnu hx hx')
    have hsum1 :
        betaPair P.Mseq P.Mtseq m s *
          (∑ z ∈ charDeltaZeroFinset L (P.rSeq N ^ 2),
            weylRes L z * greenKernelDEvalLeft Ltilde lam₀ z x * greenKernelDEvalLeft L z nu₀ x) =
        ∑ k ∈ P.pairFinset N,
          kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
            kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq k 0 m s x := by
      rw [Finset.mul_sum, ← P.pairFinset_image_lam N hN,
        Finset.sum_image (fun a _ b _ hab ↦ P.lam_inj hab)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [kernelBLeft_apply, zPair_zero, betaPair_zero, P.Mseq_eq k, lam₀, nu₀]; ring
    have hsum2 :
        betaPair P.Mseq P.Mtseq m s *
          (∑ w ∈ charDeltaZeroFinset Ltilde (P.rSeq N ^ 2),
            weylRes Ltilde w * greenKernelDEvalLeft Ltilde lam₀ w x *
              greenKernelDEvalLeft L w nu₀ x) =
        ∑ k ∈ P.pairFinset N,
          kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 1 x *
            kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq k 1 m s x := by
      rw [Finset.mul_sum, ← P.pairFinset_image_lamt N hN,
        Finset.sum_image (fun a _ b _ hab ↦ P.lamt_inj hab)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [kernelBLeft_apply, zPair_one, betaPair_one, P.Mtseq_eq k, lam₀, nu₀]; ring
    rw [mul_add, mul_sub, mul_sub, hsum1, hsum2, ← Finset.sum_sub_distrib] at hmap
    change _ = betaPair P.Mseq P.Mtseq m s * err N at hmap
    rw [mul_comm (betaPair P.Mseq P.Mtseq m s) (greenKernelDEvalLeft L lam₀ nu₀ x),
      mul_comm (betaPair P.Mseq P.Mtseq m s) (greenKernelDEvalLeft Ltilde lam₀ nu₀ x)] at hmap
    exact hmap
  have htend_sum : Tendsto
      (fun N : ℕ ↦
        kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq n i m s x -
          kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i m s x +
        ∑ k ∈ P.pairFinset N,
          (kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
              kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq k 0 m s x -
            kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 1 x *
              kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq k 1 m s x))
      atTop
      (𝓝 (kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq n i m s x -
          kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i m s x +
        ∑' k : ℕ,
          (kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
              kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq k 0 m s x -
            kernelBLeft Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 1 x *
              kernelBLeft L P.lam P.lamt P.Mseq P.Mtseq k 1 m s x))) :=
    tendsto_const_nhds.add (hsum.hasSum.comp (tendsto_pairFinset_atTop P))
  exact tendsto_nhds_unique htend_sum (herr.congr' (heq.mono fun _ h ↦ h.symm))

end
end

end Papers.arxiv_2402_05697
