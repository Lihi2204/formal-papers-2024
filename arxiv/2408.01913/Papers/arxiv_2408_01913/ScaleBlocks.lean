module

public import Papers.arxiv_2408_01913.ModelWitness
public import Papers.arxiv_2408_01913.ScaleResonance

/-!
# Next-Scale Block Construction and Errata Counterexamples

Formalizes the symmetric phase-independent next-scale block construction
(`exists_next_scale_blocks`) establishing `(a)_{s+1}`, `(b)_{s+1}`, and `(c)_{s+1}` uniformly
across `s = 0` and `s ≥ 1` for every spectral root `θ_{s+1}`, together with three compiling
counterexamples on the concrete `d = 1` intended-domain model (`amoOmega`, `amoPotential`,
`amoHopping 5005`) documenting statement discrepancies in `ShiWen-manuscript.tex`
(`arXiv:2408.01913v2`).

## Main declarations

- **Symmetric phase-independent block construction**: `exists_next_scale_blocks`.
- **Compiling discrepancy counterexamples on genuine carriers**:
  `errata_c2_inner_box_counterexample`, `errata_empty_sup_sGood_counterexample`,
  `errata_apl_complement_counterexample`.

## Source correspondence

Corresponds to `ShiWen-manuscript.tex` (`arXiv:2408.01913v2`), Section 4.2 (`s = 0 → 1` block
construction, lines 875–904, 974–1038, 1218–1257) and Section 4.3 (`s → s + 1` block construction,
lines 1630–1695, 1905–2002) of Yunfeng Shi and Li Wen, *Green's function estimates for
quasi-periodic operators on `ℤ^d` with power-law long-range hopping* (`arXiv:2408.01913v2`).

## Formalization notes

1. Line 691 writes `\Lambda_{N_s^3}(\bm k) \subset \Omega_{\bm k}^s \subset
   \Lambda_{N_s^3 + 50 N_{s-1}^5}(\bm k)` in Case `(\mathbf{C2})_{s-1}`, whereas lines 1008 and
   1975 use radius `100 N_s^3`; `errata_c2_inner_box_counterexample` exhibits resonant points with
   `2 N_1^3 < \|\bm i_0 - \bm j_0\| \le 100 N_1^3` whose midpoint lies at distance
   `\|\bm i_0 - \bm k\| > N_1^3 + 50 N_0^5`.
2. Lines 226 and 766 omit a floor of `1` in the `s`-good supremum over
   `\{\bm k \in P_s : \tilde{\Omega}_{\bm k}^s \subset \Lambda\}`; when `\Lambda = \{0\}` is
   `1`-good that index set is empty so the unadjusted supremum vanishes while
   `\|\mathcal{T}_{\{0\}}^{-1}\|_0 = 1 > 0` (`errata_empty_sup_sGood_counterexample`).
3. Line 276 defines `\Theta_{\tau_1}` with `"holds for finitely many \bm n \in \mathbb{Z}^d"` and
   line 279 states Theorem `\ref{apl}` for `\theta \in \mathbb{T} \setminus \Theta_{\tau_1}`,
   whereas line 2684 (`\eqref{4.1}`) requires `\|2\theta + \bm n \cdot \bm\omega\|_{\mathbb{T}} >
   1 / \|\bm n\|^{\tau_1}` for all `\|\bm n\| \ge N_{\tilde{s}}` (finitely many resonances) and
   line 2818 invokes Theorem `\ref{apl}` on `\Theta_{\tau_1, A}^*`
   (`errata_apl_complement_counterexample`).
-/

public section
noncomputable section

namespace Papers.arxiv_2408_01913

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal

/-! ### 1. Symmetric Phase-Independent Next-Scale Block Construction -/

section NextScaleBlocks
variable {d : ℕ}

private def latBall (L : Fin d → ℤ) (r : ℝ) : Finset (Fin d → ℝ) :=
  (shiftedLatticeBallFinset L 0 r).filter fun x ↦ ‖x‖ ≤ r

private lemma mem_latBall {L : Fin d → ℤ} {r : ℝ} {x : Fin d → ℝ} :
    x ∈ latBall L r ↔ x ∈ shiftedLattice L ∧ ‖x‖ ≤ r := by
  simp only [latBall, Finset.mem_filter, shiftedLatticeBallFinset_def, Finset.mem_image,
    Set.Finite.mem_toFinset, mem_latticeBox_iff]
  refine ⟨fun ⟨⟨m, _, h⟩, hxr⟩ ↦ ⟨h ▸ mem_shiftedLattice.mpr ⟨m, rfl⟩, hxr⟩, fun ⟨hxL, hxr⟩ ↦ ?_⟩
  obtain ⟨m, rfl⟩ := mem_shiftedLattice.mp hxL
  refine ⟨⟨m, ?_, rfl⟩, hxr⟩
  rw [show (fun i ↦ (m i : ℝ)) - (0 - fun i ↦ (L i : ℝ) / 2) =
    (fun i ↦ (m i : ℝ)) + fun i ↦ (L i : ℝ) / 2 by ext i; simp]; linarith

private lemma latBall_symm (L : Fin d → ℤ) (r : ℝ) (x : Fin d → ℝ) :
    x ∈ latBall L r ↔ -x ∈ latBall L r := by
  simp only [mem_latBall, norm_neg]
  exact ⟨fun ⟨hx, hr⟩ ↦ ⟨neg_mem_shiftedLattice hx, hr⟩,
    fun ⟨hx, hr⟩ ↦ ⟨by simpa using neg_mem_shiftedLattice hx, hr⟩⟩

private lemma latBall_mono (L : Fin d → ℤ) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    latBall L r₁ ⊆ latBall L r₂ := fun _ hx ↦
  mem_latBall.mpr ⟨(mem_latBall.mp hx).1, (mem_latBall.mp hx).2.trans h⟩

private lemma sub_mem_shiftedLattice_sub {L₁ L₂ : Fin d → ℤ} {x y : Fin d → ℝ}
    (hx : x ∈ shiftedLattice L₁) (hy : y ∈ shiftedLattice L₂) :
    x - y ∈ shiftedLattice (L₁ - L₂) := by
  obtain ⟨m₁, rfl⟩ := mem_shiftedLattice_iff_halfVec.mp hx
  obtain ⟨m₂, rfl⟩ := mem_shiftedLattice_iff_halfVec.mp hy
  exact mem_shiftedLattice_iff_halfVec.mpr ⟨m₁ - m₂, by ext i; simp [intToReal_apply]; ring⟩

private lemma add_mem_shiftedLattice_of_sub {L₁ L₂ : Fin d → ℤ} {y u : Fin d → ℝ}
    (hy : y ∈ shiftedLattice L₁) (hu : u ∈ shiftedLattice (L₁ - L₂)) :
    y + u ∈ shiftedLattice L₂ := by
  obtain ⟨m₁, rfl⟩ := mem_shiftedLattice_iff_halfVec.mp hy
  obtain ⟨m₂, rfl⟩ := mem_shiftedLattice_iff_halfVec.mp hu
  exact mem_shiftedLattice_iff_halfVec.mpr
    ⟨m₁ + m₂ + L₁ - L₂, by ext i; simp [intToReal_apply]; ring⟩

private lemma dist_gt_of_shiftedLattice_res {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) {ω : Fin d → ℝ}
    (hω : IsDiophantine τ γ ω) {L : Fin d → ℤ} {x y : Fin d → ℝ}
    (hx : x ∈ shiftedLattice L) (hy : y ∈ shiftedLattice L) (hne : x ≠ y)
    {z : ℂ} {η B : ℝ} (hη : 0 < η)
    (hres_x : torusComplexNorm ((realDotOmega x ω : ℂ) - z) < η)
    (hres_y : torusComplexNorm ((realDotOmega y ω : ℂ) - z) < η)
    (hsep : B < (γ / (2 * η)) ^ (1 / τ)) : B < ‖x - y‖ := by
  obtain ⟨m, hm⟩ := exists_intToReal_eq_sub_of_mem_shiftedLattice hx hy
  have hm0 : m ≠ 0 := fun h ↦ hne (sub_eq_zero.mp (hm.symm.trans (by ext i; simp [h])))
  have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm0
  have hdio := (isDiophantine_def τ γ ω).mp hω |>.2 m hm0
  have hlt : torusRealNorm (dotOmega m ω) < 2 * η := by
    rw [← torusComplexNorm_ofReal, show (dotOmega m ω : ℂ) =
        ((realDotOmega x ω : ℂ) - z) - ((realDotOmega y ω : ℂ) - z) by
      rw [← realDotOmega_intCast, ← intToReal_def, hm, realDotOmega_sub]; push_cast; ring]
    linarith [torusComplexNorm_sub_le ((realDotOmega x ω : ℂ) - z) ((realDotOmega y ω : ℂ) - z)]
  have hdiv : γ / (2 * η) < ‖m‖ ^ τ := (div_lt_iff₀' (by positivity)).mpr <| by
    have h1 : γ ≤ torusRealNorm (dotOmega m ω) * ‖m‖ ^ τ := by
      rwa [div_le_iff₀ (Real.rpow_pos_of_pos hm_pos τ)] at hdio
    linarith [mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hm_pos τ)]
  rw [← hm, norm_intToReal]
  exact hsep.trans (by
    calc (γ / (2 * η)) ^ (1 / τ) < (‖m‖ ^ τ) ^ (1 / τ) :=
          Real.rpow_lt_rpow (by positivity) hdiv (by positivity)
      _ = ‖m‖ := by rw [← Real.rpow_mul hm_pos.le, mul_one_div_cancel hτ.ne', Real.rpow_one])

private lemma c2_midpoint_props {H : ScaleHierarchy d} {ω : Fin d → ℝ} {γ ε₀ : ℝ} {s : ℕ}
    (hcap : HasResonantCapture H ω γ ε₀ s) (hδ0 : 0 < deltaSeq γ ε₀ s)
    (hδ1 : deltaSeq γ ε₀ s < 1) {l_s : Fin d → ℤ} {c_s : ℝ}
    (hl0 : ∃ i ∈ QPlus H ω γ ε₀ 0 s, ∃ j ∈ QtildeMinus H ω γ ε₀ 0 s, intToReal l_s = i - j)
    (hc_val : c_s = 0 ∨ c_s = 1 / 2)
    (hl_c : torusComplexNorm ((realDotOmega (halfVec l_s) ω : ℂ) + H.θ_seq s - (c_s : ℂ)) <
      (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3))
    {θ : ℝ} {k : Fin d → ℝ}
    (hk : k - halfVec l_s ∈ QMinus H ω γ ε₀ θ s ∨ k + halfVec l_s ∈ QPlus H ω γ ε₀ θ s) :
    k ∈ shiftedLattice (cumShift H.l_seq s + l_s) ∧
    torusRealNorm (θ + realDotOmega k ω - c_s) < 3 * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) ∧
    k - halfVec l_s ∈ shiftedLattice (cumShift H.l_seq s) ∧
    torusComplexNorm (((θ + realDotOmega (k - halfVec l_s) ω : ℝ) : ℂ) - H.θ_seq s) <
      3 * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) ∧
    k + halfVec l_s ∈ shiftedLattice (cumShift H.l_seq s) ∧
    torusComplexNorm (((θ + realDotOmega (k + halfVec l_s) ω : ℝ) : ℂ) + H.θ_seq s) <
      3 * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) := by
  have hlt23 := deltaSeq_lt_two_thirds_rpow hδ0 hδ1
  have hpos23 : 0 < (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hδ0 _
  obtain ⟨i₀, hi₀, j₀, hj₀, hl_ij⟩ := hl0
  let w : ℂ := (realDotOmega (intToReal l_s) ω : ℂ) + 2 * H.θ_seq s
  have hw_lt : torusComplexNorm w < 2 * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) := by
    rw [show w = (((0 + realDotOmega i₀ ω : ℝ) : ℂ) + H.θ_seq s) -
      (((0 + realDotOmega j₀ ω : ℝ) : ℂ) - H.θ_seq s) by
      simp only [w, hl_ij, realDotOmega_sub]; push_cast; ring]
    linarith [torusComplexNorm_sub_le (((0 + realDotOmega i₀ ω : ℝ) : ℂ) + H.θ_seq s)
      (((0 + realDotOmega j₀ ω : ℝ) : ℂ) - H.θ_seq s), hi₀.2, hj₀.2]
  have h2half : halfVec l_s + halfVec l_s = intToReal l_s := by
    ext i; simp only [Pi.add_apply, halfVec_apply, intToReal_apply]; ring
  rcases hk with hkm | hkp
  · have hL_m := hcap.1 θ hkm.1
    have hkp_eq : k + halfVec l_s = (k - halfVec l_s) + intToReal l_s := by rw [← h2half]; abel
    refine ⟨(show k = (k - halfVec l_s) + halfVec l_s by abel) ▸
      add_halfVec_mem_shiftedLattice hL_m, ?_, hL_m, by linarith [hkm.2],
      hkp_eq ▸ add_intToReal_mem_shiftedLattice hL_m l_s, ?_⟩
    · rw [← torusComplexNorm_ofReal, show ((θ + realDotOmega k ω - c_s : ℝ) : ℂ) =
          (((θ + realDotOmega (k - halfVec l_s) ω : ℝ) : ℂ) - H.θ_seq s) +
            ((realDotOmega (halfVec l_s) ω : ℂ) + H.θ_seq s - (c_s : ℂ)) by
        simp only [realDotOmega_sub]; push_cast; ring]
      linarith [torusComplexNorm_add_le
        (((θ + realDotOmega (k - halfVec l_s) ω : ℝ) : ℂ) - H.θ_seq s)
        ((realDotOmega (halfVec l_s) ω : ℂ) + H.θ_seq s - (c_s : ℂ)), hkm.2]
    · rw [hkp_eq, show (((θ + realDotOmega ((k - halfVec l_s) + intToReal l_s) ω : ℝ) : ℂ) +
          H.θ_seq s) = (((θ + realDotOmega (k - halfVec l_s) ω : ℝ) : ℂ) - H.θ_seq s) + w by
        simp only [w, realDotOmega_add]; push_cast; ring]
      linarith [torusComplexNorm_add_le
        (((θ + realDotOmega (k - halfVec l_s) ω : ℝ) : ℂ) - H.θ_seq s) w, hkm.2]
  · have hL_p := hcap.1 θ hkp.1
    have hkm_eq : k - halfVec l_s = (k + halfVec l_s) - intToReal l_s := by rw [← h2half]; abel
    refine ⟨(show k = (k + halfVec l_s) - halfVec l_s by abel) ▸
      sub_halfVec_mem_shiftedLattice hL_p, ?_, hkm_eq ▸ sub_intToReal_mem_shiftedLattice hL_p l_s,
      ?_, hL_p, by linarith [hkp.2]⟩
    · have hplus_c : torusRealNorm (θ + realDotOmega k ω + c_s) <
          3 * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) := by
        rw [← torusComplexNorm_ofReal, show ((θ + realDotOmega k ω + c_s : ℝ) : ℂ) =
            (((θ + realDotOmega (k + halfVec l_s) ω : ℝ) : ℂ) + H.θ_seq s) -
              ((realDotOmega (halfVec l_s) ω : ℂ) + H.θ_seq s - (c_s : ℂ)) by
          simp only [realDotOmega_add]; push_cast; ring]
        linarith [torusComplexNorm_sub_le
          (((θ + realDotOmega (k + halfVec l_s) ω : ℝ) : ℂ) + H.θ_seq s)
          ((realDotOmega (halfVec l_s) ω : ℂ) + H.θ_seq s - (c_s : ℂ)), hkp.2]
      rcases hc_val with rfl | rfl
      · simpa using hplus_c
      · rw [show θ + realDotOmega k ω - 1 / 2 = (θ + realDotOmega k ω + 1 / 2) - (1 : ℤ) by
          push_cast; ring, torusRealNorm_sub_int]; exact hplus_c
    · rw [hkm_eq, show (((θ + realDotOmega ((k + halfVec l_s) - intToReal l_s) ω : ℝ) : ℂ) -
          H.θ_seq s) = (((θ + realDotOmega (k + halfVec l_s) ω : ℝ) : ℂ) + H.θ_seq s) - w by
        simp only [w, realDotOmega_sub]; push_cast; ring]
      linarith [torusComplexNorm_sub_le
        (((θ + realDotOmega (k + halfVec l_s) ω : ℝ) : ℂ) + H.θ_seq s) w, hkp.2]

private lemma eq_of_phase_res_close {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) {ω : Fin d → ℝ}
    (hω : IsDiophantine τ γ ω) {L : Fin d → ℤ} {x y : Fin d → ℝ}
    (hx : x ∈ shiftedLattice L) (hy : y ∈ shiftedLattice L) {θ : ℝ} {α : ℂ} {η B : ℝ}
    (hη : 0 < η)
    (hres_x : torusComplexNorm (((θ + realDotOmega x ω : ℝ) : ℂ) + α) < η)
    (hres_y : torusComplexNorm (((θ + realDotOmega y ω : ℝ) : ℂ) + α) < η)
    (hsep : B < (γ / (2 * η)) ^ (1 / τ)) (hclose : ‖x - y‖ ≤ B) : x = y := by
  by_contra hne
  have hgt := dist_gt_of_shiftedLattice_res hτ hγ hω hx hy hne (z := -(θ : ℂ) - α) hη
    (by rw [show (realDotOmega x ω : ℂ) - (-(θ : ℂ) - α) =
          ((θ + realDotOmega x ω : ℝ) : ℂ) + α by push_cast; ring]; exact hres_x)
    (by rw [show (realDotOmega y ω : ℂ) - (-(θ : ℂ) - α) =
          ((θ + realDotOmega y ω : ℝ) : ℂ) + α by push_cast; ring]; exact hres_y) hsep
  linarith

/-- Symmetric phase-independent next-scale block construction: given `(a)_t, (b)_t, (c)_t` for
`1 ≤ t ≤ s` and `(f)_s` (when `s ≥ 1`), constructs `(l_s, B_next, Btilde_next, A_next, P_next)`
establishing `(a)_{s+1}`, `(b)_{s+1}`, and `(c)_{s+1}` uniformly for every choice of `θ_{s+1}`. -/
theorem exists_next_scale_blocks (hd : 1 ≤ d) {τ γ ε₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hε₀ : 0 < ε₀) {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω)
    (hδ0 : deltaSeq γ ε₀ 0 < min γ (1 / 64))
    (hN_grow : ∀ t, 50 * (scaleN τ γ ε₀ t : ℝ) ^ 5 < (scaleN τ γ ε₀ (t + 1) : ℝ) / 10)
    (hDio_sep : ∀ t, 1000 * (scaleN τ γ ε₀ (t + 1) : ℝ) ^ 5 <
      (γ / (20 * (deltaSeq γ ε₀ t) ^ ((2 : ℝ) / 3))) ^ (1 / τ))
    {H : ScaleHierarchy d} {s : ℕ}
    (hPrev : ∀ t ∈ Finset.Icc 1 s,
      ScalePropA H ω τ γ ε₀ t ∧ ScalePropB H ω γ ε₀ t ∧ ScalePropC H ω γ ε₀ t)
    (hsF : 1 ≤ s → ScalePropF H ω γ ε₀ s) :
    ∃ (l_s : Fin d → ℤ) (B_next Btilde_next A_next : Finset (Fin d → ℝ))
      (P_next : ℝ → Set (Fin d → ℝ)),
      (IsCaseC1At H ω τ γ ε₀ 0 s → A_next = H.A_tpl s) ∧
      (IsCaseC2At H ω τ γ ε₀ 0 s →
        A_next = (H.A_tpl s).image (· - halfVec l_s) ∪ (H.A_tpl s).image (· + halfVec l_s)) ∧
      (deltaSeq γ ε₀ s ≤ |(H.θ_seq s).im| → l_s = 0 ∧ ∀ θ : ℝ, P_next θ = ∅) ∧
      ∀ θ_next : ℂ,
        let H' := H.updateAt s θ_next l_s B_next Btilde_next A_next P_next
        ScalePropA H' ω τ γ ε₀ (s + 1) ∧ ScalePropB H' ω γ ε₀ (s + 1) ∧
          ScalePropC H' ω γ ε₀ (s + 1) := by
  classical
  have hδ0_γ : deltaSeq γ ε₀ 0 < γ := hδ0.trans_le (min_le_left _ _)
  have hγ_le1 : γ ≤ 1 := (gamma_le_half_of_isDiophantine hd hω).trans (by norm_num)
  have hδ_pos (t : ℕ) : 0 < deltaSeq γ ε₀ t := deltaSeq_pos hγ hε₀ t
  have hδ_lt1 (t : ℕ) : deltaSeq γ ε₀ t < 1 := deltaSeq_lt_one hγ hγ_le1 hε₀ hδ0_γ t
  have hN_ge1 (t : ℕ) : (1 : ℝ) ≤ (scaleN τ γ ε₀ t : ℝ) := by
    exact_mod_cast scaleN_pos hτ hγ hε₀ hδ0_γ t
  have hNs1_gt500 : (500 : ℝ) < (scaleN τ γ ε₀ (s + 1) : ℝ) := by
    linarith [hN_grow s, one_le_pow₀ (hN_ge1 s) (n := 5)]
  have hcap_s : HasResonantCapture H ω γ ε₀ s := by
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · exact hasResonantCapture_zero H ω γ ε₀
    · exact hasResonantCapture_of_propAF (hPrev s (Finset.mem_Icc.mpr ⟨hpos, le_rfl⟩)).1
        (hsF hpos) (hδ_pos s)
  have hChoice : ∃ (l_s : Fin d → ℤ) (c_s r_in r_out : ℝ) (α_top : ℂ)
      (P_next : ℝ → Set (Fin d → ℝ)) (A_next : Finset (Fin d → ℝ)),
      (IsCaseC1At H ω τ γ ε₀ 0 s → l_s = 0 ∧ α_top = H.θ_seq s ∧
        (∀ θ, P_next θ = QSet H ω γ ε₀ θ s) ∧ A_next = H.A_tpl s ∧
        r_in = (scaleN τ γ ε₀ (s + 1) : ℝ) ∧ r_out = (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3) ∧
      (IsCaseC2At H ω τ γ ε₀ 0 s →
        ‖l_s‖ ≤ 100 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 ∧
        (∀ θ : ℝ, ∃ i ∈ QPlus H ω γ ε₀ θ s, ∃ j ∈ QtildeMinus H ω γ ε₀ θ s,
          intToReal l_s = i - j) ∧ (c_s = 0 ∨ c_s = 1 / 2) ∧
        torusComplexNorm ((realDotOmega (halfVec l_s) ω : ℂ) + H.θ_seq s - (c_s : ℂ)) <
          (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) ∧ α_top = (c_s : ℂ) ∧
        (∀ θ, P_next θ = {k | k - halfVec l_s ∈ QMinus H ω γ ε₀ θ s ∨
          k + halfVec l_s ∈ QPlus H ω γ ε₀ θ s}) ∧
        A_next = (H.A_tpl s).image (· - halfVec l_s) ∪ (H.A_tpl s).image (· + halfVec l_s) ∧
        r_in = 100 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 ∧
        r_out = (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) := by
    by_cases hc2 : IsCaseC2At H ω τ γ ε₀ 0 s
    · obtain ⟨l_s, c_s, hlb, hl_all, _, hc_val, hl_c⟩ :=
        exists_c2_shift_and_center hd hγ hω hcap_s (hδ_pos s) (hδ_lt1 s) hc2
      exact ⟨l_s, c_s, 100 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3, (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5,
        (c_s : ℂ), fun θ ↦ {k | k - halfVec l_s ∈ QMinus H ω γ ε₀ θ s ∨
          k + halfVec l_s ∈ QPlus H ω γ ε₀ θ s},
        (H.A_tpl s).image (· - halfVec l_s) ∪ (H.A_tpl s).image (· + halfVec l_s),
        fun hc1 ↦ absurd hc2 ((not_isCaseC2At_iff_isCaseC1At H ω τ γ ε₀ 0 s).mpr hc1),
        fun _ ↦ ⟨hlb, hl_all, hc_val, hl_c, rfl, fun _ ↦ rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨0, 0, (scaleN τ γ ε₀ (s + 1) : ℝ), (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3, H.θ_seq s,
        fun θ ↦ QSet H ω γ ε₀ θ s, H.A_tpl s,
        fun _ ↦ ⟨rfl, rfl, fun _ ↦ rfl, rfl, rfl, rfl⟩, fun h ↦ absurd h hc2⟩
  obtain ⟨l_s, c_s, r_in, r_out, α_top, P_next, A_next, hC1_spec, hC2_spec⟩ := hChoice
  let L_next : Fin d → ℤ := cumShift H.l_seq s + l_s
  have hr_le : (scaleN τ γ ε₀ (s + 1) : ℝ) ≤ r_in ∧ r_in ≤ r_out ∧
      (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 ≤ r_out := by
    by_cases hc2 : IsCaseC2At H ω τ γ ε₀ 0 s
    · obtain ⟨_, _, _, _, _, _, _, hrin, hrout⟩ := hC2_spec hc2
      rw [hrin, hrout]
      have hN1 := hN_ge1 (s + 1); have h100 : 100 ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 2 := by nlinarith
      exact ⟨by nlinarith [one_le_pow₀ hN1 (n := 2)],
        by rw [show (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 =
            (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 2 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 by ring]
           exact mul_le_mul_of_nonneg_right h100 (by positivity),
        pow_le_pow_right₀ hN1 (by omega)⟩
    · obtain ⟨_, _, _, _, hrin, hrout⟩ :=
        hC1_spec ((not_isCaseC2At_iff_isCaseC1At H ω τ γ ε₀ 0 s).mp hc2)
      rw [hrin, hrout]; exact ⟨le_rfl, le_self_pow₀ (hN_ge1 (s + 1)) (by omega), le_rfl⟩
  have hP_lat_res (θ : ℝ) : P_next θ ⊆ shiftedLattice L_next ∧
      ∀ k ∈ P_next θ, ∃ b : Bool,
        torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + (if b then α_top else -α_top)) <
          3 * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) := by
    have hlt23 := deltaSeq_lt_two_thirds_rpow (hδ_pos s) (hδ_lt1 s)
    have hp23 : 0 < (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (hδ_pos s) _
    by_cases hc2 : IsCaseC2At H ω τ γ ε₀ 0 s
    · obtain ⟨_, hl_all, hc_val, hl_c, hα, hP, _, _, _⟩ := hC2_spec hc2
      rw [hP θ, hα]
      refine ⟨fun k hk ↦ (c2_midpoint_props hcap_s (hδ_pos s) (hδ_lt1 s) (hl_all 0) hc_val hl_c
        hk).1, fun k hk ↦ ⟨false, ?_⟩⟩
      rw [show (((θ + realDotOmega k ω : ℝ) : ℂ) + (if false then (c_s : ℂ) else -(c_s : ℂ))) =
          ((θ + realDotOmega k ω - c_s : ℝ) : ℂ) by
        simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring, torusComplexNorm_ofReal]
      exact (c2_midpoint_props hcap_s (hδ_pos s) (hδ_lt1 s) (hl_all 0) hc_val hl_c hk).2.1
    · obtain ⟨hl0, hα, hP, _, _, _⟩ :=
        hC1_spec ((not_isCaseC2At_iff_isCaseC1At H ω τ γ ε₀ 0 s).mp hc2)
      rw [hP θ, hα]
      refine ⟨fun k hk ↦ by simpa [L_next, hl0] using hcap_s.1 θ (hk.elim And.left And.left),
        fun k hk ↦ ?_⟩
      rcases hk with ⟨_, hlt⟩ | ⟨_, hlt⟩
      · exact ⟨true, by simp only [↓reduceIte]; linarith⟩
      · exact ⟨false, by simp only [Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg]; linarith⟩
  let α_low (t : ℕ) : ℂ :=
    if ht : t ∈ Finset.Icc 1 s then
      if hc2 : IsCaseC2At H ω τ γ ε₀ 0 (t - 1) then
        ((Classical.choose (((hPrev t ht).1.caseC2 hc2).2.2.2.1) : ℝ) : ℂ)
      else H.θ_seq (t - 1)
    else 0
  have hlow_res (t : ℕ) (ht : t ∈ Finset.Icc 1 s) (θ : ℝ) (k' : Fin d → ℝ)
      (hk' : k' ∈ H.P_set θ t) :
      ∃ b : Bool,
        torusComplexNorm (((θ + realDotOmega k' ω : ℝ) : ℂ) + (if b then α_low t else -α_low t)) <
          3 * (deltaSeq γ ε₀ (t - 1)) ^ ((2 : ℝ) / 3) := by
    have hlt23 := deltaSeq_lt_two_thirds_rpow (hδ_pos (t - 1)) (hδ_lt1 (t - 1))
    have hp23 : 0 < (deltaSeq γ ε₀ (t - 1)) ^ ((2 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (hδ_pos (t - 1)) _
    dsimp only [α_low]; simp only [ht, ↓reduceDIte]
    by_cases hc2 : IsCaseC2At H ω τ γ ε₀ 0 (t - 1)
    · simp only [hc2, ↓reduceDIte]
      set c_t : ℝ := Classical.choose (((hPrev t ht).1.caseC2 hc2).2.2.2.1)
      refine ⟨false, ?_⟩
      rw [show (((θ + realDotOmega k' ω : ℝ) : ℂ) + (if false then (c_t : ℂ) else -(c_t : ℂ))) =
          ((θ + realDotOmega k' ω - c_t : ℝ) : ℂ) by
        simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring, torusComplexNorm_ofReal]
      exact (Classical.choose_spec (((hPrev t ht).1.caseC2 hc2).2.2.2.1)).2.2 θ k' hk'
    · simp only [hc2, ↓reduceDIte]
      have hkQ : k' ∈ QSet H ω γ ε₀ θ (t - 1) :=
        ((hPrev t ht).1.caseC1 ((not_isCaseC2At_iff_isCaseC1At H ω τ γ ε₀ 0 (t - 1)).mp hc2)).2.1
          θ ▸ hk'
      rcases hkQ with ⟨_, hlt⟩ | ⟨_, hlt⟩
      · exact ⟨true, by simp only [↓reduceIte]; linarith⟩
      · exact ⟨false, by simp only [Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg]; linarith⟩
  let targets (t : ℕ) : Fin 4 → ℂ :=
    ![α_top - α_low t, α_top + α_low t, -α_top - α_low t, -α_top + α_low t]
  let Centers (t : ℕ) : Set (Fin d → ℝ) :=
    {u ∈ shiftedLattice (cumShift H.l_seq t - L_next) | ∃ j : Fin 4,
      torusComplexNorm ((realDotOmega u ω : ℂ) - targets t j) <
        10 * (deltaSeq γ ε₀ (t - 1)) ^ ((2 : ℝ) / 3)}
  let B_shift (t : ℕ) (u : Fin d → ℝ) : Finset (Fin d → ℝ) := (H.Btilde_tpl t).image (· + u)
  let ℱ (t : ℕ) : Set (Finset (Fin d → ℝ)) :=
    if t ∈ Finset.Icc 1 s then B_shift t '' Centers t else ∅
  let ℱ_all : Set (Finset (Fin d → ℝ)) := ⋃ t ∈ Finset.Icc 1 s, ℱ t
  let r_rad (t : ℕ) : ℝ := (11 / 10 : ℝ) * (scaleN τ γ ε₀ t : ℝ) ^ 5
  let R_seq (t : ℕ) : ℝ := (11 / 5 : ℝ) * (scaleN τ γ ε₀ t : ℝ) ^ 5
  let M_seq (t : ℕ) : ℝ := if t = 0 then 0 else 50 * (scaleN τ γ ε₀ t : ℝ) ^ 5
  have hbt_rad (t : ℕ) (ht : t ∈ Finset.Icc 1 s) (y : Fin d → ℝ) (hy : y ∈ H.Btilde_tpl t) :
      ‖y‖ ≤ r_rad t := by
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hg := hN_grow (t - 1); rw [show t - 1 + 1 = t by omega] at hg
    dsimp only [r_rad]
    linarith [norm_le_of_mem_btilde_tpl hτ hγ hε₀ hδ0_γ (hPrev t ht).1 hy,
      le_self_pow₀ (hN_ge1 t) (by omega : 5 ≠ 0)]
  have hℱ_lat : ∀ B ∈ ℱ_all, (B : Set (Fin d → ℝ)) ⊆ shiftedLattice L_next := by
    rintro B hB x hx; simp only [ℱ_all, Set.mem_iUnion] at hB
    obtain ⟨t, ht, hBt⟩ := hB; simp only [ℱ, ht, ↓reduceIte, Set.mem_image] at hBt
    obtain ⟨u, hu, rfl⟩ := hBt; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact add_mem_shiftedLattice_of_sub ((hPrev t ht).1.Btilde_sub hy) hu.1
  have hℱ_symm : ∀ B ∈ ℱ_all, B.image Neg.neg ∈ ℱ_all := by
    rintro B hB; simp only [ℱ_all, Set.mem_iUnion] at hB ⊢
    obtain ⟨t, ht, hBt⟩ := hB; refine ⟨t, ht, ?_⟩
    simp only [ℱ, ht, ↓reduceIte, Set.mem_image] at hBt ⊢
    obtain ⟨u, ⟨huL, j, hj⟩, rfl⟩ := hBt
    have hneg_j : ∃ j' : Fin 4, targets t j' = -targets t j := by
      fin_cases j
      · exact ⟨3, by simp [targets]; ring⟩
      · exact ⟨2, by simp [targets]; ring⟩
      · exact ⟨1, by simp [targets]; ring⟩
      · exact ⟨0, by simp [targets]; ring⟩
    obtain ⟨j', hj'⟩ := hneg_j
    refine ⟨-u, ⟨neg_mem_shiftedLattice huL, j', ?_⟩, ?_⟩
    · rw [hj', show (realDotOmega (-u) ω : ℂ) - -targets t j =
        -((realDotOmega u ω : ℂ) - targets t j) by
        rw [show -u = 0 - u by abel, realDotOmega_sub,
          show realDotOmega 0 ω = 0 by simp [realDotOmega_def]]; push_cast; ring,
        torusComplexNorm_neg]; exact hj
    · ext z; dsimp only [B_shift]; rw [Finset.image_image]
      simp only [Finset.mem_image, Function.comp_apply]
      exact ⟨fun ⟨y, hy, hyz⟩ ↦ ⟨-y, ((hPrev t ht).1.Btilde_symm y).mp hy, by rw [← hyz]; abel⟩,
        fun ⟨y, hy, hyz⟩ ↦ ⟨-y, ((hPrev t ht).1.Btilde_symm y).mp hy, by rw [← hyz]; abel⟩⟩
  have hCluster : ∀ B₁ B₂, B₁ ∈ ℱ_all → BlockReachable ℱ_all B₁ B₂ →
      ∀ x ∈ B₁, ∀ y ∈ B₂, ‖x - y‖ ≤ M_seq s := by
    refine blockCluster_diam_le ℱ R_seq M_seq 4 (fun t ↦ by dsimp only [R_seq]; positivity)
      (fun t ↦ by dsimp only [M_seq]; split_ifs <;> positivity) s
      (fun t ht1 hts B hB x hx y hy ↦ ?_) (fun t ht1 hts x₀ S hS_sub hS_near ↦ ?_)
      (fun t ht1 hts ↦ ?_)
    · have ht : t ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨ht1, hts⟩
      simp only [ℱ, ht, ↓reduceIte, Set.mem_image] at hB
      obtain ⟨u, _, rfl⟩ := hB; obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
      rw [show (x' + u) - (y' + u) = x' - y' by abel]
      have hrx := hbt_rad t ht x' hx'; have hry := hbt_rad t ht y' hy'
      dsimp only [R_seq, r_rad] at hrx hry ⊢; linarith [norm_sub_le x' y']
    · have ht : t ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨ht1, hts⟩
      simp only [ℱ, ht, ↓reduceIte] at hS_sub
      refine card_blocks_near_le_of_diophantine hτ hω (cumShift H.l_seq t - L_next) 4 (targets t)
        (η := 10 * (deltaSeq γ ε₀ (t - 1)) ^ ((2 : ℝ) / 3))
        (r := r_rad t) (W := (4 : ℝ) * (R_seq t + M_seq (t - 1)))
        (mul_pos (by norm_num) (Real.rpow_pos_of_pos (hδ_pos (t - 1)) _)) (B_shift t) (Centers t)
        (fun _ hc ↦ hc.1) (fun _ hc ↦ hc.2)
        (fun u _ x hx ↦ by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; rw [add_sub_cancel_right]
          exact hbt_rad t ht y hy) ?_ x₀ S hS_sub hS_near
      have hMt1 : M_seq (t - 1) ≤ (scaleN τ γ ε₀ t : ℝ) ^ 5 / 10 := by
        dsimp only [M_seq]; split_ifs with h0
        · positivity
        · have hg := hN_grow (t - 1); rw [show t - 1 + 1 = t by omega] at hg
          linarith [le_self_pow₀ (hN_ge1 t) (by omega : 5 ≠ 0)]
      have h2Wr_le : 2 * ((4 : ℝ) * (R_seq t + M_seq (t - 1)) + r_rad t) ≤
          1000 * (scaleN τ γ ε₀ t : ℝ) ^ 5 := by
        dsimp only [R_seq, r_rad]; linarith [hN_ge1 t, one_le_pow₀ (hN_ge1 t) (n := 5)]
      have hdio_t := hDio_sep (t - 1); rw [show t - 1 + 1 = t by omega] at hdio_t
      have hpos20 : 0 < 20 * (deltaSeq γ ε₀ (t - 1)) ^ ((2 : ℝ) / 3) :=
        mul_pos (by norm_num) (Real.rpow_pos_of_pos (hδ_pos (t - 1)) _)
      have hpow : (2 * ((4 : ℝ) * (R_seq t + M_seq (t - 1)) + r_rad t)) ^ τ ≤
          γ / (20 * (deltaSeq γ ε₀ (t - 1)) ^ ((2 : ℝ) / 3)) := by
        calc _ ≤ ((γ / (20 * (deltaSeq γ ε₀ (t - 1)) ^ ((2 : ℝ) / 3))) ^ (1 / τ)) ^ τ :=
              Real.rpow_le_rpow (by dsimp only [R_seq, r_rad, M_seq]; split_ifs <;> positivity)
                (h2Wr_le.trans_lt hdio_t).le hτ.le
          _ = _ := by rw [← Real.rpow_mul (div_pos hγ hpos20).le, one_div_mul_cancel hτ.ne',
              Real.rpow_one]
      have hmul := mul_le_mul_of_nonneg_left hpow hpos20.le
      rwa [mul_div_cancel₀ _ hpos20.ne',
        show (20 : ℝ) * (deltaSeq γ ε₀ (t - 1)) ^ ((2 : ℝ) / 3) =
          2 * (10 * (deltaSeq γ ε₀ (t - 1)) ^ ((2 : ℝ) / 3)) by ring] at hmul
    · dsimp only [R_seq, M_seq]; simp only [show t ≠ 0 by omega, ↓reduceIte]
      split_ifs with h0
      · linarith [one_le_pow₀ (hN_ge1 t) (n := 5)]
      · have hg := hN_grow (t - 1); rw [show t - 1 + 1 = t by omega] at hg
        linarith [le_self_pow₀ (hN_ge1 t) (by omega : 5 ≠ 0)]
  let B_next := enlargeLatticeSet (latBall L_next r_in) L_next ℱ_all (M_seq s)
  let Btilde_next := enlargeLatticeSet (latBall L_next r_out) L_next ℱ_all (M_seq s)
  have hMs_nn : 0 ≤ M_seq s := by dsimp only [M_seq]; split_ifs <;> positivity
  have hMs_le : M_seq s ≤ 50 * (scaleN τ γ ε₀ s : ℝ) ^ 5 := by
    dsimp only [M_seq]; split_ifs <;> [positivity; exact le_rfl]
  have hB_sub_Bt : B_next ⊆ Btilde_next := fun x hx ↦ by
    rw [mem_enlargeLatticeSet hℱ_lat hCluster] at hx ⊢
    rcases hx with hx_in | ⟨B₁, hB₁, B₂, hB₂, ⟨z, hz⟩, hreach, hxB₂⟩
    · exact Or.inl (latBall_mono L_next hr_le.2.1 hx_in)
    · rw [Finset.mem_inter] at hz
      exact Or.inr ⟨B₁, hB₁, B₂, hB₂, ⟨z, Finset.mem_inter.mpr
        ⟨latBall_mono L_next hr_le.2.1 hz.1, hz.2⟩⟩, hreach, hxB₂⟩
  have hB_rad (x : Fin d → ℝ) (hx : x ∈ B_next) :
      ‖x‖ ≤ r_in + 50 * (scaleN τ γ ε₀ s : ℝ) ^ 5 := by
    obtain ⟨y, hy, hxy⟩ := enlargeLatticeSet_dist_le hMs_nn hCluster x hx
    linarith [(mem_latBall.mp hy).2, norm_sub_norm_le x y]
  have hBt_rad (x : Fin d → ℝ) (hx : x ∈ Btilde_next) :
      ‖x‖ ≤ r_out + 50 * (scaleN τ γ ε₀ s : ℝ) ^ 5 := by
    obtain ⟨y, hy, hxy⟩ := enlargeLatticeSet_dist_le hMs_nn hCluster x hx
    linarith [(mem_latBall.mp hy).2, norm_sub_norm_le x y]
  have hBt_11_10 (x : Fin d → ℝ) (hx : x ∈ Btilde_next) : ‖x‖ ≤ (11 / 10 : ℝ) * r_out := by
    linarith [hBt_rad x hx, hN_grow s, hr_le.2.2,
      le_self_pow₀ (hN_ge1 (s + 1)) (by omega : 3 ≠ 0)]
  have hu_mem_Centers (θ : ℝ) (k : Fin d → ℝ) (hk : k ∈ P_next θ) (t : ℕ)
      (ht : t ∈ Finset.Icc 1 s) (k' : Fin d → ℝ) (hk' : k' ∈ H.P_set θ t) :
      k' - k ∈ Centers t := by
    have hts : t ≤ s := (Finset.mem_Icc.mp ht).2
    refine ⟨sub_mem_shiftedLattice_sub ((hPrev t ht).1.P_sub θ hk') ((hP_lat_res θ).1 hk), ?_⟩
    obtain ⟨b₁, hb₁⟩ := hlow_res t ht θ k' hk'
    obtain ⟨b₂, hb₂⟩ := (hP_lat_res θ).2 k hk
    have hle_δ : (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) ≤ (deltaSeq γ ε₀ (t - 1)) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (hδ_pos s).le
        (deltaSeq_antitone hγ hε₀ hδ0_γ (by omega : t - 1 ≤ s)) (by positivity)
    have hp23 : 0 < (deltaSeq γ ε₀ (t - 1)) ^ ((2 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (hδ_pos (t - 1)) _
    let j : Fin 4 := match b₂, b₁ with
      | true, true => 0 | true, false => 1 | false, true => 2 | false, false => 3
    refine ⟨j, ?_⟩
    have htar : targets t j =
        (if b₂ then α_top else -α_top) - (if b₁ then α_low t else -α_low t) := by
      cases b₂ <;> cases b₁ <;> simp [j, targets]
    rw [htar, show (realDotOmega (k' - k) ω : ℂ) -
        ((if b₂ then α_top else -α_top) - (if b₁ then α_low t else -α_low t)) =
        (((θ + realDotOmega k' ω : ℝ) : ℂ) + (if b₁ then α_low t else -α_low t)) -
          (((θ + realDotOmega k ω : ℝ) : ℂ) + (if b₂ then α_top else -α_top)) by
      simp only [realDotOmega_sub]; push_cast; ring]
    linarith [torusComplexNorm_sub_le
      (((θ + realDotOmega k' ω : ℝ) : ℂ) + (if b₁ then α_low t else -α_low t))
      (((θ + realDotOmega k ω : ℝ) : ℂ) + (if b₂ then α_top else -α_top))]
  have hNest (S : Finset (Fin d → ℝ)) (θ : ℝ) (k : Fin d → ℝ) (hk : k ∈ P_next θ) (s' : ℕ)
      (hs' : s' < s + 1) (k' : Fin d → ℝ) (hk' : k' ∈ H.P_set θ s')
      (hne : (intBlockOfTemplate (enlargeLatticeSet S L_next ℱ_all (M_seq s)) k ∩
        omegaTildeBlock H s' k').Nonempty) :
      omegaTildeBlock H s' k' ⊆
        intBlockOfTemplate (enlargeLatticeSet S L_next ℱ_all (M_seq s)) k := by
    obtain ⟨n₀, hn₀⟩ := hne; rw [Finset.mem_inter] at hn₀
    rcases Nat.eq_zero_or_pos s' with rfl | hpos
    · obtain ⟨m', hm'⟩ := mem_shiftedLattice_iff_halfVec.mp (H.P_set_zero_eq θ ▸ hk')
      have hkm' : k' = intToReal m' := by ext i; simp [hm']
      subst hkm'; rw [omegaTildeBlock_zero_intToReal] at hn₀ ⊢
      rw [Finset.mem_singleton] at hn₀; exact Finset.singleton_subset_iff.mpr (hn₀.2 ▸ hn₀.1)
    · have ht_mem : s' ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨hpos, by omega⟩
      have hB_mem : B_shift s' (k' - k) ∈ ℱ_all := by
        refine Set.mem_iUnion.mpr ⟨s', Set.mem_iUnion.mpr ⟨ht_mem, ?_⟩⟩
        simp only [ℱ, ht_mem, ↓reduceIte, Set.mem_image]
        exact ⟨k' - k, hu_mem_Centers θ k hk s' ht_mem k' hk', rfl⟩
      have hcl := enlargeLatticeSet_closed hℱ_lat hCluster _ hB_mem
        ⟨intToReal n₀ - k, Finset.mem_inter.mpr ⟨mem_intBlockOfTemplate.mp hn₀.1,
          Finset.mem_image.mpr ⟨intToReal n₀ - k', mem_omegaTildeBlock.mp hn₀.2, by abel⟩⟩⟩
      intro n hn; exact mem_intBlockOfTemplate.mpr (hcl (Finset.mem_image.mpr
        ⟨intToReal n - k', mem_omegaTildeBlock.mp hn, by abel⟩))
  have hsep_s : 1000 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 <
      (γ / (2 * (10 * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3)))) ^ (1 / τ) := by
    simpa only [show (2 : ℝ) * (10 * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3)) =
      20 * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) by ring] using hDio_sep s
  have hη_pos : 0 < 10 * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (hδ_pos s) _)
  have hP_sep (θ : ℝ) (k : Fin d → ℝ) (hk : k ∈ P_next θ) (k' : Fin d → ℝ) (hk' : k' ∈ P_next θ)
      (hne : k ≠ k') : 100 * r_out < ‖k - k'‖ := by
    have hlt23 := deltaSeq_lt_two_thirds_rpow (hδ_pos s) (hδ_lt1 s)
    have h100_le : 100 * r_out ≤ 1000 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 := by
      by_cases hc2 : IsCaseC2At H ω τ γ ε₀ 0 s
      · rw [(hC2_spec hc2).2.2.2.2.2.2.2.2]
        nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ scaleN τ γ ε₀ (s + 1)) 5]
      · rw [(hC1_spec ((not_isCaseC2At_iff_isCaseC1At H ω τ γ ε₀ 0 s).mp hc2)).2.2.2.2.2]
        nlinarith [pow_le_pow_right₀ (hN_ge1 (s + 1)) (by omega : 3 ≤ 5)]
    by_cases hc2 : IsCaseC2At H ω τ γ ε₀ 0 s
    · obtain ⟨_, hl_all, hc_val, hl_c, _, hP, _, _, _⟩ := hC2_spec hc2
      rw [hP θ] at hk hk'
      have h1 := c2_midpoint_props hcap_s (hδ_pos s) (hδ_lt1 s) (hl_all 0) hc_val hl_c hk
      have h2 := c2_midpoint_props hcap_s (hδ_pos s) (hδ_lt1 s) (hl_all 0) hc_val hl_c hk'
      by_contra hle; push Not at hle
      exact hne (eq_of_phase_res_close hτ hγ hω h1.1 h2.1 (α := -(c_s : ℂ)) hη_pos
        (by rw [show (((θ + realDotOmega k ω : ℝ) : ℂ) + -(c_s : ℂ)) =
              ((θ + realDotOmega k ω - c_s : ℝ) : ℂ) by push_cast; ring, torusComplexNorm_ofReal]
            linarith [h1.2.1])
        (by rw [show (((θ + realDotOmega k' ω : ℝ) : ℂ) + -(c_s : ℂ)) =
              ((θ + realDotOmega k' ω - c_s : ℝ) : ℂ) by push_cast; ring, torusComplexNorm_ofReal]
            linarith [h2.2.1])
        hsep_s (hle.trans h100_le))
    · have hc1_0 := (not_isCaseC2At_iff_isCaseC1At H ω τ γ ε₀ 0 s).mp hc2
      have hc1_θ := (isCaseC1At_iff_zero hd hγ hω hcap_s (hδ_pos s) (hδ_lt1 s) θ).mpr hc1_0
      obtain ⟨_, _, hP, _, _, hrout⟩ := hC1_spec hc1_0
      rw [hP θ] at hk hk'
      rcases hk with hkp | hkm <;> rcases hk' with hk'p | hk'm
      · by_contra hle; push Not at hle
        exact hne (eq_of_phase_res_close hτ hγ hω (hcap_s.1 θ hkp.1) (hcap_s.1 θ hk'p.1)
          (α := H.θ_seq s) hη_pos (by linarith [hkp.2]) (by linarith [hk'p.2]) hsep_s
          (hle.trans h100_le))
      · rw [hrout]; exact hc1_θ k hkp k' ⟨hk'm.1, hk'm.2.trans hlt23⟩
      · rw [hrout, norm_sub_rev]; exact hc1_θ k' hk'p k ⟨hkm.1, hkm.2.trans hlt23⟩
      · by_contra hle; push Not at hle
        exact hne (eq_of_phase_res_close hτ hγ hω (hcap_s.1 θ hkm.1) (hcap_s.1 θ hk'm.1)
          (α := -H.θ_seq s) hη_pos
          (by rw [← sub_eq_add_neg]; linarith [hkm.2])
          (by rw [← sub_eq_add_neg]; linarith [hk'm.2]) hsep_s (hle.trans h100_le))
  refine ⟨l_s, B_next, Btilde_next, A_next, P_next, fun hc1 ↦ (hC1_spec hc1).2.2.2.1,
    fun hc2 ↦ (hC2_spec hc2).2.2.2.2.2.2.1, fun him ↦ ?_, fun θ_next ↦ ?_⟩
  · have hq0 := qSet_eq_empty_of_deltaSeq_le_abs_im (ω := ω) him
    obtain ⟨hl0, _, hP, _, _, _⟩ := hC1_spec (fun i hi ↦ absurd hi (by rw [(hq0 0).1]; simp))
    exact ⟨hl0, fun θ ↦ by rw [hP θ, (hq0 θ).2.2]⟩
  · dsimp only
    set H' := H.updateAt s θ_next l_s B_next Btilde_next A_next P_next
    have hag : H.AgreesUpTo H' s :=
      H.agreesUpTo_updateAt s θ_next l_s B_next Btilde_next A_next P_next
    have hls_eq : H'.l_seq s = l_s := H.updateAt_l_seq_self _ _ _ _ _ _ _
    have hcum_next : cumShift H'.l_seq (s + 1) = L_next := by
      rw [cumShift_succ, ← cumShift_eq_of_agreesUpTo le_rfl hag, hls_eq]
    have hB'_eq : H'.B_tpl (s + 1) = B_next := H.updateAt_B_tpl_self _ _ _ _ _ _ _
    have hBt'_eq : H'.Btilde_tpl (s + 1) = Btilde_next := H.updateAt_Btilde_tpl_self _ _ _ _ _ _ _
    have hA'_eq : H'.A_tpl (s + 1) = A_next := H.updateAt_A_tpl_self _ _ _ _ _ _ _
    have hP'_eq (θ : ℝ) : H'.P_set θ (s + 1) = P_next θ := H.updateAt_P_set_self _ _ _ _ _ _ _ θ
    have hθs_eq : H'.θ_seq s = H.θ_seq s := (hag.θ_eq s le_rfl).symm
    have hb_s (θ : ℝ) := blocks_and_q_eq_of_agreesUpTo le_rfl hag ω γ ε₀ θ
    have hc1_iff : IsCaseC1At H' ω τ γ ε₀ 0 s ↔ IsCaseC1At H ω τ γ ε₀ 0 s := by
      simp only [isCaseC1At_def, (hb_s 0).2.2.2.2.2.1, (hb_s 0).2.2.2.2.2.2.2.2.2]
    have hc2_iff : IsCaseC2At H' ω τ γ ε₀ 0 s ↔ IsCaseC2At H ω τ γ ε₀ 0 s := by
      simp only [isCaseC2At_def, (hb_s 0).2.2.2.2.2.1, (hb_s 0).2.2.2.2.2.2.2.2.2]
    have hAs_props : (H.A_tpl s : Set (Fin d → ℝ)) ⊆ shiftedLattice (cumShift H.l_seq s) ∧
        1 ≤ (H.A_tpl s).card ∧ (H.A_tpl s).card ≤ 2 ^ s ∧ (∀ x, x ∈ H.A_tpl s ↔ -x ∈ H.A_tpl s) ∧
        (∀ x ∈ H.A_tpl s, ‖x‖ ≤ (11 / 10 : ℝ) * (scaleN τ γ ε₀ s : ℝ) ^ 5) := by
      rcases Nat.eq_zero_or_pos s with rfl | hpos
      · refine ⟨fun x hx ↦ ?_, by simp, by simp, fun x ↦ by simp, fun x hx ↦ ?_⟩
        · rw [Finset.mem_coe, H.A_tpl_zero_eq, Finset.mem_singleton] at hx; subst hx
          simpa using halfVec_mem_shiftedLattice (0 : Fin d → ℤ)
        · simp only [H.A_tpl_zero_eq, Finset.mem_singleton] at hx; subst hx
          rw [norm_zero]; positivity
      · have hst := hPrev s (Finset.mem_Icc.mpr ⟨hpos, le_rfl⟩)
        exact ⟨fun x hx ↦ hst.1.B_sub (hst.2.2.A_sub_B hx), hst.2.2.one_le_card, hst.2.2.card_le,
          hst.2.2.A_symm, fun x hx ↦ hbt_rad s (Finset.mem_Icc.mpr ⟨hpos, le_rfl⟩) x
            (hst.1.B_sub_Btilde (hst.2.2.A_sub_B hx))⟩
    have hbt_s_rad (y : Fin d → ℝ) (hy : y ∈ H.Btilde_tpl s) :
        y ∈ shiftedLattice (cumShift H.l_seq s) ∧
        ‖y‖ ≤ (11 / 10 : ℝ) * (scaleN τ γ ε₀ s : ℝ) ^ 5 := by
      rcases Nat.eq_zero_or_pos s with rfl | hpos
      · simp only [H.Btilde_tpl_zero_eq, Finset.mem_singleton] at hy; subst hy
        exact ⟨by simpa using halfVec_mem_shiftedLattice (0 : Fin d → ℤ),
          by rw [norm_zero]; positivity⟩
      · have hst := hPrev s (Finset.mem_Icc.mpr ⟨hpos, le_rfl⟩)
        exact ⟨hst.1.Btilde_sub hy, hbt_rad s (Finset.mem_Icc.mpr ⟨hpos, le_rfl⟩) y hy⟩
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨(fun θ ↦ by rw [hP'_eq, hcum_next]; exact (hP_lat_res θ).1),
        (by rw [hB'_eq, hcum_next]
            exact enlargeLatticeSet_subset_shiftedLattice (M := M_seq s)
              (fun _ hx ↦ (mem_latBall.mp hx).1) hℱ_lat),
        (by rw [hBt'_eq, hcum_next]
            exact enlargeLatticeSet_subset_shiftedLattice (M := M_seq s)
              (fun _ hx ↦ (mem_latBall.mp hx).1) hℱ_lat),
        (by rw [hB'_eq, hBt'_eq]; exact hB_sub_Bt),
        (by rw [hB'_eq]
            exact enlargeLatticeSet_symm hℱ_lat hCluster (latBall_symm L_next r_in) hℱ_symm),
        (by rw [hBt'_eq]
            exact enlargeLatticeSet_symm hℱ_lat hCluster (latBall_symm L_next r_out) hℱ_symm),
        fun hc1 ↦ ?_, fun hc2 ↦ ?_, fun θ k hk s' hs' k' hk' hne ↦ ?_,
        fun θ k hk s' hs' k' hk' hne ↦ ?_, fun θ k hk k' hk' hne x hx y hy ↦ ?_⟩
      · simp only [Nat.add_sub_cancel, hc1_iff, hls_eq, hP'_eq, hcum_next, hB'_eq,
          hBt'_eq] at hc1 ⊢
        obtain ⟨hl0, _, hP, _, hrin, hrout⟩ := hC1_spec hc1
        exact ⟨hl0, fun θ ↦ by rw [hP θ, (hb_s θ).2.2.2.2.2.2.2.1],
          fun x hxL hxr ↦ subset_enlargeLatticeSet _ _ _ _
            (mem_latBall.mpr ⟨hxL, hrin.symm ▸ hxr⟩),
          fun x hx ↦ hrin ▸ hB_rad x hx,
          fun x hxL hxr ↦ subset_enlargeLatticeSet _ _ _ _
            (mem_latBall.mpr ⟨hxL, hrout.symm ▸ hxr⟩),
          fun x hx ↦ hrout ▸ hBt_rad x hx⟩
      · simp only [Nat.add_sub_cancel, hc2_iff, hls_eq, hP'_eq, hcum_next, hB'_eq, hBt'_eq,
          hθs_eq] at hc2 ⊢
        obtain ⟨hlb, hl_all, hc_val, hl_c, _, hP, _, hrin, hrout⟩ := hC2_spec hc2
        exact ⟨hlb, fun θ ↦ by
            rw [← (hb_s θ).2.2.2.2.2.1, ← (hb_s θ).2.2.2.2.2.2.2.2.2]; exact hl_all θ,
          fun θ ↦ by rw [hP θ, (hb_s θ).2.2.2.2.2.2.1, (hb_s θ).2.2.2.2.2.1],
          ⟨c_s, hc_val, hl_c, fun θ k hk ↦ (c2_midpoint_props hcap_s (hδ_pos s) (hδ_lt1 s)
            (hl_all 0) hc_val hl_c (by rw [hP θ] at hk; exact hk)).2.1⟩,
          fun x hxL hxr ↦ subset_enlargeLatticeSet _ _ _ _
            (mem_latBall.mpr ⟨hxL, hrin.symm ▸ hxr⟩),
          fun x hx ↦ hrin ▸ hB_rad x hx,
          fun x hxL hxr ↦ subset_enlargeLatticeSet _ _ _ _
            (mem_latBall.mpr ⟨hxL, hrout.symm ▸ hxr⟩),
          fun x hx ↦ hrout ▸ hBt_rad x hx⟩
      · have hs's : s' ≤ s := by omega
        rw [hP'_eq] at hk; rw [← hag.P_eq θ s' hs's] at hk'
        rw [show omegaBlock H' (s + 1) k = intBlockOfTemplate B_next k by
            rw [omegaBlock_def, hB'_eq],
          ← (blocks_and_q_eq_of_agreesUpTo hs's hag ω γ ε₀ θ).2.1] at hne ⊢
        exact hNest (latBall L_next r_in) θ k hk s' hs' k' hk' hne
      · have hs's : s' ≤ s := by omega
        rw [hP'_eq] at hk; rw [← hag.P_eq θ s' hs's] at hk'
        rw [show omegaTildeBlock H' (s + 1) k = intBlockOfTemplate Btilde_next k by
            rw [omegaTildeBlock_def, hBt'_eq],
          ← (blocks_and_q_eq_of_agreesUpTo hs's hag ω γ ε₀ θ).2.1] at hne ⊢
        exact hNest (latBall L_next r_out) θ k hk s' hs' k' hk' hne
      · rw [hP'_eq] at hk hk'
        rw [show omegaTildeBlock H' (s + 1) k = intBlockOfTemplate Btilde_next k by
            rw [omegaTildeBlock_def, hBt'_eq]] at hx
        rw [show omegaTildeBlock H' (s + 1) k' = intBlockOfTemplate Btilde_next k' by
            rw [omegaTildeBlock_def, hBt'_eq]] at hy
        have hx' := hBt_11_10 _ (mem_intBlockOfTemplate.mp hx)
        have hy' := hBt_11_10 _ (mem_intBlockOfTemplate.mp hy)
        have hr_pos : 0 < r_out := by linarith [hr_le.2.2, one_le_pow₀ (hN_ge1 (s + 1)) (n := 3)]
        have hzeta : zetaTildeSeq H' (s + 1) ≤ (22 / 10 : ℝ) * r_out := by
          rw [zetaTildeSeq_def, hBt'_eq]
          refine Metric.diam_le_of_forall_dist_le (by positivity) fun u hu v hv ↦ ?_
          rw [dist_eq_norm]; linarith [norm_sub_le u v, hBt_11_10 u hu, hBt_11_10 v hv]
        have hxy_tri : ‖k - k'‖ ≤ ‖x - y‖ + ‖intToReal x - k‖ + ‖intToReal y - k'‖ := by
          rw [← norm_intToReal_sub, show k - k' = (intToReal x - intToReal y) -
              (intToReal x - k) + (intToReal y - k') by abel]
          linarith [norm_add_le ((intToReal x - intToReal y) - (intToReal x - k))
            (intToReal y - k'), norm_sub_le (intToReal x - intToReal y) (intToReal x - k)]
        linarith [hP_sep θ k hk k' hk' hne]
    · intro θ k' hk'
      simp only [Nat.add_sub_cancel] at hk' ⊢
      rw [← (hb_s θ).2.2.2.2.2.2.2.1] at hk'; rw [hP'_eq θ]; have hg := hN_grow s
      by_cases hc2 : IsCaseC2At H ω τ γ ε₀ 0 s
      · obtain ⟨hlb, _, _, _, _, hP, _, hrin, _⟩ := hC2_spec hc2
        have hhl : ‖halfVec l_s‖ ≤ 50 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 := by
          rw [norm_halfVec]; linarith
        rcases hk' with hk'p | hk'm
        · refine ⟨k' - halfVec l_s, by rw [hP θ]; exact Or.inr (by simpa using hk'p), fun n hn ↦ ?_⟩
          rw [← (hb_s θ).2.1, mem_omegaTildeBlock] at hn
          rw [omegaBlock_def, hB'_eq, mem_intBlockOfTemplate]
          refine subset_enlargeLatticeSet _ _ _ _ (mem_latBall.mpr ⟨?_, ?_⟩)
          · rw [show intToReal n - (k' - halfVec l_s) = (intToReal n - k') + halfVec l_s by abel]
            exact add_halfVec_mem_shiftedLattice (hbt_s_rad _ hn).1
          · rw [hrin, show intToReal n - (k' - halfVec l_s) =
                (intToReal n - k') + halfVec l_s by abel]
            linarith [norm_add_le (intToReal n - k') (halfVec l_s), (hbt_s_rad _ hn).2,
              le_self_pow₀ (hN_ge1 (s + 1)) (by omega : 3 ≠ 0)]
        · refine ⟨k' + halfVec l_s, by rw [hP θ]; exact Or.inl (by simpa using hk'm), fun n hn ↦ ?_⟩
          rw [← (hb_s θ).2.1, mem_omegaTildeBlock] at hn
          rw [omegaBlock_def, hB'_eq, mem_intBlockOfTemplate]
          refine subset_enlargeLatticeSet _ _ _ _ (mem_latBall.mpr ⟨?_, ?_⟩)
          · rw [show intToReal n - (k' + halfVec l_s) = (intToReal n - k') - halfVec l_s by abel]
            exact sub_halfVec_mem_shiftedLattice (hbt_s_rad _ hn).1
          · rw [hrin, show intToReal n - (k' + halfVec l_s) =
                (intToReal n - k') - halfVec l_s by abel]
            linarith [norm_sub_le (intToReal n - k') (halfVec l_s), (hbt_s_rad _ hn).2,
              le_self_pow₀ (hN_ge1 (s + 1)) (by omega : 3 ≠ 0)]
      · obtain ⟨hl0, _, hP, _, hrin, _⟩ :=
          hC1_spec ((not_isCaseC2At_iff_isCaseC1At H ω τ γ ε₀ 0 s).mp hc2)
        refine ⟨k', (hP θ).symm ▸ hk', fun n hn ↦ ?_⟩
        rw [← (hb_s θ).2.1, mem_omegaTildeBlock] at hn
        rw [omegaBlock_def, hB'_eq, mem_intBlockOfTemplate]
        exact subset_enlargeLatticeSet _ _ _ _ (mem_latBall.mpr
          ⟨by simpa [L_next, hl0] using (hbt_s_rad _ hn).1,
            by rw [hrin]; linarith [(hbt_s_rad _ hn).2]⟩)
    · have hAn_sub_Bn : A_next ⊆ B_next := fun x hx ↦ by
        have hg := hN_grow s
        by_cases hc2 : IsCaseC2At H ω τ γ ε₀ 0 s
        · obtain ⟨hlb, _, _, _, _, _, hA, hrin, _⟩ := hC2_spec hc2
          have hhl : ‖halfVec l_s‖ ≤ 50 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 := by
            rw [norm_halfVec]; linarith
          rw [hA, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx
          rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
          · exact subset_enlargeLatticeSet _ _ _ _ (mem_latBall.mpr
              ⟨sub_halfVec_mem_shiftedLattice (hAs_props.1 hy), by
                rw [hrin]; linarith [norm_sub_le y (halfVec l_s), hAs_props.2.2.2.2 y hy,
                  le_self_pow₀ (hN_ge1 (s + 1)) (by omega : 3 ≠ 0)]⟩)
          · exact subset_enlargeLatticeSet _ _ _ _ (mem_latBall.mpr
              ⟨add_halfVec_mem_shiftedLattice (hAs_props.1 hy), by
                rw [hrin]; linarith [norm_add_le y (halfVec l_s), hAs_props.2.2.2.2 y hy,
                  le_self_pow₀ (hN_ge1 (s + 1)) (by omega : 3 ≠ 0)]⟩)
        · obtain ⟨hl0, _, _, hA, hrin, _⟩ :=
            hC1_spec ((not_isCaseC2At_iff_isCaseC1At H ω τ γ ε₀ 0 s).mp hc2)
          rw [hA] at hx
          exact subset_enlargeLatticeSet _ _ _ _ (mem_latBall.mpr
            ⟨by simpa [L_next, hl0] using hAs_props.1 hx, by
              rw [hrin]; linarith [hAs_props.2.2.2.2 x hx]⟩)
      have hAn_card : 1 ≤ A_next.card ∧ A_next.card ≤ 2 ^ (s + 1) := by
        by_cases hc2 : IsCaseC2At H ω τ γ ε₀ 0 s
        · rw [(hC2_spec hc2).2.2.2.2.2.2.1]
          obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hAs_props.2.1
          refine ⟨Finset.card_pos.mpr ⟨y₀ - halfVec l_s, Finset.mem_union_left _
            (Finset.mem_image_of_mem _ hy₀)⟩, ?_⟩
          calc ((H.A_tpl s).image (· - halfVec l_s) ∪ (H.A_tpl s).image (· + halfVec l_s)).card
              ≤ ((H.A_tpl s).image (· - halfVec l_s)).card +
                  ((H.A_tpl s).image (· + halfVec l_s)).card := Finset.card_union_le _ _
            _ ≤ (H.A_tpl s).card + (H.A_tpl s).card :=
                add_le_add Finset.card_image_le Finset.card_image_le
            _ ≤ 2 ^ s + 2 ^ s := add_le_add hAs_props.2.2.1 hAs_props.2.2.1
            _ = 2 ^ (s + 1) := by rw [pow_succ]; ring
        · rw [(hC1_spec ((not_isCaseC2At_iff_isCaseC1At H ω τ γ ε₀ 0 s).mp hc2)).2.2.2.1]
          exact ⟨hAs_props.2.1, hAs_props.2.2.1.trans (Nat.pow_le_pow_right (by omega)
            (Nat.le_succ s))⟩
      have hAn_symm : ∀ x, x ∈ A_next ↔ -x ∈ A_next := by
        have himp : ∀ x, x ∈ A_next → -x ∈ A_next := fun x hx ↦ by
          by_cases hc2 : IsCaseC2At H ω τ γ ε₀ 0 s
          · rw [(hC2_spec hc2).2.2.2.2.2.2.1] at hx ⊢
            simp only [Finset.mem_union, Finset.mem_image] at hx ⊢
            rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
            · exact Or.inr ⟨-y, (hAs_props.2.2.2.1 y).mp hy, by abel⟩
            · exact Or.inl ⟨-y, (hAs_props.2.2.2.1 y).mp hy, by abel⟩
          · rw [(hC1_spec ((not_isCaseC2At_iff_isCaseC1At H ω τ γ ε₀ 0 s).mp hc2)).2.2.2.1]
              at hx ⊢
            exact (hAs_props.2.2.2.1 x).mp hx
        exact fun x ↦ ⟨himp x, fun h ↦ by simpa using himp (-x) h⟩
      refine ⟨by rw [hA'_eq, hB'_eq]; exact hAn_sub_Bn, by rw [hA'_eq]; exact hAn_card.1,
        by rw [hA'_eq]; exact hAn_card.2, by rw [hA'_eq]; exact hAn_symm, fun θ k hk ↦ ?_⟩
      rw [hP'_eq] at hk
      rw [Nat.add_sub_cancel, show omegaTildeBlock H' (s + 1) k = intBlockOfTemplate Btilde_next k
          by rw [omegaTildeBlock_def, hBt'_eq],
        show coreBlock H' (s + 1) k = intBlockOfTemplate A_next k by rw [coreBlock_def, hA'_eq],
        ← IsGoodAtScale.congr le_rfl hag]
      have hcore_decomp : ∀ y ∈ intBlockOfTemplate A_next k, 1 ≤ s →
          ∃ p ∈ H.P_set θ s, y ∈ coreBlock H s p ∧
            coreBlock H s p ⊆ intBlockOfTemplate A_next k := fun y hy hs1 ↦ by
        rw [mem_intBlockOfTemplate] at hy
        by_cases hc2 : IsCaseC2At H ω τ γ ε₀ 0 s
        · obtain ⟨_, hl_all, hc_val, hl_c, _, hP, hA, _, _⟩ := hC2_spec hc2
          have hcm := c2_midpoint_props hcap_s (hδ_pos s) (hδ_lt1 s) (hl_all 0) hc_val hl_c
            (by rw [hP θ] at hk; exact hk)
          have hp23 : 0 < (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (hδ_pos s) _
          rw [hA, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hy
          rcases hy with ⟨z, hz, hzy⟩ | ⟨z, hz, hzy⟩
          · refine ⟨k - halfVec l_s, hsF hs1 θ _ hcm.2.2.1 ((min_le_right _ _).trans_lt
              (by linarith [hcm.2.2.2.1])), mem_coreBlock.mpr ?_, fun w hw ↦ ?_⟩
            · rwa [show intToReal y - (k - halfVec l_s) = z by rw [← sub_add, ← hzy]; abel]
            · rw [mem_intBlockOfTemplate, hA]
              exact Finset.mem_union_left _ (Finset.mem_image.mpr
                ⟨intToReal w - (k - halfVec l_s), mem_coreBlock.mp hw, by abel⟩)
          · refine ⟨k + halfVec l_s, hsF hs1 θ _ hcm.2.2.2.2.1 ((min_le_left _ _).trans_lt
              (by linarith [hcm.2.2.2.2.2])), mem_coreBlock.mpr ?_, fun w hw ↦ ?_⟩
            · rwa [show intToReal y - (k + halfVec l_s) = z by rw [← sub_sub, ← hzy]; abel]
            · rw [mem_intBlockOfTemplate, hA]
              exact Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨intToReal w - (k + halfVec l_s), mem_coreBlock.mp hw, by abel⟩)
        · obtain ⟨_, _, hP, hA, _, _⟩ :=
            hC1_spec ((not_isCaseC2At_iff_isCaseC1At H ω τ γ ε₀ 0 s).mp hc2)
          exact ⟨k, ((hP θ) ▸ hk).elim And.left And.left, mem_coreBlock.mpr (hA ▸ hy),
            fun w hw ↦ mem_intBlockOfTemplate.mpr (hA.symm ▸ mem_coreBlock.mp hw)⟩
      refine ⟨fun s' hs' k₁ hk₁ k₂ hk₂ hsub1 hsub2 ↦ ?_, fun k' hk'P hsub hk'Q ↦ ?_⟩
      · have hs1 : 1 ≤ s := by omega
        have hst := hPrev s (Finset.mem_Icc.mpr ⟨hs1, le_rfl⟩)
        obtain ⟨x₀, hx₀⟩ := omegaTildeBlock_nonempty_of_propAC (by
          rcases Nat.eq_zero_or_pos s' with rfl | hp
          · exact Or.inl rfl
          · exact Or.inr ⟨(hPrev s' (Finset.mem_Icc.mpr ⟨hp, by omega⟩)).1,
              (hPrev s' (Finset.mem_Icc.mpr ⟨hp, by omega⟩)).2.2⟩) (hk₁.elim And.left And.left)
        have hs'1_mem : s' + 1 ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hinc_Bt : omegaTildeBlock H (s' + 1) k₂ ⊆ intBlockOfTemplate Btilde_next k :=
          hNest (latBall L_next r_out) θ k hk (s' + 1) (by omega) k₂ hk₂
            ⟨x₀, Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (hsub1 hx₀)).1,
              intBlockOfTemplate_mono (hPrev (s' + 1) hs'1_mem).1.B_sub_Btilde k₂ (hsub2 hx₀)⟩⟩
        intro y hy; refine Finset.mem_sdiff.mpr ⟨hinc_Bt hy, fun hyA ↦ ?_⟩
        obtain ⟨p, hp, hyp_core, hp_sub_A⟩ := hcore_decomp y hyA hs1
        have hyp_B : y ∈ omegaBlock H s p := intBlockOfTemplate_mono hst.2.2.A_sub_B p hyp_core
        have hyp_Bt : y ∈ omegaTildeBlock H s p :=
          intBlockOfTemplate_mono hst.1.B_sub_Btilde p hyp_B
        have hk₁_sdiff_p : ∀ z ∈ omegaTildeBlock H s' k₁, z ∉ coreBlock H s p :=
          fun z hz hzc ↦ (Finset.mem_sdiff.mp (hsub1 hz)).2 (hp_sub_A hzc)
        have hp_good := hst.2.2.sdiff_good θ p hp
        rcases Nat.lt_or_eq_of_le (show s' + 1 ≤ s by omega) with hlt | heq
        · have hk₂_sub_p : omegaTildeBlock H (s' + 1) k₂ ⊆ omegaBlock H s p :=
            hst.1.nest_B θ p hp (s' + 1) hlt k₂ hk₂ ⟨y, Finset.mem_inter.mpr ⟨hyp_B, hy⟩⟩
          have hk₁_sub_p : omegaTildeBlock H s' k₁ ⊆ omegaTildeBlock H s p \ coreBlock H s p :=
            fun z hz ↦ Finset.mem_sdiff.mpr ⟨intBlockOfTemplate_mono hst.1.B_sub_Btilde p
              (hk₂_sub_p (intBlockOfTemplate_mono (hPrev (s' + 1) hs'1_mem).1.B_sub_Btilde k₂
                (hsub2 hz))), hk₁_sdiff_p z hz⟩
          exact (Finset.mem_sdiff.mp (hp_good.1 s' (by omega) k₁ hk₁ k₂ hk₂ hk₁_sub_p hsub2 hy)).2
            hyp_core
        · subst heq
          have hk₂_eq_p : k₂ = p := by
            by_contra hne
            have hsep := hst.1.sep θ k₂ hk₂ p hp hne y hy y hyp_Bt
            simp only [sub_self, norm_zero] at hsep; linarith [zetaTildeSeq_nonneg H (s' + 1)]
          subst hk₂_eq_p
          exact hp_good.2 k₁ (hk₁.elim And.left And.left) (fun z hz ↦ Finset.mem_sdiff.mpr
            ⟨intBlockOfTemplate_mono hst.1.B_sub_Btilde k₂ (hsub2 hz), hk₁_sdiff_p z hz⟩) hk₁
      · obtain ⟨n₀, hn₀⟩ := omegaTildeBlock_nonempty_of_propAC (by
          rcases Nat.eq_zero_or_pos s with rfl | hp
          · exact Or.inl rfl
          · exact Or.inr ⟨(hPrev s (Finset.mem_Icc.mpr ⟨hp, le_rfl⟩)).1,
              (hPrev s (Finset.mem_Icc.mpr ⟨hp, le_rfl⟩)).2.2⟩) hk'P
        have hkk'_le : ‖k' - k‖ ≤ 2 * r_out := by
          have h1 := hBt_11_10 _ (mem_intBlockOfTemplate.mp (Finset.mem_sdiff.mp (hsub hn₀)).1)
          have h2 := (hbt_s_rad _ (mem_omegaTildeBlock.mp hn₀)).2
          have htri : ‖k' - k‖ ≤ ‖intToReal n₀ - k‖ + ‖intToReal n₀ - k'‖ := by
            rw [show k' - k = (intToReal n₀ - k) - (intToReal n₀ - k') by abel]
            exact norm_sub_le _ _
          linarith [hN_grow s, hr_le.2.2, le_self_pow₀ (hN_ge1 (s + 1)) (by omega : 3 ≠ 0)]
        have hcore_sub_A : coreBlock H s k' ⊆ intBlockOfTemplate A_next k := by
          by_cases hc2 : IsCaseC2At H ω τ γ ε₀ 0 s
          · obtain ⟨hlb, hl_all, hc_val, hl_c, _, hP, hA, _, hrout⟩ := hC2_spec hc2
            have hcm := c2_midpoint_props hcap_s (hδ_pos s) (hδ_lt1 s) (hl_all 0) hc_val hl_c
              (by rw [hP θ] at hk; exact hk)
            have hlt23 := deltaSeq_lt_two_thirds_rpow (hδ_pos s) (hδ_lt1 s)
            have hhl : ‖halfVec l_s‖ ≤ 50 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 := by
              rw [norm_halfVec]; linarith
            have h35 := pow_le_pow_right₀ (hN_ge1 (s + 1)) (by omega : 3 ≤ 5)
            rcases hk'Q with hk'Qp | hk'Qm
            · have heq : k' = k + halfVec l_s := eq_of_phase_res_close hτ hγ hω (hcap_s.1 θ hk'P)
                hcm.2.2.2.2.1 (α := H.θ_seq s) hη_pos (by linarith [hk'Qp.2])
                (by linarith [hcm.2.2.2.2.2]) hsep_s (by
                  rw [show k' - (k + halfVec l_s) = (k' - k) - halfVec l_s by abel]
                  rw [hrout] at hkk'_le
                  linarith [norm_sub_le (k' - k) (halfVec l_s),
                    one_le_pow₀ (hN_ge1 (s + 1)) (n := 5)])
              subst heq; intro w hw; rw [mem_intBlockOfTemplate, hA]
              exact Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨intToReal w - (k + halfVec l_s), mem_coreBlock.mp hw, by abel⟩)
            · have heq : k' = k - halfVec l_s := eq_of_phase_res_close hτ hγ hω (hcap_s.1 θ hk'P)
                hcm.2.2.1 (α := -H.θ_seq s) hη_pos
                (by rw [← sub_eq_add_neg]; linarith [hk'Qm.2])
                (by rw [← sub_eq_add_neg]; linarith [hcm.2.2.2.1]) hsep_s (by
                  rw [show k' - (k - halfVec l_s) = (k' - k) + halfVec l_s by abel]
                  rw [hrout] at hkk'_le
                  linarith [norm_add_le (k' - k) (halfVec l_s),
                    one_le_pow₀ (hN_ge1 (s + 1)) (n := 5)])
              subst heq; intro w hw; rw [mem_intBlockOfTemplate, hA]
              exact Finset.mem_union_left _ (Finset.mem_image.mpr
                ⟨intToReal w - (k - halfVec l_s), mem_coreBlock.mp hw, by abel⟩)
          · obtain ⟨_, _, hP, hA, _, _⟩ :=
              hC1_spec ((not_isCaseC2At_iff_isCaseC1At H ω τ γ ε₀ 0 s).mp hc2)
            have heq : k' = k := by
              by_contra hne
              linarith [hP_sep θ k' ((hP θ).symm ▸ hk'Q) k hk hne,
                hr_le.2.2, one_le_pow₀ (hN_ge1 (s + 1)) (n := 3)]
            subst heq; intro w hw; exact mem_intBlockOfTemplate.mpr (hA.symm ▸ mem_coreBlock.mp hw)
        have hcore_card : 0 < (coreBlock H s k').card := by
          rw [coreBlock_def, card_intBlockOfTemplate hAs_props.1 (hcap_s.1 θ hk'P)]
          exact hAs_props.2.1
        obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hcore_card
        have hz₀_Bt : z₀ ∈ omegaTildeBlock H s k' := by
          rcases Nat.eq_zero_or_pos s with rfl | hpos
          · rw [mem_coreBlock] at hz₀; rw [mem_omegaTildeBlock, H.Btilde_tpl_zero_eq]
            rwa [H.A_tpl_zero_eq] at hz₀
          · have hst := hPrev s (Finset.mem_Icc.mpr ⟨hpos, le_rfl⟩)
            exact intBlockOfTemplate_mono (hst.2.2.A_sub_B.trans hst.1.B_sub_Btilde) k' hz₀
        exact (Finset.mem_sdiff.mp (hsub hz₀_Bt)).2 (hcore_sub_A hz₀)

end NextScaleBlocks

/-! ### 2. Compiling Errata Counterexamples on Genuine Model Carriers
(`ShiWen-manuscript.tex` lines 226, 276, 279, 691, 766, 2684, 2818) -/

section ErrataCounterexamples

/-- Counterexample for the proximity-regime inner-box radius bound: on the genuine `d = 1`
Diophantine carrier `amoOmega = √2 - 1` (`τ = 2`, `γ = 1 / 4`), for every sufficiently small
`ε₀ > 0` there exist `θ₀ ∈ ℂ`, `θ ∈ ℝ`, `i₀ ∈ Q_0^+(θ)`, and `j₀ ∈ Q̃_0^-(θ)` realizing
`IsCaseC2At` at `s = 0` with `2 N_1^3 < ‖i₀ - j₀‖ ≤ 100 N_1^3` such that for the midpoint
`k = (i₀ + j₀) / 2`, no subset `Ω ⊆ latticeBox (N_1^3 + 50 N_0^5) k` can contain both `i₀` and
`j₀`, whereas `latticeBox (100 N_1^3) k` contains both. -/
theorem errata_c2_inner_box_counterexample :
    ∃ ε_max > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_max →
      let N₁ : ℕ := scaleN 2 (1 / 4) ε₀ 1
      let N₀ : ℕ := scaleN 2 (1 / 4) ε₀ 0
      ∃ (θ₀ : ℂ) (θ : ℝ) (i₀ j₀ : Fin 1 → ℤ) (k : Fin 1 → ℝ),
        let H₀ : ScaleHierarchy 1 := ScaleHierarchy.base θ₀
        IsDiophantine 2 (1 / 4) amoOmega ∧
        intToReal i₀ ∈ QPlus H₀ amoOmega (1 / 4) ε₀ θ 0 ∧
        intToReal j₀ ∈ QtildeMinus H₀ amoOmega (1 / 4) ε₀ θ 0 ∧
        IsCaseC2At H₀ amoOmega 2 (1 / 4) ε₀ θ 0 ∧
        k = halfVec (i₀ + j₀) ∧
        2 * (N₁ : ℝ) ^ 3 < ‖intToReal i₀ - intToReal j₀‖ ∧
        ‖intToReal i₀ - intToReal j₀‖ ≤ 100 * (N₁ : ℝ) ^ 3 ∧
        (∀ Ω : Set (Fin 1 → ℤ),
          Ω ⊆ latticeBox ((N₁ : ℝ) ^ 3 + 50 * (N₀ : ℝ) ^ 5) k → ¬ (i₀ ∈ Ω ∧ j₀ ∈ Ω)) ∧
        i₀ ∈ latticeBox (100 * (N₁ : ℝ) ^ 3) k ∧
        j₀ ∈ latticeBox (100 * (N₁ : ℝ) ^ 3) k := by
  obtain ⟨ε_max, hε_max, hbounds⟩ := exists_eps_geom_bounds (τ := 2) (γ := 1 / 4)
    (by norm_num) (by norm_num)
  refine ⟨ε_max, hε_max, fun ε₀ hε₀ hle ↦ ?_⟩
  obtain ⟨hδ0, hN_grow, _⟩ := hbounds ε₀ hε₀ hle
  set N₁ : ℕ := scaleN 2 (1 / 4) ε₀ 1
  set N₀ : ℕ := scaleN 2 (1 / 4) ε₀ 0
  have hN₀ : N₀ = 1 := scaleN_zero 2 (1 / 4) ε₀
  have hN₁_gt500 : (500 : ℝ) < (N₁ : ℝ) := by
    have h0 := hN_grow 0; simp only [scaleN_zero, Nat.cast_one, one_pow, mul_one] at h0
    dsimp only [N₁]; linarith
  let L₀ : ℤ := 50 * (N₁ : ℤ) ^ 3
  let i₀ : Fin 1 → ℤ := fun _ ↦ L₀
  let j₀ : Fin 1 → ℤ := 0
  let θ_val : ℝ := -((L₀ : ℝ) * (Real.sqrt 2 - 1)) / 2
  let θ₀ : ℂ := (θ_val : ℂ)
  let k : Fin 1 → ℝ := halfVec (i₀ + j₀)
  have hδ0_pos : 0 < deltaSeq (1 / 4) ε₀ 0 := deltaSeq_pos (by norm_num) hε₀ 0
  have hδ0_23_pos : 0 < (deltaSeq (1 / 4) ε₀ 0) ^ ((2 : ℝ) / 3) :=
    Real.rpow_pos_of_pos hδ0_pos _
  have hdot_i₀ : realDotOmega (intToReal i₀) amoOmega = (L₀ : ℝ) * (Real.sqrt 2 - 1) := by
    simp [realDotOmega_def, intToReal_apply, i₀, amoOmega_apply]
  have hdot_j₀ : realDotOmega (intToReal j₀) amoOmega = 0 := by
    simp [realDotOmega_def, intToReal_apply, j₀]
  have hi₀_norm : ‖intToReal i₀ - intToReal j₀‖ = 50 * (N₁ : ℝ) ^ 3 := by
    rw [show intToReal j₀ = 0 by ext a; simp [j₀, intToReal_apply], sub_zero, norm_intToReal,
      Pi.norm_def]
    dsimp only [i₀, L₀]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton, coe_nnNorm,
      Int.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]; push_cast; ring
  have hi₀_mem : intToReal i₀ ∈ QPlus (ScaleHierarchy.base θ₀) amoOmega (1 / 4) ε₀ θ_val 0 := by
    rw [mem_QPlus]
    refine ⟨by rw [ScaleHierarchy.P_set_zero_eq]; exact intToReal_mem_shiftedLattice_zero i₀, ?_⟩
    rw [show (((θ_val + realDotOmega (intToReal i₀) amoOmega : ℝ) : ℂ) +
        (ScaleHierarchy.base θ₀).θ_seq 0) = 0 by
      rw [ScaleHierarchy.base_θ_seq]; dsimp only [θ₀, θ_val]; rw [hdot_i₀]; push_cast; ring]
    simpa [torusComplexNorm_def] using hδ0_pos
  have hj₀_mem :
      intToReal j₀ ∈ QtildeMinus (ScaleHierarchy.base θ₀) amoOmega (1 / 4) ε₀ θ_val 0 := by
    rw [mem_QtildeMinus]
    refine ⟨by rw [ScaleHierarchy.P_set_zero_eq]; exact intToReal_mem_shiftedLattice_zero j₀, ?_⟩
    rw [show (((θ_val + realDotOmega (intToReal j₀) amoOmega : ℝ) : ℂ) -
        (ScaleHierarchy.base θ₀).θ_seq 0) = 0 by
      rw [ScaleHierarchy.base_θ_seq]; dsimp only [θ₀]; rw [hdot_j₀]; push_cast; ring]
    simpa [torusComplexNorm_def] using hδ0_23_pos
  have hdist_i₀_k : ‖(fun a : Fin 1 ↦ (i₀ a : ℝ)) - k‖ = 25 * (N₁ : ℝ) ^ 3 := by
    rw [Pi.norm_def]
    dsimp only [k, i₀, j₀, L₀]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton, coe_nnNorm,
      Pi.sub_apply, Real.norm_eq_abs, halfVec_apply, add_zero]
    rw [show ((50 * (N₁ : ℤ) ^ 3 : ℤ) : ℝ) - ((50 * (N₁ : ℤ) ^ 3 : ℤ) : ℝ) / 2 =
      25 * (N₁ : ℝ) ^ 3 by push_cast; ring, abs_of_nonneg (by positivity)]
  have hdist_j₀_k : ‖(fun a : Fin 1 ↦ (j₀ a : ℝ)) - k‖ = 25 * (N₁ : ℝ) ^ 3 := by
    rw [Pi.norm_def]
    dsimp only [k, i₀, j₀, L₀]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton, coe_nnNorm,
      Pi.sub_apply, Real.norm_eq_abs, halfVec_apply, Pi.zero_apply, Int.cast_zero, zero_sub,
      abs_neg, add_zero]
    rw [show ((50 * (N₁ : ℤ) ^ 3 : ℤ) : ℝ) / 2 = 25 * (N₁ : ℝ) ^ 3 by push_cast; ring,
      abs_of_nonneg (by positivity)]
  have hN₁3_pos : (0 : ℝ) < (N₁ : ℝ) ^ 3 := pow_pos (by linarith) 3
  refine ⟨θ₀, θ_val, i₀, j₀, k, isDiophantine_amoOmega, hi₀_mem, hj₀_mem,
    ⟨intToReal i₀, hi₀_mem, intToReal j₀, hj₀_mem, by rw [hi₀_norm]; linarith⟩,
    rfl, by rw [hi₀_norm]; linarith, by rw [hi₀_norm]; linarith,
    fun Ω hΩ ⟨hiΩ, _⟩ ↦ ?_,
    mem_latticeBox_iff.mpr (by rw [hdist_i₀_k]; linarith),
    mem_latticeBox_iff.mpr (by rw [hdist_j₀_k]; linarith)⟩
  have hi_box := mem_latticeBox_iff.mp (hΩ hiΩ)
  rw [hdist_i₀_k, hN₀] at hi_box
  have hN₁3 : (500 : ℝ) ^ 3 < (N₁ : ℝ) ^ 3 := pow_lt_pow_left₀ hN₁_gt500 (by norm_num) (by omega)
  norm_num at hi_box hN₁3; linarith

/-- Counterexample for the missing `max 1` floor in the `s`-good supremum: on the genuine `d = 1`
model (`amoPotential`, `amoOmega`, `amoHopping 5005`, `E = 1`, `θ = 1 / 4`), for every
sufficiently small `ε₀ > 0` and any `ε : ℂ`, the scale-`1` block construction produces a hierarchy
`H₁` for which `{0}` is `1`-good, the unadjusted supremum
`goodResonantSup H₁ amoOmega (1 / 4) 1 {0}` vanishes, `shiftedOp` is invertible on `{0}`, and
`sobolevNorm 0 (greenOp {0} (shiftedOp ...)) = 1 > 0`. -/
theorem errata_empty_sup_sGood_counterexample :
    ∃ ε_max > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_max → ∀ ε : ℂ,
      ∃ H₁ : ScaleHierarchy 1,
        ScalePropA H₁ amoOmega 2 (1 / 4) ε₀ 1 ∧
        ScalePropB H₁ amoOmega (1 / 4) ε₀ 1 ∧
        ScalePropC H₁ amoOmega (1 / 4) ε₀ 1 ∧
        IsGoodAtScale H₁ amoOmega (1 / 4) ε₀ 1 (1 / 4) ({0} : Finset (Fin 1 → ℤ)) ∧
        goodResonantSup H₁ amoOmega (1 / 4) 1 ({0} : Finset (Fin 1 → ℤ)) = 0 ∧
        IsInvertibleOn (({0} : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ))
          (shiftedOp amoPotential amoOmega (amoHopping 5005) ε ((1 / 4 : ℝ) : ℂ) 1) ∧
        sobolevNorm 0 (greenOp (({0} : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ))
          (shiftedOp amoPotential amoOmega (amoHopping 5005) ε ((1 / 4 : ℝ) : ℂ) 1)) = 1 := by
  obtain ⟨ε_max, hε_max, hbounds⟩ := exists_eps_geom_bounds (τ := 2) (γ := 1 / 4)
    (by norm_num) (by norm_num)
  refine ⟨ε_max, hε_max, fun ε₀ hε₀ hle ε ↦ ?_⟩
  obtain ⟨hδ0, hN_grow, hDio_sep⟩ := hbounds ε₀ hε₀ hle
  have hδ0_lt : deltaSeq (1 / 4) ε₀ 0 < 1 / 64 := hδ0.trans_le (min_le_right _ _)
  have hδ0_γ : deltaSeq (1 / 4) ε₀ 0 < 1 / 4 := hδ0.trans_le (min_le_left _ _)
  let H₀ : ScaleHierarchy 1 := ScaleHierarchy.base 0
  obtain ⟨l₀, B₁, Bt₁, A₁, P₁, _, _, _, hnext⟩ := exists_next_scale_blocks (d := 1) le_rfl
    (by norm_num) (by norm_num) hε₀ isDiophantine_amoOmega hδ0 hN_grow hDio_sep
    (H := H₀) (s := 0) (fun _ ht ↦ by simp at ht) (fun h ↦ by omega)
  let H₁ : ScaleHierarchy 1 := H₀.updateAt 0 0 l₀ B₁ Bt₁ A₁ P₁
  obtain ⟨hA₁, hB₁, hC₁⟩ := hnext 0
  have hBt₁_card : 2 ≤ Bt₁.card := by
    let y₀ : Fin 1 → ℝ := fun i ↦ ((cumShift H₁.l_seq 1 i % 2 : ℤ) : ℝ) / 2
    let y₁ : Fin 1 → ℝ := y₀ + intToReal (fun _ ↦ 1)
    have hy₀L : y₀ ∈ shiftedLattice (cumShift H₁.l_seq 1) := by
      refine mem_shiftedLattice_iff_halfVec.mpr ⟨fun i ↦ -(cumShift H₁.l_seq 1 i / 2), ?_⟩
      ext i; simp only [y₀, Pi.add_apply, intToReal_apply, halfVec_apply, Int.cast_neg]
      have hdiv_int :
          2 * (cumShift H₁.l_seq 1 i / 2) + cumShift H₁.l_seq 1 i % 2 = cumShift H₁.l_seq 1 i := by
        omega
      have hdiv : 2 * ((cumShift H₁.l_seq 1 i / 2 : ℤ) : ℝ) +
          ((cumShift H₁.l_seq 1 i % 2 : ℤ) : ℝ) = (cumShift H₁.l_seq 1 i : ℝ) := by
        exact_mod_cast hdiv_int
      linarith
    have hy₀_norm : ‖y₀‖ ≤ 1 / 2 := pi_norm_le_iff_of_nonneg (by norm_num) |>.mpr fun i ↦ by
      rw [Real.norm_eq_abs, abs_le]
      have h1 : (0 : ℤ) ≤ cumShift H₁.l_seq 1 i % 2 := Int.emod_nonneg _ (by omega)
      have h2 : cumShift H₁.l_seq 1 i % 2 ≤ 1 := by
        have := Int.emod_lt_of_pos (cumShift H₁.l_seq 1 i) (by omega : (0 : ℤ) < 2)
        omega
      have h1' : (0 : ℝ) ≤ ((cumShift H₁.l_seq 1 i % 2 : ℤ) : ℝ) := by exact_mod_cast h1
      have h2' : ((cumShift H₁.l_seq 1 i % 2 : ℤ) : ℝ) ≤ 1 := by exact_mod_cast h2
      dsimp only [y₀]; constructor <;> linarith
    have hy₁L : y₁ ∈ shiftedLattice (cumShift H₁.l_seq 1) :=
      add_intToReal_mem_shiftedLattice hy₀L (fun _ ↦ 1)
    have hy₁_norm : ‖y₁‖ ≤ 3 / 2 := by
      have h1 : ‖intToReal (fun _ : Fin 1 ↦ (1 : ℤ))‖ = 1 := by
        rw [norm_intToReal, Pi.norm_def]; simp
      linarith [norm_add_le y₀ (intToReal (fun _ ↦ 1))]
    have hN₁_gt500 : (500 : ℝ) < (scaleN 2 (1 / 4) ε₀ 1 : ℝ) := by
      have h0 := hN_grow 0; simp only [scaleN_zero, Nat.cast_one, one_pow, mul_one] at h0; linarith
    have hmem_Bt (y : Fin 1 → ℝ) (hyL : y ∈ shiftedLattice (cumShift H₁.l_seq 1))
        (hyn : ‖y‖ ≤ 3 / 2) : y ∈ Bt₁ := by
      have hBt_eq : H₁.Btilde_tpl 1 = Bt₁ := H₀.updateAt_Btilde_tpl_self 0 0 l₀ B₁ Bt₁ A₁ P₁
      rw [← hBt_eq]
      by_cases hc2 : IsCaseC2At H₁ amoOmega 2 (1 / 4) ε₀ 0 0
      · exact (hA₁.caseC2 hc2).2.2.2.2.2.2.1 y hyL
          (hyn.trans (by nlinarith [pow_lt_pow_left₀ hN₁_gt500 (by norm_num) (by omega : 5 ≠ 0)]))
      · exact (hA₁.caseC1 ((not_isCaseC2At_iff_isCaseC1At _ _ _ _ _ _ _).mp hc2)).2.2.2.2.1 y hyL
          (hyn.trans (by nlinarith [pow_lt_pow_left₀ hN₁_gt500 (by norm_num) (by omega : 3 ≠ 0)]))
    have hne : y₀ ≠ y₁ := fun h ↦ by
      have h0 := congrFun h 0; simp [y₁, intToReal_apply] at h0
    calc 2 = ({y₀, y₁} : Finset (Fin 1 → ℝ)).card := (Finset.card_pair hne).symm
      _ ≤ Bt₁.card := Finset.card_le_card (by
          intro y hy; rw [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact hmem_Bt y₀ hy₀L (by linarith)
          · exact hmem_Bt y₁ hy₁L hy₁_norm)
  have hno_sub (k : Fin 1 → ℝ) (hk : k ∈ H₁.P_set (1 / 4) 1) :
      ¬ omegaTildeBlock H₁ 1 k ⊆ ({0} : Finset (Fin 1 → ℤ)) := fun hsub ↦ by
    have hcard : (omegaTildeBlock H₁ 1 k).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    rw [omegaTildeBlock_def, card_intBlockOfTemplate hA₁.Btilde_sub (hA₁.P_sub _ hk),
      H₀.updateAt_Btilde_tpl_self 0 0 l₀ B₁ Bt₁ A₁ P₁] at hcard
    omega
  have h0_not_Q0 : intToReal (0 : Fin 1 → ℤ) ∉ QSet H₁ amoOmega (1 / 4) ε₀ (1 / 4) 0 := by
    have hθ0 : H₁.θ_seq 0 = 0 := by
      have hag := H₀.agreesUpTo_updateAt 0 0 l₀ B₁ Bt₁ A₁ P₁
      exact (hag.θ_eq 0 le_rfl).symm.trans (ScaleHierarchy.base_θ_seq 0 0)
    have hdot0 : realDotOmega (intToReal (0 : Fin 1 → ℤ)) amoOmega = 0 := by
      simp [realDotOmega_def, intToReal_apply]
    rintro (⟨_, hlt⟩ | ⟨_, hlt⟩) <;>
      simp only [hθ0, hdot0, add_zero, sub_zero, torusComplexNorm_ofReal] at hlt <;>
      rw [torusRealNorm_eq_abs_of_abs_le_half (by norm_num), abs_of_pos (by norm_num)] at hlt <;>
      linarith
  have h1good : IsGoodAtScale H₁ amoOmega (1 / 4) ε₀ 1 (1 / 4) ({0} : Finset (Fin 1 → ℤ)) := by
    refine ⟨fun s' hs' k' hk' _ _ hsub _ ↦ ?_, fun k hk hsub _ ↦ hno_sub k hk hsub⟩
    have hs'0 : s' = 0 := by omega
    subst hs'0
    obtain ⟨m, hm⟩ := mem_shiftedLattice_iff_halfVec.mp
      (H₁.P_set_zero_eq (1 / 4) ▸ hk'.elim And.left And.left)
    have hkm : k' = intToReal m := by ext i; simp [hm]
    subst hkm; rw [omegaTildeBlock_zero_intToReal, Finset.singleton_subset_iff,
      Finset.mem_singleton] at hsub
    subst hsub; exact absurd hk' h0_not_Q0
  let T : L2Op 1 := shiftedOp amoPotential amoOmega (amoHopping 5005) ε ((1 / 4 : ℝ) : ℂ) 1
  have hT00 : opEntry T 0 0 = -1 := by
    have h0 := opEntry_shiftedOp (v := amoPotential) (ω := amoOmega) (φ := amoHopping 5005)
      ε ((1 / 4 : ℝ) : ℂ) 1
      (amoHopping_l1_lt_top (by norm_num : (1 : ℝ) < 5005))
      ⟨1, by rintro _ ⟨n, rfl⟩; dsimp only
             rw [← Complex.ofReal_add, amoPotential_ofReal, Complex.norm_real, Real.norm_eq_abs]
             exact Real.abs_cos_le_one _⟩ 0 0
    simp only [sub_self, amoHopping_zero, mul_zero, zero_add, ↓reduceIte, dotOmega_zero,
      Complex.ofReal_zero, add_zero, amoPotential_apply] at h0
    have hcos : Complex.cos (2 * (Real.pi : ℂ) * ((1 / 4 : ℝ) : ℂ)) = 0 := by
      rw [show (2 : ℂ) * (Real.pi : ℂ) * ((1 / 4 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 by push_cast; ring,
        Complex.cos_pi_div_two]
    rw [h0, hcos, zero_sub]
  have hsubMat : toSubMatrix T ({0} : Finset (Fin 1 → ℤ)) = -(1 : Matrix _ _ ℂ) := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [Finset.mem_singleton] at hi hj; subst hi; subst hj
    simp [toSubMatrix_apply, hT00]
  have hdet : IsUnit (toSubMatrix T ({0} : Finset (Fin 1 → ℤ))).det := by
    rw [hsubMat, Matrix.det_neg, Fintype.card_unique, pow_one, Matrix.det_one, mul_one]
    exact IsUnit.neg isUnit_one
  have hinv : IsInvertibleOn (({0} : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) T :=
    (isInvertibleOn_iff_isUnit_det _ T).mpr hdet
  have hgreen : sobolevNorm 0 (greenOp (({0} : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)) T) = 1 := by
    rw [sobolevNorm_zero_greenOp_eq_matZeroNorm_inv hdet]
    have hinv_mat : (toSubMatrix T ({0} : Finset (Fin 1 → ℤ)))⁻¹ = -(1 : Matrix _ _ ℂ) := by
      rw [hsubMat]
      exact Matrix.inv_eq_right_inv (by rw [neg_mul_neg, Matrix.mul_one])
    rw [hinv_mat]
    change ENNReal.ofReal (rectMatZeroNorm _) = 1
    have hone : rectMatZeroNorm (1 : Matrix ↥({0} : Finset (Fin 1 → ℤ)) _ ℂ) = 1 :=
      matZeroNorm_one_of_nonempty (Finset.singleton_nonempty 0)
    rw [rectMatZeroNorm_neg, hone, ENNReal.ofReal_one]
  exact ⟨H₁, hA₁, hB₁, hC₁, h1good, goodResonantSup_eq_zero_of_empty hno_sub, hinv, hgreen⟩

private lemma exists_subinterval_doublePhase_amoOmega {a b M : ℝ} (hab : a < b) (hM : 0 ≤ M) :
    ∃ (a' b' : ℝ) (n : Fin 1 → ℤ),
      a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ M ≤ ‖n‖ ∧
      ∀ θ ∈ Set.Icc a' b',
        torusRealNorm (2 * θ + dotOmega n amoOmega) ≤ 1 / ‖n‖ ^ (7 / 4 : ℝ) := by
  let mid : ℝ := (a + b) / 2
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨n₀, hn₀⟩ := dense_dotOmega_of_isDiophantine (d := 1) le_rfl
    (by norm_num : (0 : ℝ) < 1 / 4) isDiophantine_amoOmega (2 * mid)
    (by positivity : 0 < (b - a) / 4)
  let K : ℝ := M + ‖n₀‖ + 1
  have hK_pos : 0 < K := by dsimp only [K]; linarith [norm_nonneg n₀]
  let ε_d : ℝ := min ((b - a) / 8) (min (1 / 8) (1 / (32 * K ^ 2)))
  have hε_d_pos : 0 < ε_d := by dsimp only [ε_d]; positivity
  have hε_ba : ε_d ≤ (b - a) / 8 := min_le_left _ _
  have hε_8 : ε_d ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_K : ε_d ≤ 1 / (32 * K ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨p, hp⟩ := dense_dotOmega_of_isDiophantine (d := 1) le_rfl
    (by norm_num : (0 : ℝ) < 1 / 4) isDiophantine_amoOmega (1 / 2) hε_d_pos
  let d_vec : Fin 1 → ℤ := p + p
  have hd_ne : d_vec ≠ 0 := fun hd0 ↦ by
    have hp0 : p = 0 := by
      ext i
      have h0 := congrFun hd0 i; simp only [d_vec, Pi.add_apply, Pi.zero_apply] at h0 ⊢; omega
    subst hp0
    rw [dotOmega_zero, add_zero, torusRealNorm_eq_abs_of_abs_le_half (by norm_num),
      abs_of_pos (by norm_num)] at hp
    linarith
  have hd_pos : 0 < ‖d_vec‖ := norm_pos_iff.mpr hd_ne
  have hd_torus : torusRealNorm (dotOmega d_vec amoOmega) < 2 * ε_d := by
    have hsum : torusRealNorm ((1 / 2 + dotOmega p amoOmega) + (1 / 2 + dotOmega p amoOmega)) ≤
        2 * torusRealNorm (1 / 2 + dotOmega p amoOmega) := by
      have htri := torusComplexNorm_add_le ((1 / 2 + dotOmega p amoOmega : ℝ) : ℂ)
        ((1 / 2 + dotOmega p amoOmega : ℝ) : ℂ)
      rw [← Complex.ofReal_add, torusComplexNorm_ofReal, torusComplexNorm_ofReal] at htri
      linarith
    rw [show dotOmega d_vec amoOmega =
      ((1 / 2 + dotOmega p amoOmega) + (1 / 2 + dotOmega p amoOmega)) - (1 : ℤ) by
      dsimp only [d_vec]; rw [dotOmega_add]; push_cast; ring, torusRealNorm_sub_int]
    linarith
  have hK_lt_d : K < ‖d_vec‖ := by
    have hdio := (isDiophantine_def 2 (1 / 4) amoOmega).mp isDiophantine_amoOmega |>.2 d_vec hd_ne
    rw [Real.rpow_two] at hdio
    have h1 : (1 / 4 : ℝ) ≤ torusRealNorm (dotOmega d_vec amoOmega) * ‖d_vec‖ ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hd_pos)).mp hdio
    have h2 : (1 / 4 : ℝ) < (2 * ε_d) * ‖d_vec‖ ^ 2 :=
      lt_of_le_of_lt h1 (mul_lt_mul_of_pos_right hd_torus (sq_pos_of_pos hd_pos))
    have h3 : (2 * ε_d) * ‖d_vec‖ ^ 2 ≤ (1 / (16 * K ^ 2)) * ‖d_vec‖ ^ 2 :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hε_K zero_le_two).trans_eq
        (by field_simp [hK_pos.ne']; ring)) (sq_nonneg _)
    have h4 : 4 * K ^ 2 < ‖d_vec‖ ^ 2 := by
      have hlt := lt_of_lt_of_le h2 h3
      have hK2 : 0 < 16 * K ^ 2 := by positivity
      have hm := mul_lt_mul_of_pos_left hlt hK2
      field_simp [hK_pos.ne'] at hm ⊢; linarith
    nlinarith
  let n : Fin 1 → ℤ := n₀ + d_vec
  have hn_ge : M + 1 ≤ ‖n‖ := by
    have htri : ‖d_vec‖ ≤ ‖n‖ + ‖n₀‖ := by
      rw [show d_vec = n - n₀ by dsimp only [n]; abel]; exact norm_sub_le n n₀
    dsimp only [K] at hK_lt_d; linarith
  have hn_pos : 0 < ‖n‖ := by linarith
  have hn_mid : torusRealNorm (2 * mid + dotOmega n amoOmega) < (b - a) / 2 := by
    have htri := torusComplexNorm_add_le ((2 * mid + dotOmega n₀ amoOmega : ℝ) : ℂ)
      ((dotOmega d_vec amoOmega : ℝ) : ℂ)
    have hsum_eq : (2 * mid + dotOmega n₀ amoOmega) + dotOmega d_vec amoOmega =
        2 * mid + dotOmega n amoOmega := by
      dsimp only [n]; rw [dotOmega_add n₀ d_vec]; ring
    rw [← Complex.ofReal_add, torusComplexNorm_ofReal, torusComplexNorm_ofReal,
      torusComplexNorm_ofReal, hsum_eq] at htri
    linarith
  let m : ℤ := round (2 * mid + dotOmega n amoOmega)
  let c : ℝ := ((m : ℝ) - dotOmega n amoOmega) / 2
  have hc_mid : |mid - c| < (b - a) / 4 := by
    rw [torusRealNorm_eq_abs_sub_round] at hn_mid
    have heq : (2 * mid + dotOmega n amoOmega) - (m : ℝ) = 2 * (mid - c) := by
      dsimp only [c]; ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hn_mid; linarith
  let r : ℝ := min ((b - a) / 4) (1 / (2 * ‖n‖ ^ (7 / 4 : ℝ)))
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_ba : r ≤ (b - a) / 4 := min_le_left _ _
  have hr_n : r ≤ 1 / (2 * ‖n‖ ^ (7 / 4 : ℝ)) := min_le_right _ _
  obtain ⟨hc1, hc2⟩ := abs_lt.mp hc_mid
  dsimp only [mid] at hc1 hc2
  refine ⟨c - r, c + r, n, by linarith, by linarith, by linarith, by linarith, fun θ hθ ↦ ?_⟩
  have hθc : |θ - c| ≤ r := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  calc torusRealNorm (2 * θ + dotOmega n amoOmega)
      ≤ |(m : ℝ) - (2 * θ + dotOmega n amoOmega)| := torusRealNorm_le_abs_sub_int _ m
    _ = 2 * |θ - c| := by
        rw [abs_sub_comm,
          show (2 * θ + dotOmega n amoOmega) - (m : ℝ) = 2 * (θ - c) by dsimp only [c]; ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * (1 / (2 * ‖n‖ ^ (7 / 4 : ℝ))) := by linarith
    _ = 1 / ‖n‖ ^ (7 / 4 : ℝ) := by ring

/-- Counterexample on `amoOmega` (`d = 1`, `τ = 2`, `γ = 1 / 4`, `τ₁ = 7 / 4`) for the
complement inversion in the arithmetic localization phase set:
1. There exists `θ₁ ∈ [0, 1]` for which `{n ∈ ℤ^1 | ‖2 θ₁ + n · amoOmega‖_𝕋 ≤ 1 / ‖n‖^(7/4)}`
   is infinite, so no threshold `N₀` (and in particular no scale `scaleN 2 (1 / 4) ε₀ s̃`) can
   satisfy `1 / ‖n‖^(7/4) < ‖2 θ₁ + n · amoOmega‖_𝕋` for all `‖n‖ ≥ N₀`.
2. Conversely, there exist `A ∈ (0, 1)` and `θ₂ ∈ [0, 1]` satisfying the uniform Diophantine
   bound `∀ n ≠ 0, A / ‖n‖^(7/4) < ‖2 θ₂ + n · amoOmega‖_𝕋` for which
   `{n ∈ ℤ^1 | ‖2 θ₂ + n · amoOmega‖_𝕋 ≤ 1 / ‖n‖^(7/4)}` is finite. -/
theorem errata_apl_complement_counterexample :
    IsDiophantine 2 (1 / 4) amoOmega ∧
    (∃ θ₁ ∈ Set.Icc (0 : ℝ) 1,
      ¬ {n : Fin 1 → ℤ |
          torusRealNorm (2 * θ₁ + dotOmega n amoOmega) ≤ 1 / ‖n‖ ^ (7 / 4 : ℝ)}.Finite ∧
      (¬ ∃ N₀ : ℝ, ∀ n : Fin 1 → ℤ, N₀ ≤ ‖n‖ →
          1 / ‖n‖ ^ (7 / 4 : ℝ) < torusRealNorm (2 * θ₁ + dotOmega n amoOmega)) ∧
      ∀ (ε₀ : ℝ) (s_tilde : ℕ), ¬ ∀ n : Fin 1 → ℤ,
        (scaleN 2 (1 / 4) ε₀ s_tilde : ℝ) ≤ ‖n‖ →
        1 / ‖n‖ ^ (7 / 4 : ℝ) < torusRealNorm (2 * θ₁ + dotOmega n amoOmega)) ∧
    ∃ A ∈ Set.Ioo (0 : ℝ) 1, ∃ θ₂ ∈ Set.Icc (0 : ℝ) 1,
      (∀ n : Fin 1 → ℤ, n ≠ 0 →
        A / ‖n‖ ^ (7 / 4 : ℝ) < torusRealNorm (2 * θ₂ + dotOmega n amoOmega)) ∧
      {n : Fin 1 → ℤ |
        torusRealNorm (2 * θ₂ + dotOmega n amoOmega) ≤ 1 / ‖n‖ ^ (7 / 4 : ℝ)}.Finite := by
  refine ⟨isDiophantine_amoOmega, ?_, exists_joint_localization_phase_amoOmega⟩
  let Box := {p : ℝ × ℝ // 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1}
  have hStep (k : ℕ) (cur : Box) : ∃ next : Box,
      cur.1.1 ≤ next.1.1 ∧ next.1.2 ≤ cur.1.2 ∧
      ∃ n : Fin 1 → ℤ, (k + 1 : ℝ) ≤ ‖n‖ ∧
        ∀ θ ∈ Set.Icc next.1.1 next.1.2,
          torusRealNorm (2 * θ + dotOmega n amoOmega) ≤ 1 / ‖n‖ ^ (7 / 4 : ℝ) := by
    obtain ⟨a', b', n, ha, hab', hb, hn, hres⟩ :=
      exists_subinterval_doublePhase_amoOmega cur.2.2.1 (by positivity : (0 : ℝ) ≤ k + 1)
    exact ⟨⟨(a', b'), cur.2.1.trans ha, hab', hb.trans cur.2.2.2⟩, ha, hb, n, hn, hres⟩
  let seq : ℕ → Box :=
    Nat.rec ⟨(0, 1), le_rfl, zero_lt_one, le_rfl⟩ fun k cur ↦ Classical.choose (hStep k cur)
  have hmono_a : Monotone (fun k ↦ (seq k).1.1) :=
    monotone_nat_of_le_succ fun k ↦ (Classical.choose_spec (hStep k (seq k))).1
  have hanti_b : Antitone (fun k ↦ (seq k).1.2) :=
    antitone_nat_of_succ_le fun k ↦ (Classical.choose_spec (hStep k (seq k))).2.1
  have hab_le (j k : ℕ) : (seq j).1.1 ≤ (seq k).1.2 := by
    rcases le_total j k with hjk | hkj
    · exact (hmono_a hjk).trans (seq k).2.2.1.le
    · exact (seq j).2.2.1.le.trans (hanti_b hkj)
  have hbdd : BddAbove (Set.range fun j ↦ (seq j).1.1) := by
    refine ⟨1, ?_⟩; rintro _ ⟨j, rfl⟩; exact (seq j).2.2.1.le.trans (seq j).2.2.2
  let θ₁ : ℝ := ⨆ j : ℕ, (seq j).1.1
  have hθ₁_mem (k : ℕ) : θ₁ ∈ Set.Icc (seq k).1.1 (seq k).1.2 :=
    ⟨le_ciSup hbdd k, ciSup_le fun j ↦ hab_le j k⟩
  have hno_N₀ : ¬ ∃ N₀ : ℝ, ∀ n : Fin 1 → ℤ, N₀ ≤ ‖n‖ →
      1 / ‖n‖ ^ (7 / 4 : ℝ) < torusRealNorm (2 * θ₁ + dotOmega n amoOmega) := by
    rintro ⟨N₀, hN₀⟩
    let k : ℕ := ⌈max 0 N₀⌉₊
    obtain ⟨_, _, n, hn_norm, hn_res⟩ := Classical.choose_spec (hStep k (seq k))
    have hN₀_le : N₀ ≤ ‖n‖ := by
      have hceil : max 0 N₀ ≤ (k : ℝ) := Nat.le_ceil _
      linarith [le_max_right (0 : ℝ) N₀]
    linarith [hN₀ n hN₀_le, hn_res θ₁ (hθ₁_mem (k + 1))]
  have hnot_fin : ¬ {n : Fin 1 → ℤ |
      torusRealNorm (2 * θ₁ + dotOmega n amoOmega) ≤ 1 / ‖n‖ ^ (7 / 4 : ℝ)}.Finite := fun hfin ↦
    hno_N₀ ⟨((hfin.toFinset.sup fun n ↦ ‖n‖₊ : NNReal) : ℝ) + 1, fun n hn ↦ by
      by_contra hle; push Not at hle
      have hmem : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr hle
      have hsup : ‖n‖ ≤ ((hfin.toFinset.sup fun m ↦ ‖m‖₊ : NNReal) : ℝ) := by
        exact_mod_cast Finset.le_sup (f := fun m : Fin 1 → ℤ ↦ ‖m‖₊) hmem
      linarith⟩
  exact ⟨θ₁, ⟨(seq 0).2.1.trans (hθ₁_mem 0).1, (hθ₁_mem 0).2.trans (seq 0).2.2.2⟩,
    hnot_fin, hno_N₀, fun ε₀ s_tilde hall ↦ hno_N₀ ⟨(scaleN 2 (1 / 4) ε₀ s_tilde : ℝ), hall⟩⟩

end ErrataCounterexamples

end Papers.arxiv_2408_01913
