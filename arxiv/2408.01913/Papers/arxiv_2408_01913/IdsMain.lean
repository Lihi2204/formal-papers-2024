module

public import Papers.arxiv_2408_01913.IdsFiniteGluing
public import Papers.arxiv_2408_01913.IdsInterlacing
public import Papers.arxiv_2408_01913.IdsInfiniteVolume
import Papers.arxiv_2408_01913.MainGreen

/-!
# Uniform Finite-Volume Gluing and `(1/2 - μ)`-Hölder Continuity of the IDS (Theorem 1.4)

This module completes Section 7 of `arXiv:2408.01913v2` (`ShiWen-manuscript.tex`) and proves
Theorem 1.4 (`\ref{tids}`):

1. **Boundary and resonant-block cardinality ratio bound (`ids_in_strip_ratio_le`)**: combines the
   boundary-shell volume growth of the enlarged box `Λtilde ⊇ Λ_N` with the uniform shifted Weyl
   equidistribution bound (`uniform_weyl_shifted_count_le`) on the resonant block centers `𝒦` to
   obtain `((Λtilde \ Λ'').card + (Λtilde \ Λ_N).card : ℝ) / Λ_N.card ≤ η ^ (1 / 2 - μ)`.
2. **Uniform finite-volume gluing (`ids_finite_gluing_uniform`)**: unifies the in-strip regime
   (`ids_in_strip_greenOp_lt` + `ids_in_strip_ratio_le`) and the off-strip regime
   (`ids_off_strip_greenOp_lt`) to produce a uniform `N₀ : ℕ` (independent of `θ, E : ℝ`) for every
   `0 < η < δ_1 ^ (17 / (135 * μ))`.
3. **Theorem 1.4 (`theorem_tids`)**: combines `ids_finite_gluing_uniform`, two-step Cauchy
   interlacing (`finiteVolumeIDS_oscillation_le_of_greenOp`), infinite-volume convergence
   (`tendsto_finiteVolumeIDS_atTop`), and global Hölder continuity
   (`integratedDensityOfStates_holderWith`).

## Main declarations

- `ids_in_strip_ratio_le`: uniform boundary and resonant cardinality ratio bound.
- `ids_finite_gluing_uniform`: uniform-in-`(θ, E)` finite-volume gluing and ratio theorem.
- `theorem_tids`: Theorem 1.4 (`\ref{tids}`) — finite-volume uniform oscillation bound, existence
  and phase independence of the infinite-volume IDS, and global `(1/2 - μ)`-Hölder continuity.

## Source correspondence

Corresponds to `ShiWen-manuscript.tex` (`arXiv:2408.01913v2`), Section 1.1.2 (Theorem `\ref{tids}`,
lines 318–324) and Section 7 (`\eqref{et}`, `\eqref{ets}`, `\eqref{idsql}`, `\eqref{et-1}`,
lines 2893–3024).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913

open Complex Filter Set Topology
open scoped ENNReal NNReal

/-! ### 1. Boundary and Resonant Ratio Bound and Uniform Finite-Volume Gluing -/

section RatioBoundAndMain

variable {d : ℕ}

/-- Uniform boundary and resonant cardinality ratio bound: for `N ≥ max N₁ (max N_weyl M_ctr)`
(where `N₁, N_weyl, M_ctr` depend only on `(d, τ, γ, ε₀, ω, μ, η)` — completely independent of
`θ, E`), `((Λtilde \ Λ''_N).card + (Λtilde \ Λ_N).card : ℝ) / Λ_N.card ≤ η ^ (1 / 2 - μ)`. -/
theorem ids_in_strip_ratio_le {τ γ ε₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ m, 50 * (scaleN τ γ ε₀ m : ℝ) ^ 5 < (scaleN τ γ ε₀ (m + 1) : ℝ) / 10)
    {H : ScaleHierarchy d} {ω : Fin d → ℝ} {s : ℕ} {μ η : ℝ} (hη_pos : 0 < η)
    (hAs1 : ScalePropA H ω τ γ ε₀ (s + 1)) (hCs1 : ScalePropC H ω γ ε₀ (s + 1))
    (hCount_ineq : 8 * (14 : ℝ) ^ d * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ d *
      η ^ ((1 : ℝ) / 2 - μ / 2) ≤ (1 / 2) * η ^ ((1 : ℝ) / 2 - μ))
    {N N_weyl : ℕ}
    (hN1 : (1 + 2 * ((50 * (scaleN τ γ ε₀ (s + 1)) ^ 5 : ℕ) : ℝ) / (2 * (N : ℝ) + 1)) ^ d - 1 ≤
      (1 / 2) * η ^ ((1 : ℝ) / 2 - μ))
    (hN_weyl_ge : N_weyl ≤ N)
    (hN_ctr_ge : 53 * (scaleN τ γ ε₀ (s + 1)) ^ 5 ≤ N)
    (hWeyl : ∀ M ≥ N_weyl, ∀ (α : ℝ) (shift : Fin d → ℝ),
      ((Finset.filter
        (fun m ↦ torusRealNorm (α + realDotOmega ((fun i ↦ (m i : ℝ)) + shift) ω) <
          η ^ ((1 : ℝ) / 2 - μ / 2))
        (latticeBoxFinset (d := d) M)).card : ℝ) ≤
        4 * η ^ ((1 : ℝ) / 2 - μ / 2) * ((latticeBoxFinset (d := d) M).card : ℝ))
    {θ : ℝ} {Λtilde : Finset (Fin d → ℤ)}
    (hnear : ∀ x ∈ Λtilde, ∃ y ∈ latticeBoxFinset (d := d) N,
      ‖x - y‖ ≤ 50 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5)
    {P_Λ : Finset (Fin d → ℝ)}
    (hP_Λ : ∀ k, k ∈ P_Λ ↔ k ∈ H.P_set θ (s + 1) ∧ omegaTildeBlock H (s + 1) k ⊆ Λtilde) :
    let Λ_N := latticeBoxFinset (d := d) N
    let 𝒦 := P_Λ.filter fun k ↦
      min (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq (s + 1)))
        (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq (s + 1))) <
        η ^ ((1 : ℝ) / 2 - μ / 2)
    let Λ'' := Λtilde \ 𝒦.biUnion (omegaBlock H (s + 1))
    (((Λtilde \ Λ'').card + (Λtilde \ Λ_N).card : ℕ) : ℝ) / (Λ_N.card : ℝ) ≤
      η ^ ((1 : ℝ) / 2 - μ) := by
  classical
  intro Λ_N 𝒦 Λ''
  let M_bdy : ℕ := 50 * (scaleN τ γ ε₀ (s + 1)) ^ 5
  let M_ctr : ℕ := 53 * (scaleN τ γ ε₀ (s + 1)) ^ 5
  have hN_card_pos : (0 : ℝ) < (Λ_N.card : ℝ) := by
    rw [show Λ_N = latticeBoxFinset (d := d) N from rfl, card_latticeBoxFinset]; positivity
  have hΛtilde_sub : Λtilde ⊆ latticeBoxFinset (d := d) (N + M_bdy) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hnear x hx
    rw [mem_latticeBoxFinset] at hy ⊢
    intro i
    have hdiff : |(x i - y i : ℝ)| ≤ (M_bdy : ℝ) := by
      have h1 : |(x i - y i : ℝ)| = ‖(x - y) i‖ := by simp [Int.norm_eq_abs]
      rw [h1]
      exact (norm_le_pi_norm (x - y) i).trans (by exact_mod_cast hxy)
    have hdiffZ : -(M_bdy : ℤ) ≤ x i - y i ∧ x i - y i ≤ (M_bdy : ℤ) := by
      have h' := abs_le.mp hdiff
      exact ⟨by exact_mod_cast h'.1, by exact_mod_cast h'.2⟩
    have hyi := hy i
    push_cast; constructor <;> omega
  have hBdy_ratio : ((Λtilde \ Λ_N).card : ℝ) / (Λ_N.card : ℝ) ≤
      (1 / 2) * η ^ ((1 : ℝ) / 2 - μ) := by
    have hsdiff_sub : Λtilde \ Λ_N ⊆ latticeBoxFinset (d := d) (N + M_bdy) \ Λ_N :=
      Finset.sdiff_subset_sdiff hΛtilde_sub Finset.Subset.rfl
    have hcard_le : (Λtilde \ Λ_N).card ≤
        (latticeBoxFinset (d := d) (N + M_bdy)).card - Λ_N.card := by
      rw [← Finset.card_sdiff_of_subset (fun x hx ↦ by
        rw [mem_latticeBoxFinset] at hx ⊢
        intro i; have := hx i; push_cast; constructor <;> omega)]
      exact Finset.card_le_card hsdiff_sub
    have hbox_le : ((latticeBoxFinset (d := d) (N + M_bdy)).card : ℝ) - (Λ_N.card : ℝ) =
        ((2 * (N : ℝ) + 1) ^ d) *
          ((1 + 2 * (M_bdy : ℝ) / (2 * (N : ℝ) + 1)) ^ d - 1) := by
      rw [show Λ_N = latticeBoxFinset (d := d) N from rfl,
        card_latticeBoxFinset, card_latticeBoxFinset]
      push_cast
      have h2N : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
      have hrew : (2 * ((N : ℝ) + (M_bdy : ℝ)) + 1) =
          (2 * (N : ℝ) + 1) * (1 + 2 * (M_bdy : ℝ) / (2 * (N : ℝ) + 1)) := by
        field_simp [h2N]; ring
      rw [hrew, mul_pow]; ring
    have hreal : ((Λtilde \ Λ_N).card : ℝ) ≤
        ((latticeBoxFinset (d := d) (N + M_bdy)).card : ℝ) - (Λ_N.card : ℝ) := by
      have hsub_le : Λ_N.card ≤ (latticeBoxFinset (d := d) (N + M_bdy)).card :=
        Finset.card_le_card (fun x hx ↦ by
          rw [mem_latticeBoxFinset] at hx ⊢
          intro i; have := hx i; push_cast; constructor <;> omega)
      have hcast : ((Λtilde \ Λ_N).card : ℝ) ≤
          (((latticeBoxFinset (d := d) (N + M_bdy)).card - Λ_N.card : ℕ) : ℝ) := by
        exact_mod_cast hcard_le
      rwa [Nat.cast_sub hsub_le] at hcast
    calc ((Λtilde \ Λ_N).card : ℝ) / (Λ_N.card : ℝ)
        ≤ (((latticeBoxFinset (d := d) (N + M_bdy)).card : ℝ) - (Λ_N.card : ℝ)) /
            (Λ_N.card : ℝ) := div_le_div_of_nonneg_right hreal hN_card_pos.le
      _ = (1 + 2 * (M_bdy : ℝ) / (2 * (N : ℝ) + 1)) ^ d - 1 := by
          rw [hbox_le, show (Λ_N.card : ℝ) = (2 * (N : ℝ) + 1) ^ d by
            rw [show Λ_N = latticeBoxFinset (d := d) N from rfl, card_latticeBoxFinset]
            push_cast; rfl]
          have hp : (2 * (N : ℝ) + 1) ^ d ≠ 0 := by positivity
          field_simp [hp]
      _ ≤ (1 / 2) * η ^ ((1 : ℝ) / 2 - μ) := hN1
  have hNs1_pos : 1 ≤ scaleN τ γ ε₀ (s + 1) := scaleN_pos hτ hγ hε₀ hδ0 (s + 1)
  have hNs1_500 : (500 : ℝ) < (scaleN τ γ ε₀ (s + 1) : ℝ) :=
    scaleN_gt_five_hundred hτ hγ hε₀ hδ0 hN_grow (by omega)
  have hNs1_5 : (1 : ℝ) ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 :=
    one_le_pow₀ (Nat.one_le_cast.mpr hNs1_pos)
  have hbtilde_bound : ∀ x ∈ H.Btilde_tpl (s + 1),
      ‖x‖ ≤ 2 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 := fun x hx ↦ by
    have h1 := norm_le_of_mem_btilde_tpl hτ hγ hε₀ hδ0 hAs1 hx
    simp only [Nat.add_sub_cancel] at h1
    have hprev := hN_grow s
    have h15 : (scaleN τ γ ε₀ (s + 1) : ℝ) ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 :=
      le_self_pow₀ (Nat.one_le_cast.mpr hNs1_pos) (by omega)
    linarith
  let L_shift : Fin d → ℤ := cumShift H.l_seq (s + 1)
  let q_shift : Fin d → ℤ := fun i ↦ L_shift i / 2
  let r_shift : Fin d → ℤ := fun i ↦ L_shift i % 2
  let shift : Fin d → ℝ := halfVec r_shift
  let f : (Fin d → ℝ) → (Fin d → ℤ) := fun k i ↦ ⌊k i - shift i⌋
  have hshift_bd : ∀ i : Fin d, 0 ≤ shift i ∧ shift i ≤ 1 / 2 := fun i ↦ by
    have hr0 : (0 : ℝ) ≤ (r_shift i : ℝ) := by
      exact_mod_cast Int.emod_nonneg (L_shift i) two_ne_zero
    have hr1 : (r_shift i : ℝ) ≤ 1 := by
      exact_mod_cast (by omega : L_shift i % 2 ≤ 1)
    dsimp only [shift, halfVec_apply]; constructor <;> linarith
  have hf_eq : ∀ k ∈ shiftedLattice L_shift, k = intToReal (f k) + shift := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := mem_shiftedLattice_iff_halfVec.mp hk
    ext i
    have hdiv : 2 * (q_shift i : ℝ) + (r_shift i : ℝ) = (L_shift i : ℝ) := by
      exact_mod_cast Int.mul_ediv_add_emod (L_shift i) 2
    have hsub : (intToReal m + halfVec L_shift) i - shift i = ((m i + q_shift i : ℤ) : ℝ) := by
      simp only [Pi.add_apply, intToReal_apply, halfVec_apply, shift, Int.cast_add]
      linarith
    have hfl : f (intToReal m + halfVec L_shift) i = m i + q_shift i := by
      dsimp only [f]; rw [hsub, Int.floor_intCast]
    simp only [Pi.add_apply, intToReal_apply, hfl, shift, halfVec_apply, Int.cast_add]
    linarith
  have hf_inj : Set.InjOn f (𝒦 : Set (Fin d → ℝ)) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    have h1 := hAs1.P_sub θ ((hP_Λ k₁).mp (Finset.mem_filter.mp hk₁).1).1
    have h2 := hAs1.P_sub θ ((hP_Λ k₂).mp (Finset.mem_filter.mp hk₂).1).1
    rw [hf_eq k₁ h1, hf_eq k₂ h2, heq]
  let N' : ℕ := N + M_ctr
  have hf_maps : ∀ k ∈ 𝒦, f k ∈ latticeBoxFinset (d := d) N' := fun k hk ↦ by
    have hkP := (hP_Λ k).mp (Finset.mem_filter.mp hk).1
    obtain ⟨y, hy⟩ := omegaTildeBlock_nonempty_of_propAC (Or.inr ⟨hAs1, hCs1⟩) hkP.1
    have hy_box : y ∈ latticeBoxFinset (d := d) (N + M_bdy) := hΛtilde_sub (hkP.2 hy)
    rw [mem_latticeBoxFinset] at hy_box ⊢
    have hyk : ‖intToReal y - k‖ ≤ 2 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 :=
      hbtilde_bound _ (mem_omegaTildeBlock.mp hy)
    have hkeq := hf_eq k (hAs1.P_sub θ hkP.1)
    intro i
    have hy_abs : |(y i : ℝ)| ≤ (N : ℝ) + (M_bdy : ℝ) := by
      have h1 := hy_box i
      have h1R : -((N : ℝ) + (M_bdy : ℝ)) ≤ (y i : ℝ) := by exact_mod_cast h1.1
      have h2R : (y i : ℝ) ≤ (N : ℝ) + (M_bdy : ℝ) := by exact_mod_cast h1.2
      exact abs_le.mpr ⟨h1R, h2R⟩
    have hyk_i : |(y i : ℝ) - k i| ≤ 2 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 := by
      have h1 : |(y i : ℝ) - k i| = ‖(intToReal y - k) i‖ := by simp [Real.norm_eq_abs]
      rw [h1]; exact (norm_le_pi_norm (intToReal y - k) i).trans hyk
    have hf_abs : |(f k i : ℝ)| ≤ (N : ℝ) + (M_ctr : ℝ) := by
      have hk_i : (f k i : ℝ) = (y i : ℝ) - ((y i : ℝ) - k i) - shift i := by
        have := congrFun hkeq i
        simp only [Pi.add_apply, intToReal_apply] at this; linarith
      rw [hk_i]
      have hs_abs : |shift i| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [(hshift_bd i).1], (hshift_bd i).2⟩
      have htri : |(y i : ℝ) - ((y i : ℝ) - k i) - shift i| ≤
          |(y i : ℝ)| + |(y i : ℝ) - k i| + |shift i| :=
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      have hM_eq : (M_ctr : ℝ) = (M_bdy : ℝ) + 3 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 := by
        dsimp only [M_ctr, M_bdy]; push_cast; ring
      linarith
    have h' := abs_le.mp hf_abs
    exact ⟨by exact_mod_cast h'.1, by exact_mod_cast h'.2⟩
  let ρ : ℝ := η ^ ((1 : ℝ) / 2 - μ / 2)
  let S₁ : Finset (Fin d → ℤ) := (latticeBoxFinset (d := d) N').filter fun m ↦
    torusRealNorm ((θ + (H.θ_seq (s + 1)).re) +
      realDotOmega ((fun i ↦ (m i : ℝ)) + shift) ω) < ρ
  let S₂ : Finset (Fin d → ℤ) := (latticeBoxFinset (d := d) N').filter fun m ↦
    torusRealNorm ((θ - (H.θ_seq (s + 1)).re) +
      realDotOmega ((fun i ↦ (m i : ℝ)) + shift) ω) < ρ
  have himg_sub : 𝒦.image f ⊆ S₁ ∪ S₂ := fun m hm ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
    have hkP := (hP_Λ k).mp (Finset.mem_filter.mp hk).1
    have hkeq := hf_eq k (hAs1.P_sub θ hkP.1)
    have hm_box := hf_maps k hk
    have hdot_eq : realDotOmega k ω = realDotOmega ((fun i ↦ (f k i : ℝ)) + shift) ω := by
      conv_lhs => rw [hkeq, intToReal_def]
    have hmin := (Finset.mem_filter.mp hk).2
    rw [Finset.mem_union]
    rcases min_lt_iff.mp hmin with hlt | hlt
    · left; refine Finset.mem_filter.mpr ⟨hm_box, ?_⟩
      have hre := (torusRealNorm_re_le_torusComplexNorm
        (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq (s + 1))).trans_lt hlt
      simp only [Complex.add_re, Complex.ofReal_re] at hre
      rwa [hdot_eq, show θ + realDotOmega ((fun i ↦ (f k i : ℝ)) + shift) ω +
        (H.θ_seq (s + 1)).re = (θ + (H.θ_seq (s + 1)).re) +
        realDotOmega ((fun i ↦ (f k i : ℝ)) + shift) ω by ring] at hre
    · right; refine Finset.mem_filter.mpr ⟨hm_box, ?_⟩
      have hre := (torusRealNorm_re_le_torusComplexNorm
        (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq (s + 1))).trans_lt hlt
      simp only [Complex.sub_re, Complex.ofReal_re] at hre
      rwa [hdot_eq, show θ + realDotOmega ((fun i ↦ (f k i : ℝ)) + shift) ω -
        (H.θ_seq (s + 1)).re = (θ - (H.θ_seq (s + 1)).re) +
        realDotOmega ((fun i ↦ (f k i : ℝ)) + shift) ω by ring] at hre
  have hN'_ge : N_weyl ≤ N' := hN_weyl_ge.trans (Nat.le_add_right N M_ctr)
  have hK_card : (𝒦.card : ℝ) ≤ 8 * ρ * ((latticeBoxFinset (d := d) N').card : ℝ) := by
    have h1 : 𝒦.card ≤ S₁.card + S₂.card := by
      rw [← Finset.card_image_of_injOn hf_inj]
      exact (Finset.card_le_card himg_sub).trans (Finset.card_union_le S₁ S₂)
    have h1R : (𝒦.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by exact_mod_cast h1
    have hS1 := hWeyl N' hN'_ge (θ + (H.θ_seq (s + 1)).re) shift
    have hS2 := hWeyl N' hN'_ge (θ - (H.θ_seq (s + 1)).re) shift
    linarith
  have hbox_N' : ((latticeBoxFinset (d := d) N').card : ℝ) ≤ (2 : ℝ) ^ d * (Λ_N.card : ℝ) := by
    rw [card_latticeBoxFinset, show Λ_N = latticeBoxFinset (d := d) N from rfl,
      card_latticeBoxFinset]
    push_cast
    have hN'_le : (2 * (N' : ℝ) + 1) ≤ 2 * (2 * (N : ℝ) + 1) := by
      have hle : (M_ctr : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ctr_ge
      have hN'eq : (N' : ℝ) = (N : ℝ) + (M_ctr : ℝ) := by dsimp only [N']; push_cast; rfl
      linarith
    calc (2 * (N' : ℝ) + 1) ^ d ≤ (2 * (2 * (N : ℝ) + 1)) ^ d :=
          pow_le_pow_left₀ (by positivity) hN'_le d
      _ = (2 : ℝ) ^ d * (2 * (N : ℝ) + 1) ^ d := by rw [mul_pow]
  let R_blk : ℕ := 2 * (scaleN τ γ ε₀ (s + 1)) ^ 5 + 1
  have hblk_card : ∀ k ∈ 𝒦, ((omegaBlock H (s + 1) k).card : ℝ) ≤
      (7 : ℝ) ^ d * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ d := fun k hk ↦ by
    have hkP := (hP_Λ k).mp (Finset.mem_filter.mp hk).1
    have hkeq := hf_eq k (hAs1.P_sub θ hkP.1)
    have hsub_box : (omegaBlock H (s + 1) k).image (fun n ↦ n - f k) ⊆
        latticeBoxFinset (d := d) R_blk := fun z hz ↦ by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
      have hnk : ‖intToReal n - k‖ ≤ 2 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 :=
        hbtilde_bound _ (hAs1.B_sub_Btilde (mem_omegaBlock.mp hn))
      rw [mem_latticeBoxFinset]; intro i
      have hnk_i : |(n i : ℝ) - k i| ≤ 2 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 := by
        have h1 : |(n i : ℝ) - k i| = ‖(intToReal n - k) i‖ := by simp [Real.norm_eq_abs]
        rw [h1]; exact (norm_le_pi_norm (intToReal n - k) i).trans hnk
      have hkeq_i : k i = (f k i : ℝ) + shift i := by
        simpa [intToReal_apply] using congrFun hkeq i
      have hs_abs : |shift i| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [(hshift_bd i).1], (hshift_bd i).2⟩
      have htri : |((n i - f k i : ℤ) : ℝ)| ≤ (R_blk : ℝ) := by
        rw [Int.cast_sub, show (n i : ℝ) - (f k i : ℝ) = ((n i : ℝ) - k i) + shift i by linarith]
        refine (abs_add_le _ _).trans ?_
        dsimp only [R_blk]; push_cast; linarith
      have h' := abs_le.mp htri
      exact ⟨by exact_mod_cast h'.1, by exact_mod_cast h'.2⟩
    have hinj : Function.Injective (fun n : Fin d → ℤ ↦ n - f k) := sub_left_injective
    have hcard : (omegaBlock H (s + 1) k).card ≤ (latticeBoxFinset (d := d) R_blk).card := by
      rw [← Finset.card_image_of_injective (omegaBlock H (s + 1) k) hinj]
      exact Finset.card_le_card hsub_box
    have hR_le : (2 * (R_blk : ℝ) + 1) ≤ 7 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 := by
      dsimp only [R_blk]; push_cast; linarith
    calc ((omegaBlock H (s + 1) k).card : ℝ) ≤ ((latticeBoxFinset (d := d) R_blk).card : ℝ) := by
          exact_mod_cast hcard
      _ = (2 * (R_blk : ℝ) + 1) ^ d := by rw [card_latticeBoxFinset]; push_cast; rfl
      _ ≤ (7 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ d := pow_le_pow_left₀ (by positivity) hR_le d
      _ = (7 : ℝ) ^ d * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ d := by rw [mul_pow]
  have hRes_ratio : ((Λtilde \ Λ'').card : ℝ) / (Λ_N.card : ℝ) ≤
      (1 / 2) * η ^ ((1 : ℝ) / 2 - μ) := by
    have hsdiff_sub : Λtilde \ Λ'' ⊆ 𝒦.biUnion (omegaBlock H (s + 1)) := by
      intro x hx
      have h := Finset.mem_sdiff.mp hx
      by_contra hnot; exact h.2 (Finset.mem_sdiff.mpr ⟨h.1, hnot⟩)
    have hcard_le : ((Λtilde \ Λ'').card : ℝ) ≤
        (𝒦.card : ℝ) * ((7 : ℝ) ^ d * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ d) := by
      have h1 : (Λtilde \ Λ'').card ≤ ∑ k ∈ 𝒦, (omegaBlock H (s + 1) k).card :=
        (Finset.card_le_card hsdiff_sub).trans Finset.card_biUnion_le
      calc ((Λtilde \ Λ'').card : ℝ) ≤ ∑ k ∈ 𝒦, ((omegaBlock H (s + 1) k).card : ℝ) := by
            exact_mod_cast h1
        _ ≤ ∑ _k ∈ 𝒦, ((7 : ℝ) ^ d * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ d) :=
            Finset.sum_le_sum fun k hk ↦ hblk_card k hk
        _ = (𝒦.card : ℝ) * ((7 : ℝ) ^ d * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ d) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hρ_nn : 0 ≤ ρ := Real.rpow_nonneg hη_pos.le _
    have hnum_le : ((Λtilde \ Λ'').card : ℝ) ≤
        (8 * (14 : ℝ) ^ d * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ d * ρ) * (Λ_N.card : ℝ) := by
      have hK_tot : (𝒦.card : ℝ) ≤ (8 * ρ * (2 : ℝ) ^ d) * (Λ_N.card : ℝ) :=
        hK_card.trans (by
          calc 8 * ρ * ((latticeBoxFinset (d := d) N').card : ℝ)
              ≤ 8 * ρ * ((2 : ℝ) ^ d * (Λ_N.card : ℝ)) :=
                mul_le_mul_of_nonneg_left hbox_N' (by positivity)
            _ = (8 * ρ * (2 : ℝ) ^ d) * (Λ_N.card : ℝ) := by ring)
      calc ((Λtilde \ Λ'').card : ℝ)
          ≤ (𝒦.card : ℝ) * ((7 : ℝ) ^ d * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ d) := hcard_le
        _ ≤ ((8 * ρ * (2 : ℝ) ^ d) * (Λ_N.card : ℝ)) *
              ((7 : ℝ) ^ d * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ d) :=
            mul_le_mul_of_nonneg_right hK_tot (by positivity)
        _ = (8 * ((2 : ℝ) * 7) ^ d * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ d * ρ) *
              (Λ_N.card : ℝ) := by rw [mul_pow]; ring
        _ = (8 * (14 : ℝ) ^ d * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ d * ρ) * (Λ_N.card : ℝ) := by
            norm_num
    rw [div_le_iff₀ hN_card_pos]
    exact hnum_le.trans (mul_le_mul_of_nonneg_right hCount_ineq hN_card_pos.le)
  rw [Nat.cast_add, add_div]
  linarith

private lemma exists_boundary_shell_threshold (d M_bdy : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ N₁ : ℕ, ∀ N ≥ N₁,
      (1 + 2 * (M_bdy : ℝ) / (2 * (N : ℝ) + 1)) ^ d - 1 ≤ c := by
  have htend_div : Tendsto (fun N : ℕ ↦ 2 * (M_bdy : ℝ) / (2 * (N : ℝ) + 1)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
      tendsto_const_nhds)
  have htend : Tendsto (fun N : ℕ ↦ (1 + 2 * (M_bdy : ℝ) / (2 * (N : ℝ) + 1)) ^ d - 1)
      atTop (𝓝 0) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).add htend_div).pow d).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using h1
  obtain ⟨N₁, hN₁⟩ := (htend.eventually (gt_mem_nhds hc)).exists_forall_of_atTop
  exact ⟨N₁, fun N hN ↦ (hN₁ N hN).le⟩

/-- **Headline Section 7 finite-volume gluing theorem (`\eqref{et}`, `\eqref{ets}`,
`\eqref{idsql}`, `\eqref{et-1}`)**: under `1 ≤ d < α₀ < τ`, `2200 * τ < α₁`, `0 < γ`,
`v ∈ mathscr{V}_R`, and `W_norm ≥ 0`, there exists `ε_bound > 0` depending only on
`(R, κ₁, κ₂, τ, γ, α₀, α₁, W_norm, d, v)` such that for any `0 < ε₀ ≤ ε_bound`, `ω ∈ DC_{τ, γ}`,
`φ ∈ ℓ¹` with `‖W_φ‖_{α₁ + α₀} ≤ W_norm`, `‖ε‖ ≤ ε₀`, any
`μ ∈ [3400 τ / (2 α₁ + 3097 τ), 1 / 2)`, and any `0 < η < δ_1^{17 / (135 μ)}`, there exists
`N₀ : ℕ` (uniform over ALL `θ, E : ℝ`) such that for every `N ≥ N₀` and every `θ, E : ℝ`, there
exist `Λtilde ⊇ Λ_N` and `Λ'' ⊆ Λtilde` with `shiftedOp v ω φ ε (θ : ℂ) (E : ℂ)` invertible on
`Λ''`, `sobolevNorm 0 (greenOp Λ'' ...) < ENNReal.ofReal ((1 / 2) * η⁻¹)`, and
`((Λtilde \ Λ'').card + (Λtilde \ Λ_N).card : ℝ) / Λ_N.card ≤ η ^ (1 / 2 - μ)`. -/
theorem ids_finite_gluing_uniform {R κ₁ κ₂ τ γ α₀ α₁ W_norm : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hd : 1 ≤ d)
    (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ) (hα₁ : 2200 * τ < α₁)
    (hγ : 0 < γ) (hW0 : 0 ≤ W_norm) :
    ∃ ε_bound > 0, ∀ {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε : ℂ} {ε₀ : ℝ},
      IsDiophantine τ γ ω →
      (∑' m : Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤ →
      sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm →
      0 < ε₀ → ε₀ ≤ ε_bound → ‖ε‖ ≤ ε₀ →
      ∀ {μ : ℝ}, 3400 * τ / (2 * α₁ + 3097 * τ) ≤ μ → μ < 1 / 2 →
      ∀ {η : ℝ}, 0 < η → η < (deltaSeq γ ε₀ 1) ^ ((17 : ℝ) / (135 * μ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ θ E : ℝ,
        ∃ Λtilde Λ'' : Finset (Fin d → ℤ),
          latticeBoxFinset (d := d) N ⊆ Λtilde ∧ Λ'' ⊆ Λtilde ∧
          IsInvertibleOn (Λ'' : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) (E : ℂ)) ∧
          sobolevNorm 0 (greenOp (Λ'' : Set (Fin d → ℤ))
            (shiftedOp v ω φ ε (θ : ℂ) (E : ℂ))) < ENNReal.ofReal ((1 / 2) * η⁻¹) ∧
          (((Λtilde \ Λ'').card + (Λtilde \ latticeBoxFinset (d := d) N).card : ℕ) : ℝ) /
            ((latticeBoxFinset (d := d) N).card : ℝ) ≤ η ^ ((1 : ℝ) / 2 - μ) := by
  classical
  have hτ : 0 < τ := lt_of_le_of_lt (Nat.cast_nonneg d) (hdα₀.trans hα₀)
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (Nat.cast_nonneg d) hdα₀
  have hα₁_pos : 0 < α₁ := lt_trans (by positivity) hα₁
  have hκ₁ : 0 < κ₁ := ((isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv).2.1
  obtain ⟨ε_ge, hε_ge, hGE⟩ := theorem_ge (d := d) hv hd hdα₀ hα₀ hα₁ hγ hW0
  obtain ⟨ε_s23, hε_s23, hS23⟩ :=
    exists_step23_eps_threshold (d := d) (W_norm := W_norm) (R := R) hdα₀ hα₀ hα₁ hγ hκ₁ v
  obtain ⟨η_v, hη_v, hStrip⟩ := exists_mem_image_complexStrip_of_dist_le hv
  let R_c := (rowsConst d α₀).toReal
  let K_s := max 1 (R_c * rowBoundConstB α₁ α₀ * max W_norm 1 * 4 ^ α₀ * 2)
  let C_t := tameConst 2 α₁
  let C_s := neumannSeriesConst α₁
  let L_c := R_c * 4 ^ α₀
  let C_MN := max (2 * L_c + C_t * (3 + C_s) * 4 ^ α₁ * (L_c * (1 + K_s) + L_c))
    (1 + C_t * ((5 + C_s) / 2) * 4 ^ α₁ * (1 + K_s))
  let C_row := R_c * threeZoneRowConst α₁ α₀ * max W_norm 1 * C_MN
  have hRc_pos : 0 < R_c := zero_lt_one.trans_le (one_le_rowsConst_toReal d hdα₀)
  have hCt_pos : 0 < C_t := tameConst_pos (n := 2) (by omega) α₁
  have hCs_pos : 0 < C_s := neumannSeriesConst_pos α₁
  have hLc_pos : 0 < L_c := mul_pos hRc_pos (by positivity)
  have hCrow_pos : 0 < C_row := by
    have htz := threeZoneRowConst_pos α₁ α₀
    have hCmn : 0 < C_MN := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hW1 : 0 < max W_norm 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    positivity
  let C_green : ℝ := 2 * R_c * 5 ^ α₀
  have hCgreen_pos : 0 < C_green := mul_pos (mul_pos two_pos hRc_pos) (by positivity)
  let C_count : ℝ := 8 * (14 : ℝ) ^ d
  have hCcount_pos : 0 < C_count := by positivity
  obtain ⟨ε_row, hε_row, hRow⟩ :=
    ids_case3_row_bound hτ hα₀_pos hα₀ hα₁ hγ hCrow_pos
  obtain ⟨ε_green, hε_green, hGreen⟩ :=
    ids_green_zero_lt_half_inv_eta hτ hα₀ hγ hCgreen_pos
  obtain ⟨ε_cnt, hε_cnt, hCnt⟩ :=
    ids_eigenvalue_count_bound (d := d) (hdα₀.trans hα₀) hγ hCcount_pos
  let c_eta : ℝ := min (η_v / 4) (1 / 2)
  have hc_eta_pos : 0 < c_eta := lt_min (by positivity) (by norm_num)
  let ε_eta : ℝ := γ ^ (29 : ℕ) * c_eta ^ ((135 : ℝ) / 16)
  have hε_eta : 0 < ε_eta := mul_pos (pow_pos hγ 29) (Real.rpow_pos_of_pos hc_eta_pos _)
  let ε_off : ℝ := 1 / (2 * η_v⁻¹ * max W_norm 1)
  have hε_off : 0 < ε_off := by
    have hW1 : 0 < max W_norm 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    positivity
  refine ⟨min (min ε_ge ε_s23) (min (min ε_row ε_green) (min ε_cnt (min ε_eta ε_off))),
    by positivity, ?_⟩
  intro ω φ ε ε₀ hω hφ hW hε₀ hle hε μ hμ_lo hμ_hi η hη_pos hη_lt
  have hγ1 : γ ≤ 1 := (gamma_le_half_of_isDiophantine hd hω).trans (by norm_num)
  have hle_ge : ε₀ ≤ ε_ge := (hle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hle_s23 : ε₀ ≤ ε_s23 := (hle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hle_row : ε₀ ≤ ε_row := ((hle.trans (min_le_right _ _)).trans (min_le_left _ _)).trans
    (min_le_left _ _)
  have hle_green : ε₀ ≤ ε_green := ((hle.trans (min_le_right _ _)).trans (min_le_left _ _)).trans
    (min_le_right _ _)
  have hle_cnt : ε₀ ≤ ε_cnt := ((hle.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
    (min_le_left _ _)
  have hle_eta : ε₀ ≤ ε_eta := (((hle.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_left _ _)
  have hle_off : ε₀ ≤ ε_off := (((hle.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_right _ _)
  have hb := hS23 ε₀ hε₀ hle_s23 hγ1
  have hδ0 : deltaSeq γ ε₀ 0 < γ := hb.δ0_lt.trans_le (min_le_left _ _)
  have hden_pos : 0 < 2 * α₁ + 3097 * τ := by linarith
  have hμ_pos : 0 < μ := lt_of_lt_of_le (div_pos (by positivity) hden_pos) hμ_lo
  have hδ1_eq : deltaSeq γ ε₀ 1 = ε₀ / γ ^ (29 : ℕ) := by
    have hε₀_pow : (deltaSeq γ ε₀ 0) ^ (30 : ℕ) = ε₀ := by
      rw [deltaSeq_zero, ← Real.rpow_natCast, ← Real.rpow_mul hε₀.le]; norm_num
    rw [deltaSeq_succ, div_pow, hε₀_pow,
      show (γ ^ (30 : ℕ)) = γ * γ ^ (29 : ℕ) by rw [← pow_succ']]
    field_simp [hγ.ne']
  have hδ1_16 : (deltaSeq γ ε₀ 1) ^ ((16 : ℝ) / 135) ≤ c_eta := by
    have h1 : deltaSeq γ ε₀ 1 ≤ c_eta ^ ((135 : ℝ) / 16) := by
      rw [hδ1_eq, div_le_iff₀ (pow_pos hγ 29), mul_comm]; exact hle_eta
    calc (deltaSeq γ ε₀ 1) ^ ((16 : ℝ) / 135)
        ≤ (c_eta ^ ((135 : ℝ) / 16)) ^ ((16 : ℝ) / 135) :=
          Real.rpow_le_rpow (deltaSeq_pos hγ hε₀ 1).le h1 (by positivity)
      _ = c_eta := by rw [← Real.rpow_mul hc_eta_pos.le]; norm_num
  have hδ1_lt1 : deltaSeq γ ε₀ 1 < 1 := deltaSeq_lt_one hγ hγ1 hε₀ hδ0 1
  have hη_v4 : η < η_v / 4 := by
    have hexp : (16 : ℝ) / 135 ≤ 17 / (135 * μ) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    have hpow : (deltaSeq γ ε₀ 1) ^ ((17 : ℝ) / (135 * μ)) ≤
        (deltaSeq γ ε₀ 1) ^ ((16 : ℝ) / 135) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ (deltaSeq_pos hγ hε₀ 1)).mpr
        hδ1_lt1.le) hexp
      rwa [Real.inv_rpow (deltaSeq_pos hγ hε₀ 1).le, Real.inv_rpow (deltaSeq_pos hγ hε₀ 1).le,
        inv_le_inv₀ (Real.rpow_pos_of_pos (deltaSeq_pos hγ hε₀ 1) _)
          (Real.rpow_pos_of_pos (deltaSeq_pos hγ hε₀ 1) _)] at h1
    exact hη_lt.trans_le (hpow.trans (hδ1_16.trans (min_le_left _ _)))
  obtain ⟨s, hs_lo, hs_hi⟩ := exists_ids_scale_of_lt hγ hε₀ hδ0 hμ_pos hη_pos hη_lt
  have hδs1_16 : (deltaSeq γ ε₀ (s + 1)) ^ ((16 : ℝ) / 135) ≤ 1 / 2 :=
    (Real.rpow_le_rpow (deltaSeq_pos hγ hε₀ (s + 1)).le
      (deltaSeq_antitone hγ hε₀ hδ0 (show 1 ≤ s + 1 by omega)) (by positivity)).trans
      (hδ1_16.trans (min_le_right _ _))
  let M_bdy : ℕ := 50 * (scaleN τ γ ε₀ (s + 1)) ^ 5
  let M_ctr : ℕ := 53 * (scaleN τ γ ε₀ (s + 1)) ^ 5
  obtain ⟨N₁, hN₁⟩ := exists_boundary_shell_threshold d M_bdy
    (show 0 < (1 / 2) * η ^ ((1 : ℝ) / 2 - μ) by positivity)
  obtain ⟨N_weyl, hWeyl⟩ := uniform_weyl_shifted_count_le hd hγ hω
    (show 0 < η ^ ((1 : ℝ) / 2 - μ / 2) by positivity)
  refine ⟨max N₁ (max N_weyl M_ctr), fun N hN θ E ↦ ?_⟩
  by_cases hE_strip : ∃ θ₀ ∈ complexStrip (R / 2), v θ₀ = (E : ℂ)
  · obtain ⟨θ₀, hθ₀, hE0⟩ := hE_strip
    obtain ⟨H, hH0, hP, _, _, _⟩ := hGE hω hφ hW hε₀ hle_ge hε hθ₀ hE0.symm
    obtain ⟨Λtilde, hsub, hnear, hclosed⟩ := exists_nested_enlargement hτ hγ hε₀ hδ0 hb.N_grow
      (s + 1) (fun t ht ↦ (hP t (Finset.mem_Icc.mp ht).1).propA) θ (latticeBoxFinset (d := d) N)
    let P_Λ : Finset (Fin d → ℝ) :=
      ((Λtilde ×ˢ H.Btilde_tpl (s + 1)).image fun p ↦ intToReal p.1 - p.2).filter fun k ↦
        k ∈ H.P_set θ (s + 1) ∧ omegaTildeBlock H (s + 1) k ⊆ Λtilde
    have hP_Λ : ∀ k, k ∈ P_Λ ↔ k ∈ H.P_set θ (s + 1) ∧ omegaTildeBlock H (s + 1) k ⊆ Λtilde := by
      intro k; simp only [P_Λ, Finset.mem_filter]
      refine ⟨And.right, fun ⟨hkP, hsub_k⟩ ↦ ⟨?_, hkP, hsub_k⟩⟩
      obtain ⟨y, hy⟩ := omegaTildeBlock_nonempty_of_propAC
        (Or.inr ⟨(hP (s + 1) (by omega)).propA, (hP (s + 1) (by omega)).propC⟩) hkP
      rw [Finset.mem_image]
      refine ⟨(y, intToReal y - k), Finset.mem_product.mpr ⟨hsub_k hy, mem_omegaTildeBlock.mp hy⟩,
        sub_sub_cancel (intToReal y) k⟩
    let 𝒦 := P_Λ.filter fun k ↦
      min (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq (s + 1)))
        (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq (s + 1))) <
        η ^ ((1 : ℝ) / 2 - μ / 2)
    let Λ'' := Λtilde \ 𝒦.biUnion (omegaBlock H (s + 1))
    have hRow_s := hRow ε₀ hε₀ hle_row s
    have hRow_pair := hRow_s.2 μ η hμ_lo hμ_hi hs_lo
    have hGreen_s := hGreen ε₀ hε₀ hle_green s μ η hμ_pos hη_pos hs_hi
    have hCnt_s := (hCnt ε₀ hε₀ hle_cnt s μ η hμ_pos hη_pos hs_hi).2
    obtain ⟨hinv, hg0⟩ := ids_in_strip_greenOp_lt hv hd hτ hdα₀ hα₀ hα₁ hγ hγ1 hκ₁ hW0
      hω hW hε₀ hb hε hθ₀ hE0.symm hH0 hP hμ_lo hμ_hi hη_pos hs_lo hs_hi hδs1_16
      ⟨hRow_s.1, hRow_pair.2⟩ (hGreen_s.1.trans hGreen_s.2) hclosed hP_Λ
    have hRatio := ids_in_strip_ratio_le hτ hγ hε₀ hδ0 hb.N_grow hη_pos
      (hP (s + 1) (by omega)).propA (hP (s + 1) (by omega)).propC hCnt_s
      (hN₁ N (le_trans (le_max_left _ _) hN))
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
      hWeyl hnear hP_Λ
    exact ⟨Λtilde, Λ'', hsub, Finset.sdiff_subset, hinv, hg0, hRatio⟩
  · have hsmall : ‖ε‖ * η_v⁻¹ * W_norm ≤ 1 / 2 := by
      have hW_le : W_norm ≤ max W_norm 1 := le_max_left _ _
      have hW1 : 0 < max W_norm 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have h1 : ‖ε‖ * η_v⁻¹ * W_norm ≤ ε_off * η_v⁻¹ * max W_norm 1 := by
        gcongr; exact hε.trans hle_off
      refine h1.trans_eq ?_
      dsimp only [ε_off]
      have hηv0 : η_v ≠ 0 := hη_v.ne'
      have hW10 : max W_norm 1 ≠ 0 := hW1.ne'
      field_simp [hηv0, hW10]
    obtain ⟨hinv, _, hg0⟩ := ids_off_strip_greenOp_lt hv (by linarith) hη_v hStrip hW hsmall
      hE_strip θ (latticeBoxFinset (d := d) N)
    refine ⟨latticeBoxFinset (d := d) N, latticeBoxFinset (d := d) N, Finset.Subset.rfl,
      Finset.Subset.rfl, hinv, hg0 η hη_pos hη_v4, ?_⟩
    simp only [Finset.sdiff_self, Finset.card_empty, add_zero, Nat.cast_zero, zero_div]
    exact Real.rpow_nonneg hη_pos.le _

end RatioBoundAndMain

/-! ### 2. Main IDS Regularity Theorem (Theorem 1.4 / `\ref{tids}`) -/

section TheoremTids

variable {d : ℕ}

/-- **Theorem 1.4 (`\ref{tids}`)**: Finite-volume uniform `(1/2 - μ)`-oscillation bound, existence
and phase independence of the infinite-volume integrated density of states, and global
`(1/2 - μ)`-Hölder continuity of the IDS for `d`-dimensional quasi-periodic operators with
cosine-type potential `v ∈ mathscr{V}_R`, Diophantine frequency `ω ∈ DC_{τ, γ}`, and self-adjoint
small long-range hopping `ε W_φ`. -/
theorem theorem_tids {R κ₁ κ₂ τ γ α₀ α₁ W_norm : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hd : 1 ≤ d)
    (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ) (hα₁ : 2200 * τ < α₁)
    (hγ : 0 < γ) (hW0 : 0 ≤ W_norm) :
    ∃ ε_bound > 0, ∀ {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε : ℂ} {ε₀ : ℝ},
      IsDiophantine τ γ ω →
      (∑' m : Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤ →
      sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm →
      0 < ε₀ → ε₀ ≤ ε_bound → ‖ε‖ ≤ ε₀ →
      (∀ θ : ℝ, IsSelfAdjoint (qpHamiltonian v ω φ ε (θ : ℂ))) →
      ∀ {μ : ℝ}, 3400 * τ / (2 * α₁ + 3097 * τ) ≤ μ → ∀ (hμ_hi : μ < 1 / 2),
      let η₀ : ℝ := (deltaSeq γ ε₀ 1) ^ ((17 : ℝ) / (135 * μ))
      0 < η₀ ∧
      (∀ η ∈ Set.Ioo (0 : ℝ) η₀, ∃ N₀ : ℕ, ∀ N ≥ N₀,
        (∀ θ E : ℝ,
          finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε θ (E + η) -
            finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε θ (E - η) ≤
            η ^ ((1 : ℝ) / 2 - μ)) ∧
        sSup (Set.range fun p : ℝ × ℝ ↦
          finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε p.1 (p.2 + η) -
            finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε p.1 (p.2 - η)) ≤
          η ^ ((1 : ℝ) / 2 - μ)) ∧
      (∀ E θ : ℝ,
        Filter.Tendsto
          (fun N : ℕ ↦ finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε θ E)
          Filter.atTop (nhds (integratedDensityOfStates (d := d) v ω φ ε E))) ∧
      (Monotone (integratedDensityOfStates (d := d) v ω φ ε) ∧
        (∀ E₁ E₂ : ℝ, |E₁ - E₂| < 2 * η₀ →
          |integratedDensityOfStates (d := d) v ω φ ε E₁ -
            integratedDensityOfStates (d := d) v ω φ ε E₂| ≤
            |E₁ - E₂| ^ ((1 : ℝ) / 2 - μ)) ∧
        HolderWith (⟨max 1 (η₀ ^ (-((1 : ℝ) / 2 - μ))), by positivity⟩ : ℝ≥0)
          (⟨(1 : ℝ) / 2 - μ, sub_nonneg.mpr hμ_hi.le⟩ : ℝ≥0)
          (integratedDensityOfStates (d := d) v ω φ ε)) := by
  obtain ⟨ε_bound, hε_bound, hUnif⟩ :=
    ids_finite_gluing_uniform (d := d) hv hd hdα₀ hα₀ hα₁ hγ hW0
  rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨hR, _, _, hper, _, _⟩
  have hcont : ContinuousOn v (complexStrip 0) :=
    hv.continuousOn.mono fun z hz ↦ by
      rw [mem_complexStrip] at hz ⊢
      linarith
  refine ⟨ε_bound, hε_bound, ?_⟩
  intro ω φ ε ε₀ hω hφ hW hε₀ hle hε hSA μ hμ_lo hμ_hi
  dsimp only
  let η₀ : ℝ := (deltaSeq γ ε₀ 1) ^ ((17 : ℝ) / (135 * μ))
  have hη₀ : 0 < η₀ := Real.rpow_pos_of_pos (deltaSeq_pos hγ hε₀ 1) _
  have hOsc : ∀ η ∈ Set.Ioo (0 : ℝ) η₀, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ θ E : ℝ,
      finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε θ (E + η) -
        finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε θ (E - η) ≤
        η ^ ((1 : ℝ) / 2 - μ) := by
    intro η hη
    obtain ⟨N₀, hN₀⟩ := hUnif hω hφ hW hε₀ hle hε hμ_lo hμ_hi hη.1 hη.2
    refine ⟨N₀, fun N hN θ E ↦ ?_⟩
    obtain ⟨Λtilde, Λ'', hsub, h''sub, hinv, hg0, hratio⟩ := hN₀ N hN θ E
    have hΛne : (latticeBoxFinset (d := d) N).Nonempty := by
      rw [← Finset.card_pos, card_latticeBoxFinset]; positivity
    exact (finiteVolumeIDS_oscillation_le_of_greenOp hΛne hsub h''sub hη.1 (hSA θ) hinv hg0).trans
      hratio
  have hFin : ∀ η ∈ Set.Ioo (0 : ℝ) η₀, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (∀ θ E : ℝ,
        finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε θ (E + η) -
          finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε θ (E - η) ≤
          η ^ ((1 : ℝ) / 2 - μ)) ∧
      sSup (Set.range fun p : ℝ × ℝ ↦
        finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε p.1 (p.2 + η) -
          finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε p.1 (p.2 - η)) ≤
        η ^ ((1 : ℝ) / 2 - μ) := by
    intro η hη
    obtain ⟨N₀, hN₀⟩ := hOsc η hη
    refine ⟨N₀, fun N hN ↦ ⟨hN₀ N hN, ?_⟩⟩
    exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨⟨θ, E⟩, rfl⟩; exact hN₀ N hN θ E)
  have hConv : ∀ E θ : ℝ,
      Filter.Tendsto
        (fun N : ℕ ↦ finiteVolumeIDS (latticeBoxFinset (d := d) N) v ω φ ε θ E)
        Filter.atTop (nhds (integratedDensityOfStates (d := d) v ω φ ε E)) :=
    fun E θ ↦ (tendsto_finiteVolumeIDS_atTop hd hγ hμ_hi hη₀ hω hper hcont hφ hSA hOsc E).1 θ
  obtain ⟨_, hmono, hlocal, hholder⟩ :=
    integratedDensityOfStates_holderWith hd hγ hμ_hi hη₀ hω hper hcont hφ hSA hOsc
  exact ⟨hη₀, hFin, hConv, hmono, hlocal, hholder⟩

end TheoremTids

end Papers.arxiv_2408_01913
