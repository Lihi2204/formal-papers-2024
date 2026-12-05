module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuxiao Liu, Xiao Zhang, "Spherically
   symmetric Einstein-scalar-field equations for slowly particle-like decaying null infinity",
   arXiv:2404.19493 (v1), https://arxiv.org/abs/2404.19493. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.19493/README.md.
-/

public import Papers.arxiv_2404_19493.BondiGeodesicBounds
public import Papers.arxiv_2404_19493.RadialAxisAnalysis
import Papers.arxiv_2404_19493.RadialAxisStep
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Global Reflected Continuation of Radial Timelike Bondi–Sachs Geodesics

Assembles the single-step extension `radial_timelike_axis_step` via `Nat.rec` and `Nat.find` to
construct the global future causal continuation `radial_global_axis_continuation` across isolated
`r = 0` crossings for outgoing radial timelike Bondi–Sachs geodesics, inside
`Papers.«arxiv-2404.19493»`.

## Main declarations

- `radial_global_axis_continuation`

## Source correspondence

Supports Section 1 (`\eqref{me}`) and Section 3 (lines 856–861, future causal geodesic
completeness in Theorem `\ref{M}`) of Chuxiao Liu and Xiao Zhang, *Spherically symmetric
Einstein-scalar-field equations for slowly particle-like decaying null infinity*,
`sesf-lz241221-final.tex` (`arXiv:2404.19493v1`, `CC0 1.0`).
All results hold under standard Lean axioms.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_19493

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Matrix NNReal

/-! ### Local pasting helper for `IsBondiGeodesicOn` -/

private lemma isBondiGeodesicOn_of_locally_eq {g q : ℝ → ℝ → ℝ} {γ : ℝ → Fin 4 → ℝ} {J : Set ℝ}
    (hloc : ∀ s ∈ J, ∃ (U : Set ℝ) (α : ℝ → Fin 4 → ℝ),
      IsOpen U ∧ s ∈ U ∧ EqOn γ α U ∧ IsBondiGeodesicOn g q α U) :
    IsBondiGeodesicOn g q γ J ∧
      ∀ s ∈ J, ∃ α : ℝ → Fin 4 → ℝ, γ s = α s ∧ deriv γ s = deriv α s := by
  rw [isBondiGeodesicOn_iff]
  have hpoint : ∀ s ∈ J,
      γ s 1 ≠ 0 ∧ (Real.sin (γ s 2) = 0 → deriv γ s 3 = 0) ∧
        (DifferentiableAt ℝ γ s ∧ DifferentiableAt ℝ (deriv γ) s) ∧
        (∀ lam : Fin 4, deriv (deriv γ) s lam + ∑ mu : Fin 4, ∑ nu : Fin 4,
          bondiChristoffel g q (γ s) lam mu nu * deriv γ s mu * deriv γ s nu = 0) ∧
        (∃ α : ℝ → Fin 4 → ℝ, γ s = α s ∧ deriv γ s = deriv α s) := by
    intro s hs
    obtain ⟨U, α, hU, hsU, hEq, hα⟩ := hloc s hs
    obtain ⟨hr_ne, hpole, hdiff, hgeo⟩ := (isBondiGeodesicOn_iff g q α U).mp hα
    have hnh : U ∈ 𝓝 s := hU.mem_nhds hsU
    have hev : γ =ᶠ[𝓝 s] α := eventually_of_mem hnh hEq
    have hdeq : deriv γ =ᶠ[𝓝 s] deriv α := by
      filter_upwards [hnh] with t ht
      exact Filter.EventuallyEq.deriv_eq (eventually_of_mem (hU.mem_nhds ht) hEq)
    have hγ_s : γ s = α s := hEq hsU
    have hd_s : deriv γ s = deriv α s := hev.deriv_eq
    have hdd_s : deriv (deriv γ) s = deriv (deriv α) s := hdeq.deriv_eq
    refine ⟨hγ_s ▸ hr_ne s hsU, fun hsin ↦ ?_,
      ⟨hev.differentiableAt_iff.mpr (hdiff s hsU).1,
        hdeq.differentiableAt_iff.mpr (hdiff s hsU).2⟩,
      fun lam ↦ ?_, α, hγ_s, hd_s⟩
    · rw [hd_s]; exact hpole s hsU (by rwa [← hγ_s])
    · rw [hdd_s, hd_s, hγ_s]; exact hgeo s hsU lam
  exact ⟨⟨fun s hs ↦ (hpoint s hs).1, fun s hs ↦ (hpoint s hs).2.1,
    fun s hs ↦ (hpoint s hs).2.2.1, fun s hs ↦ (hpoint s hs).2.2.2.1⟩,
    fun s hs ↦ (hpoint s hs).2.2.2.2⟩

/-! ### Encapsulated bounce sequence construction via `Nat.rec` -/

private lemma radial_axis_sequence_exists {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (hsol : IsReducedESFSolution h)
    {u₀ : ℝ} (hu₀ : 0 ≤ u₀) {θ₀ ψ₀ s₀ : ℝ} {v_out₀ : Fin 4 → ℝ}
    (hE0 : bondiQuadraticForm (metricG h) (metricQ h) ![u₀, 0, θ₀, ψ₀] v_out₀ < 0)
    (hv0 : 0 < v_out₀ 0) (hv1 : 0 < v_out₀ 1) (hv2 : v_out₀ 2 = 0) (hv3 : v_out₀ 3 = 0) :
    ∃ (Δ_min : ℝ) (t_n u_n : ℕ → ℝ) (v_n : ℕ → Fin 4 → ℝ) (esc_n hit_n : ℕ → Bool)
      (Δ_n unext_n : ℕ → ℝ) (vin_n vout_n : ℕ → Fin 4 → ℝ) (α_n : ℕ → ℝ → Fin 4 → ℝ),
      0 < Δ_min ∧
      t_n 0 = s₀ ∧ u_n 0 = u₀ ∧ v_n 0 = v_out₀ ∧ esc_n 0 = false ∧
      (∀ n : ℕ, esc_n n = false →
        0 ≤ u_n n ∧ 0 < v_n n 0 ∧ 0 < v_n n 1 ∧ v_n n 2 = 0 ∧ v_n n 3 = 0 ∧
        bondiQuadraticForm (metricG h) (metricQ h) ![u_n n, 0, θ₀, ψ₀] (v_n n) < 0) ∧
      (∀ n : ℕ, esc_n n = false →
        α_n n 0 = ![u_n n, 0, θ₀, ψ₀] ∧
        HasDerivAt (α_n n) (v_n n) 0 ∧
        Tendsto (deriv (α_n n)) (𝓝[>] 0) (𝓝 (v_n n)) ∧
        ContinuousOn (α_n n) (Ici 0) ∧
        (∀ s ≥ 0, α_n n s 2 = θ₀ ∧ α_n n s 3 = ψ₀) ∧
        (hit_n n = false →
          IsBondiGeodesicOn (metricG h) (metricQ h) (α_n n) (Ioi 0) ∧
          MonotoneOn (fun s ↦ α_n n s 0) (Ici 0) ∧
          ∀ s > 0, 0 ≤ α_n n s 0 ∧ 0 < α_n n s 1 ∧
            IsFutureCausalBondiVec (metricG h) (metricQ h) (α_n n s) (deriv (α_n n) s)) ∧
        (hit_n n = true →
          Δ_min < Δ_n n ∧
          IsBondiGeodesicOn (metricG h) (metricQ h) (α_n n) (Ioo 0 (Δ_n n)) ∧
          MonotoneOn (fun s ↦ α_n n s 0) (Icc 0 (Δ_n n)) ∧
          (∀ s ∈ Ioo 0 (Δ_n n), 0 ≤ α_n n s 0 ∧ 0 < α_n n s 1 ∧
            IsFutureCausalBondiVec (metricG h) (metricQ h) (α_n n s) (deriv (α_n n) s)) ∧
          α_n n (Δ_n n) = ![unext_n n, 0, θ₀, ψ₀] ∧
          HasDerivAt (α_n n) (vin_n n) (Δ_n n) ∧
          Tendsto (deriv (α_n n)) (𝓝[<] Δ_n n) (𝓝 (vin_n n)) ∧
          vin_n n 1 < 0 ∧ vin_n n 2 = 0 ∧ vin_n n 3 = 0 ∧
          vout_n n = transmitAxisVel (metricG h) (unext_n n) (vin_n n))) ∧
      (∀ n : ℕ, esc_n n = false → hit_n n = true →
        esc_n (n + 1) = false ∧ t_n (n + 1) = t_n n + Δ_n n ∧
          u_n (n + 1) = unext_n n ∧ v_n (n + 1) = vout_n n) ∧
      (∀ n : ℕ, esc_n n = false → hit_n n = false → esc_n (n + 1) = true) ∧
      (∀ n : ℕ, esc_n n = true → esc_n (n + 1) = true) := by
  classical
  set g := metricG h; set q := metricQ h; set k := metricLowerBound ε h
  have hk_pos : 0 < k := metricLowerBound_pos ε h
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁
  have hx0 : 0 ≤ xNorm ε h := xNorm_nonneg ε h
  have hCK_nn : 0 ≤ geoCK ε h := by rw [geoCK_def, geoCgu_def, geoCΔ_def]; positivity
  let E₀ := bondiQuadraticForm g q ![u₀, 0, θ₀, ψ₀] v_out₀
  let K_top := g u₀ 0 * (q u₀ 0 * v_out₀ 0 + v_out₀ 1) *
    Real.exp ((geoCK ε h / (2 * ε)) * (1 + u₀) ^ (-(2 * ε)))
  have hg0_pos := metricG_pos h u₀ 0
  have hq0_pos := hk_pos.trans_le (metricG_and_metricQ_bounds hε₀ hε₁ hh hu₀ le_rfl).2.2.1
  have hKtop : 0 < K_top := mul_pos (mul_pos hg0_pos (add_pos (mul_pos hq0_pos hv0) hv1))
    (Real.exp_pos _)
  have hvalid0 : ValidAxisState ε h θ₀ ψ₀ E₀ K_top u₀ v_out₀ :=
    (validAxisState_iff _ _ _ _ _ _ _ _).mpr ⟨hu₀, hv0, hv1, hv2, hv3, rfl, le_rfl⟩
  let V0_bd := (2 / k ^ 2) * K_top
  let V1_bd := (1 / k + 2 / k ^ 2) * K_top
  let V_max := 2 * max V0_bd V1_bd + 2
  have hV_nn : 0 ≤ V_max := by dsimp [V_max, V0_bd, V1_bd]; positivity
  let A := Classical.choose (radial_r_second_deriv_bound hε₀ hε₁ hh hsol hV_nn)
  have hA_spec := Classical.choose_spec (radial_r_second_deriv_bound hε₀ hε₁ hh hsol hV_nn)
  have hA : 0 ≤ A := hA_spec.1
  let B := Classical.choose hA_spec.2
  have hB_spec := Classical.choose_spec hA_spec.2
  have hB : 0 ≤ B := hB_spec.1
  have hacc : ∀ {J : Set ℝ} {γ : ℝ → Fin 4 → ℝ},
      IsBondiGeodesicOn g q γ J →
      ∀ s ∈ J, 0 ≤ γ s 0 → 0 < γ s 1 →
      |deriv γ s 0| ≤ V_max → |deriv γ s 1| ≤ V_max →
      deriv γ s 2 = 0 → deriv γ s 3 = 0 →
      |deriv (deriv γ) s 1| ≤ A * γ s 1 + B * |deriv γ s 1| :=
    fun hγ s hs hu hr h0 h1 h2 h3 ↦ hB_spec.2 hγ s hs hu hr h0 h1 h2 h3
  let Δ_min := min (1 / (2 * B + 1)) (1 / Real.sqrt (2 * A + 1))
  have hΔ_min_pos : 0 < Δ_min :=
    lt_min (div_pos one_pos (by positivity)) (div_pos one_pos (Real.sqrt_pos.mpr (by positivity)))
  let StepPkg := (ℝ → Fin 4 → ℝ) × Bool × ℝ × ℝ × (Fin 4 → ℝ) × (Fin 4 → ℝ)
  let dummyPkg : StepPkg := (fun _ ↦ 0, false, 0, 0, 0, 0)
  let mkStep : ℝ → (Fin 4 → ℝ) → StepPkg := fun u v ↦
    if hv : ValidAxisState ε h θ₀ ψ₀ E₀ K_top u v then
      let s1 := radial_timelike_axis_step hε₀ hε₁ hh hsol hE0 hKtop hA hB hacc hv
      let α := Classical.choose s1
      let s2 := Classical.choose_spec s1
      let did_hit := Classical.choose s2
      let s3 := Classical.choose_spec s2
      let Δ := Classical.choose s3
      let s4 := Classical.choose_spec s3
      let u_next := Classical.choose s4
      let s5 := Classical.choose_spec s4
      let v_in := Classical.choose s5
      let v_out := Classical.choose (Classical.choose_spec s5)
      (α, did_hit, Δ, u_next, v_in, v_out)
    else dummyPkg
  let seq : ℕ → ℝ × ℝ × (Fin 4 → ℝ) × Bool := Nat.rec (s₀, u₀, v_out₀, false) fun _ st ↦
    if st.2.2.2 then st
    else
      let pkg := mkStep st.2.1 st.2.2.1
      if pkg.2.1 then (st.1 + pkg.2.2.1, pkg.2.2.2.1, pkg.2.2.2.2.2, false)
      else (st.1, st.2.1, st.2.2.1, true)
  have hseq_succ : ∀ n : ℕ, seq (n + 1) =
      if (seq n).2.2.2 then seq n
      else if (mkStep (seq n).2.1 (seq n).2.2.1).2.1 then
        ((seq n).1 + (mkStep (seq n).2.1 (seq n).2.2.1).2.2.1,
          (mkStep (seq n).2.1 (seq n).2.2.1).2.2.2.1,
          (mkStep (seq n).2.1 (seq n).2.2.1).2.2.2.2.2, false)
      else ((seq n).1, (seq n).2.1, (seq n).2.2.1, true) := fun _ ↦ rfl
  let t_n : ℕ → ℝ := fun n ↦ (seq n).1
  let u_n : ℕ → ℝ := fun n ↦ (seq n).2.1
  let v_n : ℕ → Fin 4 → ℝ := fun n ↦ (seq n).2.2.1
  let esc_n : ℕ → Bool := fun n ↦ (seq n).2.2.2
  have hseq_valid : ∀ n : ℕ, esc_n n = false →
      ValidAxisState ε h θ₀ ψ₀ E₀ K_top (u_n n) (v_n n) := by
    intro n
    induction n with
    | zero => intro _; exact hvalid0
    | succ n ih =>
      intro hesc
      by_cases hn_esc : esc_n n = true
      · exfalso
        dsimp only [esc_n] at hn_esc hesc
        have hseq_eq : seq (n + 1) = seq n := by
          rw [hseq_succ n]; simp only [hn_esc, ↓reduceIte]
        rw [hseq_eq, hn_esc] at hesc
        cases hesc
      · have hn_false : esc_n n = false := Bool.eq_false_iff.mpr hn_esc
        have hval_n := ih hn_false
        dsimp only [esc_n, u_n, v_n] at *
        have hstep_def : seq (n + 1) = if (mkStep (seq n).2.1 (seq n).2.2.1).2.1 then
            ((seq n).1 + (mkStep (seq n).2.1 (seq n).2.2.1).2.2.1,
              (mkStep (seq n).2.1 (seq n).2.2.1).2.2.2.1,
              (mkStep (seq n).2.1 (seq n).2.2.1).2.2.2.2.2, false)
          else ((seq n).1, (seq n).2.1, (seq n).2.2.1, true) := by
          rw [hseq_succ n]; simp only [hn_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hhit : (mkStep (seq n).2.1 (seq n).2.2.1).2.1 = true
        · rw [hstep_def]; simp only [hhit, ↓reduceIte]
          have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
            (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
              (radial_timelike_axis_step hε₀ hε₁ hh hsol hE0 hKtop hA hB hacc hval_n))))))
          dsimp only [mkStep] at hhit ⊢
          simp only [hval_n, ↓reduceDIte] at hhit ⊢
          exact (hspec.2.2.2.2.2.2 hhit).2.2.2.2.2.2.2.2.2.2.2
        · exfalso
          rw [hstep_def] at hesc
          simp only [hhit, Bool.false_eq_true, ↓reduceIte] at hesc
          cases hesc
  let α_n : ℕ → ℝ → Fin 4 → ℝ := fun n ↦ (mkStep (u_n n) (v_n n)).1
  let hit_n : ℕ → Bool := fun n ↦ (mkStep (u_n n) (v_n n)).2.1
  let Δ_n : ℕ → ℝ := fun n ↦ (mkStep (u_n n) (v_n n)).2.2.1
  let unext_n : ℕ → ℝ := fun n ↦ (mkStep (u_n n) (v_n n)).2.2.2.1
  let vin_n : ℕ → Fin 4 → ℝ := fun n ↦ (mkStep (u_n n) (v_n n)).2.2.2.2.1
  let vout_n : ℕ → Fin 4 → ℝ := fun n ↦ (mkStep (u_n n) (v_n n)).2.2.2.2.2
  refine ⟨Δ_min, t_n, u_n, v_n, esc_n, hit_n, Δ_n, unext_n, vin_n, vout_n, α_n,
    hΔ_min_pos, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hesc
    obtain ⟨hu, hv0n, hv1n, hv2n, hv3n, hEn, _⟩ := (validAxisState_iff _ _ _ _ _ _ _ _).mp
      (hseq_valid n hesc)
    exact ⟨hu, hv0n, hv1n, hv2n, hv3n, hEn ▸ hE0⟩
  · intro n hesc
    have hv := hseq_valid n hesc
    have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (radial_timelike_axis_step hε₀ hε₁ hh hsol hE0 hKtop hA hB hacc hv))))))
    dsimp only [α_n, hit_n, Δ_n, unext_n, vin_n, vout_n, mkStep]
    simp only [hv, ↓reduceDIte]
    refine ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, fun hh_t ↦ ?_⟩
    have ht := hsp.2.2.2.2.2.2 hh_t
    exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1,
      ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.1,
      ht.2.2.2.2.2.2.2.2.2.2.1⟩
  · intro n hesc hh_t
    dsimp only [esc_n, hit_n, Δ_n, unext_n, vout_n, t_n, u_n, v_n] at hesc hh_t ⊢
    have hstep : seq (n + 1) = ((seq n).1 + (mkStep (seq n).2.1 (seq n).2.2.1).2.2.1,
        (mkStep (seq n).2.1 (seq n).2.2.1).2.2.2.1,
        (mkStep (seq n).2.1 (seq n).2.2.1).2.2.2.2.2, false) := by
      rw [hseq_succ n]; simp [hesc, hh_t]
    simp [hstep]
  · intro n hesc hh_f
    dsimp only [esc_n, hit_n, u_n, v_n] at hesc hh_f ⊢
    rw [hseq_succ n]; simp [hesc, hh_f]
  · intro n hesc
    dsimp only [esc_n] at hesc ⊢
    rw [hseq_succ n]; simp [hesc]

/-! ### Piecewise assembly from opaque bounce sequence via `Nat.find` -/

private lemma radial_axis_seg_index_exists {Δ_min s₀ : ℝ} (hΔ_min_pos : 0 < Δ_min)
    {t_n : ℕ → ℝ} {esc_n hit_n : ℕ → Bool} {Δ_n : ℕ → ℝ}
    (ht0 : t_n 0 = s₀) (hesc0 : esc_n 0 = false)
    (hΔ_min_hit : ∀ n : ℕ, esc_n n = false → hit_n n = true → Δ_min < Δ_n n)
    (hnext_hit : ∀ n : ℕ, esc_n n = false → hit_n n = true →
      esc_n (n + 1) = false ∧ t_n (n + 1) = t_n n + Δ_n n) :
    ∃ segIdx : ℝ → ℕ,
      (∀ (s : ℝ) (k : ℕ), k < segIdx s →
        esc_n k = false ∧ hit_n k = true ∧ t_n (k + 1) ≤ s) ∧
      (∀ {s : ℝ}, s₀ ≤ s →
        let n := segIdx s
        esc_n n = false ∧ t_n n ≤ s ∧ (hit_n n = false ∨ s < t_n (n + 1))) ∧
      (∀ {n : ℕ} {s : ℝ},
        (∀ k < n, esc_n k = false ∧ hit_n k = true) → t_n n ≤ s →
        (hit_n n = false ∨ s < t_n (n + 1)) → segIdx s = n) := by
  classical
  have ht_lb : ∀ n : ℕ, (∀ k < n, esc_n k = false ∧ hit_n k = true) →
      esc_n n = false ∧ s₀ + (n : ℝ) * Δ_min ≤ t_n n := by
    intro n
    induction n with
    | zero => intro _; exact ⟨hesc0, by simp [ht0]⟩
    | succ n ih =>
      intro hk
      have ih' := ih fun k hk_n ↦ hk k (Nat.lt_succ_of_lt hk_n)
      have hn := hk n (Nat.lt_succ_self n)
      have hnx := hnext_hit n hn.1 hn.2
      have hΔ := hΔ_min_hit n hn.1 hn.2
      refine ⟨hnx.1, ?_⟩
      rw [hnx.2, Nat.cast_succ]
      linarith [ih'.2, hΔ]
  let P : ℝ → ℕ → Prop := fun s n ↦ (esc_n n = false ∧ hit_n n = false) ∨ s < t_n (n + 1)
  have hP_ex : ∀ s : ℝ, ∃ n : ℕ, P s n := by
    intro s
    by_cases h_inf : ∀ n : ℕ, esc_n n = false ∧ hit_n n = true
    · obtain ⟨N, hN⟩ := exists_nat_gt ((s - s₀) / Δ_min)
      refine ⟨N, Or.inr ?_⟩
      have hlb := (ht_lb (N + 1) fun k _ ↦ h_inf k).2
      have hlt : s < s₀ + ((N + 1 : ℕ) : ℝ) * Δ_min := by
        have h1 : s - s₀ < (N : ℝ) * Δ_min := (div_lt_iff₀ hΔ_min_pos).mp hN
        have h2 : (N : ℝ) * Δ_min < ((N + 1 : ℕ) : ℝ) * Δ_min := by
          rw [Nat.cast_succ]; nlinarith [hΔ_min_pos]
        linarith
      exact hlt.trans_le hlb
    · push Not at h_inf
      obtain ⟨m, hm⟩ := h_inf
      by_cases he : esc_n m = false
      · exact ⟨m, Or.inl ⟨he, Bool.eq_false_iff.mpr (hm he)⟩⟩
      · have he_t : esc_n m = true := Bool.eq_true_of_not_eq_false he
        let S_e := {k : ℕ | esc_n k = true}
        have hS_ne : S_e.Nonempty := ⟨m, he_t⟩
        have hm₀_t : esc_n (Nat.find hS_ne) = true := Nat.find_spec hS_ne
        cases hm₀_eq : Nat.find hS_ne with
        | zero => rw [hm₀_eq, hesc0] at hm₀_t; cases hm₀_t
        | succ k =>
          have hk_f : esc_n k = false :=
            Bool.eq_false_iff.mpr (Nat.find_min hS_ne (hm₀_eq ▸ Nat.lt_succ_self k))
          have hkh_f : hit_n k = false := by
            by_contra hh_ne
            have hh_t := Bool.eq_true_of_not_eq_false hh_ne
            rw [hm₀_eq, (hnext_hit k hk_f hh_t).1] at hm₀_t
            cases hm₀_t
          exact ⟨k, Or.inl ⟨hk_f, hkh_f⟩⟩
  let segIdx : ℝ → ℕ := fun s ↦ Nat.find (hP_ex s)
  have hseg_before : ∀ (s : ℝ) (k : ℕ), k < segIdx s →
      esc_n k = false ∧ hit_n k = true ∧ t_n (k + 1) ≤ s := by
    intro s k hk
    induction k with
    | zero =>
      have hnot : ¬ P s 0 := Nat.find_min (hP_ex s) hk
      simp only [P, not_or, not_lt] at hnot
      exact ⟨hesc0, Bool.eq_true_of_not_eq_false fun hf ↦ hnot.1 ⟨hesc0, hf⟩, hnot.2⟩
    | succ k ih =>
      have hnot : ¬ P s (k + 1) := Nat.find_min (hP_ex s) hk
      simp only [P, not_or, not_lt] at hnot
      have ih' := ih (Nat.lt_of_succ_lt hk)
      have hek : esc_n (k + 1) = false := (hnext_hit k ih'.1 ih'.2.1).1
      exact ⟨hek, Bool.eq_true_of_not_eq_false fun hf ↦ hnot.1 ⟨hek, hf⟩, hnot.2⟩
  have hseg_spec : ∀ {s : ℝ}, s₀ ≤ s →
      let n := segIdx s
      esc_n n = false ∧ t_n n ≤ s ∧ (hit_n n = false ∨ s < t_n (n + 1)) := by
    intro s hs n
    have hp := Nat.find_spec (hP_ex s)
    have hpre : esc_n n = false ∧ t_n n ≤ s := by
      cases hn : segIdx s with
      | zero =>
        have hn' : n = 0 := hn
        rw [hn']
        exact ⟨hesc0, ht0.symm ▸ hs⟩
      | succ k =>
        have hk := hseg_before s k (by rw [hn]; exact Nat.lt_succ_self k)
        have hn' : n = k + 1 := hn
        rw [hn']
        exact ⟨(hnext_hit k hk.1 hk.2.1).1, hk.2.2⟩
    refine ⟨hpre.1, hpre.2, ?_⟩
    rcases hp with ⟨_, hf⟩ | hlt
    · exact Or.inl hf
    · exact Or.inr hlt
  refine ⟨segIdx, hseg_before, hseg_spec, ?_⟩
  intro n s hprev htn hcur
  have hesc : esc_n n = false := (ht_lb n hprev).1
  have hPn : P s n := by
    rcases hcur with hf | hlt
    · exact Or.inl ⟨hesc, hf⟩
    · exact Or.inr hlt
  refine le_antisymm (Nat.find_le hPn) ?_
  by_contra hlt; push Not at hlt
  have htn_ge : s₀ ≤ t_n n := by
    have h1 := (ht_lb n hprev).2
    have hnn : 0 ≤ (n : ℝ) * Δ_min := mul_nonneg (Nat.cast_nonneg n) hΔ_min_pos.le
    linarith
  have hk := hseg_spec (htn_ge.trans htn)
  have hlt_prev := hprev (segIdx s) hlt
  rcases hk.2.2 with hf | hs_lt
  · rw [hf] at hlt_prev; cases hlt_prev.2
  · have hmono_t : ∀ a b : ℕ, a ≤ b → (∀ k < b, esc_n k = false ∧ hit_n k = true) →
        t_n a ≤ t_n b := by
      intro a b hab hb
      induction b with
      | zero => simp [Nat.le_zero.mp hab]
      | succ m ihm =>
        rcases Nat.eq_or_lt_of_le hab with rfl | ham
        · exact le_rfl
        · have hm := hb m (Nat.lt_succ_self m)
          have hnx := hnext_hit m hm.1 hm.2
          have hle := ihm (Nat.lt_succ_iff.mp ham) fun k hk ↦ hb k (Nat.lt_succ_of_lt hk)
          have hΔ := (hΔ_min_hit m hm.1 hm.2).le
          linarith [hΔ_min_pos.le]
    have htle := hmono_t (segIdx s + 1) n (Nat.succ_le_of_lt hlt) hprev
    linarith

private lemma radial_axis_piecewise_of_seq {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h)
    {u₀ : ℝ} (hu₀ : 0 ≤ u₀) {θ₀ ψ₀ s₀ : ℝ} {v_out₀ : Fin 4 → ℝ}
    {Δ_min : ℝ} (hΔ_min_pos : 0 < Δ_min)
    {t_n u_n : ℕ → ℝ} {v_n : ℕ → Fin 4 → ℝ} {esc_n hit_n : ℕ → Bool}
    {Δ_n unext_n : ℕ → ℝ} {vin_n vout_n : ℕ → Fin 4 → ℝ} {α_n : ℕ → ℝ → Fin 4 → ℝ}
    (ht0 : t_n 0 = s₀) (hu0_n : u_n 0 = u₀) (hv0_n : v_n 0 = v_out₀) (hesc0 : esc_n 0 = false)
    (hseq_valid : ∀ n : ℕ, esc_n n = false →
      0 ≤ u_n n ∧ 0 < v_n n 0 ∧ 0 < v_n n 1 ∧ v_n n 2 = 0 ∧ v_n n 3 = 0 ∧
      bondiQuadraticForm (metricG h) (metricQ h) ![u_n n, 0, θ₀, ψ₀] (v_n n) < 0)
    (hstep_props : ∀ n : ℕ, esc_n n = false →
      α_n n 0 = ![u_n n, 0, θ₀, ψ₀] ∧
      HasDerivAt (α_n n) (v_n n) 0 ∧
      Tendsto (deriv (α_n n)) (𝓝[>] 0) (𝓝 (v_n n)) ∧
      ContinuousOn (α_n n) (Ici 0) ∧
      (∀ s ≥ 0, α_n n s 2 = θ₀ ∧ α_n n s 3 = ψ₀) ∧
      (hit_n n = false →
        IsBondiGeodesicOn (metricG h) (metricQ h) (α_n n) (Ioi 0) ∧
        MonotoneOn (fun s ↦ α_n n s 0) (Ici 0) ∧
        ∀ s > 0, 0 ≤ α_n n s 0 ∧ 0 < α_n n s 1 ∧
          IsFutureCausalBondiVec (metricG h) (metricQ h) (α_n n s) (deriv (α_n n) s)) ∧
      (hit_n n = true →
        Δ_min < Δ_n n ∧
        IsBondiGeodesicOn (metricG h) (metricQ h) (α_n n) (Ioo 0 (Δ_n n)) ∧
        MonotoneOn (fun s ↦ α_n n s 0) (Icc 0 (Δ_n n)) ∧
        (∀ s ∈ Ioo 0 (Δ_n n), 0 ≤ α_n n s 0 ∧ 0 < α_n n s 1 ∧
          IsFutureCausalBondiVec (metricG h) (metricQ h) (α_n n s) (deriv (α_n n) s)) ∧
        α_n n (Δ_n n) = ![unext_n n, 0, θ₀, ψ₀] ∧
        HasDerivAt (α_n n) (vin_n n) (Δ_n n) ∧
        Tendsto (deriv (α_n n)) (𝓝[<] Δ_n n) (𝓝 (vin_n n)) ∧
        vin_n n 1 < 0 ∧ vin_n n 2 = 0 ∧ vin_n n 3 = 0 ∧
        vout_n n = transmitAxisVel (metricG h) (unext_n n) (vin_n n)))
    (hnext_hit : ∀ n : ℕ, esc_n n = false → hit_n n = true →
      esc_n (n + 1) = false ∧ t_n (n + 1) = t_n n + Δ_n n ∧
        u_n (n + 1) = unext_n n ∧ v_n (n + 1) = vout_n n)
    (hnext_esc : ∀ n : ℕ, esc_n n = false → hit_n n = false → esc_n (n + 1) = true)
    (hstay_esc : ∀ n : ℕ, esc_n n = true → esc_n (n + 1) = true) :
    ∃ γ_out : ℝ → Fin 4 → ℝ, γ_out s₀ = ![u₀, 0, θ₀, ψ₀] ∧
      ContinuousOn γ_out (Ici s₀) ∧
      HasDerivWithinAt γ_out v_out₀ (Ici s₀) s₀ ∧
      Tendsto (deriv γ_out) (𝓝[>] s₀) (𝓝 v_out₀) ∧
      MonotoneOn (fun s ↦ γ_out s 0) (Ici s₀) ∧
      (∀ s ≥ s₀, 0 ≤ γ_out s 0 ∧ 0 ≤ γ_out s 1 ∧ γ_out s 2 = θ₀ ∧ γ_out s 3 = ψ₀) ∧
      IsBondiGeodesicOn (metricG h) (metricQ h) γ_out {s ∈ Ioi s₀ | 0 < γ_out s 1} ∧
      (∀ s ∈ Ioi s₀, 0 < γ_out s 1 →
        IsFutureCausalBondiVec (metricG h) (metricQ h) (γ_out s) (deriv γ_out s)) ∧
      (∀ T ≥ s₀, Set.Finite {s ∈ Icc s₀ T | γ_out s 1 = 0}) ∧
      (∀ t > s₀, γ_out t 1 = 0 →
        ∃ v_t_in : Fin 4 → ℝ,
          HasDerivWithinAt γ_out v_t_in (Iic t) t ∧
          Tendsto (deriv γ_out) (𝓝[<] t) (𝓝 v_t_in) ∧
          v_t_in 1 < 0 ∧ v_t_in 2 = 0 ∧ v_t_in 3 = 0 ∧
          let v_t_out := transmitAxisVel (metricG h) (γ_out t 0) v_t_in
          HasDerivWithinAt γ_out v_t_out (Ici t) t ∧
          Tendsto (deriv γ_out) (𝓝[>] t) (𝓝 v_t_out) ∧
          IsFutureCausalBondiVec (metricG h) (metricQ h)
            ![γ_out t 0, 0, θ₀, ψ₀] v_t_out ∧
          0 < v_t_out 1 ∧ v_t_out 2 = 0 ∧ v_t_out 3 = 0 ∧
          bondiQuadraticForm (metricG h) (metricQ h) ![γ_out t 0, 0, θ₀, ψ₀] v_t_out =
            bondiQuadraticForm (metricG h) (metricQ h) ![γ_out t 0, 0, θ₀, ψ₀] v_t_in ∧
          metricG h (γ_out t 0) 0 * (metricQ h (γ_out t 0) 0 * v_t_out 0 + v_t_out 1) =
            metricG h (γ_out t 0) 0 * (metricQ h (γ_out t 0) 0 * v_t_in 0 + v_t_in 1)) := by
  set g := metricG h; set q := metricQ h; set k := metricLowerBound ε h
  have hk_pos : 0 < k := metricLowerBound_pos ε h
  have hΔ_min_hit : ∀ n : ℕ, esc_n n = false → hit_n n = true → Δ_min < Δ_n n := fun n hesc hh_t ↦
    ((hstep_props n hesc).2.2.2.2.2.2 hh_t).1
  obtain ⟨segIdx, hseg_before, hseg_spec, hseg_eq_of⟩ := radial_axis_seg_index_exists hΔ_min_pos
    ht0 hesc0 hΔ_min_hit fun n hesc hh_t ↦
      ⟨(hnext_hit n hesc hh_t).1, (hnext_hit n hesc hh_t).2.1⟩
  let γ_out : ℝ → Fin 4 → ℝ := fun s ↦ α_n (segIdx s) (s - t_n (segIdx s))
  have hseg_prev_at : ∀ {n : ℕ}, esc_n n = false →
      ∀ k < n, esc_n k = false ∧ hit_n k = true := by
    intro n hesc k hk
    by_contra hnot
    have hk_bad : esc_n k = true ∨ (esc_n k = false ∧ hit_n k = false) := by
      by_cases he : esc_n k = true
      · exact Or.inl he
      · have he_f := Bool.eq_false_iff.mpr he
        exact Or.inr ⟨he_f, Bool.eq_false_iff.mpr fun ht ↦ hnot ⟨he_f, ht⟩⟩
    have hfrom : ∀ j, k < j → esc_n j = true := by
      intro j hkj
      induction j with
      | zero => omega
      | succ m ihm =>
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hkj) with rfl | hkm
        · rcases hk_bad with he_t | ⟨he_f, hh_f⟩
          · exact hstay_esc k he_t
          · exact hnext_esc k he_f hh_f
        · exact hstay_esc m (ihm hkm)
    rw [hfrom n hk] at hesc; cases hesc
  have hseg_Ico : ∀ {n : ℕ}, esc_n n = false → hit_n n = true →
      ∀ s ∈ Ico (t_n n) (t_n (n + 1)), γ_out s = α_n n (s - t_n n) := by
    intro n hesc hh_t s hs
    have hidx := hseg_eq_of (hseg_prev_at hesc) hs.1 (Or.inr hs.2)
    dsimp only [γ_out]; rw [hidx]
  have hseg_Icc : ∀ {n : ℕ}, esc_n n = false → hit_n n = true →
      ∀ s ∈ Icc (t_n n) (t_n (n + 1)), γ_out s = α_n n (s - t_n n) := by
    intro n hesc hh_t s hs
    rcases lt_or_eq_of_le hs.2 with hlt | rfl
    · exact hseg_Ico hesc hh_t s ⟨hs.1, hlt⟩
    · have hnx := hnext_hit n hesc hh_t
      have hidx := hseg_eq_of (n := n + 1) (hseg_prev_at hnx.1) le_rfl (by
        by_cases hhit1 : hit_n (n + 1) = false
        · exact Or.inl hhit1
        · have hht1 := Bool.eq_true_of_not_eq_false hhit1
          have hnx1 := hnext_hit (n + 1) hnx.1 hht1
          have hΔ1 := hΔ_min_pos.trans (hΔ_min_hit (n + 1) hnx.1 hht1)
          exact Or.inr (by linarith [hnx1.2.1, hΔ1]))
      dsimp only [γ_out]; rw [hidx, sub_self]
      have hsp0 := (hstep_props (n + 1) hnx.1).1
      have hspΔ := ((hstep_props n hesc).2.2.2.2.2.2 hh_t).2.2.2.2.1
      rw [hsp0, hnx.2.2.1, hnx.2.1, add_sub_cancel_left, hspΔ]
  have hseg_Ici : ∀ {n : ℕ}, esc_n n = false → hit_n n = false →
      ∀ s ∈ Ici (t_n n), γ_out s = α_n n (s - t_n n) := by
    intro n hesc hh_f s hs
    have hidx := hseg_eq_of (hseg_prev_at hesc) hs (Or.inl hh_f)
    dsimp only [γ_out]; rw [hidx]
  have hγ_s0 : γ_out s₀ = ![u₀, 0, θ₀, ψ₀] := by
    have hidx := hseg_eq_of (n := 0) (fun _ hk ↦ absurd hk (Nat.not_lt_zero _)) ht0.le (by
      by_cases hh0 : hit_n 0 = false
      · exact Or.inl hh0
      · have hh_t := Bool.eq_true_of_not_eq_false hh0
        have hnx := hnext_hit 0 hesc0 hh_t
        have hΔ := hΔ_min_pos.trans (hΔ_min_hit 0 hesc0 hh_t)
        exact Or.inr (by linarith [hnx.2.1, hΔ]))
    dsimp only [γ_out]; rw [hidx, ht0, sub_self]
    rw [(hstep_props 0 hesc0).1, hu0_n]
  have hγ_right : ∀ {n : ℕ}, esc_n n = false →
      ContinuousWithinAt γ_out (Ici (t_n n)) (t_n n) ∧
      HasDerivWithinAt γ_out (v_n n) (Ici (t_n n)) (t_n n) ∧
      Tendsto (deriv γ_out) (𝓝[>] t_n n) (𝓝 (v_n n)) := by
    intro n hesc
    obtain ⟨_, hαd, hαlim, _, _, hnohit, hhit⟩ := hstep_props n hesc
    have hshift0 : HasDerivAt (fun s ↦ α_n n (s - t_n n)) (v_n n) (t_n n) := by
      have hsub : HasDerivAt (fun τ : ℝ ↦ τ - t_n n) 1 (t_n n) := (hasDerivAt_id _).sub_const _
      have hd := hasDerivAt_pi.mp hαd
      exact hasDerivAt_pi.mpr fun i ↦ by
        simpa [Function.comp_def, mul_one] using (hd i).comp_of_eq (t_n n) hsub (sub_self _).symm
    have hsub_gt : Tendsto (fun s : ℝ ↦ s - t_n n) (𝓝[>] t_n n) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by
          have hc : Continuous (fun s : ℝ ↦ s - t_n n) := continuous_id.sub continuous_const
          simpa [sub_self] using
            (hc.continuousAt (x := t_n n)).tendsto.mono_left nhdsWithin_le_nhds,
         eventually_of_mem self_mem_nhdsWithin fun s hs ↦ sub_pos.mpr hs⟩
    by_cases hh_f : hit_n n = false
    · have hev_nhds : γ_out =ᶠ[𝓝[≥] t_n n] fun s ↦ α_n n (s - t_n n) :=
        eventually_of_mem self_mem_nhdsWithin (hseg_Ici hesc hh_f)
      have hd_right : HasDerivWithinAt γ_out (v_n n) (Ici (t_n n)) (t_n n) :=
        hshift0.hasDerivWithinAt.congr_of_eventuallyEq hev_nhds (hseg_Ici hesc hh_f _ le_rfl)
      have hgeo_sub := isBondiGeodesicOn_shift_sub isOpen_Ioi (a := t_n n) (J := Ioi (t_n n))
        (fun _ ⟨s, hs, hx⟩ ↦ hx ▸ sub_pos.mpr hs) (hnohit hh_f).1
      have hlim : Tendsto (deriv γ_out) (𝓝[>] t_n n) (𝓝 (v_n n)) := by
        refine (hαlim.comp hsub_gt).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hev_s : γ_out =ᶠ[𝓝 s] fun τ ↦ α_n n (τ - t_n n) :=
          eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun τ hτ ↦ hseg_Ici hesc hh_f τ hτ.le
        rw [hev_s.deriv_eq, hgeo_sub.2 s hs]; rfl
      exact ⟨hd_right.continuousWithinAt, hd_right, hlim⟩
    · have hh_t := Bool.eq_true_of_not_eq_false hh_f
      have hnx := hnext_hit n hesc hh_t
      obtain ⟨hΔ_gt, hα_geo, _⟩ := hhit hh_t
      have htn_lt : t_n n < t_n (n + 1) := by linarith [hnx.2.1, hΔ_min_pos, hΔ_gt]
      have hnh_ge : Ico (t_n n) (t_n (n + 1)) ∈ 𝓝[≥] t_n n :=
        mem_nhdsWithin.mpr ⟨Iio (t_n (n + 1)), isOpen_Iio, htn_lt, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
      have hev_nhds : γ_out =ᶠ[𝓝[≥] t_n n] fun s ↦ α_n n (s - t_n n) :=
        eventually_of_mem hnh_ge (hseg_Ico hesc hh_t)
      have hd_right : HasDerivWithinAt γ_out (v_n n) (Ici (t_n n)) (t_n n) :=
        hshift0.hasDerivWithinAt.congr_of_eventuallyEq hev_nhds
          (hseg_Ico hesc hh_t _ ⟨le_rfl, htn_lt⟩)
      have hgeo_sub := isBondiGeodesicOn_shift_sub isOpen_Ioo (a := t_n n)
        (J := Ioo (t_n n) (t_n (n + 1)))
        (fun _ ⟨s, hs, hx⟩ ↦ hx ▸ ⟨sub_pos.mpr hs.1, by linarith [hs.2, hnx.2.1]⟩) hα_geo
      have hnh_gt : Ioo (t_n n) (t_n (n + 1)) ∈ 𝓝[>] t_n n :=
        mem_nhdsWithin.mpr ⟨Iio (t_n (n + 1)), isOpen_Iio, htn_lt, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
      have hlim : Tendsto (deriv γ_out) (𝓝[>] t_n n) (𝓝 (v_n n)) := by
        refine (hαlim.comp hsub_gt).congr' ?_
        filter_upwards [hnh_gt] with s hs
        have hev_s : γ_out =ᶠ[𝓝 s] fun τ ↦ α_n n (τ - t_n n) :=
          eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun τ hτ ↦
            hseg_Ico hesc hh_t τ ⟨hτ.1.le, hτ.2⟩
        rw [hev_s.deriv_eq, hgeo_sub.2 s hs]; rfl
      exact ⟨hd_right.continuousWithinAt, hd_right, hlim⟩
  have hγ_left : ∀ {n : ℕ}, esc_n n = false → hit_n n = true →
      ContinuousWithinAt γ_out (Iic (t_n (n + 1))) (t_n (n + 1)) ∧
      HasDerivWithinAt γ_out (vin_n n) (Iic (t_n (n + 1))) (t_n (n + 1)) ∧
      Tendsto (deriv γ_out) (𝓝[<] t_n (n + 1)) (𝓝 (vin_n n)) := by
    intro n hesc hh_t
    obtain ⟨_, _, _, _, _, _, hhit⟩ := hstep_props n hesc
    have hnx := hnext_hit n hesc hh_t
    obtain ⟨hΔ_gt, hα_geo, _, _, _, hαΔ_d, hαΔ_lim, _⟩ := hhit hh_t
    have htn_lt : t_n n < t_n (n + 1) := by linarith [hnx.2.1, hΔ_min_pos, hΔ_gt]
    have hshift_Δ : HasDerivAt (fun s ↦ α_n n (s - t_n n)) (vin_n n) (t_n (n + 1)) := by
      have hsub : HasDerivAt (fun τ : ℝ ↦ τ - t_n n) 1 (t_n (n + 1)) :=
        (hasDerivAt_id _).sub_const _
      have hd := hasDerivAt_pi.mp hαΔ_d
      exact hasDerivAt_pi.mpr fun i ↦ by
        simpa [Function.comp_def, mul_one] using
          (hd i).comp_of_eq (t_n (n + 1)) hsub (by linarith [hnx.2.1])
    have hnh_le : Icc (t_n n) (t_n (n + 1)) ∈ 𝓝[≤] t_n (n + 1) :=
      mem_nhdsWithin.mpr ⟨Ioi (t_n n), isOpen_Ioi, htn_lt, fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩
    have hev_nhds : γ_out =ᶠ[𝓝[≤] t_n (n + 1)] fun s ↦ α_n n (s - t_n n) :=
      eventually_of_mem hnh_le (hseg_Icc hesc hh_t)
    have hd_left : HasDerivWithinAt γ_out (vin_n n) (Iic (t_n (n + 1))) (t_n (n + 1)) :=
      hshift_Δ.hasDerivWithinAt.congr_of_eventuallyEq hev_nhds
        (hseg_Icc hesc hh_t _ ⟨htn_lt.le, le_rfl⟩)
    have hgeo_sub := isBondiGeodesicOn_shift_sub isOpen_Ioo (a := t_n n)
      (J := Ioo (t_n n) (t_n (n + 1)))
      (fun _ ⟨s, hs, hx⟩ ↦ hx ▸ ⟨sub_pos.mpr hs.1, by linarith [hs.2, hnx.2.1]⟩) hα_geo
    have hsub_lt : Tendsto (fun s : ℝ ↦ s - t_n n) (𝓝[<] t_n (n + 1)) (𝓝[<] Δ_n n) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by
          have hc : Continuous (fun s : ℝ ↦ s - t_n n) := continuous_id.sub continuous_const
          simpa [hnx.2.1] using (hc.continuousAt (x := t_n (n + 1))).tendsto.mono_left
            nhdsWithin_le_nhds,
         eventually_of_mem self_mem_nhdsWithin fun s hs ↦
           mem_Iio.mpr (by linarith [mem_Iio.mp hs, hnx.2.1])⟩
    have hnh_lt : Ioo (t_n n) (t_n (n + 1)) ∈ 𝓝[<] t_n (n + 1) :=
      mem_nhdsWithin.mpr ⟨Ioi (t_n n), isOpen_Ioi, htn_lt, fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
    have hlim : Tendsto (deriv γ_out) (𝓝[<] t_n (n + 1)) (𝓝 (vin_n n)) := by
      refine (hαΔ_lim.comp hsub_lt).congr' ?_
      filter_upwards [hnh_lt] with s hs
      have hev_s : γ_out =ᶠ[𝓝 s] fun τ ↦ α_n n (τ - t_n n) :=
        eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun τ hτ ↦
          hseg_Ico hesc hh_t τ ⟨hτ.1.le, hτ.2⟩
      rw [hev_s.deriv_eq, hgeo_sub.2 s hs]; rfl
    exact ⟨hd_left.continuousWithinAt, hd_left, hlim⟩
  have hγ_cont : ContinuousOn γ_out (Ici s₀) := fun s hs ↦ by
    obtain ⟨hesc, htn_le, hcur⟩ := hseg_spec (mem_Ici.mp hs)
    rcases eq_or_lt_of_le htn_le with h_eq | htn_lt
    · cases hn_eq : segIdx s with
      | zero =>
        have h_eq' : t_n 0 = s := by rw [← hn_eq]; exact h_eq
        rw [← h_eq', ht0]
        simpa [ht0] using (hγ_right (n := 0) hesc0).1
      | succ m =>
        have hesc1 : esc_n (m + 1) = false := hn_eq ▸ hesc
        have hm := hseg_prev_at hesc1 m (Nat.lt_succ_self m)
        have hcL := (hγ_left hm.1 hm.2).1
        have hcR := (hγ_right (n := m + 1) hesc1).1
        have hca : ContinuousAt γ_out (t_n (m + 1)) := by
          rw [← continuousWithinAt_univ, ← Iic_union_Ici (a := t_n (m + 1))]
          exact hcL.union hcR
        have h_eq' : t_n (m + 1) = s := by rw [← hn_eq]; exact h_eq
        rw [← h_eq']
        exact hca.continuousWithinAt
    · set n := segIdx s
      obtain ⟨_, _, _, _, _, hnohit, hhit⟩ := hstep_props n hesc
      by_cases hh_f : hit_n n = false
      · have hev : γ_out =ᶠ[𝓝 s] fun τ ↦ α_n n (τ - t_n n) :=
          eventually_of_mem (isOpen_Ioi.mem_nhds htn_lt) fun τ hτ ↦
            hseg_Ici hesc hh_f τ (mem_Ioi.mp hτ).le
        have hd_s := ((isBondiGeodesicOn_iff _ _ _ _).mp
          (hnohit hh_f).1).2.2.1 (s - t_n n) (sub_pos.mpr htn_lt)
        have hc_sub : ContinuousAt (fun τ : ℝ ↦ τ - t_n n) s :=
          continuousAt_id.sub continuousAt_const
        have hc_sh : ContinuousAt (fun τ ↦ α_n n (τ - t_n n)) s :=
          hd_s.1.continuousAt.comp_of_eq hc_sub rfl
        exact (hc_sh.congr hev.symm).continuousWithinAt
      · have hh_t := Bool.eq_true_of_not_eq_false hh_f
        have hs_lt := hcur.resolve_left hh_f
        have hnx := hnext_hit n hesc hh_t
        have hev : γ_out =ᶠ[𝓝 s] fun τ ↦ α_n n (τ - t_n n) :=
          eventually_of_mem (isOpen_Ioo.mem_nhds ⟨htn_lt, hs_lt⟩) fun τ hτ ↦
            hseg_Ico hesc hh_t τ ⟨hτ.1.le, hτ.2⟩
        have hd_s := ((isBondiGeodesicOn_iff _ _ _ _).mp
          (hhit hh_t).2.1).2.2.1 (s - t_n n) ⟨sub_pos.mpr htn_lt, by linarith [hs_lt, hnx.2.1]⟩
        have hc_sub : ContinuousAt (fun τ : ℝ ↦ τ - t_n n) s :=
          continuousAt_id.sub continuousAt_const
        have hc_sh : ContinuousAt (fun τ ↦ α_n n (τ - t_n n)) s :=
          hd_s.1.continuousAt.comp_of_eq hc_sub rfl
        exact (hc_sh.congr hev.symm).continuousWithinAt
  have hseg_mono : ∀ {s₁ s₂ : ℝ}, s₀ ≤ s₁ → s₁ ≤ s₂ → segIdx s₁ ≤ segIdx s₂ := by
    intro s₁ s₂ hs₀ hs12
    by_contra hlt; push Not at hlt
    have hs2 := hseg_spec (s := s₂) (hs₀.trans hs12)
    have hP : ∀ k < segIdx s₁, ¬ (esc_n k = false ∧ hit_n k = false ∨ s₁ < t_n (k + 1)) := by
      intro k hk
      have hb := hseg_before s₁ k hk
      push Not
      refine ⟨fun _ ↦ by rw [hb.2.1]; decide, hb.2.2⟩
    have hn_bad := hP (segIdx s₂) hlt
    rcases hs2.2.2 with hf | hs2_lt
    · exact hn_bad (Or.inl ⟨hs2.1, hf⟩)
    · exact hn_bad (Or.inr (hs12.trans_lt hs2_lt))
  have hγ_u_step : ∀ {j : ℕ}, esc_n (j + 1) = false → u_n j ≤ u_n (j + 1) := fun {j} hesc1 ↦ by
    have hj := hseg_prev_at hesc1 j (Nat.lt_succ_self j)
    have hnx := hnext_hit j hj.1 hj.2
    obtain ⟨hα0, _, _, _, _, _, hhit⟩ := hstep_props j hj.1
    obtain ⟨hΔ_gt, _, hmono, _, hαΔ, _⟩ := hhit hj.2
    have hΔ_pos : 0 < Δ_n j := hΔ_min_pos.trans hΔ_gt
    have hle := hmono ⟨le_rfl, hΔ_pos.le⟩ ⟨hΔ_pos.le, le_rfl⟩ hΔ_pos.le
    dsimp only at hle
    rw [hα0, hαΔ] at hle
    simpa [hnx.2.2.1] using hle
  have hγ_u_chain : ∀ {a b : ℕ}, a ≤ b → esc_n b = false → u_n a ≤ u_n b := by
    intro a b hab hescb
    induction b with
    | zero => rw [Nat.le_zero.mp hab]
    | succ m ihm =>
      rcases Nat.eq_or_lt_of_le hab with rfl | ham
      · exact le_rfl
      · have hm := hseg_prev_at hescb m (Nat.lt_succ_self m)
        exact (ihm (Nat.lt_succ_iff.mp ham) hm.1).trans (hγ_u_step hescb)
  have hγ_mono_u : MonotoneOn (fun s ↦ γ_out s 0) (Ici s₀) := by
    intro s₁ hs₁ s₂ hs₂ hs12
    set n₁ := segIdx s₁; set n₂ := segIdx s₂
    have h1 := hseg_spec (mem_Ici.mp hs₁); have h2 := hseg_spec (mem_Ici.mp hs₂)
    obtain ⟨hα0_1, _, _, _, _, _, hhit1⟩ := hstep_props n₁ h1.1
    obtain ⟨hα0_2, _, _, _, _, hnohit2, hhit2⟩ := hstep_props n₂ h2.1
    rcases eq_or_lt_of_le (hseg_mono (mem_Ici.mp hs₁) hs12) with hn_eq | hn_lt
    · have hn_eq' : n₁ = n₂ := hn_eq
      have hs1' : t_n n₂ ≤ s₁ := by rw [← hn_eq']; exact h1.2.1
      by_cases hh_f : hit_n n₂ = false
      · have hle := (hnohit2 hh_f).2.1 (sub_nonneg.mpr hs1') (sub_nonneg.mpr h2.2.1)
          (sub_le_sub_right hs12 _)
        change α_n n₁ (s₁ - t_n n₁) 0 ≤ α_n n₂ (s₂ - t_n n₂) 0
        rw [hn_eq']; exact hle
      · have hh_t := Bool.eq_true_of_not_eq_false hh_f
        have hs2_lt := h2.2.2.resolve_left hh_f
        have hnx := hnext_hit n₂ h2.1 hh_t
        have hle := (hhit2 hh_t).2.2.1
          ⟨sub_nonneg.mpr hs1', by linarith [hs12, hs2_lt, hnx.2.1]⟩
          ⟨sub_nonneg.mpr h2.2.1, by linarith [hs2_lt, hnx.2.1]⟩ (sub_le_sub_right hs12 _)
        change α_n n₁ (s₁ - t_n n₁) 0 ≤ α_n n₂ (s₂ - t_n n₂) 0
        rw [hn_eq']; exact hle
    · have hn1_hit := hseg_before s₂ n₁ hn_lt
      have hnx1 := hnext_hit n₁ h1.1 hn1_hit.2.1
      obtain ⟨hΔ_gt1, _, hmono1, _, hαΔ1, _⟩ := hhit1 hn1_hit.2.1
      have hs1_le_tn : s₁ ≤ t_n (n₁ + 1) := by
        rcases h1.2.2 with hf | hlt
        · rw [hf] at hn1_hit; cases hn1_hit.2.1
        · exact hlt.le
      have hle1 : γ_out s₁ 0 ≤ u_n (n₁ + 1) := by
        have hle := hmono1 ⟨sub_nonneg.mpr h1.2.1, by linarith [hs1_le_tn, hnx1.2.1]⟩
          ⟨(hΔ_min_pos.trans hΔ_gt1).le, le_rfl⟩ (by linarith [hs1_le_tn, hnx1.2.1])
        dsimp only [γ_out] at hle ⊢
        rw [hαΔ1] at hle; simpa [hnx1.2.2.1] using hle
      have hle2 : u_n n₂ ≤ γ_out s₂ 0 := by
        by_cases hh_f : hit_n n₂ = false
        · have hle := (hnohit2 hh_f).2.1 (le_refl (0 : ℝ)) (sub_nonneg.mpr h2.2.1)
            (sub_nonneg.mpr h2.2.1)
          dsimp only [γ_out]
          simpa [hα0_2] using hle
        · have hh_t := Bool.eq_true_of_not_eq_false hh_f
          have hs2_lt := h2.2.2.resolve_left hh_f
          have hnx2 := hnext_hit n₂ h2.1 hh_t
          obtain ⟨hΔ_gt2, _, hmono2, _⟩ := hhit2 hh_t
          have hle := hmono2 ⟨le_rfl, (hΔ_min_pos.trans hΔ_gt2).le⟩
            ⟨sub_nonneg.mpr h2.2.1, by linarith [hs2_lt, hnx2.2.1]⟩ (sub_nonneg.mpr h2.2.1)
          dsimp only [γ_out]
          simpa [hα0_2] using hle
      exact hle1.trans ((hγ_u_chain (Nat.succ_le_of_lt hn_lt) h2.1).trans hle2)
  have hγ_r_zero_iff : ∀ s ≥ s₀,
      0 ≤ γ_out s 0 ∧ 0 ≤ γ_out s 1 ∧ γ_out s 2 = θ₀ ∧ γ_out s 3 = ψ₀ ∧
        (γ_out s 1 = 0 ↔ s = t_n (segIdx s)) := by
    intro s hs
    set n := segIdx s
    have hn := hseg_spec hs
    obtain ⟨hα0, _, _, _, hαang, hnohit, hhit⟩ := hstep_props n hn.1
    have hu_nn : 0 ≤ γ_out s 0 := by
      have h0 : γ_out s₀ 0 ≤ γ_out s 0 := hγ_mono_u (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
      rw [hγ_s0] at h0; exact hu₀.trans (by simpa using h0)
    have hang := hαang (s - t_n n) (sub_nonneg.mpr hn.2.1)
    rcases eq_or_lt_of_le hn.2.1 with h_eq | htn_lt
    · have hval : γ_out s = ![u_n n, 0, θ₀, ψ₀] := by
        change α_n n (s - t_n n) = ![u_n n, 0, θ₀, ψ₀]
        rw [← h_eq, sub_self, hα0]
      exact ⟨hu_nn, by simp [hval], hang.1, hang.2,
        ⟨fun _ ↦ h_eq.symm, fun _ ↦ by simp [hval]⟩⟩
    · have hr_pos : 0 < γ_out s 1 := by
        by_cases hh_f : hit_n n = false
        · exact ((hnohit hh_f).2.2 (s - t_n n) (sub_pos.mpr htn_lt)).2.1
        · have hh_t := Bool.eq_true_of_not_eq_false hh_f
          have hs_lt := hn.2.2.resolve_left hh_f
          have hnx := hnext_hit n hn.1 hh_t
          exact ((hhit hh_t).2.2.2.1 (s - t_n n)
            ⟨sub_pos.mpr htn_lt, by linarith [hs_lt, hnx.2.1]⟩).2.1
      exact ⟨hu_nn, hr_pos.le, hang.1, hang.2,
        ⟨fun h0 ↦ absurd h0 hr_pos.ne', fun h_eq ↦ absurd h_eq.symm htn_lt.ne⟩⟩
  have hγ_loc : ∀ s ∈ {s ∈ Ioi s₀ | 0 < γ_out s 1},
      ∃ (U : Set ℝ) (α : ℝ → Fin 4 → ℝ),
        IsOpen U ∧ s ∈ U ∧ EqOn γ_out α U ∧ IsBondiGeodesicOn g q α U ∧
        IsFutureCausalBondiVec g q (α s) (deriv α s) := by
    intro s hs
    have hs_ge : s₀ ≤ s := (mem_Ioi.mp hs.1).le
    set n := segIdx s
    have hn := hseg_spec hs_ge
    obtain ⟨_, _, _, _, _, hnohit, hhit⟩ := hstep_props n hn.1
    have htn_lt : t_n n < s := lt_of_le_of_ne hn.2.1 fun h_eq ↦ by
      have h0 := ((hγ_r_zero_iff s hs_ge).2.2.2.2).mpr h_eq.symm
      exact hs.2.ne' h0
    by_cases hh_f : hit_n n = false
    · have hsh := isBondiGeodesicOn_shift_sub isOpen_Ioi (a := t_n n) (J := Ioi (t_n n))
        (fun _ ⟨τ, hτ, hx⟩ ↦ hx ▸ sub_pos.mpr hτ) (hnohit hh_f).1
      refine ⟨Ioi (t_n n), fun τ ↦ α_n n (τ - t_n n), isOpen_Ioi, htn_lt,
        fun τ hτ ↦ hseg_Ici hn.1 hh_f τ (mem_Ioi.mp hτ).le, hsh.1, ?_⟩
      rw [hsh.2 s htn_lt]
      exact ((hnohit hh_f).2.2 (s - t_n n) (sub_pos.mpr htn_lt)).2.2
    · have hh_t := Bool.eq_true_of_not_eq_false hh_f
      have hs_lt := hn.2.2.resolve_left hh_f
      have hnx := hnext_hit n hn.1 hh_t
      obtain ⟨_, hα_geo, _, hα_oo, _⟩ := hhit hh_t
      have hsh := isBondiGeodesicOn_shift_sub isOpen_Ioo (a := t_n n)
        (J := Ioo (t_n n) (t_n (n + 1)))
        (fun _ ⟨τ, hτ, hx⟩ ↦ hx ▸ ⟨sub_pos.mpr hτ.1, by linarith [hτ.2, hnx.2.1]⟩) hα_geo
      refine ⟨Ioo (t_n n) (t_n (n + 1)), fun τ ↦ α_n n (τ - t_n n), isOpen_Ioo,
        ⟨htn_lt, hs_lt⟩, fun τ hτ ↦ hseg_Ico hn.1 hh_t τ ⟨hτ.1.le, hτ.2⟩, hsh.1, ?_⟩
      rw [hsh.2 s ⟨htn_lt, hs_lt⟩]
      exact (hα_oo (s - t_n n) ⟨sub_pos.mpr htn_lt, by linarith [hs_lt, hnx.2.1]⟩).2.2
  have hgeo_pos := isBondiGeodesicOn_of_locally_eq fun s hs ↦ by
    obtain ⟨U, α, hU, hsU, hEq, hgeo, _⟩ := hγ_loc s hs
    exact ⟨U, α, hU, hsU, hEq, hgeo⟩
  have hfc_pos : ∀ s ∈ Ioi s₀, 0 < γ_out s 1 →
      IsFutureCausalBondiVec g q (γ_out s) (deriv γ_out s) := by
    intro s hs hr
    obtain ⟨U, α, hU, hsU, hEq, _, hfc⟩ := hγ_loc s ⟨hs, hr⟩
    have hev : γ_out =ᶠ[𝓝 s] α := eventually_of_mem (hU.mem_nhds hsU) hEq
    rw [hEq hsU, hev.deriv_eq]
    exact hfc
  have hfin_zeros : ∀ T ≥ s₀, Set.Finite {s ∈ Icc s₀ T | γ_out s 1 = 0} := by
    intro T _
    refine ((Finset.range (segIdx T + 1)).finite_toSet.image t_n).subset ?_
    intro s hs
    have hk_le : segIdx s ≤ segIdx T := hseg_mono hs.1.1 hs.1.2
    have heq := ((hγ_r_zero_iff s hs.1.1).2.2.2.2).mp hs.2
    exact ⟨segIdx s, by simp [Nat.lt_succ_iff.mpr hk_le], heq.symm⟩
  have hcross_pos : ∀ t > s₀, γ_out t 1 = 0 →
      ∃ v_t_in : Fin 4 → ℝ,
        HasDerivWithinAt γ_out v_t_in (Iic t) t ∧
        Tendsto (deriv γ_out) (𝓝[<] t) (𝓝 v_t_in) ∧
        v_t_in 1 < 0 ∧ v_t_in 2 = 0 ∧ v_t_in 3 = 0 ∧
        let v_t_out := transmitAxisVel (metricG h) (γ_out t 0) v_t_in
        HasDerivWithinAt γ_out v_t_out (Ici t) t ∧
        Tendsto (deriv γ_out) (𝓝[>] t) (𝓝 v_t_out) ∧
        IsFutureCausalBondiVec (metricG h) (metricQ h)
          ![γ_out t 0, 0, θ₀, ψ₀] v_t_out ∧
        0 < v_t_out 1 ∧ v_t_out 2 = 0 ∧ v_t_out 3 = 0 ∧
        bondiQuadraticForm (metricG h) (metricQ h) ![γ_out t 0, 0, θ₀, ψ₀] v_t_out =
          bondiQuadraticForm (metricG h) (metricQ h) ![γ_out t 0, 0, θ₀, ψ₀] v_t_in ∧
        metricG h (γ_out t 0) 0 * (metricQ h (γ_out t 0) 0 * v_t_out 0 + v_t_out 1) =
          metricG h (γ_out t 0) 0 * (metricQ h (γ_out t 0) 0 * v_t_in 0 + v_t_in 1) := by
    intro t ht_gt htr0
    have hn := hseg_spec ht_gt.le
    have hteq : t = t_n (segIdx t) := ((hγ_r_zero_iff t ht_gt.le).2.2.2.2).mp htr0
    cases hn_eq : segIdx t with
    | zero =>
      rw [hn_eq, ht0] at hteq
      linarith
    | succ m =>
      have hesc1 : esc_n (m + 1) = false := hn_eq ▸ hn.1
      have hm := hseg_prev_at hesc1 m (Nat.lt_succ_self m)
      have hnx := hnext_hit m hm.1 hm.2
      obtain ⟨_, _, _, _, _, _, hhitm⟩ := hstep_props m hm.1
      obtain ⟨hΔ_gtm, _, _, _, hαΔm, _, _, hvin1, hvin2, hvin3, hvout_m⟩ := hhitm hm.2
      have hL := hγ_left hm.1 hm.2
      have hR := hγ_right (n := m + 1) hesc1
      obtain ⟨hu1, hv1_0, hv1_1, hv1_2, hv1_3, hE1⟩ := hseq_valid (m + 1) hesc1
      have hteq' : t = t_n (m + 1) := hn_eq ▸ hteq
      have htn_lt : t_n m < t_n (m + 1) := by linarith [hnx.2.1, hΔ_min_pos, hΔ_gtm]
      have hγt_eq : γ_out (t_n (m + 1)) = ![u_n (m + 1), 0, θ₀, ψ₀] := by
        rw [hseg_Icc hm.1 hm.2 (t_n (m + 1)) ⟨htn_lt.le, le_rfl⟩, hnx.2.1, add_sub_cancel_left,
          hαΔm, hnx.2.2.1]
      have hγt_u : γ_out t 0 = u_n (m + 1) := by rw [hteq', hγt_eq]; rfl
      have hv_eq : v_n (m + 1) = transmitAxisVel (metricG h) (γ_out t 0) (vin_n m) := by
        rw [hnx.2.2.2, hvout_m, hγt_u, hnx.2.2.1]
      refine ⟨vin_n m, hteq' ▸ hL.2.1, hteq' ▸ hL.2.2, hvin1, hvin2, hvin3, ?_⟩
      dsimp only
      rw [← hγt_u] at hu1 hE1
      rw [hv_eq] at hv1_0 hv1_1 hv1_2 hv1_3 hE1
      have hq_pos : 0 < q (γ_out t 0) 0 :=
        hk_pos.trans_le (metricG_and_metricQ_bounds hε₀ hε₁ hh hu1 le_rfl).2.2.1
      have hfc_t : IsFutureCausalBondiVec g q ![γ_out t 0, 0, θ₀, ψ₀]
          (transmitAxisVel g (γ_out t 0) (vin_n m)) := by
        rw [isFutureCausalBondiVec_iff]
        refine ⟨hE1.le, hv1_0.le, ?_, fun h0 ↦ hv1_1.ne' (congrFun h0 1)⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        exact add_nonneg (mul_nonneg hq_pos.le hv1_0.le) (mul_nonneg zero_le_two hv1_1.le)
      have hg_ne' : metricG h (γ_out t 0) 0 ≠ 0 := (metricG_pos h _ _).ne'
      have hq_eq : metricQ h (γ_out t 0) 0 = metricG h (γ_out t 0) 0 := by simp [metricQ_def]
      have hR1 : HasDerivWithinAt γ_out (transmitAxisVel (metricG h) (γ_out t 0) (vin_n m))
          (Ici t) t := by rw [← hv_eq, hteq']; exact hR.2.1
      have hR2 : Tendsto (deriv γ_out) (𝓝[>] t)
          (𝓝 (transmitAxisVel (metricG h) (γ_out t 0) (vin_n m))) := by
        rw [← hv_eq, hteq']; exact hR.2.2
      refine ⟨hR1, hR2, hfc_t, hv1_1, hv1_2, hv1_3, ?_, ?_⟩
      · rw [bondiQuadraticForm_apply, bondiQuadraticForm_apply, transmitAxisVel_def]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hvin2, hvin3,
          zero_pow two_ne_zero, mul_zero, add_zero]
        rw [hq_eq]; field_simp [hg_ne']; ring
      · rw [transmitAxisVel_def]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hq_eq]; field_simp [hg_ne']; ring
  have hR0 := hγ_right (n := 0) hesc0
  rw [ht0, hv0_n] at hR0
  refine ⟨γ_out, hγ_s0, hγ_cont, hR0.2.1, hR0.2.2, hγ_mono_u,
    fun s hs ↦ let hr := hγ_r_zero_iff s hs; ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1⟩,
    hgeo_pos.1, hfc_pos, hfin_zeros, hcross_pos⟩

/-! ### Main global radial timelike continuation theorem -/

/-- Global piecewise/reflected future causal continuation on `[s₀, ∞)` for an outgoing radial
timelike Bondi–Sachs velocity `v_out₀` leaving `(u₀, 0, θ₀, ψ₀)` at affine parameter `s₀`,
preserving `MonotoneOn (· 0) (Ici s₀)`, geodesic motion on `{s > s₀ | 0 < γ_out s 1}`,
finitely many `r = 0` crossings on each compact `[s₀, T]`, and exact `transmitAxisVel` reflection
preserving `IsFutureCausalBondiVec`, `bondiQuadraticForm`, and `geoK` at every center crossing
`t > s₀`. -/
theorem radial_global_axis_continuation {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (hsol : IsReducedESFSolution h)
    {u₀ : ℝ} (hu₀ : 0 ≤ u₀) {θ₀ ψ₀ s₀ : ℝ} {v_out₀ : Fin 4 → ℝ}
    (hE0 : bondiQuadraticForm (metricG h) (metricQ h) ![u₀, 0, θ₀, ψ₀] v_out₀ < 0)
    (hv0 : 0 < v_out₀ 0) (hv1 : 0 < v_out₀ 1) (hv2 : v_out₀ 2 = 0) (hv3 : v_out₀ 3 = 0) :
    ∃ γ_out : ℝ → Fin 4 → ℝ, γ_out s₀ = ![u₀, 0, θ₀, ψ₀] ∧
      ContinuousOn γ_out (Ici s₀) ∧
      HasDerivWithinAt γ_out v_out₀ (Ici s₀) s₀ ∧
      Tendsto (deriv γ_out) (𝓝[>] s₀) (𝓝 v_out₀) ∧
      MonotoneOn (fun s ↦ γ_out s 0) (Ici s₀) ∧
      (∀ s ≥ s₀, 0 ≤ γ_out s 0 ∧ 0 ≤ γ_out s 1 ∧ γ_out s 2 = θ₀ ∧ γ_out s 3 = ψ₀) ∧
      IsBondiGeodesicOn (metricG h) (metricQ h) γ_out {s ∈ Ioi s₀ | 0 < γ_out s 1} ∧
      (∀ s ∈ Ioi s₀, 0 < γ_out s 1 →
        IsFutureCausalBondiVec (metricG h) (metricQ h) (γ_out s) (deriv γ_out s)) ∧
      (∀ T ≥ s₀, Set.Finite {s ∈ Icc s₀ T | γ_out s 1 = 0}) ∧
      (∀ t > s₀, γ_out t 1 = 0 →
        ∃ v_t_in : Fin 4 → ℝ,
          HasDerivWithinAt γ_out v_t_in (Iic t) t ∧
          Tendsto (deriv γ_out) (𝓝[<] t) (𝓝 v_t_in) ∧
          v_t_in 1 < 0 ∧ v_t_in 2 = 0 ∧ v_t_in 3 = 0 ∧
          let v_t_out := transmitAxisVel (metricG h) (γ_out t 0) v_t_in
          HasDerivWithinAt γ_out v_t_out (Ici t) t ∧
          Tendsto (deriv γ_out) (𝓝[>] t) (𝓝 v_t_out) ∧
          IsFutureCausalBondiVec (metricG h) (metricQ h)
            ![γ_out t 0, 0, θ₀, ψ₀] v_t_out ∧
          0 < v_t_out 1 ∧ v_t_out 2 = 0 ∧ v_t_out 3 = 0 ∧
          bondiQuadraticForm (metricG h) (metricQ h) ![γ_out t 0, 0, θ₀, ψ₀] v_t_out =
            bondiQuadraticForm (metricG h) (metricQ h) ![γ_out t 0, 0, θ₀, ψ₀] v_t_in ∧
          metricG h (γ_out t 0) 0 * (metricQ h (γ_out t 0) 0 * v_t_out 0 + v_t_out 1) =
            metricG h (γ_out t 0) 0 * (metricQ h (γ_out t 0) 0 * v_t_in 0 + v_t_in 1)) := by
  obtain ⟨Δ_min, t_n, u_n, v_n, esc_n, hit_n, Δ_n, unext_n, vin_n, vout_n, α_n,
    hΔ_pos, ht0, hu0_n, hv0_n, hesc0, hval, hprops, hnh, hne, hst⟩ :=
    radial_axis_sequence_exists hε₀ hε₁ hh hsol hu₀ hE0 hv0 hv1 hv2 hv3
  exact radial_axis_piecewise_of_seq hε₀ hε₁ hh hu₀ hΔ_pos ht0 hu0_n hv0_n hesc0
    hval hprops hnh hne hst

end Papers.arxiv_2404_19493
