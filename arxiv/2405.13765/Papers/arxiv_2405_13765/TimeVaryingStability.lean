module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Travis E. Gibson, Sawal Acharya, Anjali Parashar, Joseph E. Gaudio, and Anuradha M. Annaswamy,
"On the stability of gradient descent with second order dynamics for time-varying cost
functions", arXiv:2405.13765 (v3), https://arxiv.org/abs/2405.13765. Original paper copyright
(c) 2024-2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2405_13765.ConvexStability

import Papers.arxiv_2405_13765.StrongConvexStability

/-!
# Stability Under Time-Varying Optimal Points

Formalization of Section 2.4 (Theorem 2) of Gibson, Acharya,
Parashar, Gaudio, and Annaswamy (*On the stability of gradient descent with second order dynamics
for time-varying cost functions*, `arXiv:2405.13765v3`): piecewise-constant optimal point
sequences with finitely many changes (`HasFiniteChanges`), per-regime Lyapunov decrease and
geometric contraction on constant-minimizer windows `Set.Ico a b` / `Set.Icc a b`, and global
uniform boundedness and asymptotic/exponential convergence across all three stability regimes
(direct smooth convex, weighted smooth convex, and smooth strongly convex).

## Main declarations

- **Piecewise-constant minimizers with finitely many changes**:
  `Papers.arxiv_2405_13765.HasFiniteChanges`,
  `Papers.arxiv_2405_13765.hasFiniteChanges_def`,
  `Papers.arxiv_2405_13765.hasFiniteChanges_iff`,
  `Papers.arxiv_2405_13765.HasFiniteChanges.exists_eventually_const`,
  `Papers.arxiv_2405_13765.hasFiniteChanges_iff_exists_eventually_const`,
  `Papers.arxiv_2405_13765.HasFiniteChanges.shift`.
- **Per-regime Lyapunov decrease on constant-minimizer windows**:
  `Papers.arxiv_2405_13765.thm3_window_lyap_prop1`,
  `Papers.arxiv_2405_13765.thm3_window_lyap_thm2`,
  `Papers.arxiv_2405_13765.thm3_window_lyap_prop2`.
- **Time-varying optimal point stability and convergence**:
  `Papers.arxiv_2405_13765.thm3_prop1`,
  `Papers.arxiv_2405_13765.thm3_thm2_cleared`,
  `Papers.arxiv_2405_13765.thm3_thm2`,
  `Papers.arxiv_2405_13765.thm3_thm2_convergent_cleared`,
  `Papers.arxiv_2405_13765.thm3_thm2_convergent`,
  `Papers.arxiv_2405_13765.thm3_prop2`,
  `Papers.arxiv_2405_13765.thm3_prop2_of_sigma_lb`.

## Source correspondence

From `main.tex` (`arXiv:2405.13765v3`), Section 2.4:

- Theorem 2 (piecewise-constant optimal points with finitely many changes):
  `Papers.arxiv_2405_13765.HasFiniteChanges`,
  `Papers.arxiv_2405_13765.HasFiniteChanges.exists_eventually_const`,
  `Papers.arxiv_2405_13765.hasFiniteChanges_iff_exists_eventually_const`,
  `Papers.arxiv_2405_13765.HasFiniteChanges.shift`.
- Theorem 2 (per-regime window Lyapunov decrease and contraction):
  `Papers.arxiv_2405_13765.thm3_window_lyap_prop1`,
  `Papers.arxiv_2405_13765.thm3_window_lyap_thm2`,
  `Papers.arxiv_2405_13765.thm3_window_lyap_prop2`.
- Theorem 2 (global boundedness and tail convergence across all three regimes):
  `Papers.arxiv_2405_13765.thm3_prop1`,
  `Papers.arxiv_2405_13765.thm3_thm2_cleared`,
  `Papers.arxiv_2405_13765.thm3_thm2`,
  `Papers.arxiv_2405_13765.thm3_thm2_convergent_cleared`,
  `Papers.arxiv_2405_13765.thm3_thm2_convergent`,
  `Papers.arxiv_2405_13765.thm3_prop2`,
  `Papers.arxiv_2405_13765.thm3_prop2_of_sigma_lb`.
-/

public section

noncomputable section

open Set
open scoped Topology

namespace Papers.arxiv_2405_13765

/-! ### Piecewise-constant minimizers with finitely many changes -/

section PiecewiseConstantMinimizers

/-- A sequence `xStar : ℕ → α` is piecewise constant with finitely many changes when the set of
jump indices `{t : ℕ | xStar (t + 1) ≠ xStar t}` is finite. -/
def HasFiniteChanges {α : Type*} (xStar : ℕ → α) : Prop :=
  {t : ℕ | xStar (t + 1) ≠ xStar t}.Finite

/-- Defining predicate for `Papers.arxiv_2405_13765.HasFiniteChanges`. -/
theorem hasFiniteChanges_def {α : Type*} (xStar : ℕ → α) :
    HasFiniteChanges xStar = {t : ℕ | xStar (t + 1) ≠ xStar t}.Finite := by rfl

/-- Characterization of `Papers.arxiv_2405_13765.HasFiniteChanges`. -/
@[grind =]
theorem hasFiniteChanges_iff {α : Type*} {xStar : ℕ → α} :
    HasFiniteChanges xStar ↔ {t : ℕ | xStar (t + 1) ≠ xStar t}.Finite := Iff.rfl

/-- Any sequence with finitely many changes is eventually constant: there exists `T : ℕ` such
that `xStar t = xStar T` for all `t ≥ T`. -/
theorem HasFiniteChanges.exists_eventually_const {α : Type*} {xStar : ℕ → α}
    (h : HasFiniteChanges xStar) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → xStar t = xStar T := by
  rw [hasFiniteChanges_iff] at h
  obtain ⟨N, hN⟩ := h.bddAbove
  refine ⟨N + 1, fun t ht ↦ ?_⟩
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    have hstep : xStar (t + 1) = xStar t := by
      by_contra hne
      have hle : t ≤ N := hN hne
      omega
    exact hstep.trans ih

/-- Equivalence between `HasFiniteChanges xStar` and eventual constancy of `xStar`. -/
theorem hasFiniteChanges_iff_exists_eventually_const {α : Type*} {xStar : ℕ → α} :
    HasFiniteChanges xStar ↔ ∃ T : ℕ, ∀ t : ℕ, T ≤ t → xStar t = xStar T := by
  refine ⟨HasFiniteChanges.exists_eventually_const, ?_⟩
  rintro ⟨T, hT⟩
  rw [hasFiniteChanges_iff]
  refine (Set.finite_Iio T).subset fun t ht ↦ ?_
  by_cases hle : T ≤ t
  · exfalso
    have h1 : xStar (t + 1) = xStar T := hT (t + 1) (hle.trans (Nat.le_succ t))
    have h2 : xStar t = xStar T := hT t hle
    exact ht (h1.trans h2.symm)
  · exact Nat.lt_of_not_ge hle

/-- Time-shift invariance of `HasFiniteChanges` starting at time `s`. -/
theorem HasFiniteChanges.shift {α : Type*} {xStar : ℕ → α}
    (h : HasFiniteChanges xStar) (s : ℕ) :
    HasFiniteChanges (fun t ↦ xStar (t + s)) := by
  obtain ⟨T, hT⟩ := h.exists_eventually_const
  refine hasFiniteChanges_iff_exists_eventually_const.2 ⟨T, fun t ht ↦ ?_⟩
  rw [hT (t + s) (ht.trans (Nat.le_add_right t s)), hT (T + s) (Nat.le_add_right T s)]

end PiecewiseConstantMinimizers

/-! ### Per-regime Lyapunov decrease on constant-minimizer windows -/

section WindowLyapunov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Per-regime Lyapunov decrease on a constant-minimizer window `Set.Ico a b` under the direct
smooth convex hypotheses: if `xSeg` minimizes `f t` on `Set.univ` for all `t ∈ Set.Ico a b`,
then `lyapV xSeg y z (t + 1) ≤ lyapV xSeg y z t` for all `t ∈ Set.Ico a b`. -/
theorem thm3_window_lyap_prop1 {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L γ μ β normP : ℕ → ℝ} {x y z : ℕ → E} {xSeg : E} {a b : ℕ} {ε : ℝ}
    (hf : IsSmoothConvexBounded f g L)
    (hmin : ∀ t ∈ Set.Ico a b, IsMinOn (f t) Set.univ xSeg)
    (hN : IsSmoothnessUpperBound L normP) (hNpos : ∀ t : ℕ, 0 < normP t)
    (hht : IsHighOrderTuner g γ μ β normP x y z) (hε : 0 < ε)
    (hβ : ∀ t : ℕ, β t ∈ Set.Icc (0 : ℝ) 1) (hμ : ∀ t : ℕ, μ t ∈ Set.Icc ε 1)
    (hγ : ∀ t : ℕ, γ t = μ t / 2) :
    ∀ t ∈ Set.Ico a b, lyapV xSeg y z (t + 1) ≤ lyapV xSeg y z t := by
  intro t ht
  have hμ01 : μ t ∈ Set.Icc (0 : ℝ) 1 := ⟨hε.le.trans (hμ t).1, (hμ t).2⟩
  exact prop1_lyap_succ_le_at (hf.convexOn t) (hf.hasLipschitzGrad t) (hmin t ht)
    (hN.le t) (hNpos t) (hβ t) hμ01 (hγ t) (hht.x_eq t) (hht.y_succ t) (hht.z_succ t)

/-- Per-regime weighted Lyapunov decrease on a constant-minimizer window `Set.Ico a b` under
`thm2QuadCondCleared`: if `xSeg` minimizes `f t` on `Set.univ` for all `t ∈ Set.Ico a b`, then
`lyapW ξ xSeg y z (t + 1) ≤ lyapW ξ xSeg y z t` for all `t ∈ Set.Ico a b`. -/
theorem thm3_window_lyap_thm2 {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L γ μ β normP ξ lam : ℕ → ℝ} {x y z : ℕ → E} {xSeg : E} {a b : ℕ} {ε : ℝ}
    (hf : IsSmoothConvexBounded f g L)
    (hmin : ∀ t ∈ Set.Ico a b, IsMinOn (f t) Set.univ xSeg)
    (hN : IsSmoothnessUpperBound L normP) (hNpos : ∀ t : ℕ, 0 < normP t)
    (hht : IsHighOrderTuner g γ μ β normP x y z) (hε : 0 < ε)
    (hlam : ∀ t : ℕ, lam t ∈ Set.Icc (0 : ℝ) (1 - ε))
    (hξ : ∀ t : ℕ, ε ≤ ξ t)
    (hquad : ∀ t : ℕ, thm2QuadCondCleared γ μ β ξ lam t) :
    ∀ t ∈ Set.Ico a b, lyapW ξ xSeg y z (t + 1) ≤ lyapW ξ xSeg y z t := by
  intro t ht
  exact thm2_lyap_succ_le_at (hf.convexOn t) (hf.hasLipschitzGrad t) (hmin t ht)
    (hN.le t) (hNpos t) (hlam t).1 ((hlam t).2.trans (sub_le_self 1 hε.le))
    (hε.le.trans (hξ (t + 1))) (hquad t) (hht.x_eq t) (hht.y_succ t) (hht.z_succ t)

/-- Per-regime Lyapunov contraction on a constant-minimizer window `Set.Ico a b` and geometric
decay on `Set.Icc a b` under strong convexity (`0 ≤ σ_t`) with contraction rate lower bound
`ωMin`: if `xSeg` minimizes `f t` on `Set.univ` for all `t ∈ Set.Ico a b`, then
`lyapV xSeg y z (t + 1) ≤ (1 - ωMin) * lyapV xSeg y z t` on `Set.Ico a b` and
`lyapV xSeg y z t ≤ (1 - ωMin) ^ (t - a) * lyapV xSeg y z a` on `Set.Icc a b`. -/
theorem thm3_window_lyap_prop2 {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L σ γ μ β normP ν : ℕ → ℝ} {x y z : ℕ → E} {xSeg : E} {a b : ℕ}
    {ε βMin ωMin : ℝ}
    (hf : IsSmoothConvexBounded f g L)
    (hsc : ∀ t : ℕ, StrongConvexOn Set.univ (σ t) (f t))
    (hσ : ∀ t : ℕ, 0 ≤ σ t)
    (hmin : ∀ t ∈ Set.Ico a b, IsMinOn (f t) Set.univ xSeg)
    (hN : IsSmoothnessUpperBound L normP) (hN_pos : ∀ t : ℕ, 0 < normP t)
    (hht : IsHighOrderTuner g γ μ β normP x y z)
    (hε : 0 < ε) (hβMin : 0 < βMin)
    (hβ : ∀ t : ℕ, β t ∈ Set.Icc βMin 1)
    (hμ : ∀ t : ℕ, μ t ∈ Set.Icc ε 1)
    (hγ : ∀ t : ℕ, γ t = μ t / 2)
    (hν : ∀ t : ℕ, ν t ∈ Set.Icc ε (1 - ε))
    (hω : ∀ t : ℕ, ωMin ≤ prop2Omega μ β ν σ normP t) :
    (∀ t ∈ Set.Ico a b,
      lyapV xSeg y z (t + 1) ≤ (1 - ωMin) * lyapV xSeg y z t) ∧
    (∀ t ∈ Set.Icc a b,
      lyapV xSeg y z t ≤ (1 - ωMin) ^ (t - a) * lyapV xSeg y z a) := by
  have hstep : ∀ t ∈ Set.Ico a b,
      lyapV xSeg y z (t + 1) ≤ (1 - ωMin) * lyapV xSeg y z t := by
    intro t ht
    have h1 := prop2_lyap_step_le_at (hsc t) (hσ t) (hf.hasLipschitzGrad t)
      (hmin t ht) (hN.le t) (hN_pos t) ⟨hβMin.le.trans (hβ t).1, (hβ t).2⟩
      ⟨hε.le.trans (hμ t).1, (hμ t).2⟩ (hγ t)
      ⟨hε.trans_le (hν t).1, (hν t).2.trans_lt (sub_lt_self 1 hε)⟩
      (hht.x_eq t) (hht.y_succ t) (hht.z_succ t)
    have hsub : 1 - prop2Omega μ β ν σ normP t ≤ 1 - ωMin := sub_le_sub_left (hω t) 1
    exact h1.trans (mul_le_mul_of_nonneg_right hsub (lyapV_nonneg xSeg y z t))
  refine ⟨hstep, fun t ht ↦ ?_⟩
  have hω1 : ωMin ≤ 1 :=
    (hω 0).trans (prop2Omega_le_one μ σ normP ⟨hβMin.le.trans (hβ 0).1, (hβ 0).2⟩
      ⟨hε.le.trans (hν 0).1, (hν 0).2.trans (sub_le_self 1 hε.le)⟩)
  have h1ω : 0 ≤ 1 - ωMin := sub_nonneg.2 hω1
  have hkind : ∀ k : ℕ, a + k ≤ b →
      lyapV xSeg y z (a + k) ≤ (1 - ωMin) ^ k * lyapV xSeg y z a := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : a + k ≤ b := by omega
      have hmem : a + k ∈ Set.Ico a b := ⟨Nat.le_add_right a k, by omega⟩
      have hs1 := hstep (a + k) hmem
      have hs2 := mul_le_mul_of_nonneg_left (ih hk') h1ω
      rw [← Nat.add_assoc, pow_succ']
      linarith
  obtain ⟨hat, htb⟩ := ht
  have hle : a + (t - a) ≤ b := by omega
  simpa [Nat.add_sub_of_le hat] using hkind (t - a) hle

end WindowLyapunov

/-! ### Global stability and convergence under time-varying optimal points -/

section TimeVaryingHelpers

private lemma bddAbove_of_bddAbove_shift {φ : ℕ → ℝ} (T : ℕ)
    (h : BddAbove (Set.range fun s ↦ φ (s + T))) :
    BddAbove (Set.range φ) := by
  induction T generalizing φ with
  | zero => simpa using h
  | succ T ih =>
    have h1 : BddAbove (Set.range fun s ↦ (fun u ↦ φ (u + 1)) (s + T)) := by
      refine h.mono ?_
      rintro _ ⟨s, rfl⟩
      exact ⟨s, congrArg φ (Nat.add_assoc s T 1).symm⟩
    obtain ⟨M, hM⟩ := ih (φ := fun u ↦ φ (u + 1)) h1
    refine ⟨max (φ 0) M, ?_⟩
    rintro _ ⟨_ | t, rfl⟩
    · exact le_max_left _ _
    · exact (hM (Set.mem_range_self t)).trans (le_max_right _ _)

private lemma unshift_time_varying_bounds {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → E → ℝ} {g : ℕ → E → E} {x y z xStar : ℕ → E} {T : ℕ}
    (hT : ∀ t : ℕ, T ≤ t → xStar t = xStar T)
    (hz : BddAbove (Set.range fun s ↦ ‖z (s + T)‖))
    (hy : BddAbove (Set.range fun s ↦ ‖y (s + T)‖))
    (hx : BddAbove (Set.range fun s ↦ ‖x (s + T)‖))
    (hg : BddAbove (Set.range fun s ↦ ‖g (s + T) (x (s + T))‖))
    (hxS : BddAbove (Set.range fun s ↦ ‖x (s + T) - xStar T‖))
    (hfS : BddAbove (Set.range fun s ↦ f (s + T) (x (s + T)) - f (s + T) (xStar T))) :
    BddAbove (Set.range fun t ↦ ‖z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t‖) ∧
      BddAbove (Set.range fun t ↦ ‖g t (x t)‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t - xStar t‖) ∧
      BddAbove (Set.range fun t ↦ f t (x t) - f t (xStar t)) := by
  have hxS' : BddAbove (Set.range fun s ↦ ‖x (s + T) - xStar (s + T)‖) := by
    simpa [fun s ↦ hT (s + T) (Nat.le_add_left T s)] using hxS
  have hfS' : BddAbove (Set.range fun s ↦ f (s + T) (x (s + T)) - f (s + T) (xStar (s + T))) := by
    simpa [fun s ↦ hT (s + T) (Nat.le_add_left T s)] using hfS
  exact ⟨bddAbove_of_bddAbove_shift T hz, bddAbove_of_bddAbove_shift T hy,
    bddAbove_of_bddAbove_shift T hx, bddAbove_of_bddAbove_shift T hg,
    bddAbove_of_bddAbove_shift T hxS', bddAbove_of_bddAbove_shift T hfS'⟩

private lemma unshift_abs_obj_bound {E : Type*} {f : ℕ → E → ℝ} {x xStar : ℕ → E} {T : ℕ}
    (hT : ∀ t : ℕ, T ≤ t → xStar t = xStar T)
    (hshift : BddAbove (Set.range fun s ↦ |f (s + T) (xStar T)|) →
      BddAbove (Set.range fun s ↦ |f (s + T) (x (s + T))|))
    (habs : BddAbove (Set.range fun t ↦ |f t (xStar t)|)) :
    BddAbove (Set.range fun t ↦ |f t (x t)|) := by
  obtain ⟨M, hM⟩ := habs
  have habsT : BddAbove (Set.range fun s ↦ |f (s + T) (xStar T)|) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨s, rfl⟩
    rw [← hT (s + T) (Nat.le_add_left T s)]
    exact hM (Set.mem_range_self (s + T))
  exact bddAbove_of_bddAbove_shift T (hshift habsT)

private lemma hasCommonMinimizer_shift_of_eventually_const {E : Type*}
    {f : ℕ → E → ℝ} {xStar : ℕ → E} {T : ℕ}
    (hmin : ∀ t : ℕ, IsMinOn (f t) Set.univ (xStar t))
    (hT : ∀ t : ℕ, T ≤ t → xStar t = xStar T) :
    HasCommonMinimizer (fun s ↦ f (s + T)) (xStar T) := by
  rw [hasCommonMinimizer_iff]
  intro s
  rw [← hT (s + T) (Nat.le_add_left T s)]
  exact hmin (s + T)

private lemma tendsto_sub_min_of_shift {E : Type*} {f : ℕ → E → ℝ} {x xStar : ℕ → E} {T : ℕ}
    (hT : ∀ t : ℕ, T ≤ t → xStar t = xStar T)
    (htend : Filter.Tendsto (fun s ↦ f (s + T) (x (s + T)) - f (s + T) (xStar T))
      Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun t ↦ f t (x t) - f t (xStar t)) Filter.atTop (𝓝 0) := by
  have htend' : Filter.Tendsto (fun s ↦ f (s + T) (x (s + T)) - f (s + T) (xStar (s + T)))
      Filter.atTop (𝓝 0) := by
    simpa [fun s ↦ hT (s + T) (Nat.le_add_left T s)] using htend
  exact (Filter.tendsto_add_atTop_iff_nat T).1 htend'

private lemma thm2C5_shift (γ μ ξ lam : ℕ → ℝ) (T t : ℕ) :
    thm2C5 (fun s ↦ γ (s + T)) (fun s ↦ μ (s + T)) (fun s ↦ ξ (s + T))
      (fun s ↦ lam (s + T)) t = thm2C5 γ μ ξ lam (t + T) := by
  simp only [thm2C5_def, Nat.succ_add]

private lemma thm2C6_shift (γ μ ξ : ℕ → ℝ) (T t : ℕ) :
    thm2C6 (fun s ↦ γ (s + T)) (fun s ↦ μ (s + T)) (fun s ↦ ξ (s + T)) t =
      thm2C6 γ μ ξ (t + T) := by
  simp only [thm2C6_def, Nat.succ_add]

private lemma thm2D7_shift (ξ β : ℕ → ℝ) (T t : ℕ) :
    thm2D7 (fun s ↦ ξ (s + T)) (fun s ↦ β (s + T)) t = thm2D7 ξ β (t + T) := by
  simp only [thm2D7_def, Nat.succ_add]

private lemma thm2QuadCondCleared_shift {γ μ β ξ lam : ℕ → ℝ} {T : ℕ}
    (h : ∀ t : ℕ, thm2QuadCondCleared γ μ β ξ lam t) (t : ℕ) :
    thm2QuadCondCleared (fun s ↦ γ (s + T)) (fun s ↦ μ (s + T)) (fun s ↦ β (s + T))
      (fun s ↦ ξ (s + T)) (fun s ↦ lam (s + T)) t := by
  rw [thm2QuadCondCleared_iff, thm2C5_shift, thm2C6_shift, thm2D7_shift]
  exact thm2QuadCondCleared_iff.1 (h (t + T))

end TimeVaryingHelpers

section TimeVaryingStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Time-varying optimal point stability and convergence under direct smooth convex hypotheses:
if `xStar : ℕ → E` is a global minimizer sequence with finitely many changes (`HasFiniteChanges`),
then all High-Order Tuner trajectories, gradients, and suboptimality gaps remain uniformly
bounded over all `t : ℕ`, there is a final change time `T` after which `xStar t = xStar T` and
`lyapV (xStar T) y z` is non-increasing, and `f_t(x_t) - f_t(x_t^*) → 0`. -/
theorem thm3_prop1 {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L γ μ β normP : ℕ → ℝ} {x y z xStar : ℕ → E} {ε : ℝ}
    (hf : IsSmoothConvexBounded f g L)
    (hN : IsSmoothnessUpperBound L normP) (hNpos : ∀ t : ℕ, 0 < normP t)
    (hht : IsHighOrderTuner g γ μ β normP x y z)
    (hxStar : HasFiniteChanges xStar)
    (hmin : ∀ t : ℕ, IsMinOn (f t) Set.univ (xStar t))
    (hε : 0 < ε)
    (hβ : ∀ t : ℕ, β t ∈ Set.Icc (0 : ℝ) 1) (hμ : ∀ t : ℕ, μ t ∈ Set.Icc ε 1)
    (hγ : ∀ t : ℕ, γ t = μ t / 2) :
    BddAbove (Set.range fun t ↦ ‖z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t‖) ∧
      BddAbove (Set.range fun t ↦ ‖g t (x t)‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t - xStar t‖) ∧
      BddAbove (Set.range fun t ↦ f t (x t) - f t (xStar t)) ∧
      (BddAbove (Set.range fun t ↦ |f t (xStar t)|) →
        BddAbove (Set.range fun t ↦ |f t (x t)|)) ∧
      (∃ T : ℕ, (∀ t ≥ T, xStar t = xStar T) ∧
        (∀ t ≥ T, lyapV (xStar T) y z (t + 1) ≤ lyapV (xStar T) y z t)) ∧
      Filter.Tendsto (fun t ↦ f t (x t) - f t (xStar t)) Filter.atTop (𝓝 0) := by
  obtain ⟨T, hT⟩ := hxStar.exists_eventually_const
  have hminT := hasCommonMinimizer_shift_of_eventually_const hmin hT
  obtain ⟨hanti', _, _, hz', _, hy', hxS', hx', hg', hfS', hfAbs', htend'⟩ :=
    prop1 (hf.shift T) hminT (hN.shift T) (fun s ↦ hNpos (s + T)) (hht.shift T) hε
      (fun s ↦ hβ (s + T)) (fun s ↦ hμ (s + T)) (fun s ↦ hγ (s + T))
  obtain ⟨hz, hy, hx, hg, hxS, hfS⟩ :=
    unshift_time_varying_bounds hT hz' hy' hx' hg' hxS' hfS'
  have hlyap : ∀ t ≥ T, lyapV (xStar T) y z (t + 1) ≤ lyapV (xStar T) y z t := fun t ht ↦ by
    have hle := hanti' (Nat.le_succ (t - T))
    rw [lyapV_shift, lyapV_shift, Nat.succ_add, Nat.sub_add_cancel ht] at hle
    exact hle
  exact ⟨hz, hy, hx, hg, hxS, hfS, unshift_abs_obj_bound hT hfAbs', ⟨T, hT, hlyap⟩,
    tendsto_sub_min_of_shift hT htend'⟩

/-- Time-varying optimal point uniform boundedness under weighted smooth convex hypotheses with
cleared-denominator quadratic stability condition `thm2QuadCondCleared`: all trajectories,
gradients, and suboptimality gaps remain uniformly bounded over all `t : ℕ`, and after the final
minimizer change time `T`, `lyapW ξ (xStar T) y z` is non-increasing. -/
theorem thm3_thm2_cleared {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L γ μ β normP ξ lam : ℕ → ℝ} {x y z xStar : ℕ → E} {ε : ℝ}
    (hf : IsSmoothConvexBounded f g L)
    (hN : IsSmoothnessUpperBound L normP) (hNpos : ∀ t : ℕ, 0 < normP t)
    (hht : IsHighOrderTuner g γ μ β normP x y z)
    (hxStar : HasFiniteChanges xStar)
    (hmin : ∀ t : ℕ, IsMinOn (f t) Set.univ (xStar t))
    (hε : 0 < ε)
    (hlam : ∀ t : ℕ, lam t ∈ Set.Icc (0 : ℝ) (1 - ε))
    (hξ : ∀ t : ℕ, ε ≤ ξ t)
    (hquad : ∀ t : ℕ, thm2QuadCondCleared γ μ β ξ lam t) :
    BddAbove (Set.range fun t ↦ ‖z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t‖) ∧
      BddAbove (Set.range fun t ↦ ‖g t (x t)‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t - xStar t‖) ∧
      BddAbove (Set.range fun t ↦ f t (x t) - f t (xStar t)) ∧
      (BddAbove (Set.range fun t ↦ |f t (xStar t)|) →
        BddAbove (Set.range fun t ↦ |f t (x t)|)) ∧
      (∃ T : ℕ, (∀ t ≥ T, xStar t = xStar T) ∧
        (∀ t ≥ T, lyapW ξ (xStar T) y z (t + 1) ≤ lyapW ξ (xStar T) y z t)) := by
  obtain ⟨T, hT⟩ := hxStar.exists_eventually_const
  have hminT := hasCommonMinimizer_shift_of_eventually_const hmin hT
  obtain ⟨hanti', _, _, hz', _, hy', _, hxS', hx', hg', hfS', hfAbs'⟩ :=
    thm2_bounded_cleared (hf.shift T) hminT (hN.shift T) (fun s ↦ hNpos (s + T))
      (hht.shift T) hε (fun s ↦ hlam (s + T)) (fun s ↦ hξ (s + T))
      (thm2QuadCondCleared_shift hquad)
  obtain ⟨hz, hy, hx, hg, hxS, hfS⟩ :=
    unshift_time_varying_bounds hT hz' hy' hx' hg' hxS' hfS'
  have hlyap : ∀ t ≥ T, lyapW ξ (xStar T) y z (t + 1) ≤ lyapW ξ (xStar T) y z t := fun t ht ↦ by
    have hle := hanti' (Nat.le_succ (t - T))
    rw [lyapW_shift, lyapW_shift, Nat.succ_add, Nat.sub_add_cancel ht] at hle
    exact hle
  exact ⟨hz, hy, hx, hg, hxS, hfS, unshift_abs_obj_bound hT hfAbs', ⟨T, hT, hlyap⟩⟩

/-- Time-varying optimal point uniform boundedness under weighted smooth convex hypotheses with
quadratic stability condition `thm2QuadCond`: all trajectories, gradients, and suboptimality gaps
remain uniformly bounded over all `t : ℕ`, and after the final minimizer change time `T`,
`lyapW ξ (xStar T) y z` is non-increasing. -/
theorem thm3_thm2 {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L γ μ β normP ξ lam : ℕ → ℝ} {x y z xStar : ℕ → E} {ε : ℝ}
    (hf : IsSmoothConvexBounded f g L)
    (hN : IsSmoothnessUpperBound L normP) (hNpos : ∀ t : ℕ, 0 < normP t)
    (hht : IsHighOrderTuner g γ μ β normP x y z)
    (hxStar : HasFiniteChanges xStar)
    (hmin : ∀ t : ℕ, IsMinOn (f t) Set.univ (xStar t))
    (hε : 0 < ε)
    (hlam : ∀ t : ℕ, lam t ∈ Set.Icc (0 : ℝ) (1 - ε))
    (hξ : ∀ t : ℕ, ε ≤ ξ t)
    (hquad : ∀ t : ℕ, thm2QuadCond γ μ β ξ lam t) :
    BddAbove (Set.range fun t ↦ ‖z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t‖) ∧
      BddAbove (Set.range fun t ↦ ‖g t (x t)‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t - xStar t‖) ∧
      BddAbove (Set.range fun t ↦ f t (x t) - f t (xStar t)) ∧
      (BddAbove (Set.range fun t ↦ |f t (xStar t)|) →
        BddAbove (Set.range fun t ↦ |f t (x t)|)) ∧
      (∃ T : ℕ, (∀ t ≥ T, xStar t = xStar T) ∧
        (∀ t ≥ T, lyapW ξ (xStar T) y z (t + 1) ≤ lyapW ξ (xStar T) y z t)) :=
  thm3_thm2_cleared hf hN hNpos hht hxStar hmin hε hlam hξ
    fun t ↦ (hquad t).to_cleared (hε.trans_le (hξ (t + 1)))

/-- Time-varying optimal point uniform boundedness and asymptotic suboptimality convergence under
weighted smooth convex hypotheses with cleared-denominator quadratic stability condition
`thm2QuadCondCleared` and uniform positive step lower bound `0 < γMin ≤ γ_t`. -/
theorem thm3_thm2_convergent_cleared {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L γ μ β normP ξ lam : ℕ → ℝ} {x y z xStar : ℕ → E} {ε γMin : ℝ}
    (hf : IsSmoothConvexBounded f g L)
    (hN : IsSmoothnessUpperBound L normP) (hNpos : ∀ t : ℕ, 0 < normP t)
    (hht : IsHighOrderTuner g γ μ β normP x y z)
    (hxStar : HasFiniteChanges xStar)
    (hmin : ∀ t : ℕ, IsMinOn (f t) Set.univ (xStar t))
    (hε : 0 < ε)
    (hlam : ∀ t : ℕ, lam t ∈ Set.Icc (0 : ℝ) (1 - ε))
    (hξ : ∀ t : ℕ, ε ≤ ξ t)
    (hγMin : 0 < γMin) (hγ : ∀ t : ℕ, γMin ≤ γ t)
    (hquad : ∀ t : ℕ, thm2QuadCondCleared γ μ β ξ lam t) :
    BddAbove (Set.range fun t ↦ ‖z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t‖) ∧
      BddAbove (Set.range fun t ↦ ‖g t (x t)‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t - xStar t‖) ∧
      BddAbove (Set.range fun t ↦ f t (x t) - f t (xStar t)) ∧
      (BddAbove (Set.range fun t ↦ |f t (xStar t)|) →
        BddAbove (Set.range fun t ↦ |f t (x t)|)) ∧
      (∃ T : ℕ, (∀ t ≥ T, xStar t = xStar T) ∧
        (∀ t ≥ T, lyapW ξ (xStar T) y z (t + 1) ≤ lyapW ξ (xStar T) y z t)) ∧
      Filter.Tendsto (fun t ↦ f t (x t) - f t (xStar t)) Filter.atTop (𝓝 0) := by
  obtain ⟨hz, hy, hx, hg, hxS, hfS, hfAbs, hlyap⟩ :=
    thm3_thm2_cleared hf hN hNpos hht hxStar hmin hε hlam hξ hquad
  obtain ⟨T, hT⟩ := hxStar.exists_eventually_const
  have htend' := thm2_convergent_cleared (hf.shift T)
    (hasCommonMinimizer_shift_of_eventually_const hmin hT) (hN.shift T)
    (fun s ↦ hNpos (s + T)) (hht.shift T) hε (fun s ↦ hlam (s + T)) (fun s ↦ hξ (s + T))
    hγMin (fun s ↦ hγ (s + T)) (thm2QuadCondCleared_shift hquad)
  exact ⟨hz, hy, hx, hg, hxS, hfS, hfAbs, hlyap, tendsto_sub_min_of_shift hT htend'⟩

/-- Time-varying optimal point uniform boundedness and asymptotic suboptimality convergence under
weighted smooth convex hypotheses with quadratic stability condition `thm2QuadCond` and uniform
positive step lower bound `0 < γMin ≤ γ_t`. -/
theorem thm3_thm2_convergent {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L γ μ β normP ξ lam : ℕ → ℝ} {x y z xStar : ℕ → E} {ε γMin : ℝ}
    (hf : IsSmoothConvexBounded f g L)
    (hN : IsSmoothnessUpperBound L normP) (hNpos : ∀ t : ℕ, 0 < normP t)
    (hht : IsHighOrderTuner g γ μ β normP x y z)
    (hxStar : HasFiniteChanges xStar)
    (hmin : ∀ t : ℕ, IsMinOn (f t) Set.univ (xStar t))
    (hε : 0 < ε)
    (hlam : ∀ t : ℕ, lam t ∈ Set.Icc (0 : ℝ) (1 - ε))
    (hξ : ∀ t : ℕ, ε ≤ ξ t)
    (hγMin : 0 < γMin) (hγ : ∀ t : ℕ, γMin ≤ γ t)
    (hquad : ∀ t : ℕ, thm2QuadCond γ μ β ξ lam t) :
    BddAbove (Set.range fun t ↦ ‖z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t‖) ∧
      BddAbove (Set.range fun t ↦ ‖g t (x t)‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t - xStar t‖) ∧
      BddAbove (Set.range fun t ↦ f t (x t) - f t (xStar t)) ∧
      (BddAbove (Set.range fun t ↦ |f t (xStar t)|) →
        BddAbove (Set.range fun t ↦ |f t (x t)|)) ∧
      (∃ T : ℕ, (∀ t ≥ T, xStar t = xStar T) ∧
        (∀ t ≥ T, lyapW ξ (xStar T) y z (t + 1) ≤ lyapW ξ (xStar T) y z t)) ∧
      Filter.Tendsto (fun t ↦ f t (x t) - f t (xStar t)) Filter.atTop (𝓝 0) :=
  thm3_thm2_convergent_cleared hf hN hNpos hht hxStar hmin hε hlam hξ hγMin hγ
    fun t ↦ (hquad t).to_cleared (hε.trans_le (hξ (t + 1)))

/-- Time-varying optimal point uniform boundedness and tail exponential convergence under
strong convexity with uniform ratio lower bound `0 < rMin ≤ σ_t / normP_t`: if `xStar : ℕ → E`
is a global minimizer sequence with finitely many changes (`HasFiniteChanges`), then all
trajectories, gradients, and suboptimality gaps remain uniformly bounded over all `t : ℕ`, and
there exist a final change time `T : ℕ` and contraction rate `ωMin ∈ (0, 1]` such that
`xStar t = xStar T` for all `t ≥ T`, `lyapV (xStar T) y z t` and `‖x t - xStar T‖ ^ 2` decay
geometrically with factor `1 - ωMin` for `t ≥ T`, `‖x t - xStar t‖ → 0`, and `x t → xStar T`. -/
theorem thm3_prop2 {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L σ γ μ β normP ν : ℕ → ℝ} {x y z xStar : ℕ → E} {rMin ε βMin : ℝ}
    (hf : IsSmoothConvexBounded f g L)
    (hsc : ∀ t : ℕ, StrongConvexOn Set.univ (σ t) (f t))
    (hrMin : 0 < rMin) (hr : ∀ t : ℕ, rMin ≤ σ t / normP t)
    (hN : IsSmoothnessUpperBound L normP) (hNpos : ∀ t : ℕ, 0 < normP t)
    (hht : IsHighOrderTuner g γ μ β normP x y z)
    (hxStar : HasFiniteChanges xStar)
    (hmin : ∀ t : ℕ, IsMinOn (f t) Set.univ (xStar t))
    (hε : 0 < ε) (hβMin : 0 < βMin)
    (hβ : ∀ t : ℕ, β t ∈ Set.Icc βMin 1)
    (hμ : ∀ t : ℕ, μ t ∈ Set.Icc ε 1)
    (hγ : ∀ t : ℕ, γ t = μ t / 2)
    (hν : ∀ t : ℕ, ν t ∈ Set.Icc ε (1 - ε)) :
    BddAbove (Set.range fun t ↦ ‖z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t‖) ∧
      BddAbove (Set.range fun t ↦ ‖g t (x t)‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t - xStar t‖) ∧
      BddAbove (Set.range fun t ↦ f t (x t) - f t (xStar t)) ∧
      (∃ T : ℕ, ∃ ωMin : ℝ, 0 < ωMin ∧ ωMin ≤ 1 ∧
        (∀ t ≥ T, xStar t = xStar T) ∧
        (∀ t ≥ T, lyapV (xStar T) y z t ≤ (1 - ωMin) ^ (t - T) * lyapV (xStar T) y z T) ∧
        (∀ t ≥ T,
          ‖x t - xStar T‖ ^ 2 ≤ 2 * (1 - ωMin) ^ (t - T) * lyapV (xStar T) y z T) ∧
        Filter.Tendsto (fun t ↦ ‖x t - xStar t‖) Filter.atTop (𝓝 0) ∧
        Filter.Tendsto x Filter.atTop (𝓝 (xStar T))) := by
  obtain ⟨T, hT⟩ := hxStar.exists_eventually_const
  have hminT := hasCommonMinimizer_shift_of_eventually_const hmin hT
  obtain ⟨_, ⟨ωMin, hω_pos, hω_le, _, hdecay', hx_decay'⟩, _, hx_lim', _, _, hz', _, hy',
      hxS', hx', hg', hfS'⟩ :=
    prop2 (hf.shift T) (fun s ↦ hsc (s + T)) hrMin (fun s ↦ hr (s + T)) hminT (hN.shift T)
      (fun s ↦ hNpos (s + T)) (hht.shift T) hε hβMin (fun s ↦ hβ (s + T))
      (fun s ↦ hμ (s + T)) (fun s ↦ hγ (s + T)) (fun s ↦ hν (s + T))
  obtain ⟨hz, hy, hx, hg, hxS, hfS⟩ :=
    unshift_time_varying_bounds hT hz' hy' hx' hg' hxS' hfS'
  have hV_decay : ∀ t ≥ T,
      lyapV (xStar T) y z t ≤ (1 - ωMin) ^ (t - T) * lyapV (xStar T) y z T := by
    intro t ht
    have h1 := hdecay' (t - T)
    rw [lyapV_shift, lyapV_shift, Nat.sub_add_cancel ht, Nat.zero_add] at h1
    exact h1
  have hx_decay : ∀ t ≥ T,
      ‖x t - xStar T‖ ^ 2 ≤ 2 * (1 - ωMin) ^ (t - T) * lyapV (xStar T) y z T := by
    intro t ht
    have h1 := hx_decay' (t - T)
    rw [lyapV_shift, Nat.sub_add_cancel ht, Nat.zero_add] at h1
    exact h1
  have hx_lim : Filter.Tendsto x Filter.atTop (𝓝 (xStar T)) :=
    (Filter.tendsto_add_atTop_iff_nat T).1 hx_lim'
  have hx_norm_lim : Filter.Tendsto (fun t ↦ ‖x t - xStar t‖) Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun s ↦ ‖x (s + T) - xStar T‖) Filter.atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 hx_lim'
    have h2 : Filter.Tendsto (fun s ↦ ‖x (s + T) - xStar (s + T)‖) Filter.atTop (𝓝 0) := by
      simpa [fun s ↦ hT (s + T) (Nat.le_add_left T s)] using h1
    exact (Filter.tendsto_add_atTop_iff_nat T).1 h2
  exact ⟨hz, hy, hx, hg, hxS, hfS,
    ⟨T, ωMin, hω_pos, hω_le, hT, hV_decay, hx_decay, hx_norm_lim, hx_lim⟩⟩

/-- Specialization of `thm3_prop2` under a uniform strong-convexity lower bound
`0 < σMin ≤ σ_t`. -/
theorem thm3_prop2_of_sigma_lb {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L σ γ μ β normP ν : ℕ → ℝ} {x y z xStar : ℕ → E} {σMin ε βMin : ℝ}
    (hf : IsSmoothConvexBounded f g L)
    (hsc : ∀ t : ℕ, StrongConvexOn Set.univ (σ t) (f t))
    (hσMin : 0 < σMin) (hσ : ∀ t : ℕ, σMin ≤ σ t)
    (hN : IsSmoothnessUpperBound L normP) (hNpos : ∀ t : ℕ, 0 < normP t)
    (hht : IsHighOrderTuner g γ μ β normP x y z)
    (hxStar : HasFiniteChanges xStar)
    (hmin : ∀ t : ℕ, IsMinOn (f t) Set.univ (xStar t))
    (hε : 0 < ε) (hβMin : 0 < βMin)
    (hβ : ∀ t : ℕ, β t ∈ Set.Icc βMin 1)
    (hμ : ∀ t : ℕ, μ t ∈ Set.Icc ε 1)
    (hγ : ∀ t : ℕ, γ t = μ t / 2)
    (hν : ∀ t : ℕ, ν t ∈ Set.Icc ε (1 - ε)) :
    BddAbove (Set.range fun t ↦ ‖z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t‖) ∧
      BddAbove (Set.range fun t ↦ ‖g t (x t)‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t - xStar t‖) ∧
      BddAbove (Set.range fun t ↦ f t (x t) - f t (xStar t)) ∧
      (∃ T : ℕ, ∃ ωMin : ℝ, 0 < ωMin ∧ ωMin ≤ 1 ∧
        (∀ t ≥ T, xStar t = xStar T) ∧
        (∀ t ≥ T, lyapV (xStar T) y z t ≤ (1 - ωMin) ^ (t - T) * lyapV (xStar T) y z T) ∧
        (∀ t ≥ T,
          ‖x t - xStar T‖ ^ 2 ≤ 2 * (1 - ωMin) ^ (t - T) * lyapV (xStar T) y z T) ∧
        Filter.Tendsto (fun t ↦ ‖x t - xStar t‖) Filter.atTop (𝓝 0) ∧
        Filter.Tendsto x Filter.atTop (𝓝 (xStar T))) := by
  obtain ⟨normPMax, hN_le⟩ := hN.exists_upperBound
  have hNMax : 0 < normPMax := (hNpos 0).trans_le (hN_le 0)
  exact thm3_prop2 hf hsc (div_pos hσMin hNMax)
    (fun t ↦ div_le_div₀ (hσMin.le.trans (hσ t)) (hσ t) (hNpos t) (hN_le t))
    hN hNpos hht hxStar hmin hε hβMin hβ hμ hγ hν

end TimeVaryingStability

end Papers.arxiv_2405_13765

end
