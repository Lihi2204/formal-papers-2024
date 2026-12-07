module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Bouillon, Toon Ingelaere, Giovanni
   Samaey, "Single-ensemble multilevel Monte Carlo for discrete ensemble Kalman methods",
   arXiv:2405.10146 (2024), https://arxiv.org/abs/2405.10146. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2405_10146.Framework

/-!
# Bridge Particles, $L^{\ge 2}$ Propagation, Auxiliary Estimates, and Level Scaling Helpers

Formalizes the auxiliary bridge particle estimates from Section 5
together with $L^{\ge 2}$ propagation and level/sample-count asymptotic helpers from Section 4
of Arne Bouillon, Toon Ingelaere, and Giovanni Samaey, *Single-ensemble multilevel Monte Carlo for
discrete ensemble Kalman methods* (`arXiv:2405.10146v2`, `ms.tex`):

1. **$L^{\ge 2}$ propagation**: inductive closure of `MemLpGeTwo` for `meanFieldParticle`,
   `auxParticle`, and their forward-model evaluations.
2. **Lemma 1 & Corollary 1**:
   convergence of the auxiliary particle $\bar u_n^\ell$ to the mean-field particle $\bar u_n$
   at rate $2^{-\beta \ell / 2}$ (`meanFieldParticle_sub_auxParticle_le` and uniform-in-$n$ form),
   and level-difference bound for $\bar u_n^{\ell+1} - \bar u_n^\ell$
   (`auxParticle_succ_sub_auxParticle_le`).
3. **Lemma 3**: convergence of $\Theta^{\mathcal G_L}[\bar u_n^L]$
   to $\Theta^{\mathcal G}[\bar u_n]$ at rate $\varepsilon$ (`theta_auxParticle_sub_meanField_le`).
4. **Level, sample-count, and geometric-sum helpers**: asymptotic equivalences for
   $2^{-\beta L / 2}$, $2^{\gamma L}$, and $L = \lfloor 2 \log_2(\varepsilon^{-1}) / \beta \rfloor$,
   lower bound $1 \le J_\ell^{\mathrm{ideal}}$, two-sided bounds for `mlSampleCount`, and finite
   geometric series estimates used in both single-level and multilevel convergence proofs.

## Main declarations

* `hasLaw_comp_measurePreserving`: pushforward of `HasLaw` under `MeasurePreserving`.
* `memLpGeTwo_meanFieldParticle`, `memLpGeTwo_evalModel_meanFieldParticle`,
  `memLpGeTwo_auxParticle`, `memLpGeTwo_evalModel_auxParticle`: $L^{\ge 2}$ propagation.
* `meanFieldParticle_sub_auxParticle_le`, `meanFieldParticle_sub_auxParticle_le_uniform`,
  `auxParticle_succ_sub_auxParticle_le`, `theta_auxParticle_sub_meanField_le`: Lemma 1,
  Corollary 1, and Lemma 3.
* `rpow_neg_half_beta_mlNumLevels_asymptoticEquiv`, `rpow_gamma_mlNumLevels_asymptoticEquiv`,
  `mlNumLevels_cast_asymptoticEquiv`, `one_le_mlSampleCountIdeal`,
  `mlSampleCount_bounds_of_le_mlNumLevels`: level and sample-count asymptotics.

## Source correspondence

Anchored to `ms.tex`, Sections 4 and 5:
* Lemma 1 (`ms.tex:326`): `meanFieldParticle_sub_auxParticle_le`,
  `meanFieldParticle_sub_auxParticle_le_uniform`.
* Corollary 1 (`ms.tex:341`): `auxParticle_succ_sub_auxParticle_le`.
* Lemma 3 (`ms.tex:370`): `theta_auxParticle_sub_meanField_le`.
* Equation (16) (`ms.tex:270`) and Equation (19) (`ms.tex:295`):
  `rpow_neg_half_beta_mlNumLevels_asymptoticEquiv`, `rpow_gamma_mlNumLevels_asymptoticEquiv`,
  `mlNumLevels_cast_asymptoticEquiv`, `one_le_mlSampleCountIdeal`,
  `mlSampleCount_bounds_of_le_mlNumLevels`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2405_10146

open ProbabilityTheory

universe u

/-! ### 1. Measure-Preserving Helpers and $L^{\ge 2}$ Propagation -/

section MemLpPropagation

/-- A measure-preserving pullback preserves `HasLaw`. -/
theorem hasLaw_comp_measurePreserving {Ω Ω' α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α] {P : Measure Ω} {P' : Measure Ω'}
    {μ : Measure α} {ξ : Ω → α} {π : Ω' → Ω}
    (hξ : HasLaw ξ μ P) (hπ : MeasurePreserving π P' P) :
    HasLaw (ξ ∘ π) μ P' := by
  have hξ_map : AEMeasurable ξ (Measure.map π P') := hπ.map_eq.symm ▸ hξ.aemeasurable
  refine ⟨hξ_map.comp_aemeasurable hπ.aemeasurable, ?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable hξ_map hπ.aemeasurable, hπ.map_eq, hξ.map_eq]

/-- Pointwise evaluation of `evalModel g id u` belongs to `MemLpGeTwo` whenever `u` belongs to
`MemLpGeTwo` and `(G, G_approx)` satisfies `IsModelHierarchy`. -/
theorem memLpGeTwo_evalModel_approx_of_id {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ} (hG : IsModelHierarchy P G G_approx cost β γ)
    {u : Ω → EuclideanSpace ℝ (Fin du)} (hu : MemLpGeTwo P u) (ℓ : ℕ) :
    MemLpGeTwo P (evalModel (G_approx ℓ) id u) ∧ MemLpGeTwo P (evalModel G id u) := by
  obtain ⟨_, _, hmod⟩ := hG
  obtain ⟨d, hd, c₁, _, c₂, _, c₃, _, c₄, _, r, hr, hbound⟩ := hmod 2 le_rfl hu
  have hball : rvLpNorm P r (u - u ∘ id) ≤ d := by
    have h0 : u - u ∘ id = 0 := by ext ω i; simp
    rw [h0, rvLpNorm_zero (by linarith)]
    exact hd.le
  have hb := hbound Ω P id (MeasurePreserving.id P) hu hu hball hball ℓ
  exact ⟨hb.1, hb.2.1⟩

/-- Inductive $L^{\ge 2}$ propagation for `meanFieldParticleStep` and its forward evaluation
`evalModel (G n) id (meanFieldParticleStep ... n)`. -/
theorem memLpGeTwo_meanFieldParticleStep_and_eval {Ω : Type u} [MeasurableSpace Ω]
    {du dg dξ : ℕ} {Eθ : Type*} [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hG_adm : ∀ n ≤ N, IsAdmissible (G n))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P) :
    ∀ n ≤ N,
      MemLpGeTwo P (meanFieldParticleStep G Θ Ψ u₀ ξ n) ∧
        MemLpGeTwo P (evalModel (G n) id (meanFieldParticleStep G Θ Ψ u₀ ξ n)) := by
  intro n hn
  induction n with
  | zero =>
      refine ⟨hu₀, (memLpGeTwo_evalModel_approx_of_id (hG 0 hn) hu₀ 0).2⟩
  | succ k ih =>
      have hk_le : k ≤ N := Nat.le_of_succ_le hn
      have hk_lt : k < N := hn
      obtain ⟨hu_k, hgu_k⟩ := ih hk_le
      have hsucc : MemLpGeTwo P (meanFieldParticleStep G Θ Ψ u₀ ξ (k + 1)) := by
        have hstep := hΨ.1 hk_lt Ω P id (MeasurePreserving.id P) (hG_adm k hk_le) hu_k hgu_k
          (MemLpGeTwo.const (Θ (meanFieldParticleStep G Θ Ψ u₀ ξ k)
            (evalModel (G k) id (meanFieldParticleStep G Θ Ψ u₀ ξ k))))
          (hξ k hk_lt)
        have heq : meanFieldParticleStep G Θ Ψ u₀ ξ (k + 1) = fun ω' ↦
            Ψ k (meanFieldParticleStep G Θ Ψ u₀ ξ k ω')
              (evalModel (G k) id (meanFieldParticleStep G Θ Ψ u₀ ξ k) ω')
              (Θ (meanFieldParticleStep G Θ Ψ u₀ ξ k)
                (evalModel (G k) id (meanFieldParticleStep G Θ Ψ u₀ ξ k)))
              (ξ k ω') := funext (meanFieldParticleStep_succ G Θ Ψ u₀ ξ k)
        rwa [heq]
      exact ⟨hsucc, (memLpGeTwo_evalModel_approx_of_id (hG (k + 1) hn) hsucc 0).2⟩

/-- Inductive $L^{\ge 2}$ propagation for `meanFieldParticle` and its forward evaluation
`evalModel G id (meanFieldParticle ...)`. -/
theorem memLpGeTwo_meanFieldParticle_and_eval {Ω : Type u} [MeasurableSpace Ω]
    {du dg dξ : ℕ} {Eθ : Type*} [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hG : IsModelHierarchy P G G_approx cost β γ) (hG_adm : IsAdmissible G)
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P) :
    ∀ n ≤ N,
      MemLpGeTwo P (meanFieldParticle G Θ Ψ u₀ ξ n) ∧
        MemLpGeTwo P (evalModel G id (meanFieldParticle G Θ Ψ u₀ ξ n)) :=
  memLpGeTwo_meanFieldParticleStep_and_eval (G_approx := fun _ ↦ G_approx)
    (fun _ _ ↦ hG) (fun _ _ ↦ hG_adm) hΨ hu₀ hξ

/-- $L^{\ge 2}$ propagation for `meanFieldParticleStep` up to horizon `N`. -/
theorem memLpGeTwo_meanFieldParticleStep {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ : Type*} [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hG_adm : ∀ n ≤ N, IsAdmissible (G n))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    {n : ℕ} (hn : n ≤ N) :
    MemLpGeTwo P (meanFieldParticleStep G Θ Ψ u₀ ξ n) :=
  (memLpGeTwo_meanFieldParticleStep_and_eval hG hG_adm hΨ hu₀ hξ n hn).1

/-- $L^{\ge 2}$ propagation for `meanFieldParticle` up to horizon `N`. -/
theorem memLpGeTwo_meanFieldParticle {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ : Type*} [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hG : IsModelHierarchy P G G_approx cost β γ) (hG_adm : IsAdmissible G)
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    {n : ℕ} (hn : n ≤ N) :
    MemLpGeTwo P (meanFieldParticle G Θ Ψ u₀ ξ n) :=
  (memLpGeTwo_meanFieldParticle_and_eval hG hG_adm hΨ hu₀ hξ n hn).1

/-- $L^{\ge 2}$ propagation for `evalModel (G n) id (meanFieldParticleStep ... n)` up to `N`. -/
theorem memLpGeTwo_evalModel_meanFieldParticleStep {Ω : Type u} [MeasurableSpace Ω]
    {du dg dξ : ℕ} {Eθ : Type*} [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hG_adm : ∀ n ≤ N, IsAdmissible (G n))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    {n : ℕ} (hn : n ≤ N) :
    MemLpGeTwo P (evalModel (G n) id (meanFieldParticleStep G Θ Ψ u₀ ξ n)) :=
  (memLpGeTwo_meanFieldParticleStep_and_eval hG hG_adm hΨ hu₀ hξ n hn).2

/-- $L^{\ge 2}$ propagation for `evalModel G id (meanFieldParticle ... n)` up to horizon `N`. -/
theorem memLpGeTwo_evalModel_meanFieldParticle {Ω : Type u} [MeasurableSpace Ω]
    {du dg dξ : ℕ} {Eθ : Type*} [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hG : IsModelHierarchy P G G_approx cost β γ) (hG_adm : IsAdmissible G)
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    {n : ℕ} (hn : n ≤ N) :
    MemLpGeTwo P (evalModel G id (meanFieldParticle G Θ Ψ u₀ ξ n)) :=
  (memLpGeTwo_meanFieldParticle_and_eval hG hG_adm hΨ hu₀ hξ n hn).2

/-- Inductive $L^{\ge 2}$ propagation for `auxParticleStep` and its forward evaluation
`evalModel (G_approx n ℓ) id (auxParticleStep ... ℓ n)` across all levels `ℓ` and `n ≤ N`. -/
theorem memLpGeTwo_auxParticleStep_and_eval {Ω : Type u} [MeasurableSpace Ω]
    {du dg dξ : ℕ} {Eθ : Type*} [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hGapprox_adm : ∀ n ≤ N, ∀ ℓ, IsAdmissible (G_approx n ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (ℓ : ℕ) :
    ∀ n ≤ N,
      MemLpGeTwo P (auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ n) ∧
        MemLpGeTwo P (evalModel (G_approx n ℓ) id (auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ n)) := by
  intro n hn
  induction n with
  | zero =>
      refine ⟨hu₀, (memLpGeTwo_evalModel_approx_of_id (hG 0 hn) hu₀ ℓ).1⟩
  | succ k ih =>
      have hk_le : k ≤ N := Nat.le_of_succ_le hn
      have hk_lt : k < N := hn
      obtain ⟨hu_k, hgu_k⟩ := ih hk_le
      have hsucc : MemLpGeTwo P (auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ (k + 1)) := by
        have hstep := hΨ.1 hk_lt Ω P id (MeasurePreserving.id P) (hGapprox_adm k hk_le ℓ)
          hu_k hgu_k
          (MemLpGeTwo.const (Θ (meanFieldParticleStep G Θ Ψ u₀ ξ k)
            (evalModel (G k) id (meanFieldParticleStep G Θ Ψ u₀ ξ k))))
          (hξ k hk_lt)
        have heq : auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ (k + 1) = fun ω' ↦
            Ψ k (auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ k ω')
              (evalModel (G_approx k ℓ) id (auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ k) ω')
              (Θ (meanFieldParticleStep G Θ Ψ u₀ ξ k)
                (evalModel (G k) id (meanFieldParticleStep G Θ Ψ u₀ ξ k)))
              (ξ k ω') := funext (auxParticleStep_succ G G_approx Θ Ψ u₀ ξ ℓ k)
        rwa [heq]
      exact ⟨hsucc, (memLpGeTwo_evalModel_approx_of_id (hG (k + 1) hn) hsucc ℓ).1⟩

/-- Inductive $L^{\ge 2}$ propagation for `auxParticle` and its forward evaluation
`evalModel (G_approx ℓ) id (auxParticle ... ℓ n)` across all levels `ℓ` and times `n ≤ N`. -/
theorem memLpGeTwo_auxParticle_and_eval {Ω : Type u} [MeasurableSpace Ω]
    {du dg dξ : ℕ} {Eθ : Type*} [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hG : IsModelHierarchy P G G_approx cost β γ)
    (hGapprox_adm : ∀ ℓ, IsAdmissible (G_approx ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (ℓ : ℕ) :
    ∀ n ≤ N,
      MemLpGeTwo P (auxParticle G G_approx Θ Ψ u₀ ξ ℓ n) ∧
        MemLpGeTwo P (evalModel (G_approx ℓ) id (auxParticle G G_approx Θ Ψ u₀ ξ ℓ n)) :=
  memLpGeTwo_auxParticleStep_and_eval (G := fun _ ↦ G) (fun _ _ ↦ hG)
    (fun _ _ ↦ hGapprox_adm) hΨ hu₀ hξ ℓ

/-- $L^{\ge 2}$ propagation for `auxParticleStep` up to horizon `N`. -/
theorem memLpGeTwo_auxParticleStep {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ : Type*} [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hGapprox_adm : ∀ n ≤ N, ∀ ℓ, IsAdmissible (G_approx n ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (ℓ : ℕ) {n : ℕ} (hn : n ≤ N) :
    MemLpGeTwo P (auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ n) :=
  (memLpGeTwo_auxParticleStep_and_eval hG hGapprox_adm hΨ hu₀ hξ ℓ n hn).1

/-- $L^{\ge 2}$ propagation for `auxParticle` up to horizon `N`. -/
theorem memLpGeTwo_auxParticle {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ : Type*} [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hG : IsModelHierarchy P G G_approx cost β γ)
    (hGapprox_adm : ∀ ℓ, IsAdmissible (G_approx ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (ℓ : ℕ) {n : ℕ} (hn : n ≤ N) :
    MemLpGeTwo P (auxParticle G G_approx Θ Ψ u₀ ξ ℓ n) :=
  (memLpGeTwo_auxParticle_and_eval hG hGapprox_adm hΨ hu₀ hξ ℓ n hn).1

/-- $L^{\ge 2}$ propagation for `evalModel (G_approx n ℓ) id (auxParticleStep ... ℓ n)`. -/
theorem memLpGeTwo_evalModel_auxParticleStep {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ : Type*} [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hGapprox_adm : ∀ n ≤ N, ∀ ℓ, IsAdmissible (G_approx n ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (ℓ : ℕ) {n : ℕ} (hn : n ≤ N) :
    MemLpGeTwo P (evalModel (G_approx n ℓ) id (auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ n)) :=
  (memLpGeTwo_auxParticleStep_and_eval hG hGapprox_adm hΨ hu₀ hξ ℓ n hn).2

/-- $L^{\ge 2}$ propagation for `evalModel (G_approx ℓ) id (auxParticle ... ℓ n)`. -/
theorem memLpGeTwo_evalModel_auxParticle {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ : Type*} [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hG : IsModelHierarchy P G G_approx cost β γ)
    (hGapprox_adm : ∀ ℓ, IsAdmissible (G_approx ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    (ℓ : ℕ) {n : ℕ} (hn : n ≤ N) :
    MemLpGeTwo P (evalModel (G_approx ℓ) id (auxParticle G G_approx Θ Ψ u₀ ξ ℓ n)) :=
  (memLpGeTwo_auxParticle_and_eval hG hGapprox_adm hΨ hu₀ hξ ℓ n hn).2

end MemLpPropagation

/-! ### 2. Lemma 1, Corollary 1, and Lemma 3 for Auxiliary Particles -/

section AuxConvergence

private lemma exists_nat_two_rpow_neg_half_beta_le {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, (2 : ℝ) ^ (-β * (ℓ : ℝ) / 2) ≤ δ := by
  have ht : Tendsto (fun ℓ : ℕ ↦ (2 : ℝ) ^ (-β * (ℓ : ℝ) / 2)) atTop (𝓝 0) := by
    have hpow : (fun ℓ : ℕ ↦ (2 : ℝ) ^ (-β * (ℓ : ℝ) / 2)) =
        fun ℓ : ℕ ↦ ((2 : ℝ) ^ (-β / 2)) ^ ℓ := by
      ext ℓ
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-β / 2)) ℓ, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    rw [hpow]
    refine tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg zero_le_two _) ?_
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨ℓ₀, hℓ₀⟩ := ht δ hδ
  refine ⟨ℓ₀, fun ℓ hℓ ↦ ?_⟩
  have hd := hℓ₀ ℓ hℓ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg zero_le_two _)] at hd
  exact hd.le

private lemma auxParticleStep_sub_meanFieldStep_inductive {Ω : Type u} [MeasurableSpace Ω]
    {du dg dξ : ℕ} {Eθ : Type*} [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hG_adm : ∀ n ≤ N, IsAdmissible (G n))
    (hGapprox_adm : ∀ n ≤ N, ∀ ℓ, IsAdmissible (G_approx n ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticleStep G Θ Ψ u₀ ξ n)
      (evalModel (G n) id (meanFieldParticleStep G Θ Ψ u₀ ξ n))))
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P) :
    ∀ n ≤ N, ∀ p : ℝ, 2 ≤ p → ∃ ℓ₀ : ℕ, ∃ C > (0 : ℝ), ∀ ℓ ≥ ℓ₀,
      rvLpNorm P p (meanFieldParticleStep G Θ Ψ u₀ ξ n -
        auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ n) ≤ C * (2 : ℝ) ^ (-β * (ℓ : ℝ) / 2) := by
  intro n hn
  induction n with
  | zero =>
      intro p hp
      refine ⟨0, 1, zero_lt_one, fun ℓ _ ↦ ?_⟩
      have h0 : meanFieldParticleStep G Θ Ψ u₀ ξ 0 -
          auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ 0 = 0 := by
        ext ω i; simp
      rw [h0, rvLpNorm_zero (by linarith), one_mul]
      exact Real.rpow_nonneg zero_le_two _
  | succ k ih =>
      intro p hp
      have hk_le : k ≤ N := Nat.le_of_succ_le hn
      have hk_lt : k < N := hn
      obtain ⟨hβ, _, hmod⟩ := hG k hk_le
      let uBar := meanFieldParticleStep G Θ Ψ u₀ ξ k
      let guBar := evalModel (G k) id uBar
      let θBar := Θ uBar guBar
      have huBar : MemLpGeTwo P uBar := memLpGeTwo_meanFieldParticleStep hG hG_adm hΨ hu₀ hξ hk_le
      have hguBar : MemLpGeTwo P guBar :=
        memLpGeTwo_evalModel_meanFieldParticleStep hG hG_adm hΨ hu₀ hξ hk_le
      obtain ⟨dψ, hdψ, cψ, hcψ, rψ, hrψ, hΨ_loc⟩ :=
        hΨ.2 huBar (MemLpGeTwo.const θBar) p hp
      obtain ⟨dg₁, hdg₁, c₁, hc₁, _, _, c₃, hc₃, _, _, r₁, hr₁, hG_loc⟩ :=
        hmod rψ hrψ huBar
      let r_eff := max rψ r₁
      let d_eff := min dψ dg₁
      have hr_eff : 2 ≤ r_eff := le_trans hrψ (le_max_left _ _)
      have hd_eff : 0 < d_eff := lt_min hdψ hdg₁
      obtain ⟨ℓ₁, C₁, hC₁, hIH⟩ := ih hk_le r_eff hr_eff
      obtain ⟨ℓ₂, hℓ₂⟩ := exists_nat_two_rpow_neg_half_beta_le hβ (div_pos hd_eff hC₁)
      refine ⟨max ℓ₁ ℓ₂, cψ * ((1 + c₁) * C₁ + c₃), by positivity, fun ℓ hℓ ↦ ?_⟩
      have hℓ1 : ℓ₁ ≤ ℓ := le_trans (le_max_left _ _) hℓ
      have hℓ2 : ℓ₂ ≤ ℓ := le_trans (le_max_right _ _) hℓ
      let uAux := auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ k
      let guAux := evalModel (G_approx k ℓ) id uAux
      have huAux : MemLpGeTwo P uAux :=
        memLpGeTwo_auxParticleStep hG hGapprox_adm hΨ hu₀ hξ ℓ hk_le
      have hguAux : MemLpGeTwo P guAux :=
        memLpGeTwo_evalModel_auxParticleStep hG hGapprox_adm hΨ hu₀ hξ ℓ hk_le
      have hdiff_eff : rvLpNorm P r_eff (uBar - uAux) ≤ C₁ * (2 : ℝ) ^ (-β * (ℓ : ℝ) / 2) :=
        hIH ℓ hℓ1
      have hball_eff : rvLpNorm P r_eff (uBar - uAux) ≤ d_eff := by
        calc rvLpNorm P r_eff (uBar - uAux)
            ≤ C₁ * (2 : ℝ) ^ (-β * (ℓ : ℝ) / 2) := hdiff_eff
          _ ≤ C₁ * (d_eff / C₁) := mul_le_mul_of_nonneg_left (hℓ₂ ℓ hℓ2) hC₁.le
          _ = d_eff := mul_div_cancel₀ d_eff hC₁.ne'
      have hball_ψ : rvLpNorm P rψ (uAux - uBar ∘ id) ≤ dψ := by
        rw [show uAux - uBar ∘ id = -(uBar - uAux) from by ext ω i; simp, rvLpNorm_neg]
        exact (rvLpNorm_le_of_le (by linarith) (le_max_left _ _)
          ((huBar.sub huAux).memLp r_eff hr_eff)).trans (hball_eff.trans (min_le_left _ _))
      have hball_G : rvLpNorm P r₁ (uAux - uBar ∘ id) ≤ dg₁ := by
        rw [show uAux - uBar ∘ id = -(uBar - uAux) from by ext ω i; simp, rvLpNorm_neg]
        exact (rvLpNorm_le_of_le (by linarith) (le_max_right _ _)
          ((huBar.sub huAux).memLp r_eff hr_eff)).trans (hball_eff.trans (min_le_right _ _))
      have hball_self_ψ : rvLpNorm P rψ (uBar - uBar ∘ id) ≤ dψ := by
        have h0 : uBar - uBar ∘ id = 0 := by ext ω i; simp
        rw [h0, rvLpNorm_zero (by linarith)]; exact hdψ.le
      have hball_self_G : rvLpNorm P r₁ (uBar - uBar ∘ id) ≤ dg₁ := by
        have h0 : uBar - uBar ∘ id = 0 := by ext ω i; simp
        rw [h0, rvLpNorm_zero (by linarith)]; exact hdg₁.le
      have hball_θ : rvLpNorm P rψ ((fun _ ↦ θBar) - (fun _ ↦ θBar) ∘ id) ≤ dψ := by
        have h0 : (fun _ : Ω ↦ θBar) - (fun _ : Ω ↦ θBar) ∘ id = 0 := by ext ω; simp
        rw [h0, rvLpNorm_zero (by linarith)]; exact hdψ.le
      have hΨ_step := hΨ_loc Ω P id (MeasurePreserving.id P) hk_lt (hG_adm k hk_le)
        (hGapprox_adm k hk_le ℓ) huBar huAux hguBar hguAux (hSθ k hk_lt) (MemLpGeTwo.const θBar)
        (hξ k hk_lt) hball_self_ψ hball_ψ hball_θ hball_θ
      have hG_step := hG_loc Ω P id (MeasurePreserving.id P) huBar huAux hball_self_G hball_G ℓ
      have hgu_diff : rvLpNorm P rψ (guBar - guAux) ≤
          c₁ * rvLpNorm P r₁ (uBar - uAux) + c₃ * (2 : ℝ) ^ (-β * (ℓ : ℝ) / 2) := by
        have htri : rvLpNorm P rψ (guBar - guAux) ≤
            rvLpNorm P rψ (evalModel (G k) id uBar - evalModel (G_approx k ℓ) id uBar) +
            rvLpNorm P rψ
              (evalModel (G_approx k ℓ) id uBar - evalModel (G_approx k ℓ) id uAux) := by
          have heq : guBar - guAux =
              (evalModel (G k) id uBar - evalModel (G_approx k ℓ) id uBar) +
              (evalModel (G_approx k ℓ) id uBar - evalModel (G_approx k ℓ) id uAux) := by
            ext ω i; simp [guBar, guAux]
          rw [heq]
          exact rvLpNorm_add_le (by linarith)
            ((hguBar.sub (memLpGeTwo_evalModel_approx_of_id (hG k hk_le) huBar ℓ).1).memLp rψ hrψ)
            (((memLpGeTwo_evalModel_approx_of_id (hG k hk_le) huBar ℓ).1.sub hguAux).memLp rψ hrψ)
        have hterm1 : rvLpNorm P rψ (evalModel (G k) id uBar - evalModel (G_approx k ℓ) id uBar) ≤
            c₃ * (2 : ℝ) ^ (-β * (ℓ : ℝ) / 2) := by
          rw [show evalModel (G k) id uBar - evalModel (G_approx k ℓ) id uBar =
              -(evalModel (G_approx k ℓ) id uBar - evalModel (G k) id uBar) from by ext ω i; simp,
            rvLpNorm_neg]
          exact hG_step.2.2.2.2.1
        have hterm2 := hG_step.2.2.1
        linarith
      have hθ0 : rvLpNorm P rψ (fun _ : Ω ↦ θBar - θBar) = 0 := by
        simp only [sub_self]; exact rvLpNorm_fun_zero (by linarith)
      have hu_rψ : rvLpNorm P rψ (uBar - uAux) ≤ C₁ * (2 : ℝ) ^ (-β * (ℓ : ℝ) / 2) :=
        (rvLpNorm_le_of_le (by linarith) (le_max_left _ _)
          ((huBar.sub huAux).memLp r_eff hr_eff)).trans hdiff_eff
      have hu_r₁ : rvLpNorm P r₁ (uBar - uAux) ≤ C₁ * (2 : ℝ) ^ (-β * (ℓ : ℝ) / 2) :=
        (rvLpNorm_le_of_le (by linarith) (le_max_right _ _)
          ((huBar.sub huAux).memLp r_eff hr_eff)).trans hdiff_eff
      have hrew : (fun ω ↦ Ψ k (uBar ω) (guBar ω) θBar (ξ k ω) -
            Ψ k (uAux ω) (guAux ω) θBar (ξ k ω)) =
          meanFieldParticleStep G Θ Ψ u₀ ξ (k + 1) -
            auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ (k + 1) := by
        ext ω i; rfl
      rw [hrew, hθ0, add_zero] at hΨ_step
      calc rvLpNorm P p (meanFieldParticleStep G Θ Ψ u₀ ξ (k + 1) -
              auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ (k + 1))
          ≤ cψ * (rvLpNorm P rψ (uBar - uAux) + rvLpNorm P rψ (guBar - guAux)) := hΨ_step
        _ ≤ cψ * (C₁ * (2 : ℝ) ^ (-β * (ℓ : ℝ) / 2) +
              (c₁ * (C₁ * (2 : ℝ) ^ (-β * (ℓ : ℝ) / 2)) + c₃ * (2 : ℝ) ^ (-β * (ℓ : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left
              (add_le_add hu_rψ (hgu_diff.trans (by gcongr))) hcψ.le
        _ = cψ * ((1 + c₁) * C₁ + c₃) * (2 : ℝ) ^ (-β * (ℓ : ℝ) / 2) := by ring

/-- **Step-indexed Lemma 1**: for `n ≤ N` and `p ≥ 2`, there exist `ℓ₀`
and `C > 0` such that for all `ℓ ≥ ℓ₀`,
`rvLpNorm P p (meanFieldParticleStep ... n - auxParticleStep ... ℓ n) ≤ C * 2 ^ (-β * ℓ / 2)`. -/
theorem meanFieldParticleStep_sub_auxParticleStep_le {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ : Type*} [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hG_adm : ∀ n ≤ N, IsAdmissible (G n))
    (hGapprox_adm : ∀ n ≤ N, ∀ ℓ, IsAdmissible (G_approx n ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticleStep G Θ Ψ u₀ ξ n)
      (evalModel (G n) id (meanFieldParticleStep G Θ Ψ u₀ ξ n))))
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    {n : ℕ} (hn : n ≤ N) {p : ℝ} (hp : 2 ≤ p) :
    ∃ ℓ₀ : ℕ, ∃ C > (0 : ℝ), ∀ ℓ ≥ ℓ₀,
      rvLpNorm P p (meanFieldParticleStep G Θ Ψ u₀ ξ n -
        auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ n) ≤ C * (2 : ℝ) ^ (-β * (ℓ : ℝ) / 2) :=
  auxParticleStep_sub_meanFieldStep_inductive hG hG_adm hGapprox_adm hΨ hSθ hu₀ hξ n hn p hp

/-- **Lemma 1**: for `n ≤ N` and `p ≥ 2`, there exist `ℓ₀`
and `C > 0` such that for all `ℓ ≥ ℓ₀`,
`rvLpNorm P p (meanFieldParticle ... n - auxParticle ... ℓ n) ≤ C * 2 ^ (-β * ℓ / 2)`. -/
theorem meanFieldParticle_sub_auxParticle_le {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ : Type*} [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hG : IsModelHierarchy P G G_approx cost β γ) (hG_adm : IsAdmissible G)
    (hGapprox_adm : ∀ ℓ, IsAdmissible (G_approx ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticle G Θ Ψ u₀ ξ n)
      (evalModel G id (meanFieldParticle G Θ Ψ u₀ ξ n))))
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    {n : ℕ} (hn : n ≤ N) {p : ℝ} (hp : 2 ≤ p) :
    ∃ ℓ₀ : ℕ, ∃ C > (0 : ℝ), ∀ ℓ ≥ ℓ₀,
      rvLpNorm P p (meanFieldParticle G Θ Ψ u₀ ξ n -
        auxParticle G G_approx Θ Ψ u₀ ξ ℓ n) ≤ C * (2 : ℝ) ^ (-β * (ℓ : ℝ) / 2) :=
  meanFieldParticleStep_sub_auxParticleStep_le (fun _ _ ↦ hG) (fun _ _ ↦ hG_adm)
    (fun _ _ ↦ hGapprox_adm) hΨ hSθ hu₀ hξ hn hp

/-- Uniform-in-`n ≤ N` version of **Step-indexed Lemma 1**: for any `p ≥ 2`,
there exist `ℓ₀ : ℕ` and `C > 0` working simultaneously for all `n ≤ N` and `ℓ ≥ ℓ₀`. -/
theorem meanFieldParticleStep_sub_auxParticleStep_le_uniform {Ω : Type u} [MeasurableSpace Ω]
    {du dg dξ : ℕ} {Eθ : Type*} [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hG_adm : ∀ n ≤ N, IsAdmissible (G n))
    (hGapprox_adm : ∀ n ≤ N, ∀ ℓ, IsAdmissible (G_approx n ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticleStep G Θ Ψ u₀ ξ n)
      (evalModel (G n) id (meanFieldParticleStep G Θ Ψ u₀ ξ n))))
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    {p : ℝ} (hp : 2 ≤ p) :
    ∃ ℓ₀ : ℕ, ∃ C > (0 : ℝ), ∀ n ≤ N, ∀ ℓ ≥ ℓ₀,
      rvLpNorm P p (meanFieldParticleStep G Θ Ψ u₀ ξ n -
        auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ n) ≤ C * (2 : ℝ) ^ (-β * (ℓ : ℝ) / 2) := by
  have hsingle : ∀ k : Fin (N + 1), ∃ ℓ₀ : ℕ, ∃ C > (0 : ℝ), ∀ ℓ ≥ ℓ₀,
      rvLpNorm P p (meanFieldParticleStep G Θ Ψ u₀ ξ k.1 -
        auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ k.1) ≤ C * (2 : ℝ) ^ (-β * (ℓ : ℝ) / 2) :=
    fun k ↦ meanFieldParticleStep_sub_auxParticleStep_le hG hG_adm hGapprox_adm hΨ hSθ hu₀ hξ
      (Nat.lt_succ_iff.mp k.2) hp
  choose ℓ_k C_k hC_k hbound_k using hsingle
  let ℓ₀ : ℕ := Finset.univ.sup' Finset.univ_nonempty ℓ_k
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty C_k
  have hC : 0 < C := lt_of_lt_of_le (hC_k 0) (Finset.le_sup' C_k (Finset.mem_univ 0))
  refine ⟨ℓ₀, C, hC, fun n hn ℓ hℓ ↦ ?_⟩
  let k : Fin (N + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
  have hℓk : ℓ_k k ≤ ℓ := (Finset.le_sup' ℓ_k (Finset.mem_univ k)).trans hℓ
  have hCk : C_k k ≤ C := Finset.le_sup' C_k (Finset.mem_univ k)
  exact (hbound_k k ℓ hℓk).trans
    (mul_le_mul_of_nonneg_right hCk (Real.rpow_nonneg zero_le_two _))

/-- Uniform-in-`n ≤ N` version of **Lemma 1**: for any `p ≥ 2`,
there exist `ℓ₀ : ℕ` and `C > 0` working simultaneously for all `n ≤ N` and `ℓ ≥ ℓ₀`. -/
theorem meanFieldParticle_sub_auxParticle_le_uniform {Ω : Type u} [MeasurableSpace Ω]
    {du dg dξ : ℕ} {Eθ : Type*} [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hG : IsModelHierarchy P G G_approx cost β γ) (hG_adm : IsAdmissible G)
    (hGapprox_adm : ∀ ℓ, IsAdmissible (G_approx ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticle G Θ Ψ u₀ ξ n)
      (evalModel G id (meanFieldParticle G Θ Ψ u₀ ξ n))))
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    {p : ℝ} (hp : 2 ≤ p) :
    ∃ ℓ₀ : ℕ, ∃ C > (0 : ℝ), ∀ n ≤ N, ∀ ℓ ≥ ℓ₀,
      rvLpNorm P p (meanFieldParticle G Θ Ψ u₀ ξ n -
        auxParticle G G_approx Θ Ψ u₀ ξ ℓ n) ≤ C * (2 : ℝ) ^ (-β * (ℓ : ℝ) / 2) :=
  meanFieldParticleStep_sub_auxParticleStep_le_uniform (fun _ _ ↦ hG) (fun _ _ ↦ hG_adm)
    (fun _ _ ↦ hGapprox_adm) hΨ hSθ hu₀ hξ hp

/-- **Step-indexed Corollary 1**: for `n ≤ N` and `p ≥ 2`, there exist `ℓ₀`
and `C > 0` such that for all `ℓ ≥ ℓ₀`,
`rvLpNorm P p (auxParticleStep ... (ℓ + 1) n - auxParticleStep ... ℓ n) ≤ C * 2 ^ (-β * ℓ / 2)`.
-/
theorem auxParticleStep_succ_sub_auxParticleStep_le {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ : Type*} [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hG_adm : ∀ n ≤ N, IsAdmissible (G n))
    (hGapprox_adm : ∀ n ≤ N, ∀ ℓ, IsAdmissible (G_approx n ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticleStep G Θ Ψ u₀ ξ n)
      (evalModel (G n) id (meanFieldParticleStep G Θ Ψ u₀ ξ n))))
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    {n : ℕ} (hn : n ≤ N) {p : ℝ} (hp : 2 ≤ p) :
    ∃ ℓ₀ : ℕ, ∃ C > (0 : ℝ), ∀ ℓ ≥ ℓ₀,
      rvLpNorm P p (auxParticleStep G G_approx Θ Ψ u₀ ξ (ℓ + 1) n -
        auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ n) ≤ C * (2 : ℝ) ^ (-β * (ℓ : ℝ) / 2) := by
  have ⟨hβ, _, _⟩ := hG n hn
  obtain ⟨ℓ₀, C, hC, hbound⟩ :=
    meanFieldParticleStep_sub_auxParticleStep_le hG hG_adm hGapprox_adm hΨ hSθ hu₀ hξ hn hp
  refine ⟨ℓ₀, 2 * C, by linarith, fun ℓ hℓ ↦ ?_⟩
  have huBar := memLpGeTwo_meanFieldParticleStep (Θ := Θ) hG hG_adm hΨ hu₀ hξ hn
  have huℓ := memLpGeTwo_auxParticleStep (Θ := Θ) hG hGapprox_adm hΨ hu₀ hξ ℓ hn
  have huℓ1 := memLpGeTwo_auxParticleStep (Θ := Θ) hG hGapprox_adm hΨ hu₀ hξ (ℓ + 1) hn
  have hsplit : auxParticleStep G G_approx Θ Ψ u₀ ξ (ℓ + 1) n -
        auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ n =
      (meanFieldParticleStep G Θ Ψ u₀ ξ n - auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ n) -
        (meanFieldParticleStep G Θ Ψ u₀ ξ n -
          auxParticleStep G G_approx Θ Ψ u₀ ξ (ℓ + 1) n) := by
    ext ω i; simp only [Pi.sub_apply, PiLp.sub_apply]; ring
  rw [hsplit]
  have htri := rvLpNorm_sub_le (by linarith : 1 ≤ p)
    ((huBar.sub huℓ).memLp p hp) ((huBar.sub huℓ1).memLp p hp)
  have hb1 := hbound ℓ hℓ
  have hb2 := hbound (ℓ + 1) (Nat.le_succ_of_le hℓ)
  have hexp : (2 : ℝ) ^ (-β * ((ℓ + 1 : ℕ) : ℝ) / 2) ≤ (2 : ℝ) ^ (-β * (ℓ : ℝ) / 2) := by
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  calc rvLpNorm P p
          ((meanFieldParticleStep G Θ Ψ u₀ ξ n - auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ n) -
            (meanFieldParticleStep G Θ Ψ u₀ ξ n -
              auxParticleStep G G_approx Θ Ψ u₀ ξ (ℓ + 1) n))
      ≤ rvLpNorm P p (meanFieldParticleStep G Θ Ψ u₀ ξ n -
            auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ n) +
          rvLpNorm P p (meanFieldParticleStep G Θ Ψ u₀ ξ n -
            auxParticleStep G G_approx Θ Ψ u₀ ξ (ℓ + 1) n) := htri
    _ ≤ C * (2 : ℝ) ^ (-β * (ℓ : ℝ) / 2) + C * (2 : ℝ) ^ (-β * ((ℓ + 1 : ℕ) : ℝ) / 2) :=
        add_le_add hb1 hb2
    _ ≤ C * (2 : ℝ) ^ (-β * (ℓ : ℝ) / 2) + C * (2 : ℝ) ^ (-β * (ℓ : ℝ) / 2) := by gcongr
    _ = 2 * C * (2 : ℝ) ^ (-β * (ℓ : ℝ) / 2) := by ring

/-- **Corollary 1**: for `n ≤ N` and `p ≥ 2`, there exist `ℓ₀`
and `C > 0` such that for all `ℓ ≥ ℓ₀`,
`rvLpNorm P p (auxParticle ... (ℓ + 1) n - auxParticle ... ℓ n) ≤ C * 2 ^ (-β * ℓ / 2)`. -/
theorem auxParticle_succ_sub_auxParticle_le {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ : Type*} [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hG : IsModelHierarchy P G G_approx cost β γ) (hG_adm : IsAdmissible G)
    (hGapprox_adm : ∀ ℓ, IsAdmissible (G_approx ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticle G Θ Ψ u₀ ξ n)
      (evalModel G id (meanFieldParticle G Θ Ψ u₀ ξ n))))
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    {n : ℕ} (hn : n ≤ N) {p : ℝ} (hp : 2 ≤ p) :
    ∃ ℓ₀ : ℕ, ∃ C > (0 : ℝ), ∀ ℓ ≥ ℓ₀,
      rvLpNorm P p (auxParticle G G_approx Θ Ψ u₀ ξ (ℓ + 1) n -
        auxParticle G G_approx Θ Ψ u₀ ξ ℓ n) ≤ C * (2 : ℝ) ^ (-β * (ℓ : ℝ) / 2) :=
  auxParticleStep_succ_sub_auxParticleStep_le (fun _ _ ↦ hG) (fun _ _ ↦ hG_adm)
    (fun _ _ ↦ hGapprox_adm) hΨ hSθ hu₀ hξ hn hp

/-- **Step-indexed Lemma 3**: at level `L = mlNumLevels β ε`,
`‖Θ (auxParticleStep ... L n) ... - Θ (meanFieldParticleStep ... n) ...‖ ≤ C * ε`. -/
theorem theta_auxParticleStep_sub_meanFieldStep_le {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ : Type*} [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hG_adm : ∀ n ≤ N, IsAdmissible (G n))
    (hGapprox_adm : ∀ n ≤ N, ∀ ℓ, IsAdmissible (G_approx n ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticleStep G Θ Ψ u₀ ξ n)
      (evalModel (G n) id (meanFieldParticleStep G Θ Ψ u₀ ξ n))))
    (hΘ : IsEstimatorRegular P IsAdmissible Θ thetaHat)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    {n : ℕ} (hn : n ≤ N) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let L := mlNumLevels β ε
      let uAux := auxParticleStep G G_approx Θ Ψ u₀ ξ L n
      let uBar := meanFieldParticleStep G Θ Ψ u₀ ξ n
      ‖Θ uAux (evalModel (G_approx n L) id uAux) - Θ uBar (evalModel (G n) id uBar)‖ ≤
        C * ε := by
  have ⟨hβ, _, hmod⟩ := hG n hn
  let uBar := meanFieldParticleStep G Θ Ψ u₀ ξ n
  have huBar : MemLpGeTwo P uBar := memLpGeTwo_meanFieldParticleStep hG hG_adm hΨ hu₀ hξ hn
  have hguBar : MemLpGeTwo P (evalModel (G n) id uBar) :=
    memLpGeTwo_evalModel_meanFieldParticleStep hG hG_adm hΨ hu₀ hξ hn
  obtain ⟨rθ, hrθ, dθ, hdθ, c₁θ, hc₁θ, c₂θ, hc₂θ, hΘ_loc⟩ := meanFieldTheta_sub_le hΘ huBar
  obtain ⟨dg, hdg, cg₁, hcg₁, _, _, cg₃, hcg₃, _, _, rg, hrg, hG_loc⟩ := hmod rθ hrθ huBar
  let r_eff := max rθ rg
  have hr_eff : 2 ≤ r_eff := le_trans hrθ (le_max_left _ _)
  obtain ⟨ℓ₀, C_u, hC_u, haux⟩ :=
    meanFieldParticleStep_sub_auxParticleStep_le hG hG_adm hGapprox_adm hΨ hSθ hu₀ hξ hn hr_eff
  let d_eff := min dθ dg
  have hd_eff : 0 < d_eff := lt_min hdθ hdg
  let ε₁ := (2 : ℝ) ^ (-β * (ℓ₀ : ℝ) / 2)
  have hε₁_pos : 0 < ε₁ := Real.rpow_pos_of_pos zero_lt_two _
  let ε₂ := d_eff / (C_u * (2 : ℝ) ^ (β / 2))
  have hε₂_pos : 0 < ε₂ := by positivity
  let ε₀ := min (1 : ℝ) (min ε₁ ε₂)
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (lt_min hε₁_pos hε₂_pos)
  let C : ℝ := (c₁θ + c₂θ) * ((1 + cg₁) * C_u * (2 : ℝ) ^ (β / 2) + cg₃ * (2 : ℝ) ^ (β / 2))
  refine ⟨ε₀, hε₀_pos, C, by positivity, fun ε hε0 hε ↦ ?_⟩
  have hε1 : ε ≤ 1 := hε.trans (min_le_left _ _)
  have hε_eps1 : ε ≤ ε₁ := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_eps2 : ε ≤ ε₂ := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  let L := mlNumLevels β ε
  have hL_bounds := two_rpow_neg_half_beta_mlNumLevels_bounds hβ hε0 hε1
  have hℓ₀_le_L : ℓ₀ ≤ L := by
    by_contra hlt
    rw [not_le] at hlt
    have hL1 : (L : ℝ) + 1 ≤ ℓ₀ := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hlt2 := lt_mlNumLevels_cast_add_one β ε
    have hpow_lt : (2 : ℝ) ^ (-β * (ℓ₀ : ℝ) / 2) < ε := by
      have hexp : -β * (ℓ₀ : ℝ) / 2 < -Real.logb 2 ε⁻¹ := by
        have hmul : 2 * Real.logb 2 ε⁻¹ < β * ((L : ℝ) + 1) := by
          have := mul_lt_mul_of_pos_left hlt2 hβ
          rwa [mul_div_cancel₀ _ hβ.ne'] at this
        have hmul2 : β * ((L : ℝ) + 1) ≤ β * (ℓ₀ : ℝ) := mul_le_mul_of_nonneg_left hL1 hβ.le
        linarith
      calc (2 : ℝ) ^ (-β * (ℓ₀ : ℝ) / 2)
          < (2 : ℝ) ^ (-Real.logb 2 ε⁻¹) :=
            Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp
        _ = ε := by
            rw [Real.rpow_neg zero_le_two, Real.rpow_logb zero_lt_two (by norm_num)
              (inv_pos.mpr hε0), inv_inv]
    exact absurd hε_eps1 (not_le_of_gt hpow_lt)
  let uAux := auxParticleStep G G_approx Θ Ψ u₀ ξ L n
  let guAux := evalModel (G_approx n L) id uAux
  have huAux : MemLpGeTwo P uAux :=
    memLpGeTwo_auxParticleStep hG hGapprox_adm hΨ hu₀ hξ L hn
  have hguAux : MemLpGeTwo P guAux :=
    memLpGeTwo_evalModel_auxParticleStep hG hGapprox_adm hΨ hu₀ hξ L hn
  have hdiff_eff : rvLpNorm P r_eff (uAux - uBar) ≤ C_u * (2 : ℝ) ^ (β / 2) * ε := by
    rw [show uAux - uBar = -(uBar - uAux) from by ext ω i; simp, rvLpNorm_neg]
    calc rvLpNorm P r_eff (uBar - uAux)
        ≤ C_u * (2 : ℝ) ^ (-β * (L : ℝ) / 2) := haux L hℓ₀_le_L
      _ ≤ C_u * ((2 : ℝ) ^ (β / 2) * ε) := mul_le_mul_of_nonneg_left hL_bounds.2 hC_u.le
      _ = C_u * (2 : ℝ) ^ (β / 2) * ε := by ring
  have hball_eff : rvLpNorm P r_eff (uAux - uBar) ≤ d_eff := by
    calc rvLpNorm P r_eff (uAux - uBar)
        ≤ C_u * (2 : ℝ) ^ (β / 2) * ε := hdiff_eff
      _ ≤ C_u * (2 : ℝ) ^ (β / 2) * ε₂ := by gcongr
      _ = d_eff := mul_div_cancel₀ d_eff (by positivity)
  have hball_θ : rvLpNorm P rθ (uAux - uBar) ≤ dθ :=
    (rvLpNorm_le_of_le (by linarith) (le_max_left _ _)
      ((huAux.sub huBar).memLp r_eff hr_eff)).trans (hball_eff.trans (min_le_left _ _))
  have hball_g : rvLpNorm P rg (uAux - uBar ∘ id) ≤ dg :=
    (rvLpNorm_le_of_le (by linarith) (le_max_right _ _)
      ((huAux.sub huBar).memLp r_eff hr_eff)).trans (hball_eff.trans (min_le_right _ _))
  have hball_self_θ : rvLpNorm P rθ (uBar - uBar) ≤ dθ := by
    rw [sub_self, rvLpNorm_zero (by linarith)]; exact hdθ.le
  have hball_self_g : rvLpNorm P rg (uBar - uBar ∘ id) ≤ dg := by
    have h0 : uBar - uBar ∘ id = 0 := by ext ω i; simp
    rw [h0, rvLpNorm_zero (by linarith)]; exact hdg.le
  have hθ_step := hΘ_loc (hGapprox_adm n hn L) (hG_adm n hn) huAux huBar hguAux hguBar
    hball_θ hball_self_θ
  have hG_step := hG_loc Ω P id (MeasurePreserving.id P) huAux huBar hball_g hball_self_g L
  have hgu_diff : rvLpNorm P rθ (guAux - evalModel (G n) id uBar) ≤
      cg₁ * rvLpNorm P rg (uAux - uBar) + cg₃ * (2 : ℝ) ^ (-β * (L : ℝ) / 2) := by
    have heq : guAux - evalModel (G n) id uBar =
        (evalModel (G_approx n L) id uAux - evalModel (G_approx n L) id uBar) +
        (evalModel (G_approx n L) id uBar - evalModel (G n) id uBar) := by
      ext ω i; simp [guAux]
    rw [heq]
    have htri := rvLpNorm_add_le (by linarith : 1 ≤ rθ)
      ((hguAux.sub (memLpGeTwo_evalModel_approx_of_id (hG n hn) huBar L).1).memLp rθ hrθ)
      (((memLpGeTwo_evalModel_approx_of_id (hG n hn) huBar L).1.sub hguBar).memLp rθ hrθ)
    have h1 := hG_step.2.2.1
    have h2 := (hG_loc Ω P id (MeasurePreserving.id P) huBar huAux hball_self_g hball_g L).2.2.2.2.1
    exact htri.trans (add_le_add h1 h2)
  have hu_θ : rvLpNorm P rθ (uAux - uBar) ≤ C_u * (2 : ℝ) ^ (β / 2) * ε :=
    (rvLpNorm_le_of_le (by linarith) (le_max_left _ _)
      ((huAux.sub huBar).memLp r_eff hr_eff)).trans hdiff_eff
  have hu_g : rvLpNorm P rg (uAux - uBar) ≤ C_u * (2 : ℝ) ^ (β / 2) * ε :=
    (rvLpNorm_le_of_le (by linarith) (le_max_right _ _)
      ((huAux.sub huBar).memLp r_eff hr_eff)).trans hdiff_eff
  calc ‖Θ uAux guAux - Θ uBar (evalModel (G n) id uBar)‖
      ≤ (c₁θ + c₂θ) * (rvLpNorm P rθ (uAux - uBar) +
          rvLpNorm P rθ (guAux - evalModel (G n) id uBar)) := hθ_step
    _ ≤ (c₁θ + c₂θ) * (C_u * (2 : ℝ) ^ (β / 2) * ε +
          (cg₁ * (C_u * (2 : ℝ) ^ (β / 2) * ε) + cg₃ * ((2 : ℝ) ^ (β / 2) * ε))) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hu_θ (hgu_diff.trans (add_le_add
            (mul_le_mul_of_nonneg_left hu_g hcg₁.le)
            (mul_le_mul_of_nonneg_left hL_bounds.2 hcg₃.le))))
          (add_pos hc₁θ hc₂θ).le
    _ = C * ε := by dsimp only [C]; ring

/-- **Lemma 3**: at level `L = mlNumLevels β ε`,
`‖Θ (auxParticle ... L n) ... - Θ (meanFieldParticle ... n) ...‖ ≤ C * ε` for `0 < ε ≤ ε₀`. -/
theorem theta_auxParticle_sub_meanField_le {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ : Type*} [NormedAddCommGroup Eθ] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hG : IsModelHierarchy P G G_approx cost β γ) (hG_adm : IsAdmissible G)
    (hGapprox_adm : ∀ ℓ, IsAdmissible (G_approx ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticle G Θ Ψ u₀ ξ n)
      (evalModel G id (meanFieldParticle G Θ Ψ u₀ ξ n))))
    (hΘ : IsEstimatorRegular P IsAdmissible Θ thetaHat)
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    {n : ℕ} (hn : n ≤ N) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let L := mlNumLevels β ε
      let uAux := auxParticle G G_approx Θ Ψ u₀ ξ L n
      let uBar := meanFieldParticle G Θ Ψ u₀ ξ n
      ‖Θ uAux (evalModel (G_approx L) id uAux) - Θ uBar (evalModel G id uBar)‖ ≤ C * ε :=
  theta_auxParticleStep_sub_meanFieldStep_le (fun _ _ ↦ hG) (fun _ _ ↦ hG_adm)
    (fun _ _ ↦ hGapprox_adm) hΨ hSθ hΘ hu₀ hξ hn

end AuxConvergence

/-! ### 3. Level, Sample-Count, and Geometric-Sum Helpers -/

section ScalingHelpers

/-- For `0 < ε ≤ 1 / 2`, `1 ≤ log₂(ε⁻¹)`. -/
theorem one_le_logb_two_inv {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    1 ≤ Real.logb 2 ε⁻¹ := by
  rw [← Real.logb_self_eq_one one_lt_two]
  have h2 : (2 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ zero_lt_two hε0]
    linarith
  exact Real.logb_le_logb_of_le one_lt_two zero_lt_two h2

private lemma pos_logb_two_inv_of_lt_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < Real.logb 2 ε⁻¹ :=
  Real.logb_pos one_lt_two ((one_lt_inv₀ hε0).mpr hε1)

/-- For `β > 0` and `0 < ε ≤ 2 ^ (-β / 2)`, `1 ≤ (mlNumLevels β ε : ℝ)`. -/
theorem one_le_mlNumLevels_cast {β ε : ℝ} (hβ : 0 < β) (hε0 : 0 < ε)
    (hε : ε ≤ (2 : ℝ) ^ (-β / 2)) : 1 ≤ (mlNumLevels β ε : ℝ) := by
  have h1 : (1 : ℝ) ≤ 2 * Real.logb 2 ε⁻¹ / β := by
    rw [le_div_iff₀ hβ, one_mul]
    have hinv : (2 : ℝ) ^ (β / 2) ≤ ε⁻¹ := by
      have hsub := (inv_le_inv₀ (Real.rpow_pos_of_pos zero_lt_two _) hε0).mpr hε
      rwa [← Real.rpow_neg zero_le_two, show -(-β / 2) = β / 2 by ring] at hsub
    have hlog : β / 2 ≤ Real.logb 2 ε⁻¹ := by
      calc β / 2 = Real.logb 2 ((2 : ℝ) ^ (β / 2)) :=
            (Real.logb_rpow zero_lt_two (by norm_num)).symm
        _ ≤ Real.logb 2 ε⁻¹ :=
            Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos zero_lt_two _) hinv
    linarith
  have hfloor : 1 ≤ mlNumLevels β ε := Nat.le_floor (by exact_mod_cast h1)
  exact_mod_cast hfloor

/-- Asymptotic equivalence `2 ^ (-β * mlNumLevels β ε / 2) ≂ ε` as `ε → 0⁺` for `β > 0`. -/
theorem rpow_neg_half_beta_mlNumLevels_asymptoticEquiv {β : ℝ} (hβ : 0 < β) :
    AsymptoticEquiv (fun ε ↦ (2 : ℝ) ^ (-β * (mlNumLevels β ε : ℝ) / 2)) id := by
  refine ⟨⟨1, zero_lt_one, (2 : ℝ) ^ (β / 2), Real.rpow_pos_of_pos zero_lt_two _,
      fun ε hε0 hε1 ↦ (two_rpow_neg_half_beta_mlNumLevels_bounds hβ hε0 hε1).2⟩,
    ⟨1, zero_lt_one, 1, zero_lt_one, fun ε hε0 hε1 ↦ by
      rw [one_mul]
      exact (two_rpow_neg_half_beta_mlNumLevels_bounds hβ hε0 hε1).1⟩⟩

/-- Asymptotic equivalence `2 ^ (γ * mlNumLevels β ε) ≂ ε ^ (-2 * γ / β)` as `ε → 0⁺` for
`β > 0`. -/
theorem rpow_gamma_mlNumLevels_asymptoticEquiv {β γ : ℝ} (hβ : 0 < β) :
    AsymptoticEquiv (fun ε ↦ (2 : ℝ) ^ (γ * (mlNumLevels β ε : ℝ)))
      (fun ε ↦ ε ^ (-2 * γ / β)) := by
  have hc_pos : 0 < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos zero_lt_two _
  have hc_pos2 : 0 < (2 : ℝ) ^ γ := Real.rpow_pos_of_pos zero_lt_two _
  have hrel : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      (2 : ℝ) ^ (γ * (mlNumLevels β ε : ℝ)) =
        ((2 : ℝ) ^ (-β * (mlNumLevels β ε : ℝ) / 2)) ^ (-2 * γ / β) := by
    intro ε _ _
    rw [← Real.rpow_mul zero_le_two]
    congr 1; field_simp [hβ.ne']
  have h1 : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      (2 : ℝ) ^ (γ * (mlNumLevels β ε : ℝ)) ≤ max ((2 : ℝ) ^ (-γ)) 1 * ε ^ (-2 * γ / β) := by
    intro ε hε0 hε1
    have hb := two_rpow_neg_half_beta_mlNumLevels_bounds hβ hε0 hε1
    rw [hrel hε0 hε1]
    by_cases hγ : 0 ≤ γ
    · have hexp : -2 * γ / β ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hβ.le
      calc ((2 : ℝ) ^ (-β * (mlNumLevels β ε : ℝ) / 2)) ^ (-2 * γ / β)
          ≤ ε ^ (-2 * γ / β) := Real.rpow_le_rpow_of_nonpos hε0 hb.1 hexp
        _ ≤ max ((2 : ℝ) ^ (-γ)) 1 * ε ^ (-2 * γ / β) :=
            le_mul_of_one_le_left (Real.rpow_nonneg hε0.le _) (le_max_right _ _)
    · have hexp : 0 ≤ -2 * γ / β := div_nonneg (by linarith) hβ.le
      calc ((2 : ℝ) ^ (-β * (mlNumLevels β ε : ℝ) / 2)) ^ (-2 * γ / β)
          ≤ ((2 : ℝ) ^ (β / 2) * ε) ^ (-2 * γ / β) :=
            Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _) hb.2 hexp
        _ = (2 : ℝ) ^ (-γ) * ε ^ (-2 * γ / β) := by
            rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) hε0.le, ← Real.rpow_mul zero_le_two,
              show (β / 2) * (-2 * γ / β) = -γ by field_simp [hβ.ne']]
        _ ≤ max ((2 : ℝ) ^ (-γ)) 1 * ε ^ (-2 * γ / β) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hε0.le _)
  have h2 : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ε ^ (-2 * γ / β) ≤ max ((2 : ℝ) ^ γ) 1 * (2 : ℝ) ^ (γ * (mlNumLevels β ε : ℝ)) := by
    intro ε hε0 hε1
    have hb := two_rpow_neg_half_beta_mlNumLevels_bounds hβ hε0 hε1
    rw [hrel hε0 hε1]
    have hrhs_nn : 0 ≤ ((2 : ℝ) ^ (-β * (mlNumLevels β ε : ℝ) / 2)) ^ (-2 * γ / β) :=
      Real.rpow_nonneg (Real.rpow_nonneg zero_le_two _) _
    by_cases hγ : 0 ≤ γ
    · have hexp : -2 * γ / β ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hβ.le
      have hsub := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos zero_lt_two _) hb.2 hexp
      rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) hε0.le, ← Real.rpow_mul zero_le_two,
        show (β / 2) * (-2 * γ / β) = -γ by field_simp [hβ.ne']] at hsub
      have hmul := mul_le_mul_of_nonneg_left hsub hc_pos2.le
      rw [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrhs_nn)
    · have hexp : 0 ≤ -2 * γ / β := div_nonneg (by linarith) hβ.le
      exact (Real.rpow_le_rpow hε0.le hb.1 hexp).trans
        (le_mul_of_one_le_left hrhs_nn (le_max_right _ _))
  exact ⟨⟨1, zero_lt_one, max ((2 : ℝ) ^ (-γ)) 1, lt_max_of_lt_right zero_lt_one,
      fun _ hε0 hε1 ↦ h1 hε0 hε1⟩,
    ⟨1, zero_lt_one, max ((2 : ℝ) ^ γ) 1, lt_max_of_lt_right zero_lt_one,
      fun _ hε0 hε1 ↦ h2 hε0 hε1⟩⟩

/-- Asymptotic equivalence `mlNumLevels β ε ≂ log₂(ε⁻¹)` as `ε → 0⁺` for `β > 0`. -/
theorem mlNumLevels_cast_asymptoticEquiv {β : ℝ} (hβ : 0 < β) :
    AsymptoticEquiv (fun ε ↦ (mlNumLevels β ε : ℝ)) (fun ε ↦ Real.logb 2 ε⁻¹) := by
  have hε₂ : 0 < (2 : ℝ) ^ (-β / 2) := Real.rpow_pos_of_pos zero_lt_two _
  refine ⟨⟨1, zero_lt_one, 2 / β, by positivity, fun ε hε0 hε1 ↦ by
      rw [show (2 / β) * Real.logb 2 ε⁻¹ = 2 * Real.logb 2 ε⁻¹ / β by ring]
      exact mlNumLevels_cast_le hβ hε0 hε1⟩,
    ⟨(2 : ℝ) ^ (-β / 2), hε₂, β, hβ, fun ε hε0 hε ↦ by
      have h1 : 1 ≤ (mlNumLevels β ε : ℝ) := one_le_mlNumLevels_cast hβ hε0 hε
      have hlt := lt_mlNumLevels_cast_add_one β ε
      have hmul : 2 * Real.logb 2 ε⁻¹ / β ≤ 2 * (mlNumLevels β ε : ℝ) := by linarith
      calc Real.logb 2 ε⁻¹ = (β / 2) * (2 * Real.logb 2 ε⁻¹ / β) := by field_simp [hβ.ne']
        _ ≤ (β / 2) * (2 * (mlNumLevels β ε : ℝ)) := by gcongr
        _ = β * (mlNumLevels β ε : ℝ) := by ring⟩⟩

/-- Asymptotic equivalence `mlNumLevels β ε + 1 ≂ log₂(ε⁻¹)` as `ε → 0⁺` for `β > 0`. -/
theorem mlNumLevels_add_one_asymptoticEquiv {β : ℝ} (hβ : 0 < β) :
    AsymptoticEquiv (fun ε ↦ (mlNumLevels β ε : ℝ) + 1) (fun ε ↦ Real.logb 2 ε⁻¹) := by
  have hε₂ : 0 < (2 : ℝ) ^ (-β / 2) := Real.rpow_pos_of_pos zero_lt_two _
  have heq := mlNumLevels_cast_asymptoticEquiv hβ
  refine ⟨⟨(2 : ℝ) ^ (-β / 2), hε₂, 4 / β, by positivity, fun ε hε0 hε ↦ by
      have h1 : 1 ≤ (mlNumLevels β ε : ℝ) := one_le_mlNumLevels_cast hβ hε0 hε
      have h2 : (mlNumLevels β ε : ℝ) ≤ 2 * Real.logb 2 ε⁻¹ / β :=
        mlNumLevels_cast_le hβ hε0 (hε.trans (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
          (by linarith)))
      linarith [show 4 / β * Real.logb 2 ε⁻¹ = 2 * (2 * Real.logb 2 ε⁻¹ / β) by ring]⟩,
    asymptoticLe_trans heq.2 ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ ↦ by linarith⟩⟩

/-- For `β > 0`, `0 < ε ≤ 2 ^ (-β / 2)`, and `ℓ ≤ mlNumLevels β ε`,
`1 ≤ mlSampleCountIdeal β γ ε ℓ` in all three regimes (`γ < β`, `β = γ`, `β < γ`). -/
theorem one_le_mlSampleCountIdeal {β γ ε : ℝ} (hβ : 0 < β) (hε0 : 0 < ε)
    (hε : ε ≤ (2 : ℝ) ^ (-β / 2)) {ℓ : ℕ} (hℓ : ℓ ≤ mlNumLevels β ε) :
    1 ≤ mlSampleCountIdeal β γ ε ℓ := by
  let L := mlNumLevels β ε
  have hL1 : (1 : ℝ) ≤ L := one_le_mlNumLevels_cast hβ hε0 hε
  have hℓL : (ℓ : ℝ) ≤ L := Nat.cast_le.mpr hℓ
  rw [mlSampleCountIdeal_def]
  change 1 ≤ (2 : ℝ) ^ (-((β + 2 * γ) / 3) * (ℓ : ℝ)) * _
  split_ifs with h1 h2
  · rw [← Real.rpow_add zero_lt_two]
    refine Real.one_le_rpow one_le_two ?_
    have hcoeff : 0 ≤ (β + 2 * γ) / 3 ∨ (β + 2 * γ) / 3 < 0 := le_or_gt _ _
    rcases hcoeff with hc | hc
    · have h1' : -((β + 2 * γ) / 3) * (L : ℝ) ≤ -((β + 2 * γ) / 3) * (ℓ : ℝ) :=
        mul_le_mul_of_nonpos_left hℓL (neg_nonpos.mpr hc)
      have h2' : 0 ≤ (2 * (β - γ) / 3) * (L : ℝ) :=
        mul_nonneg (by linarith) (Nat.cast_nonneg L)
      linarith
    · have h1' : 0 ≤ -((β + 2 * γ) / 3) * (ℓ : ℝ) :=
        mul_nonneg (neg_nonneg.mpr hc.le) (Nat.cast_nonneg ℓ)
      have h2' : 0 ≤ β * (L : ℝ) := mul_nonneg hβ.le (Nat.cast_nonneg L)
      linarith
  · subst h2
    have hsq : 1 ≤ (L : ℝ) ^ 2 := by nlinarith
    have hpow : 1 ≤ (2 : ℝ) ^ (-((β + 2 * β) / 3) * (ℓ : ℝ)) * (2 : ℝ) ^ (β * (L : ℝ)) := by
      rw [← Real.rpow_add zero_lt_two]
      refine Real.one_le_rpow one_le_two ?_
      have hid : -((β + 2 * β) / 3) * (ℓ : ℝ) + β * (L : ℝ) = β * ((L : ℝ) - ℓ) := by ring
      rw [hid]
      exact mul_nonneg hβ.le (sub_nonneg.mpr hℓL)
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ (L : ℝ) ^ 2 *
            ((2 : ℝ) ^ (-((β + 2 * β) / 3) * (ℓ : ℝ)) * (2 : ℝ) ^ (β * (L : ℝ))) :=
          mul_le_mul hsq hpow zero_le_one (sq_nonneg _)
      _ = (2 : ℝ) ^ (-((β + 2 * β) / 3) * (ℓ : ℝ)) * ((L : ℝ) ^ 2 * (2 : ℝ) ^ (β * (L : ℝ))) := by
          ring
  · rw [← Real.rpow_add zero_lt_two]
    refine Real.one_le_rpow one_le_two ?_
    have hlt : β ≤ γ := le_of_not_gt h1
    have hc : 0 < (β + 2 * γ) / 3 := by linarith
    have hid : -((β + 2 * γ) / 3) * (ℓ : ℝ) + ((β + 2 * γ) / 3) * (L : ℝ) =
        ((β + 2 * γ) / 3) * ((L : ℝ) - ℓ) := by ring
    rw [hid]
    exact mul_nonneg hc.le (sub_nonneg.mpr hℓL)

/-- Two-sided levelwise bounds for `mlSampleCount cJ β γ ε ℓ` when `0 < β`, `0 < cJ`, and
`0 < ε ≤ 2 ^ (-β / 2)`. -/
theorem mlSampleCount_bounds_of_le_mlNumLevels {cJ β γ ε : ℝ} (hcJ : 0 < cJ) (hβ : 0 < β)
    (hε0 : 0 < ε) (hε : ε ≤ (2 : ℝ) ^ (-β / 2)) {ℓ : ℕ} (hℓ : ℓ ≤ mlNumLevels β ε) :
    cJ * mlSampleCountIdeal β γ ε ℓ ≤ (mlSampleCount cJ β γ ε ℓ : ℝ) ∧
      (mlSampleCount cJ β γ ε ℓ : ℝ) ≤ (cJ + 1) * mlSampleCountIdeal β γ ε ℓ := by
  refine ⟨le_mlSampleCount cJ β γ ε ℓ, ?_⟩
  have hid := one_le_mlSampleCountIdeal (γ := γ) hβ hε0 hε hℓ
  have hup := mlSampleCount_le hcJ.le β γ ε ℓ
  linarith

/-- Geometric sum bound when `r < 1`: `∑ ℓ : Fin M, r ^ ℓ.1 ≤ (1 - r)⁻¹`. -/
theorem sum_pow_fin_le_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ ℓ : Fin M, r ^ ℓ.1 ≤ (1 - r)⁻¹ := by
  have hgeom := geom_sum_mul_neg r M
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hsum_eq : ∑ ℓ : Fin M, r ^ ℓ.1 = ∑ ℓ ∈ Finset.range M, r ^ ℓ :=
    Fin.sum_univ_eq_sum_range (fun k ↦ r ^ k) M
  rw [hsum_eq]
  have hle : (∑ k ∈ Finset.range M, r ^ k) * (1 - r) ≤ 1 := by
    rw [hgeom]
    have : 0 ≤ r ^ M := pow_nonneg hr0 M
    linarith
  rwa [← le_div_iff₀ h1r, one_div] at hle

/-- Geometric sum upper bound when `1 < r`: `∑ ℓ : Fin (M + 1), r ^ ℓ.1 ≤ (r / (r - 1)) * r ^ M`.
-/
theorem sum_pow_fin_succ_le_of_one_lt {r : ℝ} (hr1 : 1 < r) (M : ℕ) :
    ∑ ℓ : Fin (M + 1), r ^ ℓ.1 ≤ (r / (r - 1)) * r ^ M := by
  have hgeom := geom_sum_mul r (M + 1)
  have hr_sub : 0 < r - 1 := sub_pos.mpr hr1
  have hsum_eq : ∑ ℓ : Fin (M + 1), r ^ ℓ.1 = ∑ k ∈ Finset.range (M + 1), r ^ k :=
    Fin.sum_univ_eq_sum_range (fun k ↦ r ^ k) (M + 1)
  rw [hsum_eq]
  have hle : (∑ k ∈ Finset.range (M + 1), r ^ k) * (r - 1) ≤ r ^ (M + 1) := by
    rw [hgeom]
    linarith
  have hdiv := (le_div_iff₀ hr_sub).mpr hle
  calc ∑ k ∈ Finset.range (M + 1), r ^ k
      ≤ r ^ (M + 1) / (r - 1) := hdiv
    _ = (r / (r - 1)) * r ^ M := by rw [pow_succ']; ring

end ScalingHelpers

end Papers.arxiv_2405_10146
