module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ala' Alalabi and Kirsten Morris, "Finite-time Linear-Quadratic optimal control of partial
differential-algebraic equations", arXiv:2404.03766 (v1), https://arxiv.org/abs/2404.03766.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2404_03766.ParabolicEllipticOperators

/-!
# Coupled Parabolic–Elliptic PDAE Example (Section 5)

This module completes the formalization of the infinite-dimensional coupled parabolic–elliptic
partial differential-algebraic equation (PDAE) of Section 5 (`\label{section5}`,
equations (5.1)–(5.4)) of Ala' Alalabi and Kirsten Morris,
*Finite-time Linear-Quadratic optimal control of partial differential-algebraic equations*
(`arXiv:2404.03766v1`), using the spectral building blocks in
`Papers.arxiv_2404_03766.ParabolicEllipticOperators`.

## Main declarations

* `coupledADomain`, `coupledAOp`: closed densely defined coupled operator
  `A : D(A) ⊂ ProdSeqL2 → ProdSeqL2`.
* `coupledParabolicEllipticPDAE`: full `RadialPDAE ProdSeqL2 ProdSeqL2 SeqL2` realization for any
  `ρ, α, β : ℝ` and `0 < γ`, including the generated `C₀`-semigroup `T` on `X₁ = range P^{X₁}`.
* `section5PDAE`, `section5Weights`: Section 5 parameters (`ρ = 1, γ = α = β = 2`, `Q = diag(I, 0)`,
  `G = 0`, `R = I`), demonstrating joint non-vacuity of `RadialPDAE` and `QuadraticWeights` on an
  infinite-dimensional Hilbert space.
* `section5_Q_comp_PX1`, `section5_Q_comp_PX0`, `section5_Pi0Tilde_eq_zero`,
  `section5_decoupled_DRE` (equation (5.3)): verification that `Q P^{X₁} = diag(I, 0)`,
  `Q P^{X₀} = 0`, `Π̃₀ = 0`, and `Π̃₁(t)` solves the decoupled projection-free DRE on `[0, 6]`.
* `section5_initialState`, `section5_initial_consistency_iff` (equation (5.4)): proof that for
  `w₀ = e₁` and `v₀ = β K w₀`, initial-value consistency `(x_i)₀ = -B̃₀ u(0)` holds iff `u(0) = 0`.
* `section5_unstable_mode_zero`: proof that the `n = 0` mode has positive eigenvalue `+1 > 0`, so
  the uncontrolled coupled PDAE is exponentially unstable.

## Source correspondence

Corresponds to `ex_article.tex` (`arXiv:2404.03766v1`):
* `\label{section5}` (Section 5, equations (5.1)–(5.4)): `coupledParabolicEllipticPDAE`,
  `section5PDAE`, `section5Weights`, `section5_Q_comp_PX1`, `section5_Q_comp_PX0`,
  `section5_Pi0Tilde_eq_zero`, `section5_decoupled_DRE`, `section5_initialState`,
  `section5_initial_consistency_iff`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped Topology NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2404_03766

namespace ParabolicEllipticExample

/-! ### 3. Coupled Operator `A` and Full `RadialPDAE` Realization -/

@[simp]
theorem fst_add_prodSeqL2 (x y : ProdSeqL2) :
    WithLp.fst (x + y) = WithLp.fst x + WithLp.fst y := rfl

@[simp]
theorem snd_add_prodSeqL2 (x y : ProdSeqL2) :
    WithLp.snd (x + y) = WithLp.snd x + WithLp.snd y := rfl

@[simp]
theorem seqL2_val_add (u v : SeqL2) (n : ℕ) :
    ((u + v : SeqL2) : ℕ → ℝ) n = u n + v n := rfl

@[simp]
theorem seqL2_val_sub (u v : SeqL2) (n : ℕ) :
    ((u - v : SeqL2) : ℕ → ℝ) n = u n - v n := rfl

@[simp]
theorem seqL2_val_neg (u : SeqL2) (n : ℕ) :
    ((-u : SeqL2) : ℕ → ℝ) n = -u n := rfl

@[simp]
theorem seqL2_val_zero (n : ℕ) :
    ((0 : SeqL2) : ℕ → ℝ) n = 0 := rfl

@[simp]
theorem seqL2_val_smul (c : ℝ) (u : SeqL2) (n : ℕ) :
    ((c • u : SeqL2) : ℕ → ℝ) n = c * u n := rfl

/-- Domain `D(A) = D(A_d) × D(A_d) ⊂ ProdSeqL2` of the coupled parabolic–elliptic operator. -/
def coupledADomain : Submodule ℝ ProdSeqL2 where
  carrier := { x : ProdSeqL2 |
    WithLp.fst x ∈ laplacianDomain ∧ WithLp.snd x ∈ laplacianDomain }
  add_mem' hx hy := ⟨laplacianDomain.add_mem hx.1 hy.1, laplacianDomain.add_mem hx.2 hy.2⟩
  zero_mem' := ⟨laplacianDomain.zero_mem, laplacianDomain.zero_mem⟩
  smul_mem' c _ hx := ⟨laplacianDomain.smul_mem c hx.1, laplacianDomain.smul_mem c hx.2⟩

/-- First component in `laplacianDomain` of an element of `coupledADomain`. -/
@[simp]
def coupledADomain.fst (x : coupledADomain) : laplacianDomain :=
  ⟨WithLp.fst (x : ProdSeqL2), x.2.1⟩

/-- Second component in `laplacianDomain` of an element of `coupledADomain`. -/
@[simp]
def coupledADomain.snd (x : coupledADomain) : laplacianDomain :=
  ⟨WithLp.snd (x : ProdSeqL2), x.2.2⟩

/-- Unbounded linear operator `A : D(A) ⊂ ProdSeqL2 → ProdSeqL2` of the coupled system. -/
def coupledAOp (ρ γ α β : ℝ) : ProdSeqL2 →ₗ.[ℝ] ProdSeqL2 where
  domain := coupledADomain
  toFun :=
    { toFun := fun x ↦
        mkProdSeqL2
          (neumannLaplacian (coupledADomain.fst x) - ρ • WithLp.fst (x : ProdSeqL2) +
            α • WithLp.snd (x : ProdSeqL2))
          (β • WithLp.fst (x : ProdSeqL2) + neumannLaplacian (coupledADomain.snd x) -
            γ • WithLp.snd (x : ProdSeqL2))
      map_add' := fun x y ↦ prodSeqL2_ext
        (by
          ext n
          change laplacianEigenvalue n *
              (WithLp.fst (x : ProdSeqL2) + WithLp.fst (y : ProdSeqL2)) n -
            ρ * (WithLp.fst (x : ProdSeqL2) + WithLp.fst (y : ProdSeqL2)) n +
            α * (WithLp.snd (x : ProdSeqL2) + WithLp.snd (y : ProdSeqL2)) n =
            (laplacianEigenvalue n * WithLp.fst (x : ProdSeqL2) n -
              ρ * WithLp.fst (x : ProdSeqL2) n + α * WithLp.snd (x : ProdSeqL2) n) +
            (laplacianEigenvalue n * WithLp.fst (y : ProdSeqL2) n -
              ρ * WithLp.fst (y : ProdSeqL2) n + α * WithLp.snd (y : ProdSeqL2) n)
          simp only [lp.coeFn_add, Pi.add_apply]
          ring)
        (by
          ext n
          change β * (WithLp.fst (x : ProdSeqL2) + WithLp.fst (y : ProdSeqL2)) n +
            laplacianEigenvalue n *
              (WithLp.snd (x : ProdSeqL2) + WithLp.snd (y : ProdSeqL2)) n -
            γ * (WithLp.snd (x : ProdSeqL2) + WithLp.snd (y : ProdSeqL2)) n =
            (β * WithLp.fst (x : ProdSeqL2) n +
              laplacianEigenvalue n * WithLp.snd (x : ProdSeqL2) n -
              γ * WithLp.snd (x : ProdSeqL2) n) +
            (β * WithLp.fst (y : ProdSeqL2) n +
              laplacianEigenvalue n * WithLp.snd (y : ProdSeqL2) n -
              γ * WithLp.snd (y : ProdSeqL2) n)
          simp only [lp.coeFn_add, Pi.add_apply]
          ring)
      map_smul' := fun c x ↦ by
        dsimp only [RingHom.id_apply]
        rw [smul_mkProdSeqL2]
        congr 1
        · ext n
          simp only [coupledADomain.fst, Submodule.coe_smul, fst_smul_prodSeqL2,
            snd_smul_prodSeqL2, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul,
            Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neumannLaplacian_apply]
          ring
        · ext n
          simp only [coupledADomain.snd, Submodule.coe_smul, fst_smul_prodSeqL2,
            snd_smul_prodSeqL2, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul,
            Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neumannLaplacian_apply]
          ring }

@[simp]
theorem coupledAOp_apply_fst (ρ γ α β : ℝ) (x : (coupledAOp ρ γ α β).domain) :
    WithLp.fst ((coupledAOp ρ γ α β) x : ProdSeqL2) =
      neumannLaplacian (coupledADomain.fst x) - ρ • WithLp.fst (x : ProdSeqL2) +
        α • WithLp.snd (x : ProdSeqL2) := rfl

@[simp]
theorem coupledAOp_apply_snd (ρ γ α β : ℝ) (x : (coupledAOp ρ γ α β).domain) :
    WithLp.snd ((coupledAOp ρ γ α β) x : ProdSeqL2) =
      β • WithLp.fst (x : ProdSeqL2) + neumannLaplacian (coupledADomain.snd x) -
        γ • WithLp.snd (x : ProdSeqL2) := rfl

/-- Full `RadialPDAE` instance for the coupled parabolic–elliptic system of Section 5
(`\label{section5}`, equations (5.1)–(5.2)) for any `ρ, α, β : ℝ` and `0 < γ`. -/
def coupledParabolicEllipticPDAE (ρ γ α β : ℝ) (hγ : 0 < γ) :
    RadialPDAE ProdSeqL2 ProdSeqL2 SeqL2 where
  E := block2 (ContinuousLinearMap.id ℝ SeqL2) 0 0 0
  A := coupledAOp ρ γ α β
  isClosed_A := by
    refine isClosed_of_closure_subset fun p hp ↦ ?_
    have := mem_closure_iff_nhdsWithin_neBot.mp hp
    have hp1 : ∀ n : ℕ, WithLp.fst p.2 n =
        laplacianEigenvalue n * WithLp.fst p.1 n -
          ρ * WithLp.fst p.1 n + α * WithLp.snd p.1 n := by
      intro n
      have hev : ∀ᶠ (q : ProdSeqL2 × ProdSeqL2) in
          𝓝[((coupledAOp ρ γ α β).graph : Set (ProdSeqL2 × ProdSeqL2))] p,
          WithLp.fst q.2 n =
            laplacianEigenvalue n * WithLp.fst q.1 n -
              ρ * WithLp.fst q.1 n + α * WithLp.snd q.1 n := by
        filter_upwards [self_mem_nhdsWithin] with q hq
        obtain ⟨x, hx1, hx2⟩ := (LinearPMap.mem_graph_iff (coupledAOp ρ γ α β)).mp hq
        have hq1 : q.1 = (x : ProdSeqL2) := hx1.symm
        have hq2 := congrFun (congrArg (fun z : SeqL2 ↦ (z : ℕ → ℝ))
          (congrArg WithLp.fst hx2)) n
        simpa [hq1] using hq2.symm
      have ht_lhs : Tendsto (fun q : ProdSeqL2 × ProdSeqL2 ↦ WithLp.fst q.2 n)
          (𝓝 p) (𝓝 (WithLp.fst p.2 n)) :=
        ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n).continuous.comp
          (continuous_fst.comp
            ((WithLp.prodContinuousLinearEquiv 2 ℝ SeqL2 SeqL2).continuous.comp
              continuous_snd))).continuousAt
      have ht_rhs : Tendsto (fun q : ProdSeqL2 × ProdSeqL2 ↦
          laplacianEigenvalue n * WithLp.fst q.1 n -
            ρ * WithLp.fst q.1 n + α * WithLp.snd q.1 n) (𝓝 p)
          (𝓝 (laplacianEigenvalue n * WithLp.fst p.1 n -
            ρ * WithLp.fst p.1 n + α * WithLp.snd p.1 n)) := by
        have h1 : Tendsto (fun q : ProdSeqL2 × ProdSeqL2 ↦ WithLp.fst q.1 n)
            (𝓝 p) (𝓝 (WithLp.fst p.1 n)) :=
          ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n).continuous.comp
            (continuous_fst.comp
              ((WithLp.prodContinuousLinearEquiv 2 ℝ SeqL2 SeqL2).continuous.comp
                continuous_fst))).continuousAt
        have h2 : Tendsto (fun q : ProdSeqL2 × ProdSeqL2 ↦ WithLp.snd q.1 n)
            (𝓝 p) (𝓝 (WithLp.snd p.1 n)) :=
          ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n).continuous.comp
            (continuous_snd.comp
              ((WithLp.prodContinuousLinearEquiv 2 ℝ SeqL2 SeqL2).continuous.comp
                continuous_fst))).continuousAt
        exact ((tendsto_const_nhds.mul h1).sub (tendsto_const_nhds.mul h1)).add
          (tendsto_const_nhds.mul h2)
      exact tendsto_nhds_unique (ht_lhs.mono_left nhdsWithin_le_nhds)
        ((ht_rhs.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h ↦ h.symm))
    have hp2 : ∀ n : ℕ, WithLp.snd p.2 n =
        β * WithLp.fst p.1 n +
          laplacianEigenvalue n * WithLp.snd p.1 n - γ * WithLp.snd p.1 n := by
      intro n
      have hev : ∀ᶠ (q : ProdSeqL2 × ProdSeqL2) in
          𝓝[((coupledAOp ρ γ α β).graph : Set (ProdSeqL2 × ProdSeqL2))] p,
          WithLp.snd q.2 n =
            β * WithLp.fst q.1 n +
              laplacianEigenvalue n * WithLp.snd q.1 n - γ * WithLp.snd q.1 n := by
        filter_upwards [self_mem_nhdsWithin] with q hq
        obtain ⟨x, hx1, hx2⟩ := (LinearPMap.mem_graph_iff (coupledAOp ρ γ α β)).mp hq
        have hq1 : q.1 = (x : ProdSeqL2) := hx1.symm
        have hq2 := congrFun (congrArg (fun z : SeqL2 ↦ (z : ℕ → ℝ))
          (congrArg WithLp.snd hx2)) n
        simpa [hq1] using hq2.symm
      have ht_lhs : Tendsto (fun q : ProdSeqL2 × ProdSeqL2 ↦ WithLp.snd q.2 n)
          (𝓝 p) (𝓝 (WithLp.snd p.2 n)) :=
        ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n).continuous.comp
          (continuous_snd.comp
            ((WithLp.prodContinuousLinearEquiv 2 ℝ SeqL2 SeqL2).continuous.comp
              continuous_snd))).continuousAt
      have ht_rhs : Tendsto (fun q : ProdSeqL2 × ProdSeqL2 ↦
          β * WithLp.fst q.1 n +
            laplacianEigenvalue n * WithLp.snd q.1 n - γ * WithLp.snd q.1 n) (𝓝 p)
          (𝓝 (β * WithLp.fst p.1 n +
            laplacianEigenvalue n * WithLp.snd p.1 n - γ * WithLp.snd p.1 n)) := by
        have h1 : Tendsto (fun q : ProdSeqL2 × ProdSeqL2 ↦ WithLp.fst q.1 n)
            (𝓝 p) (𝓝 (WithLp.fst p.1 n)) :=
          ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n).continuous.comp
            (continuous_fst.comp
              ((WithLp.prodContinuousLinearEquiv 2 ℝ SeqL2 SeqL2).continuous.comp
                continuous_fst))).continuousAt
        have h2 : Tendsto (fun q : ProdSeqL2 × ProdSeqL2 ↦ WithLp.snd q.1 n)
            (𝓝 p) (𝓝 (WithLp.snd p.1 n)) :=
          ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n).continuous.comp
            (continuous_snd.comp
              ((WithLp.prodContinuousLinearEquiv 2 ℝ SeqL2 SeqL2).continuous.comp
                continuous_fst))).continuousAt
        exact ((tendsto_const_nhds.mul h1).add (tendsto_const_nhds.mul h2)).sub
          (tendsto_const_nhds.mul h2)
      exact tendsto_nhds_unique (ht_lhs.mono_left nhdsWithin_le_nhds)
        ((ht_rhs.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h ↦ h.symm))
    have hd1 : WithLp.fst p.1 ∈ laplacianDomain := by
      have hfn : (fun n ↦ laplacianEigenvalue n * WithLp.fst p.1 n) =
          fun n ↦ (WithLp.fst p.2 + ρ • WithLp.fst p.1 -
            α • WithLp.snd p.1) n := by
        ext n
        rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add, Pi.add_apply,
          lp.coeFn_smul, Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        linarith [hp1 n]
      change Memℓp (fun n ↦ laplacianEigenvalue n * WithLp.fst p.1 n) 2
      rw [hfn]
      exact lp.memℓp _
    have hd2 : WithLp.snd p.1 ∈ laplacianDomain := by
      have hfn : (fun n ↦ laplacianEigenvalue n * WithLp.snd p.1 n) =
          fun n ↦ (WithLp.snd p.2 - β • WithLp.fst p.1 +
            γ • WithLp.snd p.1) n := by
        ext n
        rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_sub, Pi.sub_apply,
          lp.coeFn_smul, Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        linarith [hp2 n]
      change Memℓp (fun n ↦ laplacianEigenvalue n * WithLp.snd p.1 n) 2
      rw [hfn]
      exact lp.memℓp _
    refine (LinearPMap.mem_graph_iff (coupledAOp ρ γ α β)).mpr
      ⟨⟨p.1, ⟨hd1, hd2⟩⟩, rfl, prodSeqL2_ext
        (by ext n; exact (hp1 n).symm)
        (by ext n; exact (hp2 n).symm)⟩
  dense_domain_A := by
    have hprod := dense_laplacianDomain.prod dense_laplacianDomain
    have himg := DenseRange.dense_image
      (WithLp.prodContinuousLinearEquiv 2 ℝ SeqL2 SeqL2).symm.surjective.denseRange
      (WithLp.prodContinuousLinearEquiv 2 ℝ SeqL2 SeqL2).symm.continuous hprod
    refine himg.mono ?_
    rintro _ ⟨⟨w, v⟩, ⟨hw, hv⟩, rfl⟩
    exact ⟨hw, hv⟩
  B := (WithLp.prodContinuousLinearEquiv 2 ℝ SeqL2 SeqL2).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ SeqL2).prod (ContinuousLinearMap.id ℝ SeqL2))
  PX1 := coupledPX1 γ β hγ
  PZ1 := coupledPZ1 γ α hγ
  PX1_idem := by
    ext x
    refine prodSeqL2_ext
      (by ext n; simp)
      (by ext n; simp)
  PZ1_idem := by
    ext z
    refine prodSeqL2_ext
      (by ext n; simp)
      (by ext n; simp)
  intertwine_E := by
    ext x
    refine prodSeqL2_ext
      (by ext n; simp)
      (by ext n; simp)
  PX1_mem_domain := fun x ↦ by
    have hf : WithLp.fst (coupledPX1 γ β hγ (x : ProdSeqL2)) = WithLp.fst (x : ProdSeqL2) := by
      simp
    have hs : WithLp.snd (coupledPX1 γ β hγ (x : ProdSeqL2)) =
        (β • resolventOp γ hγ) (WithLp.fst (x : ProdSeqL2)) := by
      simp
    change WithLp.fst (coupledPX1 γ β hγ (x : ProdSeqL2)) ∈ laplacianDomain ∧
      WithLp.snd (coupledPX1 γ β hγ (x : ProdSeqL2)) ∈ laplacianDomain
    rw [hf, hs]
    exact ⟨x.2.1, Submodule.smul_mem _ _ (resolventOp_mem_laplacianDomain hγ _)⟩
  intertwine_A := fun x ↦ by
    refine prodSeqL2_ext ?_ ?_
    · ext n
      have hpos : (0 : ℝ) < γ + ((n : ℝ) * Real.pi) ^ 2 := by positivity
      simp [laplacianEigenvalue_def, resolventCoeff_def]
      field_simp [hpos.ne']
      ring
    · ext n
      have hpos : (0 : ℝ) < γ + ((n : ℝ) * Real.pi) ^ 2 := by positivity
      simp [laplacianEigenvalue_def, resolventCoeff_def]
      field_simp [hpos.ne']
      ring
  E_comp_PX0 := by
    ext x
    refine prodSeqL2_ext
      (by ext n; simp)
      (by ext n; simp)
  E1Inv := block2 (ContinuousLinearMap.id ℝ SeqL2) (α • resolventOp γ hγ)
    (β • resolventOp γ hγ) ((α * β) • (resolventOp γ hγ).comp (resolventOp γ hγ))
  PX1_comp_E1Inv := by
    ext z
    refine prodSeqL2_ext
      (by ext n; simp)
      (by ext n; simp; ring)
  E1Inv_comp_PZ1 := by
    ext z
    refine prodSeqL2_ext
      (by ext n; simp)
      (by ext n; simp; ring)
  E1Inv_comp_E := by
    ext x
    refine prodSeqL2_ext
      (by ext n; simp)
      (by ext n; simp)
  E_comp_E1Inv := by
    ext z
    refine prodSeqL2_ext
      (by ext n; simp)
      (by ext n; simp)
  A0Inv := block2 0 0 0 (-(resolventOp γ hγ))
  PX1_comp_A0Inv := by
    ext z
    refine prodSeqL2_ext
      (by ext n; simp)
      (by ext n; simp)
  A0Inv_comp_PZ1 := by
    ext z
    refine prodSeqL2_ext
      (by ext n; simp)
      (by ext n; simp)
  A0Inv_mem_domain := fun z ↦ by
    have hf : WithLp.fst (block2 0 0 0 (-(resolventOp γ hγ)) z) = 0 := by
      ext n; simp
    have hs : WithLp.snd (block2 0 0 0 (-(resolventOp γ hγ)) z) =
        -(resolventOp γ hγ (WithLp.snd z)) := by
      ext n; simp
    change WithLp.fst (block2 0 0 0 (-(resolventOp γ hγ)) z) ∈ laplacianDomain ∧
      WithLp.snd (block2 0 0 0 (-(resolventOp γ hγ)) z) ∈ laplacianDomain
    rw [hf, hs]
    exact ⟨laplacianDomain.zero_mem,
      laplacianDomain.neg_mem (resolventOp_mem_laplacianDomain hγ _)⟩
  A_A0Inv := fun z ↦ by
    refine prodSeqL2_ext ?_ ?_
    · ext n; simp
    · ext n
      have hpos : (0 : ℝ) < γ + ((n : ℝ) * Real.pi) ^ 2 := by positivity
      simp [laplacianEigenvalue_def, resolventCoeff_def]
      field_simp [hpos.ne']
      ring
  A0Inv_A := fun x ↦ by
    have hrel := resolventOp_gamma_sub_laplacian hγ ⟨WithLp.snd (x : ProdSeqL2), x.2.2⟩
    refine prodSeqL2_ext ?_ ?_
    · ext n; simp
    · ext n
      have h2 := congrFun (congrArg (fun w : SeqL2 ↦ (w : ℕ → ℝ)) hrel) n
      simp only [resolventOp_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, neumannLaplacian_apply] at h2
      simp
      linarith
  T := coupledConjugatedSemigroup ρ γ α β hγ
  mem_T_domain_iff := fun x1 ↦ by
    let e := coupledX1Equiv γ β hγ
    let S := coupledBaseSemigroup ρ γ α β hγ
    have hdom_iff : x1 ∈ (coupledConjugatedSemigroup ρ γ α β hγ).domain ↔ e.symm x1 ∈ S.domain := by
      rw [StronglyContinuousSemigroup.mem_domain_iff_tendsto,
        StronglyContinuousSemigroup.mem_domain_iff_tendsto]
      constructor
      · rintro ⟨Ax1, hAx1⟩
        refine ⟨e.symm Ax1, ?_⟩
        have h1 := e.symm.continuous.continuousAt.tendsto.comp hAx1
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t _
        simp [e, S, coupledConjugatedSemigroup_realOperator, map_sub, map_smul]
      · rintro ⟨Aw, hAw⟩
        refine ⟨e Aw, ?_⟩
        have h1 := e.continuous.continuousAt.tendsto.comp hAw
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t _
        simp [e, S, coupledConjugatedSemigroup_realOperator, map_sub, map_smul]
    rw [hdom_iff, coupledBaseSemigroup_domain_iff hγ]
    have hx1_eq : (x1 : ProdSeqL2) = (e (e.symm x1) : ProdSeqL2) :=
      congrArg Subtype.val (e.apply_symm_apply x1).symm
    constructor
    · intro hw1
      rw [hx1_eq]
      exact ⟨hw1, Submodule.smul_mem _ _ (resolventOp_mem_laplacianDomain hγ _)⟩
    · intro hx1
      exact hx1.1
  T_generator_apply := fun x1 hx1 ↦ by
    let e := coupledX1Equiv γ β hγ
    let S := coupledBaseSemigroup ρ γ α β hγ
    have hw_dom : e.symm x1 ∈ S.domain := by
      have hdom_iff : x1 ∈ (coupledConjugatedSemigroup ρ γ α β hγ).domain ↔
          e.symm x1 ∈ S.domain := by
        rw [StronglyContinuousSemigroup.mem_domain_iff_tendsto,
          StronglyContinuousSemigroup.mem_domain_iff_tendsto]
        constructor
        · rintro ⟨Ax1, hAx1⟩
          refine ⟨e.symm Ax1, ?_⟩
          have h1 := e.symm.continuous.continuousAt.tendsto.comp hAx1
          refine h1.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t _
          simp [e, S, coupledConjugatedSemigroup_realOperator, map_sub, map_smul]
        · rintro ⟨Aw, hAw⟩
          refine ⟨e Aw, ?_⟩
          have h1 := e.continuous.continuousAt.tendsto.comp hAw
          refine h1.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t _
          simp [e, S, coupledConjugatedSemigroup_realOperator, map_sub, map_smul]
      exact hdom_iff.mp hx1
    have hAw := S.generator_tendsto ⟨e.symm x1, hw_dom⟩
    have hAx1 : Tendsto (fun t : ℝ ↦ (1 / t) •
        ((coupledConjugatedSemigroup ρ γ α β hγ).realOperator t x1 - x1))
        (nhdsWithin 0 (Ioi 0))
        (nhds (e (S.generator ⟨e.symm x1, S.generator_domain.symm ▸ hw_dom⟩))) := by
      have h1 := e.continuous.continuousAt.tendsto.comp hAw
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      have he1 : x1 = e (e.symm x1) := (e.apply_symm_apply x1).symm
      conv_rhs => rw [coupledConjugatedSemigroup_realOperator]
      conv_rhs => arg 2; arg 2; rw [he1]
      simp [e, S, map_sub, map_smul]
    have hgen_eq := (coupledConjugatedSemigroup ρ γ α β hγ).generator_eq_of_tendsto hx1 hAx1
    have hval := congrArg Subtype.val hgen_eq
    rw [hval]
    have hx1_snd : WithLp.snd (x1 : ProdSeqL2) =
        (β • resolventOp γ hγ) (WithLp.fst (x1 : ProdSeqL2)) := by
      obtain ⟨y, hy⟩ := x1.2
      have hy1 : WithLp.fst (x1 : ProdSeqL2) = WithLp.fst y := by
        have := congrArg WithLp.fst hy
        simpa using this.symm
      have hy2 : WithLp.snd (x1 : ProdSeqL2) = (β • resolventOp γ hγ) (WithLp.fst y) := by
        have := congrArg WithLp.snd hy
        simpa using this.symm
      exact hy2.trans (congrArg (β • resolventOp γ hγ) hy1.symm)
    refine prodSeqL2_ext ?_ ?_
    · ext n
      have hg := coupledBaseSemigroup_generator_apply hγ ⟨e.symm x1, hw_dom⟩ n
      have h1 : WithLp.fst (e (S.generator
          ⟨e.symm x1, S.generator_domain.symm ▸ hw_dom⟩) : ProdSeqL2) n =
          ((S.generator ⟨e.symm x1, S.generator_domain.symm ▸ hw_dom⟩ : SeqL2)) n := rfl
      have hx1_snd_n : WithLp.snd (x1 : ProdSeqL2) n =
          β * (resolventCoeff γ n * WithLp.fst (x1 : ProdSeqL2) n) := by
        have := congrFun (congrArg (fun w : SeqL2 ↦ (w : ℕ → ℝ)) hx1_snd) n
        simpa [resolventOp_apply] using this
      have hrc : resolventCoeff γ n * (laplacianEigenvalue n - γ) = -1 := by
        have hpos : (0 : ℝ) < γ + ((n : ℝ) * Real.pi) ^ 2 := by positivity
        rw [resolventCoeff_def, laplacianEigenvalue_def]
        field_simp [hpos.ne']
        ring
      rw [h1, hg]
      change coupledEigenvalue ρ γ α β n * WithLp.fst (x1 : ProdSeqL2) n = _
      simp [hx1_snd_n, coupledEigenvalue_def]
      linear_combination -α * β * resolventCoeff γ n * WithLp.fst (x1 : ProdSeqL2) n * hrc
    · ext n
      have hg := coupledBaseSemigroup_generator_apply hγ ⟨e.symm x1, hw_dom⟩ n
      have h2 : WithLp.snd (e (S.generator
          ⟨e.symm x1, S.generator_domain.symm ▸ hw_dom⟩) : ProdSeqL2) n =
          ((β • resolventOp γ hγ)
            (S.generator ⟨e.symm x1, S.generator_domain.symm ▸ hw_dom⟩ : SeqL2)) n := rfl
      have h2' : ((β • resolventOp γ hγ)
          (S.generator ⟨e.symm x1, S.generator_domain.symm ▸ hw_dom⟩ : SeqL2)) n =
          β * (resolventCoeff γ n *
            ((S.generator ⟨e.symm x1, S.generator_domain.symm ▸ hw_dom⟩ : SeqL2)) n) := by
        simp [resolventOp_apply]
      have hx1_snd_n : WithLp.snd (x1 : ProdSeqL2) n =
          β * (resolventCoeff γ n * WithLp.fst (x1 : ProdSeqL2) n) := by
        have := congrFun (congrArg (fun w : SeqL2 ↦ (w : ℕ → ℝ)) hx1_snd) n
        simpa [resolventOp_apply] using this
      have hrc : resolventCoeff γ n * (laplacianEigenvalue n - γ) = -1 := by
        have hpos : (0 : ℝ) < γ + ((n : ℝ) * Real.pi) ^ 2 := by positivity
        rw [resolventCoeff_def, laplacianEigenvalue_def]
        field_simp [hpos.ne']
        ring
      rw [h2, h2', hg]
      change β * (resolventCoeff γ n *
        (coupledEigenvalue ρ γ α β n * WithLp.fst (x1 : ProdSeqL2) n)) = _
      simp [hx1_snd_n, coupledEigenvalue_def]
      linear_combination
        -β ^ 2 * resolventCoeff γ n ^ 2 * α * WithLp.fst (x1 : ProdSeqL2) n * hrc

/-! ### 4. Section 5 Parameter Specialization (`ρ = 1`, `γ = α = β = 2`, `t_f = 6`) -/

/-- Section 5 coupled parabolic–elliptic PDAE (`\label{section5}`, `ρ = 1`, `γ = α = β = 2`). -/
def section5PDAE : RadialPDAE ProdSeqL2 ProdSeqL2 SeqL2 :=
  coupledParabolicEllipticPDAE 1 2 2 2 (by norm_num)

/-- Section 5 quadratic cost weights (`Q = diag(I, 0)`, `G = 0`, `R = I`, `t_f = 6`). -/
def section5Weights : section5PDAE.QuadraticWeights where
  G := 0
  Q := block2 (ContinuousLinearMap.id ℝ SeqL2) 0 0 0
  R := ContinuousLinearMap.id ℝ SeqL2
  isSelfAdjoint_G := IsSelfAdjoint.zero _
  G_nonneg := fun _ ↦ by simp
  isSelfAdjoint_Q := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪block2 (ContinuousLinearMap.id ℝ SeqL2) 0 0 0 x, y⟫ =
      ⟪x, block2 (ContinuousLinearMap.id ℝ SeqL2) 0 0 0 y⟫
    simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, block2_fst, block2_snd,
      ContinuousLinearMap.id_apply, zero_apply, add_zero, inner_zero_left, inner_zero_right]
  Q_nonneg := fun x ↦ by
    simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, block2_fst, block2_snd,
      ContinuousLinearMap.id_apply, zero_apply, add_zero, inner_zero_right]
    exact real_inner_self_nonneg
  isSelfAdjoint_R := IsSelfAdjoint.one _
  eps := 1
  eps_pos := zero_lt_one
  R_coercive := fun u ↦ by
    simp only [one_mul, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, le_refl]
  PX1Adj_G_PX0 := by simp
  PX0Adj_G_PX1 := by simp
  PX0Adj_G_PX0 := by simp
  PX0Adj_Q_PX1 := by
    ext x
    refine ext_inner_left ℝ fun y ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, zero_apply, inner_zero_right]
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp [section5PDAE, coupledParabolicEllipticPDAE,
      WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd]
  PX1Adj_Q_PX0 := by
    ext x
    refine ext_inner_left ℝ fun y ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, zero_apply, inner_zero_right]
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp [section5PDAE, coupledParabolicEllipticPDAE,
      WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd]

/-- **Section 5, equation (5.3) (first identity)**: `Q P^{X₁} = diag(I, 0) = Q`. -/
theorem section5_Q_comp_PX1 :
    section5Weights.Q.comp section5PDAE.PX1 = section5Weights.Q := by
  ext x
  refine prodSeqL2_ext ?_ ?_ <;> ext n <;>
    simp [section5Weights, section5PDAE, coupledParabolicEllipticPDAE]

/-- **Section 5, equation (5.3) (second identity)**: `Q P^{X₀} = 0`. -/
theorem section5_Q_comp_PX0 :
    section5Weights.Q.comp section5PDAE.PX0 = 0 := by
  ext x
  refine prodSeqL2_ext ?_ ?_ <;> ext n <;>
    simp [section5Weights, section5PDAE, coupledParabolicEllipticPDAE]

/-- **Section 5 algebraic Riccati operator**: since `Q P^{X₀} = 0`, `Π̃₀ = 0`. -/
theorem section5_Pi0Tilde_eq_zero : section5Weights.Pi0Tilde = 0 :=
  section5Weights.Pi0Tilde_eq_zero_of_Q_comp_PX0_eq_zero section5_Q_comp_PX0

/-- **Section 5 decoupled projection-free DRE**: `Π̃₁(t)` solves equation (4.23a) on `[0, 6]`
with `Π̃₀ = 0` and `R⁻¹ = I`. -/
theorem section5_decoupled_DRE
    (xa xb : section5PDAE.A.domain) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 6) :
    HasDerivWithinAt (fun t ↦ ⟪section5PDAE.E xa, section5Weights.Pi1Tilde t 6 (section5PDAE.E xb)⟫)
      (-⟪section5PDAE.E xa, section5Weights.Pi1Tilde r 6 (section5PDAE.A xb)⟫
       - ⟪section5PDAE.A xa, section5Weights.Pi1Tilde r 6 (section5PDAE.E xb)⟫
       + ⟪section5PDAE.E xa, section5Weights.Pi1Tilde r 6
           (section5PDAE.B (section5Weights.RInv (section5PDAE.B.adjoint
             (section5Weights.Pi1Tilde r 6 (section5PDAE.E xb)))))⟫
       + ⟪section5PDAE.E xa, section5Weights.Pi1Tilde r 6
           (section5PDAE.B (section5Weights.RInv (section5PDAE.B.adjoint
             (section5Weights.Pi0Tilde xb))))⟫
       - ⟪Subtype.val xa, section5Weights.Q (section5PDAE.PX1 xb)⟫)
      (Icc (0 : ℝ) 6) r :=
  RadialPDAE.QuadraticWeights.Pi1Tilde_hasDerivWithinAt_dre_of_Q_comp_PX0_eq_zero
    (sys := section5PDAE) section5Weights section5_Q_comp_PX0 (by norm_num) xa xb hr

/-- Section 5 initial state `(w₀, v₀) = (e₁, 2 (2 I - A_d)⁻¹ e₁)` corresponding to
`w(x, 0) = sin(π x)` and `v(x, 0) = β (γ - d_{xx})⁻¹ sin(π x)`. -/
def section5_initialState : ProdSeqL2 :=
  mkProdSeqL2 (lp.single 2 1 1) ((2 : ℝ) • resolventOp 2 (by norm_num) (lp.single 2 1 1))

/-- **Section 5, equation (5.4) (initial-value consistency)**:
for `x_i = (w₀, 2 K w₀)`, a continuous control `u` on `[0, 6]` is admissible (`u ∈ 𝒰_a`) if and
only if `u(0) = 0`. -/
theorem section5_initial_consistency_iff (u : ℝ → SeqL2) :
    section5PDAE.IsAdmissibleControl section5_initialState 0 6 u ↔
      ContinuousOn u (Icc (0 : ℝ) 6) ∧ u 0 = 0 := by
  rw [RadialPDAE.isAdmissibleControl_def]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hcons
    ext n
    have hcons' : section5PDAE.PX0 section5_initialState =
        -(section5PDAE.A0Inv (section5PDAE.B (u 0))) :=
      congrArg Subtype.val hcons
    have hn := congrFun (congrArg (fun w : SeqL2 ↦ (w : ℕ → ℝ))
      (congrArg WithLp.snd hcons')) n
    simp [section5PDAE, coupledParabolicEllipticPDAE, section5_initialState] at hn
    have hrc_ne : resolventCoeff 2 n ≠ 0 := by
      rw [resolventCoeff_def]
      exact inv_ne_zero (by positivity)
    exact hn.resolve_left hrc_ne
  · intro hu0
    apply Subtype.ext
    change section5PDAE.PX0 section5_initialState = -(section5PDAE.A0Inv (section5PDAE.B (u 0)))
    refine prodSeqL2_ext ?_ ?_ <;> ext n <;>
      simp [section5PDAE, coupledParabolicEllipticPDAE, section5_initialState, hu0]

/-- **Exponential instability of the uncontrolled Section 5 system**:
the `n = 0` spatial mode has positive growth eigenvalue `ν₀ = -0 - 1 + 4/2 = 1 > 0`. -/
theorem section5_unstable_mode_zero : coupledEigenvalue 1 2 2 2 0 = 1 := by
  simp [coupledEigenvalue_def, laplacianEigenvalue_def, resolventCoeff_def]
  norm_num

end ParabolicEllipticExample

end Papers.arxiv_2404_03766
