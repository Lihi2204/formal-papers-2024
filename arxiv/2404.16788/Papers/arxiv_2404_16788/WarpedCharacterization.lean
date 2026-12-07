module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Adela Mihai, Cihan
   Özgür, "Rectifying submanifolds of Riemannian manifolds with anti-torqued axis",
   arXiv:2404.16788, https://arxiv.org/abs/2404.16788v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.TorseForming

import PaperLib.Geometry.Riemannian.WarpedReconstruction

/-!
# Anti-Torqued Vector Fields and Local Warped-Product Characterization

Formalization of Section 3 of Aydin, Mihai, and Özgür, *"Rectifying
submanifolds of Riemannian manifolds with anti-torqued axis"* (`arXiv:2404.16788v1`).

## Main declarations

- `Papers.arxiv_2404_16788.exists_local_warpedProduct_of_antiTorquedField`: any smooth
  Riemannian $(n + 1)$-manifold carrying a smooth non-unit anti-torqued vector field $V$
  ($\|V(p_0)\| \neq 1$) is locally isometric around $p_0$ to a warped product $J \times_\mu N$
  whose horizontal coordinate direction $\partial_t$ maps to $V / \|V\|$.
- `Papers.arxiv_2404_16788.exists_local_warpedProduct_of_unit_antiTorquedField`: local
  warped-product reconstruction for a unit anti-torqued vector field whose conformal scalar
  $\kappa$ satisfies $d\kappa(u) = 0$ for all $u \perp E_1$.
- `Papers.arxiv_2404_16788.warpedProd_admits_antiTorquedField`: conversely, on any warped
  product $J \times_\lambda F$, the unit horizontal vector field $\partial_s$ is unit
  anti-torqued with conformal scalar $\lambda'(s) / \lambda(s)$.
- `Papers.arxiv_2404_16788.warpedProd_horizontal_leviCivitaConnection_self`,
  `Papers.arxiv_2404_16788.warpedProd_horizontal_isConcircularField_imp_zero`,
  `Papers.arxiv_2404_16788.warpedProd_horizontal_not_isConcircularField`: Remark 3.2 showing
  that $\partial_s$ satisfies $\widetilde{\nabla}_{\partial_s} \partial_s = 0$ and cannot be a
  nontrivial concircular vector field.

## Source correspondence (`main.tex`)

- Theorem 3.1: `exists_local_warpedProduct_of_antiTorquedField`,
  `exists_local_warpedProduct_of_unit_antiTorquedField`, `warpedProd_admits_antiTorquedField`.
- Remark 3.2 (lines 298–300): `warpedProd_horizontal_leviCivitaConnection_self`,
  `warpedProd_horizontal_isConcircularField_imp_zero`,
  `warpedProd_horizontal_not_isConcircularField`.

## Formalization Notes

Theorem 3.1 is split into the $\|V(p_0)\| \neq 1$ case
(`exists_local_warpedProduct_of_antiTorquedField`), where automatic orthogonality yields
$d(f / \|V\|)(u) = 0$ for $u \perp V$, and the unit-norm case $\|V\| \equiv 1$
(`exists_local_warpedProduct_of_unit_antiTorquedField`), which requires the explicit hypothesis
$d\kappa(u) = 0$ for $u \perp E_1$ (twisted products provide counterexamples otherwise); see
`README.md#formalization-notes` and `ErrataCounterexamples.lean`
(`counterexample_thm_3_1_unit_antiTorqued`).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold Metric Module Set TopologicalSpace VectorField
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2404_16788

universe u

/-! ### 1. Necessity: Local warped-product splitting from an anti-torqued field (Theorem 3.1) -/

section Necessity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Theorem 3.1 (necessary condition — unit anti-torqued case)**:
If $(M, g)$ carries a smooth unit anti-torqued vector field $E_1$ on an open neighborhood $W_0$
of $p_0$ whose smooth conformal scalar $\kappa$ satisfies $d\kappa(u) = 0$ for all $u \perp E_1$,
then around $p_0$ there exist an open interval $J = (a, b) \ni 0$, a connected smooth
$n$-dimensional Riemannian manifold $(N, g_N)$, a smooth positive warping function $\mu : J \to
(0, \infty)$ with $\mu(0) = 1$, and a Riemannian isometry $\Phi : J \times_\mu N \xrightarrow{\sim}
W \subseteq W_0$ mapping $\partial_t$ to $E_1$ with $\mu'(t)/\mu(t) = \kappa(\Phi(t, y))$. -/
theorem exists_local_warpedProduct_of_unit_antiTorquedField
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    {p₀ : M} {W₀ : Set M} (hW₀ : IsOpen W₀) (hp₀ : p₀ ∈ W₀)
    {E₁ : Π x : M, TangentSpace I x} (hE₁_sm : CMDiff ∞ (T% E₁))
    {κ : M → ℝ} (hκ_sm : ContMDiff I 𝓘(ℝ) ∞ κ)
    (hE₁_norm : ∀ x ∈ W₀, ‖E₁ x‖ = 1)
    (hE₁_cov : ∀ x ∈ W₀, ∀ u : TangentSpace I x,
      leviCivitaConnection I M E₁ x u = κ x • (u - inner ℝ u (E₁ x) • E₁ x))
    (hκ_orth : ∀ x ∈ W₀, ∀ u : TangentSpace I x,
      inner ℝ u (E₁ x) = 0 → mvfderiv I κ x u = 0) :
    ∃ (a b : ℝ) (ha : a < 0) (hb : 0 < b)
      (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
      (_ : T2Space N) (_ : ConnectedSpace N) (_ : IsManifold (𝓡 n) ∞ N)
      (gN : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun y : N ↦ TangentSpace (𝓡 n) y))
      (μ : (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ) → ℝ)
      (hμ_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ μ) (hμ_pos : ∀ t, 0 < μ t) (W : Opens M)
      (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 n)) I
        (WithMetric ((contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, ℝ)) (n := ∞)
          (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ)).warpedProdTangentSpace
          μ hμ_sm (fun t ↦ (hμ_pos t).ne') gN))
        (WithMetric (contMDiffRiemannianMetricOpen (I := I) (n := ∞) W))),
      p₀ ∈ W ∧ W.1 ⊆ W₀ ∧ μ ⟨0, ha, hb⟩ = 1 ∧
      (∃ y₀ : N, (Φ { ofWithMetric := (⟨0, ha, hb⟩, y₀) }).ofWithMetric.1 = p₀) ∧
      ∀ q,
        (Φ q).ofWithMetric.1 ∈ W₀ ∧
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) I (Subtype.val ∘ WithMetric.ofWithMetric ∘ Φ) q
          ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) q.ofWithMetric).symm
            ((tangentSpaceCastModel 𝓘(ℝ, ℝ) q.ofWithMetric.1).symm 1, 0)) =
          E₁ ((Φ q).ofWithMetric.1) ∧
        mvfderiv 𝓘(ℝ, ℝ) μ q.ofWithMetric.1
            ((tangentSpaceCastModel 𝓘(ℝ, ℝ) q.ofWithMetric.1).symm 1) / μ q.ofWithMetric.1 =
          κ ((Φ q).ofWithMetric.1) :=
  exists_local_warpedProduct_of_unit_umbilic_foliation hdim hW₀ hp₀ hE₁_sm hκ_sm
    hE₁_norm hE₁_cov hκ_orth

/-- **Theorem 3.1 (necessary condition — general anti-torqued case)**:
If $(M, g)$ is a smooth Riemannian $(n + 1)$-manifold endowed with a smooth anti-torqued vector
field $V$ with smooth conformal scalar $f$ and $\|V(p_0)\| \neq 1$, then $M$ is locally isometric
around $p_0$ to a warped product $J \times_\mu N$ whose horizontal coordinate field $\partial_t$
pushes forward to $V / \|V\|$ and whose warping function satisfies
$\mu'(t)/\mu(t) = f(\Phi(t, y)) / \|V(\Phi(t, y))\|$. -/
theorem exists_local_warpedProduct_of_antiTorquedField
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    {p₀ : M} {W₀ : Set M} (hW₀ : IsOpen W₀) (hp₀ : p₀ ∈ W₀)
    {V : Π x : M, TangentSpace I x} (hV_sm : CMDiff ∞ (T% V))
    {f : M → ℝ} (hf_sm : ContMDiff I 𝓘(ℝ) ∞ f)
    (hV : IsAntiTorquedField I V f) (hnorm_ne : ‖V p₀‖ ≠ 1) :
    ∃ (a b : ℝ) (ha : a < 0) (hb : 0 < b)
      (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
      (_ : T2Space N) (_ : ConnectedSpace N) (_ : IsManifold (𝓡 n) ∞ N)
      (gN : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun y : N ↦ TangentSpace (𝓡 n) y))
      (μ : (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ) → ℝ)
      (hμ_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ μ) (hμ_pos : ∀ t, 0 < μ t) (W : Opens M)
      (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 n)) I
        (WithMetric ((contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, ℝ)) (n := ∞)
          (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ)).warpedProdTangentSpace
          μ hμ_sm (fun t ↦ (hμ_pos t).ne') gN))
        (WithMetric (contMDiffRiemannianMetricOpen (I := I) (n := ∞) W))),
      p₀ ∈ W ∧ W.1 ⊆ W₀ ∧ μ ⟨0, ha, hb⟩ = 1 ∧
      (∃ y₀ : N, (Φ { ofWithMetric := (⟨0, ha, hb⟩, y₀) }).ofWithMetric.1 = p₀) ∧
      ∀ q,
        (Φ q).ofWithMetric.1 ∈ W₀ ∧
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) I (Subtype.val ∘ WithMetric.ofWithMetric ∘ Φ) q
          ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) q.ofWithMetric).symm
            ((tangentSpaceCastModel 𝓘(ℝ, ℝ) q.ofWithMetric.1).symm 1, 0)) =
          unitField V ((Φ q).ofWithMetric.1) ∧
        mvfderiv 𝓘(ℝ, ℝ) μ q.ofWithMetric.1
            ((tangentSpaceCastModel 𝓘(ℝ, ℝ) q.ofWithMetric.1).symm 1) / μ q.ofWithMetric.1 =
          f ((Φ q).ofWithMetric.1) / ‖V ((Φ q).ofWithMetric.1)‖ := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hnorm_sm : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ‖V x‖) :=
    contMDiff_norm_of_ne_zero hV_sm hV.ne_zero
  let W₁ : Set M := W₀ ∩ {x : M | ‖V x‖ ≠ 1}
  have hW₁ : IsOpen W₁ := hW₀.inter (isOpen_ne.preimage hnorm_sm.continuous)
  have hp₀_W₁ : p₀ ∈ W₁ := ⟨hp₀, hnorm_ne⟩
  let E₁ := unitField V
  let κ : M → ℝ := fun x ↦ f x / ‖V x‖
  have hE₁_sm : CMDiff ∞ (T% E₁) := contMDiff_unitField hV_sm hV.ne_zero
  have hκ_sm : ContMDiff I 𝓘(ℝ) ∞ κ :=
    hf_sm.div₀ hnorm_sm fun x ↦ norm_ne_zero_iff.mpr (hV.ne_zero x)
  have hVd : ∀ x : M, MDiffAt (T% V) x := fun x ↦ (hV_sm x).mdifferentiableAt (by simp)
  have hE₁_AT := hV.unitField_isAntiTorquedField hVd
  obtain ⟨a, b, ha, hb, N, hTN, hCN, hT2N, hConn, hManN, gN, μ, hμ_sm, hμ_pos, W, Φ,
      hp₀W, hWW₁, hμ₀, hy₀, hq⟩ :=
    exists_local_warpedProduct_of_unit_umbilic_foliation hdim hW₁ hp₀_W₁ hE₁_sm hκ_sm
      (fun x _ ↦ norm_unitField (hV.ne_zero x))
      (fun x _ u ↦ hE₁_AT.leviCivitaConnection_apply x u)
      (fun x hx u hu ↦
        hV.mvfderiv_div_norm_eq_zero_of_orth_of_norm_ne_one (hV_sm.of_le (by simp))
          ((hf_sm x).mdifferentiableAt (by simp)) hx.2
          ((inner_unitField_eq_zero_iff (hV.ne_zero x) u).1 hu))
  refine ⟨a, b, ha, hb, N, hTN, hCN, hT2N, hConn, hManN, gN, μ, hμ_sm, hμ_pos, W, Φ,
    hp₀W, hWW₁.trans inter_subset_left, hμ₀, hy₀, fun q ↦ ?_⟩
  exact ⟨(hWW₁ (Φ q).ofWithMetric.2).1, (hq q).2.1, (hq q).2.2⟩

end Necessity

/-! ### 2. Sufficiency & Remark 3.2: Warped product admits an anti-torqued vector field -/

section Sufficiency

variable
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {I_N : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold I_N ∞ N]

/-- **Theorem 3.1 (sufficient condition)**: On the warped product
$J \times_\lambda N$ of an open interval $J \subseteq \mathbb{R}$ and a smooth Riemannian
manifold $(N, g_N)$ with smooth positive warping function $\lambda : J \to (0, \infty)$, the unit
horizontal vector field $V = \partial_s$ is a smooth unit anti-torqued vector field with
conformal scalar $f(s, y) = \lambda'(s) / \lambda(s)$. -/
theorem warpedProd_admits_antiTorquedField (J : Opens ℝ)
    (gN : ContMDiffRiemannianMetric I_N ∞ F (fun y : N ↦ TangentSpace I_N y))
    (lam : J → ℝ) (hlam : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ lam) (hlam_pos : ∀ s : J, 0 < lam s) :
    let gJ := contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, ℝ)) (n := ∞) J
    let hlam_ne := fun s : J ↦ (hlam_pos s).ne'
    let V := warpedProdOpenIntervalUnitLift gJ gN lam hlam hlam_ne
    ContMDiff (𝓘(ℝ, ℝ).prod I_N) (𝓘(ℝ, ℝ).prod I_N).tangent ∞ (T% V) ∧
      (∀ p, ‖V p‖ = 1) ∧
      IsAntiTorquedField (𝓘(ℝ, ℝ).prod I_N) V
        (fun p ↦ deriv (lam ∘ (extChartAt 𝓘(ℝ, ℝ) p.ofWithMetric.1).symm) p.ofWithMetric.1 /
          lam p.ofWithMetric.1) :=
  isAntiTorquedField_warpedProd_openInterval J gN lam hlam hlam_pos

/-- **Remark 3.2 (first part)**: On $J \times_\lambda N$, the unit horizontal field
$V = \partial_s$ satisfies $\widetilde{\nabla}_V V = 0$ (i.e. $V$ is a geodesic vector field). -/
theorem warpedProd_horizontal_leviCivitaConnection_self (J : Opens ℝ)
    (gN : ContMDiffRiemannianMetric I_N ∞ F (fun y : N ↦ TangentSpace I_N y))
    (lam : J → ℝ) (hlam : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ lam) (hlam_pos : ∀ s : J, 0 < lam s) :
    let gJ := contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, ℝ)) (n := ∞) J
    let hlam_ne := fun s : J ↦ (hlam_pos s).ne'
    let V := warpedProdOpenIntervalUnitLift gJ gN lam hlam hlam_ne
    IsGeodesicVectorField (𝓘(ℝ, ℝ).prod I_N) V := by
  intro gJ hlam_ne V
  obtain ⟨_, hunit, hAT⟩ := warpedProd_admits_antiTorquedField J gN lam hlam hlam_pos
  exact hAT.isGeodesicVectorField_of_norm_eq_one hunit

/-- **Remark 3.2 (second part — scalar vanishing)**: Because $\widetilde{\nabla}_V V = 0$ and
$V \neq 0$, if $V = \partial_s$ on $J \times_\lambda N$ were concircular with scalar $g$, then
$g \equiv 0$. -/
theorem warpedProd_horizontal_isConcircularField_imp_zero (J : Opens ℝ)
    (gN : ContMDiffRiemannianMetric I_N ∞ F (fun y : N ↦ TangentSpace I_N y))
    (lam : J → ℝ) (hlam : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ lam) (hlam_pos : ∀ s : J, 0 < lam s)
    {g : WithMetric ((contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, ℝ)) (n := ∞)
      J).warpedProdTangentSpace lam hlam (fun s : J ↦ (hlam_pos s).ne') gN) → ℝ}
    (hg : IsConcircularField (𝓘(ℝ, ℝ).prod I_N)
      (warpedProdOpenIntervalUnitLift
        (contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, ℝ)) (n := ∞) J) gN lam hlam
        (fun s : J ↦ (hlam_pos s).ne')) g) :
    g = 0 := by
  ext p
  let gJ := contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, ℝ)) (n := ∞) J
  let hlam_ne := fun s : J ↦ (hlam_pos s).ne'
  obtain ⟨_, hunit, hAT⟩ := warpedProd_admits_antiTorquedField J gN lam hlam hlam_pos
  exact hAT.eq_zero_of_isConcircularField (hunit p) hg

/-- **Remark 3.2 (third part — non-concircularity for non-trivial warping)**: Whenever
$\dim N \ge 1$ and $\lambda'(s_0) \neq 0$ at some $s_0 \in J$, $V = \partial_s$ is not
concircular for any scalar function $g$. -/
theorem warpedProd_horizontal_not_isConcircularField (hdimF : 1 ≤ Module.finrank ℝ F)
    (J : Opens ℝ) (gN : ContMDiffRiemannianMetric I_N ∞ F (fun y : N ↦ TangentSpace I_N y))
    (lam : J → ℝ) (hlam : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ lam) (hlam_pos : ∀ s : J, 0 < lam s)
    {s₀ : J} (y₀ : N)
    (hderiv_ne : deriv (lam ∘ (extChartAt 𝓘(ℝ, ℝ) s₀).symm) (s₀ : ℝ) ≠ 0) :
    ¬ ∃ g : WithMetric ((contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, ℝ)) (n := ∞)
      J).warpedProdTangentSpace lam hlam (fun s : J ↦ (hlam_pos s).ne') gN) → ℝ,
      IsConcircularField (𝓘(ℝ, ℝ).prod I_N)
        (warpedProdOpenIntervalUnitLift
          (contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, ℝ)) (n := ∞) J) gN lam hlam
          (fun s : J ↦ (hlam_pos s).ne')) g := by
  let gJ := contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, ℝ)) (n := ∞) J
  let hlam_ne := fun s : J ↦ (hlam_pos s).ne'
  let gW := gJ.warpedProdTangentSpace lam hlam hlam_ne gN
  obtain ⟨_, _, hAT⟩ := warpedProd_admits_antiTorquedField J gN lam hlam hlam_pos
  let p₀ : WithMetric gW := WithMetric.toWithMetric gW (s₀, y₀)
  have hdim : 2 ≤ Module.finrank ℝ (ℝ × F) := by
    rw [Module.finrank_prod, Module.finrank_self]; omega
  have hf_ne : deriv (lam ∘ (extChartAt 𝓘(ℝ, ℝ) p₀.ofWithMetric.1).symm) p₀.ofWithMetric.1 /
      lam p₀.ofWithMetric.1 ≠ 0 :=
    div_ne_zero hderiv_ne (hlam_pos s₀).ne'
  exact hAT.not_isConcircularField_of_finrank hdim hf_ne

end Sufficiency

end Papers.arxiv_2404_16788

end
