module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, Haishan Ye, Luo Luo,
   "Near-Optimal Distributed Minimax Optimization under the Second-Order Similarity",
   arXiv:2405.16126, https://arxiv.org/abs/2405.16126. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16126.Basic

/-!
# Duality Gap, Projected Gradient Mapping, and Variational Optimality Criteria

Duality gap $\mathrm{Gap}(x, y)$, projected gradient mapping $\mathscr{F}_\tau(z)$,
linearized duality-gap upper bound for averaged iterates, and existence/uniqueness of
variational inequality solutions for minimax problems and SVOGS proximal subproblems.

## Main declarations

- `Papers.arxiv_2405_16126.dualityGap`: the duality gap
  $\sup_{y' \in \mathcal{Y}} f(x, y') - \inf_{x' \in \mathcal{X}} f(x', y)$.
- `Papers.arxiv_2405_16126.dualityGap_avg_le_of_convexConcave`: variational upper bound on the
  duality gap at the averaged iterate (inequality `\label{ieq:gap-inner}`).
- `Papers.arxiv_2405_16126.gradientMapping`: the projected gradient mapping
  $\mathscr{F}_\tau(z) = \tau^{-1}(z - \mathcal{P}_Z(z - \tau F(z)))$.
- `Papers.arxiv_2405_16126.gradientMapping_eq_zero_iff_viSol`,
  `Papers.arxiv_2405_16126.gradientMapping_univ`,
  `Papers.arxiv_2405_16126.existsUnique_viSol_of_stronglyConvexConcave`,
  `Papers.arxiv_2405_16126.existsUnique_subproblem_sol`: gradient-mapping characterization and
  saddle-point / subproblem existence and uniqueness.

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.16126`):
- Section 2 (duality gap, gradient mapping, lines 160–240).
- Section 4.1 (`\label{ieq:gap-inner}`, line 465).

## Formalization notes

None.
-/

@[expose] public section

open Filter Set Topology Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16126

/-! ### Duality Gap -/

section DualityGapSection

/-- The duality gap $\mathrm{Gap}(x, y) := \sup_{y' \in \mathcal{Y}} f(x, y') -
\inf_{x' \in \mathcal{X}} f(x', y)$ on constraint sets $\mathcal{X}, \mathcal{Y}$. -/
noncomputable def dualityGap {X Y : Type*} (Xset : Set X) (Yset : Set Y)
    (f : SaddleSpace X Y → ℝ) (z : SaddleSpace X Y) : ℝ :=
  sSup ((fun y' ↦ f (mkZ z.fst y')) '' Yset) -
  sInf ((fun x' ↦ f (mkZ x' z.snd)) '' Xset)

/-- Definitional unfolding of `dualityGap`. -/
theorem dualityGap_def {X Y : Type*} (Xset : Set X) (Yset : Set Y)
    (f : SaddleSpace X Y → ℝ) (z : SaddleSpace X Y) :
    dualityGap Xset Yset f z =
      sSup ((fun y' ↦ f (mkZ z.fst y')) '' Yset) -
      sInf ((fun x' ↦ f (mkZ x' z.snd)) '' Xset) := rfl

/-- The duality gap is nonnegative at any feasible point $z \in \mathcal{X} \times \mathcal{Y}$
whenever the slice supremum and infimum are finite (bounded above/below). -/
theorem dualityGap_nonneg {X Y : Type*} {Xset : Set X} {Yset : Set Y} {f : SaddleSpace X Y → ℝ}
    {z : SaddleSpace X Y} (hz : z ∈ prodConstraint Xset Yset)
    (hbddY : BddAbove ((fun y' ↦ f (mkZ z.fst y')) '' Yset))
    (hbddX : BddBelow ((fun x' ↦ f (mkZ x' z.snd)) '' Xset)) :
    0 ≤ dualityGap Xset Yset f z := by
  rw [dualityGap_def]
  have h1 : f z ≤ sSup ((fun y' ↦ f (mkZ z.fst y')) '' Yset) :=
    le_csSup hbddY ⟨z.snd, hz.2, congrArg f (mkZ_eta z)⟩
  have h2 : sInf ((fun x' ↦ f (mkZ x' z.snd)) '' Xset) ≤ f z :=
    csInf_le hbddX ⟨z.fst, hz.1, congrArg f (mkZ_eta z)⟩
  linarith

end DualityGapSection

/-! ### Gradient Mapping and Optimality Criteria -/

section OptimalityCriteria

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Variational upper bound on the duality gap at the averaged iterate $u_{\mathrm{avg}}^K$:
if $f$ is convex-concave with saddle operator $F$, then
$\mathrm{Gap}(u_{\mathrm{avg}}^K) \le \sup_{z \in \mathcal{Z}} \frac{1}{K} \sum_{k=0}^{K-1}
\langle F(u^k), u^k - z \rangle$ (equation `\label{ieq:gap-inner}`). -/
theorem dualityGap_avg_le_of_convexConcave {Xset : Set X} {Yset : Set Y}
    {f : SaddleSpace X Y → ℝ} {F : SaddleSpace X Y → SaddleSpace X Y}
    (hcc : IsConvexConcave f F) (hX : Xset.Nonempty) (hY : Yset.Nonempty)
    {K : ℕ} (hK : 0 < K) (u : Fin K → SaddleSpace X Y)
    (hX_conv : Convex ℝ Xset) (hY_conv : Convex ℝ Yset)
    (hu : ∀ k, u k ∈ prodConstraint Xset Yset)
    {M : ℝ} (hM : ∀ z ∈ prodConstraint Xset Yset,
      (K : ℝ)⁻¹ * ∑ k : Fin K, inner ℝ (F (u k)) (u k - z) ≤ M) :
    dualityGap Xset Yset f (((K : ℝ)⁻¹) • ∑ k : Fin K, u k) ≤ M := by
  set uAvg : SaddleSpace X Y := ((K : ℝ)⁻¹) • ∑ k : Fin K, u k
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hweights_nonneg : ∀ k : Fin K, (0 : ℝ) ≤ (K : ℝ)⁻¹ := fun _ ↦ inv_nonneg.mpr hKR.le
  have hweights_sum : ∑ _k : Fin K, (K : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hKR.ne']
  have hfst : uAvg.fst = ∑ k : Fin K, (K : ℝ)⁻¹ • (u k).fst := by
    change (K : ℝ)⁻¹ • (∑ k : Fin K, u k).fst = _
    rw [fst_sum, Finset.smul_sum]
  have hsnd : uAvg.snd = ∑ k : Fin K, (K : ℝ)⁻¹ • (u k).snd := by
    change (K : ℝ)⁻¹ • (∑ k : Fin K, u k).snd = _
    rw [snd_sum, Finset.smul_sum]
  have hpair : ∀ x' ∈ Xset, ∀ y' ∈ Yset,
      f (mkZ uAvg.fst y') - f (mkZ x' uAvg.snd) ≤ M := by
    intro x' hx' y' hy'
    have h1 : f (mkZ uAvg.fst y') ≤ ∑ k : Fin K, (K : ℝ)⁻¹ * f (mkZ (u k).fst y') := by
      rw [hfst]
      exact (hcc.convexOn_fst hX_conv y').map_sum_le
        (fun k _ ↦ hweights_nonneg k) hweights_sum (fun k _ ↦ (hu k).1)
    have h2 : ∑ k : Fin K, (K : ℝ)⁻¹ * f (mkZ x' (u k).snd) ≤ f (mkZ x' uAvg.snd) := by
      rw [hsnd]
      exact (hcc.concaveOn_snd x' hY_conv).le_map_sum
        (fun k _ ↦ hweights_nonneg k) hweights_sum (fun k _ ↦ (hu k).2)
    have h3 : (K : ℝ)⁻¹ * ∑ k : Fin K, (f (mkZ (u k).fst y') - f (mkZ x' (u k).snd)) ≤
        (K : ℝ)⁻¹ * ∑ k : Fin K, inner ℝ (F (u k)) (u k - mkZ x' y') := by
      gcongr with k
      exact sub_le_inner_saddleOp_of_convexConcave hcc (u k) (mkZ x' y')
    have h4 : ∑ k : Fin K, (K : ℝ)⁻¹ * f (mkZ (u k).fst y') -
        ∑ k : Fin K, (K : ℝ)⁻¹ * f (mkZ x' (u k).snd) =
        (K : ℝ)⁻¹ * ∑ k : Fin K, (f (mkZ (u k).fst y') - f (mkZ x' (u k).snd)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have h5 := hM (mkZ x' y') ⟨hx', hy'⟩
    linarith
  rw [dualityGap_def]
  have hYimg_ne : ((fun y' ↦ f (mkZ uAvg.fst y')) '' Yset).Nonempty := hY.image _
  have hXimg_ne : ((fun x' ↦ f (mkZ x' uAvg.snd)) '' Xset).Nonempty := hX.image _
  obtain ⟨x₀, hx₀⟩ := hX
  have hYbdd : BddAbove ((fun y' ↦ f (mkZ uAvg.fst y')) '' Yset) :=
    ⟨M + f (mkZ x₀ uAvg.snd), by
      rintro _ ⟨y', hy', rfl⟩
      linarith [hpair x₀ hx₀ y' hy']⟩
  obtain ⟨y₀, hy₀⟩ := hY
  have hXbdd : BddBelow ((fun x' ↦ f (mkZ x' uAvg.snd)) '' Xset) :=
    ⟨f (mkZ uAvg.fst y₀) - M, by
      rintro _ ⟨x', hx', rfl⟩
      linarith [hpair x' hx' y₀ hy₀]⟩
  have hsup_le : sSup ((fun y' ↦ f (mkZ uAvg.fst y')) '' Yset) ≤
      M + sInf ((fun x' ↦ f (mkZ x' uAvg.snd)) '' Xset) := by
    refine csSup_le hYimg_ne ?_
    rintro _ ⟨y', hy', rfl⟩
    have hle_inf : f (mkZ uAvg.fst y') - M ≤
        sInf ((fun x' ↦ f (mkZ x' uAvg.snd)) '' Xset) := by
      refine le_csInf hXimg_ne ?_
      rintro _ ⟨x', hx', rfl⟩
      linarith [hpair x' hx' y' hy']
    linarith
  linarith

/-- The projected gradient mapping $\mathscr{F}_\tau(z) := \frac{1}{\tau}(z - \mathcal{P}_Z(z -
\tau F(z)))$ for step parameter $\tau > 0$ on a nonempty complete convex set $Z$. -/
noncomputable def gradientMapping (Z : Set (SaddleSpace X Y))
    (hne : Z.Nonempty) (hcomp : IsComplete Z) (hconv : Convex ℝ Z)
    (F : SaddleSpace X Y → SaddleSpace X Y) (τ : ℝ) (z : SaddleSpace X Y) :
    SaddleSpace X Y :=
  τ⁻¹ • (z - GameTheory.hilbertProjection Z hne hcomp hconv (z - τ • F z))

/-- Definitional unfolding of `gradientMapping`. -/
theorem gradientMapping_def (Z : Set (SaddleSpace X Y))
    (hne : Z.Nonempty) (hcomp : IsComplete Z) (hconv : Convex ℝ Z)
    (F : SaddleSpace X Y → SaddleSpace X Y) (τ : ℝ) (z : SaddleSpace X Y) :
    gradientMapping Z hne hcomp hconv F τ z =
      τ⁻¹ • (z - GameTheory.hilbertProjection Z hne hcomp hconv (z - τ • F z)) := rfl

/-- In the unconstrained case $Z = \mathrm{Set.univ}$, the gradient mapping reduces to $F(z)$
for every $\tau \ne 0$. -/
theorem gradientMapping_univ [CompleteSpace X] [CompleteSpace Y]
    (F : SaddleSpace X Y → SaddleSpace X Y) {τ : ℝ} (hτ : τ ≠ 0) (z : SaddleSpace X Y) :
    gradientMapping Set.univ Set.univ_nonempty isComplete_univ convex_univ F τ z = F z := by
  rw [gradientMapping_def,
    GameTheory.hilbertProjection_eq_self _ _ _ (Set.mem_univ _)]
  simp only [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hτ, one_smul]

/-- For $\tau > 0$ and $z \in Z$, vanishing of the gradient mapping $\mathscr{F}_\tau(z) = 0$ is
equivalent to $z$ being a Stampacchia variational inequality solution of $(Z, F)$. -/
theorem gradientMapping_eq_zero_iff_viSol {Z : Set (SaddleSpace X Y)}
    (hne : Z.Nonempty) (hcomp : IsComplete Z) (hconv : Convex ℝ Z)
    {F : SaddleSpace X Y → SaddleSpace X Y} {τ : ℝ} (hτ : 0 < τ) {z : SaddleSpace X Y} :
    gradientMapping Z hne hcomp hconv F τ z = 0 ↔
      GameTheory.IsVariationalInequalitySol Z F z := by
  rw [gradientMapping_def, smul_eq_zero, inv_eq_zero]
  have hτne : τ ≠ 0 := hτ.ne'
  simp only [hτne, false_or, sub_eq_zero]
  rw [eq_comm, GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hne hcomp hconv hτ]

/-- Uniqueness of variational inequality solutions (and saddle points) for a
$\mu$-strongly-convex-$\mu$-strongly-concave problem with $\mu > 0$. -/
theorem eq_of_viSol_of_stronglyConvexConcave {Z : Set (SaddleSpace X Y)}
    {f : SaddleSpace X Y → ℝ} {F : SaddleSpace X Y → SaddleSpace X Y}
    {μ : ℝ} (hμ : 0 < μ) (hsc : IsStronglyConvexConcave f F μ)
    {z₁ z₂ : SaddleSpace X Y}
    (h₁ : GameTheory.IsVariationalInequalitySol Z F z₁)
    (h₂ : GameTheory.IsVariationalInequalitySol Z F z₂) :
    z₁ = z₂ := by
  have h12 : 0 ≤ inner ℝ (F z₁) (z₂ - z₁) := h₁.inner_nonneg h₂.mem
  have h21 : 0 ≤ inner ℝ (F z₂) (z₁ - z₂) := h₂.inner_nonneg h₁.mem
  have hmon := inner_saddleOp_sub_ge_of_stronglyConvexConcave hsc z₁ z₂
  have hsub : inner ℝ (F z₁ - F z₂) (z₁ - z₂) =
      -inner ℝ (F z₁) (z₂ - z₁) - inner ℝ (F z₂) (z₁ - z₂) := by
    rw [inner_sub_left, ← inner_neg_right (F z₁), neg_sub]
  have hsq : ‖z₁ - z₂‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm0 : ‖z₁ - z₂‖ = 0 := by
    nlinarith [norm_nonneg (z₁ - z₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Existence and uniqueness of the variational inequality solution on any nonempty closed convex
set $Z$ for an $L$-smooth $\mu$-strongly-convex-$\mu$-strongly-concave problem with $0 < \mu \le L$.
-/
theorem existsUnique_viSol_of_stronglyConvexConcave [CompleteSpace X] [CompleteSpace Y]
    {Z : Set (SaddleSpace X Y)} (hne : Z.Nonempty) (hclosed : IsClosed Z) (hconv : Convex ℝ Z)
    {f : SaddleSpace X Y → ℝ} {F : SaddleSpace X Y → SaddleSpace X Y}
    {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hsmooth : IsSmoothOp F L) (hsc : IsStronglyConvexConcave f F μ) :
    ∃! zStar, GameTheory.IsVariationalInequalitySol Z F zStar := by
  have hsm : GameTheory.IsStronglyMonotoneOperatorOn Z μ F :=
    fun z₁ _ z₂ _ ↦ inner_saddleOp_sub_ge_of_stronglyConvexConcave hsc z₁ z₂
  exact GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
    hne hclosed.isComplete hconv hμ hμL hsm (fun z₁ _ z₂ _ ↦ hsmooth z₁ z₂)

/-- The SVOGS proximal subproblem (Problem `\label{prob:sub-svogs}`) has a unique variational
solution $\hat{u}^k \in Z$ whenever $f_1$ is $L$-smooth convex-concave ($L \ge 0$) and $\eta > 0$.
-/
theorem existsUnique_subproblem_sol [CompleteSpace X] [CompleteSpace Y]
    {Z : Set (SaddleSpace X Y)} (hne : Z.Nonempty) (hclosed : IsClosed Z) (hconv : Convex ℝ Z)
    {f₁ : SaddleSpace X Y → ℝ} {F₁ : SaddleSpace X Y → SaddleSpace X Y}
    {L η : ℝ} (hL : 0 ≤ L) (hη : 0 < η)
    (hsmooth : IsSmoothOp F₁ L) (hcc : IsConvexConcave f₁ F₁)
    (v : SaddleSpace X Y) :
    ∃! uHat, GameTheory.IsVariationalInequalitySol Z
      (fun u ↦ η • F₁ u + (u - v)) uHat := by
  have hL' : (1 : ℝ) ≤ η * L + 1 := by linarith [mul_nonneg hη.le hL]
  have hsm : GameTheory.IsStronglyMonotoneOperatorOn Z 1 (fun u ↦ η • F₁ u + (u - v)) := by
    intro z₁ _ z₂ _
    have hdiff : (η • F₁ z₁ + (z₁ - v)) - (η • F₁ z₂ + (z₂ - v)) =
        η • (F₁ z₁ - F₁ z₂) + (z₁ - z₂) := by
      rw [smul_sub]; abel
    rw [hdiff, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, one_mul]
    simp only [conj_trivial]
    have hmon := inner_saddleOp_sub_nonneg_of_convexConcave hcc z₁ z₂
    nlinarith
  have hlip : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z,
      ‖(η • F₁ z₁ + (z₁ - v)) - (η • F₁ z₂ + (z₂ - v))‖ ≤ (η * L + 1) * ‖z₁ - z₂‖ := by
    intro z₁ _ z₂ _
    have hdiff : (η • F₁ z₁ + (z₁ - v)) - (η • F₁ z₂ + (z₂ - v)) =
        η • (F₁ z₁ - F₁ z₂) + (z₁ - z₂) := by
      rw [smul_sub]; abel
    rw [hdiff]
    calc ‖η • (F₁ z₁ - F₁ z₂) + (z₁ - z₂)‖
        ≤ ‖η • (F₁ z₁ - F₁ z₂)‖ + ‖z₁ - z₂‖ := norm_add_le _ _
      _ = η * ‖F₁ z₁ - F₁ z₂‖ + ‖z₁ - z₂‖ := by
          rw [norm_smul, Real.norm_of_nonneg hη.le]
      _ ≤ η * (L * ‖z₁ - z₂‖) + ‖z₁ - z₂‖ := by
          gcongr
          exact hsmooth z₁ z₂
      _ = (η * L + 1) * ‖z₁ - z₂‖ := by ring
  exact GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
    hne hclosed.isComplete hconv zero_lt_one hL' hsm hlip

end OptimalityCriteria

end Papers.arxiv_2405_16126
