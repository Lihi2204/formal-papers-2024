module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, Pascal J.
   Thomas, "Lipschitzness of the width and diameter functions of convex bodies in $\mathbb
   R^n$", arXiv:2406.12537, https://arxiv.org/abs/2406.12537. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12537.Basic
public import Papers.arxiv_2406_12537.PolytopeApprox
public import Papers.arxiv_2406_12537.LipschitzBounds
public import Papers.arxiv_2406_12537.DiameterAndSharpness

/-!
# Local Width Lipschitz Function, Upper Semicontinuity, and Polytope Regularity

Formalizes the definitions, Lemma 11 (`pusc`), and regular-direction approximation lemmas of
Subsection 4.1 (`main.tex`, lines 485–617) of Mushkarov, Nikolov,
and Thomas (*Lipschitzness of the width and diameter functions of convex bodies in $\mathbb{R}^n$*,
`arXiv:2406.12537`):

* Supporting-slab diameter $s_K(u)$ (`supportSlabDiam`), local width Lipschitz function $p_K(u)$
  (`localWidthLip`), refined constant $\hat{M}_K$ (`refinedWidthLipConst`), and regular polytope
  supremum $\tilde{M}_K$ (`regWidthLipConst`).
* **Lemma 11**: upper semicontinuity of $s_K$ and $p_K$ along decreasing sequences of convex bodies
  and on $S^{n-1}$, and attainment of $\hat{M}_K$.
* Regular-direction approximation and local projective Lipschitz estimates on convex polytopes.

## Main declarations

* `Papers.arxiv_2406_12537.supportSlabDiam`, `Papers.arxiv_2406_12537.localWidthLip`,
  `Papers.arxiv_2406_12537.refinedWidthLipConst`, `Papers.arxiv_2406_12537.regWidthLipConst`.
* `Papers.arxiv_2406_12537.limsup_supportSlabDiam_le_of_antitone_iInter`,
  `Papers.arxiv_2406_12537.limsup_localWidthLip_le_of_antitone_iInter`,
  `Papers.arxiv_2406_12537.upperSemicontinuousOn_supportSlabDiam`,
  `Papers.arxiv_2406_12537.upperSemicontinuousOn_localWidthLip`,
  `Papers.arxiv_2406_12537.exists_mem_sphere_localWidthLip_eq_refinedWidthLipConst`: Lemma 11.

## Source correspondence

* `main.tex` (`arXiv:2406.12537`, Section 4.1, lines 485–617):
  - Definitions (lines 493–533): `supportSlabDiam`, `localWidthLip`, `refinedWidthLipConst`,
    `regWidthLipConst`.
  - Lemma 11 (`\label{pusc}`, lines 500–524): `limsup_supportSlabDiam_le_of_antitone_iInter`,
    `limsup_localWidthLip_le_of_antitone_iInter`, `upperSemicontinuousOn_supportSlabDiam`,
    `upperSemicontinuousOn_localWidthLip`,
    `exists_mem_sphere_localWidthLip_eq_refinedWidthLipConst`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2406_12537

/-! ### Subsection 4.1: Refined Width Lipschitz Bounds -/
section WidthRefinement
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Maximum distance between points in the two opposite supporting faces of $K$ orthogonal to $u$:
$s_K(u) = \sup\{\|A' - B'\| : A' \in K.\mathrm{supportFaceSet}\,u,\,
B' \in K.\mathrm{supportFaceSet}\,(-u)\}$. -/
noncomputable def supportSlabDiam (K : ConvexBody E) (u : E) : ℝ :=
  sSup {r : ℝ | ∃ A' ∈ Convex.supportFaceSet (K : Set E) u,
    ∃ B' ∈ Convex.supportFaceSet (K : Set E) (-u), r = ‖A' - B'‖}

/-- Definitional unfolding of `supportSlabDiam`. -/
theorem supportSlabDiam_def (K : ConvexBody E) (u : E) :
    supportSlabDiam K u =
      sSup {r : ℝ | ∃ A' ∈ Convex.supportFaceSet (K : Set E) u,
        ∃ B' ∈ Convex.supportFaceSet (K : Set E) (-u), r = ‖A' - B'‖} := (rfl)

private lemma supportSlabDiam_set_nonempty (K : ConvexBody E) (u : E) :
    {r : ℝ | ∃ A' ∈ Convex.supportFaceSet (K : Set E) u,
      ∃ B' ∈ Convex.supportFaceSet (K : Set E) (-u), r = ‖A' - B'‖}.Nonempty := by
  obtain ⟨A, hA⟩ := Convex.supportFaceSet_nonempty K.isCompact K.nonempty u
  obtain ⟨B, hB⟩ := Convex.supportFaceSet_nonempty K.isCompact K.nonempty (-u)
  exact ⟨‖A - B‖, A, hA, B, hB, rfl⟩

private lemma supportSlabDiam_set_bddAbove (K : ConvexBody E) (u : E) :
    BddAbove {r : ℝ | ∃ A' ∈ Convex.supportFaceSet (K : Set E) u,
      ∃ B' ∈ Convex.supportFaceSet (K : Set E) (-u), r = ‖A' - B'‖} :=
  ⟨maxDiam K, by rintro _ ⟨A, hA, B, hB, rfl⟩; rw [maxDiam_def, ← dist_eq_norm];
                  exact Metric.dist_le_diam_of_mem K.isBounded hA.1 hB.1⟩

/-- Supporting-slab diameter is nonnegative. -/
theorem supportSlabDiam_nonneg (K : ConvexBody E) (u : E) : 0 ≤ supportSlabDiam K u := by
  obtain ⟨r, ⟨A, hA, B, hB, rfl⟩⟩ := supportSlabDiam_set_nonempty K u
  exact (norm_nonneg _).trans (le_csSup (supportSlabDiam_set_bddAbove K u) ⟨A, hA, B, hB, rfl⟩)

/-- Supporting-slab diameter never exceeds the maximum diameter $\delta_K$. -/
theorem supportSlabDiam_le_maxDiam (K : ConvexBody E) (u : E) : supportSlabDiam K u ≤ maxDiam K :=
  csSup_le (supportSlabDiam_set_nonempty K u)
    (by rintro _ ⟨A, hA, B, hB, rfl⟩; rw [maxDiam_def, ← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem K.isBounded hA.1 hB.1)

/-- Supporting-slab diameter is even: $s_K(-u) = s_K(u)$. -/
@[simp, grind =]
theorem supportSlabDiam_neg (K : ConvexBody E) (u : E) :
    supportSlabDiam K (-u) = supportSlabDiam K u := by
  rw [supportSlabDiam_def, supportSlabDiam_def]
  congr 1; ext r
  simp only [Set.mem_ofPred_eq, neg_neg]
  exact ⟨fun ⟨A, hA, B, hB, hr⟩ ↦ ⟨B, hB, A, hA, by rwa [norm_sub_rev]⟩,
    fun ⟨A, hA, B, hB, hr⟩ ↦ ⟨B, hB, A, hA, by rwa [norm_sub_rev]⟩⟩

/-- Attainment of $s_K(u)$ by points in the two opposite supporting faces. -/
theorem exists_mem_supportFaceSet_norm_sub_eq_supportSlabDiam (K : ConvexBody E) (u : E) :
    ∃ A ∈ Convex.supportFaceSet (K : Set E) u,
      ∃ B ∈ Convex.supportFaceSet (K : Set E) (-u), ‖A - B‖ = supportSlabDiam K u := by
  let F₁ := Convex.supportFaceSet (K : Set E) u
  let F₂ := Convex.supportFaceSet (K : Set E) (-u)
  have hF₁_cpt : IsCompact F₁ := Convex.isCompact_supportFaceSet K.isCompact u
  have hF₂_cpt : IsCompact F₂ := Convex.isCompact_supportFaceSet K.isCompact (-u)
  have hF₁_ne : F₁.Nonempty := Convex.supportFaceSet_nonempty K.isCompact K.nonempty u
  have hF₂_ne : F₂.Nonempty := Convex.supportFaceSet_nonempty K.isCompact K.nonempty (-u)
  have hcont : ContinuousOn (fun p : E × E ↦ ‖p.1 - p.2‖) (F₁ ×ˢ F₂) :=
    (continuous_fst.sub continuous_snd).norm.continuousOn
  obtain ⟨⟨A, B⟩, ⟨hA, hB⟩, hmax⟩ :=
    (hF₁_cpt.prod hF₂_cpt).exists_isMaxOn (hF₁_ne.prod hF₂_ne) hcont
  refine ⟨A, hA, B, hB, le_antisymm ?_ ?_⟩
  · exact le_csSup (supportSlabDiam_set_bddAbove K u) ⟨A, hA, B, hB, rfl⟩
  · refine csSup_le (supportSlabDiam_set_nonempty K u) ?_
    rintro _ ⟨A', hA', B', hB', rfl⟩
    exact hmax (mk_mem_prod hA' hB')

/-- On the unit sphere $S^{n-1}$, $w_K(u) \le s_K(u)$. -/
theorem dirWidth_le_supportSlabDiam (K : ConvexBody E) {u : E} (hu : u ∈ sphere (0 : E) 1) :
    dirWidth K u ≤ supportSlabDiam K u := by
  obtain ⟨A, hA, B, hB, hAB⟩ := exists_mem_supportFaceSet_norm_sub_eq_supportSlabDiam K u
  have hA_supp : inner ℝ A u = K.innerSupportFun u :=
    ((Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun K u A).mp hA).2
  have hB_supp : inner ℝ B (-u) = K.innerSupportFun (-u) :=
    ((Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun K (-u) B).mp hB).2
  have hw_eq : dirWidth K u = inner ℝ (A - B) u := by
    rw [dirWidth_def, K.innerWidth_def, inner_sub_left, hA_supp, ← hB_supp, inner_neg_right]
    ring
  rw [hw_eq, ← hAB]
  calc inner ℝ (A - B) u ≤ ‖A - B‖ * ‖u‖ := real_inner_le_norm _ _
    _ = ‖A - B‖ := by rw [mem_sphere_zero_iff_norm.mp hu, mul_one]

/-- When the opposite supporting faces at $u$ are singletons $\{A\}$ and $\{B\}$,
$s_K(u) = \|A - B\|$. -/
theorem supportSlabDiam_eq_norm_sub_of_singleton (K : ConvexBody E) {u A B : E}
    (hA : Convex.supportFaceSet (K : Set E) u = {A})
    (hB : Convex.supportFaceSet (K : Set E) (-u) = {B}) :
    supportSlabDiam K u = ‖A - B‖ := by
  rw [supportSlabDiam_def, hA, hB]
  have heq : {r : ℝ | ∃ A' ∈ ({A} : Set E), ∃ B' ∈ ({B} : Set E), r = ‖A' - B'‖} = {‖A - B‖} := by
    ext r; simp
  rw [heq, csSup_singleton]

/-- Local width Lipschitz function $p_K(u) = \sqrt{s_K(u)^2 - w_K(u)^2}$. -/
noncomputable def localWidthLip (K : ConvexBody E) (u : E) : ℝ :=
  Real.sqrt (supportSlabDiam K u ^ 2 - dirWidth K u ^ 2)

/-- Definitional unfolding of `localWidthLip`. -/
theorem localWidthLip_def (K : ConvexBody E) (u : E) :
    localWidthLip K u = Real.sqrt (supportSlabDiam K u ^ 2 - dirWidth K u ^ 2) := (rfl)

/-- Local width Lipschitz function is nonnegative. -/
theorem localWidthLip_nonneg (K : ConvexBody E) (u : E) :
    0 ≤ localWidthLip K u :=
  Real.sqrt_nonneg _

/-- Local width Lipschitz function is even: $p_K(-u) = p_K(u)$. -/
@[simp, grind =]
theorem localWidthLip_neg (K : ConvexBody E) (u : E) :
    localWidthLip K (-u) = localWidthLip K u := by
  simp [localWidthLip_def]

/-- On the unit sphere $S^{n-1}$, $p_K(u) \le M_K$. -/
theorem localWidthLip_le_widthLipConst (K : ConvexBody E) {u : E} (hu : u ∈ sphere (0 : E) 1) :
    localWidthLip K u ≤ widthLipConst K := by
  rw [localWidthLip_def, widthLipConst_def]
  refine Real.sqrt_le_sqrt ?_
  have hs_le : supportSlabDiam K u ≤ maxDiam K := supportSlabDiam_le_maxDiam K u
  have hs_nn : 0 ≤ supportSlabDiam K u := supportSlabDiam_nonneg K u
  have hw_ge : thickness K ≤ dirWidth K u := thickness_le_dirWidth K hu
  have hw_nn : 0 ≤ thickness K := thickness_nonneg K
  nlinarith

/-- When the opposite supporting faces at $u$ are singletons $\{A\}$ and $\{B\}$,
$p_K(u) = \sqrt{\|A - B\|^2 - w_K(u)^2}$. -/
theorem localWidthLip_eq_of_singleton (K : ConvexBody E) {u A B : E}
    (hA : Convex.supportFaceSet (K : Set E) u = {A})
    (hB : Convex.supportFaceSet (K : Set E) (-u) = {B}) :
    localWidthLip K u = Real.sqrt (‖A - B‖ ^ 2 - dirWidth K u ^ 2) := by
  rw [localWidthLip_def, supportSlabDiam_eq_norm_sub_of_singleton K hA hB]

/-- Refined width Lipschitz constant $\hat{M}_K = \sup_{u \in S^{n-1}} p_K(u)$. -/
noncomputable def refinedWidthLipConst (K : ConvexBody E) : ℝ :=
  sSup (localWidthLip K '' sphere (0 : E) 1)

/-- Definitional unfolding of `refinedWidthLipConst`. -/
theorem refinedWidthLipConst_def (K : ConvexBody E) :
    refinedWidthLipConst K = sSup (localWidthLip K '' sphere (0 : E) 1) := (rfl)

/-- Regular-direction width Lipschitz supremum $\tilde{M}_K = \sup_{u \in \mathcal{W}_K} p_K(u)$. -/
noncomputable def regWidthLipConst (K : ConvexBody E) : ℝ :=
  sSup (localWidthLip K '' polytopeWidthRegSet K)

/-- Definitional unfolding of `regWidthLipConst`. -/
theorem regWidthLipConst_def (K : ConvexBody E) :
    regWidthLipConst K = sSup (localWidthLip K '' polytopeWidthRegSet K) := (rfl)

/-- Refined width Lipschitz constant is nonnegative. -/
theorem refinedWidthLipConst_nonneg [Nontrivial E] (K : ConvexBody E) :
    0 ≤ refinedWidthLipConst K := by
  obtain ⟨u, hu⟩ := NormedSpace.sphere_nonempty (x := (0 : E)) (r := (1 : ℝ)) |>.mpr zero_le_one
  have hbdd : BddAbove (localWidthLip K '' sphere (0 : E) 1) :=
    ⟨widthLipConst K, by rintro _ ⟨v, hv, rfl⟩; exact localWidthLip_le_widthLipConst K hv⟩
  exact (localWidthLip_nonneg K u).trans (le_csSup hbdd ⟨u, hu, rfl⟩)

/-- Refined width Lipschitz constant never exceeds the global width Lipschitz constant $M_K$:
$\hat{M}_K \le M_K$. -/
theorem refinedWidthLipConst_le_widthLipConst [Nontrivial E] (K : ConvexBody E) :
    refinedWidthLipConst K ≤ widthLipConst K := by
  obtain ⟨u, hu⟩ := NormedSpace.sphere_nonempty (x := (0 : E)) (r := (1 : ℝ)) |>.mpr zero_le_one
  have hs_ne : (sphere (0 : E) 1).Nonempty := ⟨u, hu⟩
  exact csSup_le (hs_ne.image _)
    (by rintro _ ⟨v, hv, rfl⟩; exact localWidthLip_le_widthLipConst K hv)

/-! ### Sequential limsup/liminf and semicontinuity helpers -/

lemma exists_subseq_tendsto_limsup_real {f : ℕ → ℝ} {a b : ℝ}
    (ha : ∀ j, a ≤ f j) (hb : ∀ j, f j ≤ b) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ f (φ k)) atTop (nhds (Filter.limsup f atTop)) := by
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop f :=
    Filter.isCoboundedUnder_le_of_le _ ha
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop f :=
    Filter.isBoundedUnder_of_eventually_le (a := b) (Eventually.of_forall hb)
  let L : ℝ := Filter.limsup f atTop
  have hfreq : ∀ k : ℕ, ∃ᶠ j in atTop, |f j - L| < (1 : ℝ) / ((k : ℝ) + 1) := by
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h1 : ∃ᶠ j in atTop, L - (1 : ℝ) / ((k : ℝ) + 1) < f j :=
      Filter.frequently_lt_of_lt_limsup hcobdd (by linarith)
    have h2 : ∀ᶠ j in atTop, f j < L + (1 : ℝ) / ((k : ℝ) + 1) :=
      Filter.eventually_lt_of_limsup_lt (by linarith) hbdd
    exact (h1.and_eventually h2).mono fun j ⟨hj1, hj2⟩ ↦ abs_lt.mpr ⟨by linarith, by linarith⟩
  have hex : ∀ k n : ℕ, ∃ m ≥ n, |f m - L| < (1 : ℝ) / ((k : ℝ) + 1) := fun k n ↦
    Filter.frequently_atTop.mp (hfreq k) n
  choose g hg_ge hg_lt using hex
  let φ : ℕ → ℕ := Nat.rec (g 0 0) fun k prev ↦ g (k + 1) (prev + 1)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hg_ge (k + 1) (φ k + 1))
  have hφ_prop : ∀ k : ℕ, |f (φ k) - L| < (1 : ℝ) / ((k : ℝ) + 1) := by
    intro k
    cases k with
    | zero => exact hg_lt 0 0
    | succ k => exact hg_lt (k + 1) (φ k + 1)
  refine ⟨φ, hφ_mono, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  refine (hφ_prop k).trans ?_
  rw [div_lt_iff₀ (by positivity)]
  have h1 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr hk))
  linarith

lemma exists_subseq_tendsto_liminf_real {f : ℕ → ℝ} {a b : ℝ}
    (ha : ∀ j, a ≤ f j) (hb : ∀ j, f j ≤ b) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ f (φ k)) atTop (nhds (Filter.liminf f atTop)) := by
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop f :=
    Filter.isCoboundedUnder_ge_of_le _ hb
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) atTop f :=
    Filter.isBoundedUnder_of_eventually_ge (a := a) (Eventually.of_forall ha)
  let L : ℝ := Filter.liminf f atTop
  have hfreq : ∀ k : ℕ, ∃ᶠ j in atTop, |f j - L| < (1 : ℝ) / ((k : ℝ) + 1) := by
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h1 : ∀ᶠ j in atTop, L - (1 : ℝ) / ((k : ℝ) + 1) < f j :=
      Filter.eventually_lt_of_lt_liminf (by linarith) hbdd
    have h2 : ∃ᶠ j in atTop, f j < L + (1 : ℝ) / ((k : ℝ) + 1) :=
      Filter.frequently_lt_of_liminf_lt hcobdd (by linarith)
    exact (h2.and_eventually h1).mono fun j ⟨hj2, hj1⟩ ↦ abs_lt.mpr ⟨by linarith, by linarith⟩
  have hex : ∀ k n : ℕ, ∃ m ≥ n, |f m - L| < (1 : ℝ) / ((k : ℝ) + 1) := fun k n ↦
    Filter.frequently_atTop.mp (hfreq k) n
  choose g hg_ge hg_lt using hex
  let φ : ℕ → ℕ := Nat.rec (g 0 0) fun k prev ↦ g (k + 1) (prev + 1)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hg_ge (k + 1) (φ k + 1))
  have hφ_prop : ∀ k : ℕ, |f (φ k) - L| < (1 : ℝ) / ((k : ℝ) + 1) := by
    intro k
    cases k with
    | zero => exact hg_lt 0 0
    | succ k => exact hg_lt (k + 1) (φ k + 1)
  refine ⟨φ, hφ_mono, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  refine (hφ_prop k).trans ?_
  rw [div_lt_iff₀ (by positivity)]
  have h1 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr hk))
  linarith

omit [InnerProductSpace ℝ E] in
lemma upperSemicontinuousOn_of_seq_limsup {f : E → ℝ} {s : Set E} {M : ℝ}
    (hM : ∀ x ∈ s, f x ≤ M)
    (hseq : ∀ u ∈ s, ∀ u_seq : ℕ → E, (∀ j, u_seq j ∈ s) →
      Tendsto u_seq atTop (nhds u) → Filter.limsup (fun j ↦ f (u_seq j)) atTop ≤ f u) :
    UpperSemicontinuousOn f s := by
  intro u hu y hy
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hfreq : ∀ k : ℕ, ∃ w ∈ s, dist w u < (1 : ℝ) / (k + 1) ∧ y ≤ f w := by
    intro k
    have hball : Metric.ball u ((1 : ℝ) / (k + 1)) ∈ nhdsWithin u s :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds u (by positivity))
    have hself : ∀ᶠ w in nhdsWithin u s, w ∈ s := self_mem_nhdsWithin
    obtain ⟨w, hnot_lt, hw_s, hw_b⟩ :=
      (hnot.and_eventually (hself.and hball)).exists
    exact ⟨w, hw_s, mem_ball.mp hw_b, le_of_not_gt hnot_lt⟩
  choose u_seq hu_s hu_dist hu_ge using hfreq
  have hu_tend : Tendsto u_seq atTop (nhds u) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun k hk ↦ (hu_dist k).trans ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr hk))
    linarith
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun j ↦ f (u_seq j)) :=
    Filter.isBoundedUnder_of_eventually_le (a := M) (Eventually.of_forall fun j ↦ hM _ (hu_s j))
  have hle : y ≤ Filter.limsup (fun j ↦ f (u_seq j)) atTop :=
    Filter.le_limsup_of_frequently_le (Eventually.of_forall hu_ge).frequently hbdd
  linarith [hseq u hu u_seq hu_s hu_tend]

omit [InnerProductSpace ℝ E] in
lemma lowerSemicontinuousOn_of_seq_liminf {f : E → ℝ} {s : Set E} {m : ℝ}
    (hm : ∀ x ∈ s, m ≤ f x)
    (hseq : ∀ u ∈ s, ∀ u_seq : ℕ → E, (∀ j, u_seq j ∈ s) →
      Tendsto u_seq atTop (nhds u) → f u ≤ Filter.liminf (fun j ↦ f (u_seq j)) atTop) :
    LowerSemicontinuousOn f s := by
  intro u hu y hy
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hfreq : ∀ k : ℕ, ∃ w ∈ s, dist w u < (1 : ℝ) / (k + 1) ∧ f w ≤ y := by
    intro k
    have hball : Metric.ball u ((1 : ℝ) / (k + 1)) ∈ nhdsWithin u s :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds u (by positivity))
    have hself : ∀ᶠ w in nhdsWithin u s, w ∈ s := self_mem_nhdsWithin
    obtain ⟨w, hnot_gt, hw_s, hw_b⟩ :=
      (hnot.and_eventually (hself.and hball)).exists
    exact ⟨w, hw_s, mem_ball.mp hw_b, le_of_not_gt hnot_gt⟩
  choose u_seq hu_s hu_dist hu_le using hfreq
  have hu_tend : Tendsto u_seq atTop (nhds u) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun k hk ↦ (hu_dist k).trans ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr hk))
    linarith
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) atTop (fun j ↦ f (u_seq j)) :=
    Filter.isBoundedUnder_of_eventually_ge (a := m) (Eventually.of_forall fun j ↦ hm _ (hu_s j))
  have hge : Filter.liminf (fun j ↦ f (u_seq j)) atTop ≤ y :=
    Filter.liminf_le_of_frequently_le (Eventually.of_forall hu_le).frequently hbdd
  linarith [hseq u hu u_seq hu_s hu_tend]

omit [InnerProductSpace ℝ E] in
lemma exists_mem_isMaxOn_of_upperSemicontinuousOn {f : E → ℝ} {s : Set E}
    (hs_cpt : IsCompact s) (hs_ne : s.Nonempty) (hf_usc : UpperSemicontinuousOn f s)
    (hf_bdd : BddAbove (f '' s)) :
    ∃ u ∈ s, f u = sSup (f '' s) := by
  let S : ℝ := sSup (f '' s)
  have hseq : ∀ k : ℕ, ∃ w ∈ s, S - (1 : ℝ) / ((k : ℝ) + 1) < f w := by
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hex_w : ∃ y ∈ f '' s, S - (1 : ℝ) / ((k : ℝ) + 1) < y :=
      (lt_csSup_iff hf_bdd (hs_ne.image f)).mp (by linarith)
    obtain ⟨_, ⟨w, hw, rfl⟩, hlt⟩ := hex_w
    exact ⟨w, hw, hlt⟩
  choose u_seq hu_s hu_gt using hseq
  obtain ⟨u, hu_mem, φ, hφ_mono, hu_sub⟩ := hs_cpt.tendsto_subseq hu_s
  have hsub_within : Tendsto (fun k ↦ u_seq (φ k)) atTop (nhdsWithin u s) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_sub
      (Eventually.of_forall fun k ↦ hu_s (φ k))
  refine ⟨u, hu_mem, le_antisymm (le_csSup hf_bdd ⟨u, hu_mem, rfl⟩) ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm1, hm2⟩ := exists_between hlt
  have hev : ∀ᶠ k in atTop, f (u_seq (φ k)) < m :=
    hsub_within.eventually (hf_usc u hu_mem m hm1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (S - m))
  let k : ℕ := max N K
  have hk_lt : f (u_seq (φ k)) < m := hN k (le_max_left _ _)
  have hk_gt : S - (1 : ℝ) / ((φ k : ℝ) + 1) < f (u_seq (φ k)) := hu_gt (φ k)
  have hK_le : (K : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr ((le_max_right N K).trans (hφ_mono.id_le k))
  have hstep : 1 / ((φ k : ℝ) + 1) < S - m := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (K : ℝ) * (S - m) := (div_lt_iff₀ (by linarith)).mp hK
    nlinarith
  linarith

/-! ### Lemma 11 (`pusc`): Upper semicontinuity of $s_K$ and $p_K$ -/

/-- **Lemma 11, Part (1)** (`arXiv:2406.12537`, Section 4.1, Lemma 11): along a decreasing sequence
of convex bodies $K_j \downarrow K$ and $u_j \to u \in S^{n-1}$,
$$\limsup_{j \to \infty} s_{K_j}(u_j) \le s_K(u).$$ -/
theorem limsup_supportSlabDiam_le_of_antitone_iInter {K : ConvexBody E} {K_seq : ℕ → ConvexBody E}
    (hsub : ∀ j, (K : Set E) ⊆ K_seq (j + 1)) (hanti : ∀ j, (K_seq (j + 1) : Set E) ⊆ K_seq j)
    (hiInter : (⋂ j, (K_seq j : Set E)) = (K : Set E))
    {u_seq : ℕ → E} {u : E} (hu_lim : Tendsto u_seq atTop (nhds u)) :
    Filter.limsup (fun j ↦ supportSlabDiam (K_seq j) (u_seq j)) atTop ≤ supportSlabDiam K u := by
  have hK_anti : Antitone (fun j ↦ (K_seq j : Set E)) := antitone_nat_of_succ_le hanti
  have hK_sub : ∀ j, (K : Set E) ⊆ K_seq j := fun j ↦ by
    cases j with
    | zero => exact (hsub 0).trans (hanti 0)
    | succ k => exact hsub k
  have hbdd_top : ∀ j, supportSlabDiam (K_seq j) (u_seq j) ≤ maxDiam (K_seq 0) := fun j ↦ by
    refine (supportSlabDiam_le_maxDiam (K_seq j) (u_seq j)).trans ?_
    rw [maxDiam_def, maxDiam_def]
    exact Metric.diam_mono (hK_anti (Nat.zero_le j)) (K_seq 0).isBounded
  obtain ⟨φ, hφ_mono, hφ_lim⟩ :=
    exists_subseq_tendsto_limsup_real (fun j ↦ supportSlabDiam_nonneg (K_seq j) (u_seq j)) hbdd_top
  have hex : ∀ k : ℕ, ∃ A ∈ Convex.supportFaceSet (K_seq (φ k) : Set E) (u_seq (φ k)),
      ∃ B ∈ Convex.supportFaceSet (K_seq (φ k) : Set E) (-u_seq (φ k)),
        ‖A - B‖ = supportSlabDiam (K_seq (φ k)) (u_seq (φ k)) := fun k ↦
    exists_mem_supportFaceSet_norm_sub_eq_supportSlabDiam (K_seq (φ k)) (u_seq (φ k))
  choose A hA_supp B hB_supp hAB_eq using hex
  have hA_in0 : ∀ k, A k ∈ (K_seq 0 : Set E) := fun k ↦ hK_anti (Nat.zero_le _) (hA_supp k).1
  have hB_in0 : ∀ k, B k ∈ (K_seq 0 : Set E) := fun k ↦ hK_anti (Nat.zero_le _) (hB_supp k).1
  obtain ⟨A_star, _, ψ₁, hψ₁_mono, hA_lim⟩ := (K_seq 0).isCompact.tendsto_subseq hA_in0
  obtain ⟨B_star, _, ψ₂, hψ₂_mono, hB_lim⟩ :=
    (K_seq 0).isCompact.tendsto_subseq (fun m ↦ hB_in0 (ψ₁ m))
  let ψ : ℕ → ℕ := fun m ↦ φ (ψ₁ (ψ₂ m))
  have hψ_mono : StrictMono ψ := hφ_mono.comp (hψ₁_mono.comp hψ₂_mono)
  have hA_tend : Tendsto (fun m ↦ A (ψ₁ (ψ₂ m))) atTop (nhds A_star) :=
    hA_lim.comp hψ₂_mono.tendsto_atTop
  have hB_tend : Tendsto (fun m ↦ B (ψ₁ (ψ₂ m))) atTop (nhds B_star) := hB_lim
  have hu_tend : Tendsto (fun m ↦ u_seq (ψ m)) atTop (nhds u) :=
    hu_lim.comp hψ_mono.tendsto_atTop
  have hA_K : A_star ∈ (K : Set E) := by
    rw [← hiInter, mem_iInter]
    intro r
    refine (K_seq r).isClosed.mem_of_tendsto hA_tend ?_
    filter_upwards [eventually_ge_atTop r] with m hm
    exact hK_anti (hm.trans (hψ_mono.id_le m)) (hA_supp _).1
  have hB_K : B_star ∈ (K : Set E) := by
    rw [← hiInter, mem_iInter]
    intro r
    refine (K_seq r).isClosed.mem_of_tendsto hB_tend ?_
    filter_upwards [eventually_ge_atTop r] with m hm
    exact hK_anti (hm.trans (hψ_mono.id_le m)) (hB_supp _).1
  have hA_face : A_star ∈ Convex.supportFaceSet (K : Set E) u := by
    refine ⟨hA_K, fun y hyK ↦ ?_⟩
    have hlhs : Tendsto (fun m ↦ inner ℝ y (u_seq (ψ m))) atTop (nhds (inner ℝ y u)) :=
      tendsto_const_nhds.inner hu_tend
    have hrhs : Tendsto (fun m ↦ inner ℝ (A (ψ₁ (ψ₂ m))) (u_seq (ψ m))) atTop
        (nhds (inner ℝ A_star u)) :=
      hA_tend.inner hu_tend
    exact le_of_tendsto_of_tendsto hlhs hrhs
      (Eventually.of_forall fun m ↦ (hA_supp _).2 y (hK_sub (ψ m) hyK))
  have hB_face : B_star ∈ Convex.supportFaceSet (K : Set E) (-u) := by
    refine ⟨hB_K, fun y hyK ↦ ?_⟩
    have hlhs : Tendsto (fun m ↦ inner ℝ y (-u_seq (ψ m))) atTop (nhds (inner ℝ y (-u))) :=
      tendsto_const_nhds.inner hu_tend.neg
    have hrhs : Tendsto (fun m ↦ inner ℝ (B (ψ₁ (ψ₂ m))) (-u_seq (ψ m))) atTop
        (nhds (inner ℝ B_star (-u))) :=
      hB_tend.inner hu_tend.neg
    exact le_of_tendsto_of_tendsto hlhs hrhs
      (Eventually.of_forall fun m ↦ (hB_supp _).2 y (hK_sub (ψ m) hyK))
  have hnorm_lim : Tendsto (fun m ↦ ‖A (ψ₁ (ψ₂ m)) - B (ψ₁ (ψ₂ m))‖) atTop
      (nhds ‖A_star - B_star‖) :=
    (hA_tend.sub hB_tend).norm
  have hsup_lim : Tendsto (fun m ↦ supportSlabDiam (K_seq (ψ m)) (u_seq (ψ m))) atTop
      (nhds (Filter.limsup (fun j ↦ supportSlabDiam (K_seq j) (u_seq j)) atTop)) :=
    hφ_lim.comp (hψ₁_mono.comp hψ₂_mono).tendsto_atTop
  have heq_lim : Filter.limsup (fun j ↦ supportSlabDiam (K_seq j) (u_seq j)) atTop =
      ‖A_star - B_star‖ :=
    tendsto_nhds_unique hsup_lim (hnorm_lim.congr fun m ↦ hAB_eq _)
  rw [heq_lim]
  exact le_csSup (supportSlabDiam_set_bddAbove K u) ⟨A_star, hA_face, B_star, hB_face, rfl⟩

/-- **Lemma 11, Part (2)** (`arXiv:2406.12537`, Section 4.1, Lemma 11): along a decreasing sequence
of convex bodies $K_j \downarrow K$ and $u_j \to u \in S^{n-1}$,
$$\limsup_{j \to \infty} p_{K_j}(u_j) \le p_K(u).$$ -/
theorem limsup_localWidthLip_le_of_antitone_iInter {K : ConvexBody E} {K_seq : ℕ → ConvexBody E}
    (hsub : ∀ j, (K : Set E) ⊆ K_seq (j + 1)) (hanti : ∀ j, (K_seq (j + 1) : Set E) ⊆ K_seq j)
    (hiInter : (⋂ j, (K_seq j : Set E)) = (K : Set E))
    {u_seq : ℕ → E} {u : E} (hu_sph : ∀ j, u_seq j ∈ sphere (0 : E) 1)
    (hu_lim : Tendsto u_seq atTop (nhds u)) :
    Filter.limsup (fun j ↦ localWidthLip (K_seq j) (u_seq j)) atTop ≤ localWidthLip K u := by
  have hK_anti : Antitone (fun j ↦ (K_seq j : Set E)) := antitone_nat_of_succ_le hanti
  have hbdd_top : ∀ j, localWidthLip (K_seq j) (u_seq j) ≤ maxDiam (K_seq 0) := fun j ↦ by
    calc localWidthLip (K_seq j) (u_seq j)
        ≤ widthLipConst (K_seq j) := localWidthLip_le_widthLipConst (K_seq j) (hu_sph j)
      _ ≤ maxDiam (K_seq j) := by
          rw [widthLipConst_def]
          refine Real.sqrt_le_iff.mpr ⟨maxDiam_nonneg _, ?_⟩
          nlinarith [sq_nonneg (thickness (K_seq j))]
      _ ≤ maxDiam (K_seq 0) := by
          rw [maxDiam_def, maxDiam_def]
          exact Metric.diam_mono (hK_anti (Nat.zero_le j)) (K_seq 0).isBounded
  obtain ⟨φ, hφ_mono, hφ_lim⟩ :=
    exists_subseq_tendsto_limsup_real (fun j ↦ localWidthLip_nonneg (K_seq j) (u_seq j)) hbdd_top
  have hs_bdd : ∀ k, supportSlabDiam (K_seq (φ k)) (u_seq (φ k)) ≤ maxDiam (K_seq 0) := fun k ↦ by
    refine (supportSlabDiam_le_maxDiam (K_seq (φ k)) (u_seq (φ k))).trans ?_
    rw [maxDiam_def, maxDiam_def]
    exact Metric.diam_mono (hK_anti (Nat.zero_le _)) (K_seq 0).isBounded
  obtain ⟨S_star, hS_mem, ψ, hψ_mono, hS_lim⟩ :=
    isCompact_Icc.tendsto_subseq (fun k ↦
      ⟨supportSlabDiam_nonneg (K_seq (φ k)) (u_seq (φ k)), hs_bdd k⟩)
  let σ : ℕ → ℕ := fun m ↦ φ (ψ m)
  have hσ_mono : StrictMono σ := hφ_mono.comp hψ_mono
  have hS_le : S_star ≤ supportSlabDiam K u := by
    have hbdd_s : Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun j ↦ supportSlabDiam (K_seq j) (u_seq j)) :=
      Filter.isBoundedUnder_of_eventually_le (a := maxDiam (K_seq 0))
        (Eventually.of_forall fun j ↦ (supportSlabDiam_le_maxDiam (K_seq j) (u_seq j)).trans
          (by
            rw [maxDiam_def, maxDiam_def]
            exact Metric.diam_mono (hK_anti (Nat.zero_le j)) (K_seq 0).isBounded))
    refine (le_of_forall_pos_le_add fun ε hε ↦ ?_).trans
      (limsup_supportSlabDiam_le_of_antitone_iInter hsub hanti hiInter hu_lim)
    have hev : ∀ᶠ j in atTop, supportSlabDiam (K_seq j) (u_seq j) <
        Filter.limsup (fun i ↦ supportSlabDiam (K_seq i) (u_seq i)) atTop + ε :=
      Filter.eventually_lt_of_limsup_lt (by linarith) hbdd_s
    have hev_m : ∀ᶠ m in atTop, supportSlabDiam (K_seq (σ m)) (u_seq (σ m)) ≤
        Filter.limsup (fun i ↦ supportSlabDiam (K_seq i) (u_seq i)) atTop + ε :=
      (hσ_mono.tendsto_atTop.eventually hev).mono fun _ h ↦ h.le
    exact le_of_tendsto hS_lim hev_m
  have hw_tend : Tendsto (fun m ↦ dirWidth (K_seq (σ m)) (u_seq (σ m))) atTop
      (nhds (dirWidth K u)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J, hJ⟩ := tendsto_dirWidth_uniformOn_sphere_of_antitone_iInter hsub hanti hiInter
      (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      (((continuous_dirWidth K).continuousAt (x := u)).tendsto.comp
        (hu_lim.comp hσ_mono.tendsto_atTop)) (ε / 2) (half_pos hε)
    refine ⟨max J N, fun m hm ↦ ?_⟩
    have hmJ : J ≤ σ m := (le_max_left J N).trans (hm.trans (hσ_mono.id_le m))
    have hmN : N ≤ m := (le_max_right J N).trans hm
    obtain ⟨h1a, h1b⟩ := hJ (σ m) hmJ (u_seq (σ m)) (hu_sph (σ m))
    have h2 := hN m hmN
    dsimp only [Function.comp] at h2
    rw [Real.dist_eq] at h2 ⊢
    have hε2 : 0 < ε / 2 := half_pos hε
    have habs1 : |dirWidth (K_seq (σ m)) (u_seq (σ m)) - dirWidth K (u_seq (σ m))| ≤ ε / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc |dirWidth (K_seq (σ m)) (u_seq (σ m)) - dirWidth K u|
        ≤ |dirWidth (K_seq (σ m)) (u_seq (σ m)) - dirWidth K (u_seq (σ m))| +
          |dirWidth K (u_seq (σ m)) - dirWidth K u| := abs_sub_le _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt habs1 h2
      _ = ε := add_halves ε
  have hp_sub : Tendsto (fun m ↦ localWidthLip (K_seq (σ m)) (u_seq (σ m))) atTop
      (nhds (Real.sqrt (S_star ^ 2 - dirWidth K u ^ 2))) := by
    simp only [localWidthLip_def]
    exact ((hS_lim.pow 2).sub (hw_tend.pow 2)).sqrt
  have hp_eq : Filter.limsup (fun j ↦ localWidthLip (K_seq j) (u_seq j)) atTop =
      Real.sqrt (S_star ^ 2 - dirWidth K u ^ 2) :=
    tendsto_nhds_unique (hφ_lim.comp hψ_mono.tendsto_atTop) hp_sub
  rw [hp_eq, localWidthLip_def]
  refine Real.sqrt_le_sqrt ?_
  have hS_nn : 0 ≤ S_star := hS_mem.1
  nlinarith

/-- **Lemma 11, Part (3)** (`arXiv:2406.12537`, Section 4.1, Lemma 11): $s_K$ is upper
semicontinuous on $S^{n-1}$. -/
theorem upperSemicontinuousOn_supportSlabDiam (K : ConvexBody E) :
    UpperSemicontinuousOn (supportSlabDiam K) (sphere (0 : E) 1) :=
  upperSemicontinuousOn_of_seq_limsup (M := maxDiam K)
    (fun x _ ↦ supportSlabDiam_le_maxDiam K x)
    fun _ _ _ _ hu_lim ↦
      limsup_supportSlabDiam_le_of_antitone_iInter (K_seq := fun _ ↦ K)
        (fun _ ↦ Subset.rfl) (fun _ ↦ Subset.rfl) (iInter_const _) hu_lim

/-- **Lemma 11, Part (4)** (`arXiv:2406.12537`, Section 4.1, Lemma 11): $p_K$ is upper
semicontinuous on $S^{n-1}$. -/
theorem upperSemicontinuousOn_localWidthLip (K : ConvexBody E) :
    UpperSemicontinuousOn (localWidthLip K) (sphere (0 : E) 1) :=
  upperSemicontinuousOn_of_seq_limsup (M := widthLipConst K)
    (fun _ hx ↦ localWidthLip_le_widthLipConst K hx)
    fun _ _ _ hu_sph hu_lim ↦
      limsup_localWidthLip_le_of_antitone_iInter (K_seq := fun _ ↦ K)
        (fun _ ↦ Subset.rfl) (fun _ ↦ Subset.rfl) (iInter_const _) hu_sph hu_lim

/-- **Lemma 11, Part (5)** (`arXiv:2406.12537`, Section 4.1, Lemma 11): in finite dimension,
$\hat{M}_K = \max_{u \in S^{n-1}} p_K(u)$ is attained on $S^{n-1}$. -/
theorem exists_mem_sphere_localWidthLip_eq_refinedWidthLipConst
    [FiniteDimensional ℝ E] [Nontrivial E] (K : ConvexBody E) :
    ∃ u ∈ sphere (0 : E) 1, localWidthLip K u = refinedWidthLipConst K :=
  exists_mem_isMaxOn_of_upperSemicontinuousOn (isCompact_sphere (0 : E) 1)
    (NormedSpace.sphere_nonempty.mpr zero_le_one)
    (upperSemicontinuousOn_localWidthLip K)
    ⟨widthLipConst K, by rintro _ ⟨v, hv, rfl⟩; exact localWidthLip_le_widthLipConst K hv⟩


/-! ### Proposition 12 (`nongen`), Corollary 13 (`global`), and Proposition 14 (`bodies`) -/

lemma exists_mem_sphere_sdiff_edges_close [FiniteDimensional ℝ E]
    {K : ConvexBody E} (hP : Convex.IsPolytope (K : Set E))
    {u : E} (hu : u ∈ sphere (0 : E) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u' ∈ sphere (0 : E) 1 \
      ⋃ F : {F : Set E // Convex.IsEdge (K : Set E) F}, ((vectorSpan ℝ F.1)ᗮ : Set E),
      ‖u' - u‖ < δ := by
  have hfin_edges : {F : Set E | Convex.IsEdge (K : Set E) F}.Finite :=
    hP.finite_faces.subset fun _ h ↦ h.1
  let EdgeIdx := {F : Set E // Convex.IsEdge (K : Set E) F}
  have : Finite EdgeIdx := hfin_edges.to_subtype
  let M : EdgeIdx → Submodule ℝ E := fun F ↦ (vectorSpan ℝ F.1)ᗮ
  have hM_proper : ∀ F : EdgeIdx, M F ≠ ⊤ := by
    intro F htop
    have hbot : vectorSpan ℝ F.1 = ⊥ := by
      simpa [M] using congrArg (fun S : Submodule ℝ E ↦ Sᗮ) htop
    have hdim := F.2.2.2
    rw [Convex.affineDim_def, hbot, finrank_bot] at hdim
    omega
  have hdense : Dense ((⋃ F : EdgeIdx, (M F : Set E))ᶜ) := by
    classical
    cases nonempty_fintype EdgeIdx
    rw [Metric.dense_iff]
    intro x r hr
    suffices h : ∀ S : Finset EdgeIdx, ∀ y : E, ∀ ε > 0,
        ∃ z ∈ Metric.ball y ε, ∀ F ∈ S, z ∉ M F by
      obtain ⟨z, hz_ball, hz_not⟩ := h Finset.univ x r hr
      refine ⟨z, hz_ball, ?_⟩
      simp only [mem_compl_iff, mem_iUnion, SetLike.mem_coe, not_exists]
      exact fun F ↦ hz_not F (Finset.mem_univ F)
    intro S
    induction S using Finset.induction_on with
    | empty => intro y ε hε; exact ⟨y, Metric.mem_ball_self hε, fun _ hi ↦ by simp at hi⟩
    | @insert a S _ ih =>
      intro y ε hε
      obtain ⟨z₁, hz₁_ball, hz₁_not⟩ := ih y (ε / 2) (half_pos hε)
      by_cases hza : z₁ ∈ M a
      · obtain ⟨w, hw⟩ : ∃ w : E, w ∉ M a := by
          by_contra hall; push Not at hall
          exact hM_proper a (eq_top_iff.mpr fun w _ ↦ hall w)
        have hw_ne : w ≠ 0 := fun h0 ↦ hw (h0 ▸ (M a).zero_mem)
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        let r₀ : ℝ := ε / (4 * ‖w‖)
        have hr₀ : 0 < r₀ := div_pos hε (by positivity)
        let bad : EdgeIdx → Set ℝ := fun i ↦ {s : ℝ | z₁ + s • w ∈ M i}
        have hbad_fin : ∀ i ∈ S, (bad i).Finite := by
          intro i hiS
          refine Set.Subsingleton.finite fun s₁ hs₁ s₂ hs₂ ↦ ?_
          by_contra hne
          have hsw : (s₁ - s₂) • w ∈ M i := by
            have heq : (s₁ - s₂) • w = (z₁ + s₁ • w) - (z₁ + s₂ • w) := by module
            rw [heq]; exact (M i).sub_mem hs₁ hs₂
          have hwM : w ∈ M i := by
            have := (M i).smul_mem (s₁ - s₂)⁻¹ hsw
            rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
          exact hz₁_not i hiS (by
            simpa [add_sub_cancel_right] using (M i).sub_mem hs₁ ((M i).smul_mem s₁ hwM))
        obtain ⟨t, ht_Ioo, ht_not⟩ :=
          ((Set.Ioo_infinite hr₀).sdiff (S.finite_toSet.biUnion hbad_fin)).nonempty
        simp only [mem_iUnion, exists_prop, not_exists, not_and] at ht_not
        refine ⟨z₁ + t • w, ?_, fun i hi ↦ ?_⟩
        · rw [Metric.mem_ball] at hz₁_ball ⊢
          calc dist (z₁ + t • w) y ≤ dist (z₁ + t • w) z₁ + dist z₁ y := dist_triangle _ _ _
            _ = t * ‖w‖ + dist z₁ y := by
                rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_Ioo.1.le]
            _ < r₀ * ‖w‖ + dist z₁ y := by gcongr; exact ht_Ioo.2
            _ = ε / 4 + dist z₁ y := by dsimp [r₀]; field_simp [hw_pos.ne']
            _ < ε := by linarith
        · rcases Finset.mem_insert.mp hi with hi_eq | hiS
          · subst hi_eq
            intro hmem
            have htw : t • w ∈ M i := by
              simpa [add_sub_cancel_left] using (M i).sub_mem hmem hza
            have hw_mem : w ∈ M i := by
              have := (M i).smul_mem t⁻¹ htw
              rwa [smul_smul, inv_mul_cancel₀ ht_Ioo.1.ne', one_smul] at this
            exact hw hw_mem
          · exact ht_not i hiS
      · refine ⟨z₁, ?_, fun i hi ↦ ?_⟩
        · rw [Metric.mem_ball] at hz₁_ball ⊢; linarith
        · rcases Finset.mem_insert.mp hi with hi_eq | hiS
          · subst hi_eq; exact hza
          · exact hz₁_not i hiS
  let r : ℝ := min (δ / 3) (1 / 2)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  obtain ⟨x, hx_ball, hx_compl⟩ := Metric.dense_iff.mp hdense u r hr
  rw [Metric.mem_ball, dist_eq_norm] at hx_ball
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hx_ge : 1 / 2 ≤ ‖x‖ := by
    have htri : ‖u‖ ≤ ‖x - u‖ + ‖x‖ := by
      have h := norm_add_le (u - x) x
      rw [sub_add_cancel, norm_sub_rev u x] at h
      exact h
    linarith [min_le_right (δ / 3) (1 / 2 : ℝ)]
  have hx_pos : 0 < ‖x‖ := by linarith
  let u' : E := ‖x‖⁻¹ • x
  have hu'_norm : ‖u'‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
  have hu'_not : u' ∉ ⋃ F : EdgeIdx, (M F : Set E) := by
    simp only [mem_compl_iff, mem_iUnion, SetLike.mem_coe, not_exists] at hx_compl ⊢
    intro F hmem
    have hx_mem : x ∈ M F := by
      have := (M F).smul_mem ‖x‖ hmem
      rwa [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul] at this
    exact hx_compl F hx_mem
  have hnorm_diff : |‖x‖ - 1| ≤ ‖x - u‖ := by simpa [hu_norm] using abs_norm_sub_norm_le x u
  have hu'_dist : ‖u' - u‖ < δ := by
    have hdecomp : u' - u = (x - u) + (‖x‖⁻¹ - 1) • x := by
      dsimp [u']; rw [sub_smul, one_smul]; abel
    have hsmul_norm : ‖(‖x‖⁻¹ - 1) • x‖ = |1 - ‖x‖| := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |‖x‖⁻¹ - 1| * ‖x‖ = |‖x‖⁻¹ - 1| * |‖x‖| := by rw [abs_of_pos hx_pos]
        _ = |(‖x‖⁻¹ - 1) * ‖x‖| := (abs_mul _ _).symm
        _ = |1 - ‖x‖| := by congr 1; field_simp [hx_pos.ne']
    calc ‖u' - u‖ ≤ ‖x - u‖ + ‖(‖x‖⁻¹ - 1) • x‖ := by rw [hdecomp]; exact norm_add_le _ _
      _ = ‖x - u‖ + |‖x‖ - 1| := by rw [hsmul_norm, abs_sub_comm]
      _ ≤ 2 * ‖x - u‖ := by linarith
      _ < 2 * (δ / 3) := by linarith [min_le_left (δ / 3) (1 / 2 : ℝ)]
      _ < δ := by linarith
  exact ⟨u', ⟨mem_sphere_zero_iff_norm.mpr hu'_norm, hu'_not⟩, hu'_dist⟩

private lemma supportFaceSet_eq_singleton_of_extremePoints_lt {K : ConvexBody E}
    (hP : Convex.IsPolytope (K : Set E)) {A : E} (hAK : A ∈ (K : Set E)) {w : E}
    (hlt : ∀ X ∈ (K : Set E).extremePoints ℝ, X ≠ A → inner ℝ X w < inner ℝ A w) :
    Convex.supportFaceSet (K : Set E) w = {A} := by
  have hK_hull : (K : Set E) = convexHull ℝ ((K : Set E).extremePoints ℝ) :=
    hP.convexHull_extremePoints
  have hA_supp : A ∈ Convex.supportFaceSet (K : Set E) w := by
    refine ⟨hAK, fun y hyK ↦ ?_⟩
    have hy_hull : y ∈ convexHull ℝ ((K : Set E).extremePoints ℝ) := hK_hull ▸ hyK
    have hconv : Convex ℝ {z : E | inner ℝ z w ≤ inner ℝ A w} := by
      convert (convex_Iic (inner ℝ A w)).linear_preimage (innerSL ℝ w).toLinearMap using 1
      ext z; simp [real_inner_comm]
    refine convexHull_min (fun X hx_ext ↦ ?_) hconv hy_hull
    by_cases hXA : X = A
    · rw [hXA]; exact le_refl (inner ℝ A w)
    · exact (hlt X hx_ext hXA).le
  let F : Set E := Convex.supportFaceSet (K : Set E) w
  have hF_face : Convex.IsFace (K : Set E) F := Convex.isFace_supportFaceSet (K : Set E) w
  have hF_sub : F ⊆ {A} := by
    rw [Convex.IsFace.eq_convexHull_extremePoints hP hF_face]
    refine convexHull_min (fun X ⟨hx_ext, hxF⟩ ↦ ?_) (convex_singleton A)
    by_contra hXA
    linarith [hlt X hx_ext hXA, hxF.2 A hAK]
  exact Subset.antisymm hF_sub (singleton_subset_iff.mpr hA_supp)

lemma exists_seq_mem_polytopeWidthRegSet_tendsto_localWidthLip [FiniteDimensional ℝ E]
    {K : ConvexBody E} (hP : Convex.IsPolytope (K : Set E))
    {u : E} (hu : u ∈ sphere (0 : E) 1) :
    ∃ u_seq : ℕ → E, (∀ k, u_seq k ∈ polytopeWidthRegSet K) ∧
      Tendsto u_seq atTop (nhds u) ∧
      Tendsto (fun k ↦ localWidthLip K (u_seq k)) atTop (nhds (localWidthLip K u)) := by
  classical
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  obtain ⟨A_m, hA_supp, B_m, hB_supp, hAB_eq⟩ :=
    exists_mem_supportFaceSet_norm_sub_eq_supportSlabDiam K u
  have hA_val : inner ℝ A_m u = K.innerSupportFun u :=
    ((Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun K u A_m).mp hA_supp).2
  have hB_val : inner ℝ B_m (-u) = K.innerSupportFun (-u) :=
    ((Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun K (-u) B_m).mp hB_supp).2
  let c : ℝ := dirWidth K u
  have hc_eq : c = inner ℝ (A_m - B_m) u := by
    dsimp [c]
    rw [dirWidth_def, K.innerWidth_def, inner_sub_left, hA_val, ← hB_val, inner_neg_right]
    ring
  let z : E := (A_m - B_m) - c • u
  have hzu : inner ℝ z u = 0 := by
    dsimp [z]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, hc_eq]
    ring
  have hdecomp : z + c • u = A_m - B_m := sub_add_cancel (A_m - B_m) (c • u)
  have hpyth : ‖A_m - B_m‖ ^ 2 = ‖z‖ ^ 2 + c ^ 2 := by
    have horth : inner ℝ z (c • u) = 0 := by rw [real_inner_smul_right, hzu, mul_zero]
    rw [← hdecomp, norm_add_sq_real, horth, norm_smul, Real.norm_of_nonneg (dirWidth_nonneg K u),
      hu_norm, mul_one]
    ring
  have hp_norm_z : localWidthLip K u = ‖z‖ := by
    rw [localWidthLip_def, ← hAB_eq, hpyth, add_sub_cancel_right, Real.sqrt_sq (norm_nonneg z)]
  by_cases hz : z = 0
  · have hp0 : localWidthLip K u = 0 := by rw [hp_norm_z, hz, norm_zero]
    have hseq : ∀ k : ℕ, ∃ u' ∈ polytopeWidthRegSet K, ‖u' - u‖ < (1 : ℝ) / ((k : ℝ) + 1) := by
      intro k
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨u', hu'_reg, hu'_dist⟩ := exists_mem_sphere_sdiff_edges_close hP hu hk_pos
      exact ⟨u', sphere_sdiff_iUnion_edges_subset_polytopeWidthRegSet hP hu'_reg, hu'_dist⟩
    choose u_seq hu_reg hu_dist using hseq
    have hu_tend : Tendsto u_seq atTop (nhds u) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [dist_eq_norm]
      refine (hu_dist k).trans ?_
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr hk))
      linarith
    have hlim_zero : Tendsto (fun k ↦ localWidthLip K (u_seq k)) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun k ↦ localWidthLip K (u_seq k)) :=
        Filter.isBoundedUnder_of_eventually_le (a := widthLipConst K)
          (Eventually.of_forall fun k ↦
            localWidthLip_le_widthLipConst K (mem_polytopeWidthRegSet_iff.mp (hu_reg k)).1)
      have hlimsup_le : Filter.limsup (fun k ↦ localWidthLip K (u_seq k)) atTop ≤ 0 := by
        rw [← hp0]
        exact limsup_localWidthLip_le_of_antitone_iInter (K_seq := fun _ ↦ K)
          (fun _ ↦ Subset.rfl) (fun _ ↦ Subset.rfl) (iInter_const _)
          (fun k ↦ (mem_polytopeWidthRegSet_iff.mp (hu_reg k)).1) hu_tend
      have hev : ∀ᶠ k in atTop, localWidthLip K (u_seq k) < 0 + ε :=
        Filter.eventually_lt_of_limsup_lt (by linarith) hbdd
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (localWidthLip_nonneg K (u_seq k))]
      linarith [hN k hk]
    exact ⟨u_seq, hu_reg, hu_tend, hp0 ▸ hlim_zero⟩
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    obtain ⟨v, hv_def⟩ : ∃ v : E, v = ‖z‖⁻¹ • z := ⟨_, rfl⟩
    have hv_norm : ‖v‖ = 1 := by
      rw [hv_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
        inv_mul_cancel₀ hz_pos.ne']
    have huv : inner ℝ u v = 0 := by
      rw [hv_def, real_inner_smul_right, real_inner_comm, hzu, mul_zero]
    have hvu : inner ℝ v u = 0 := by rw [real_inner_comm]; exact huv
    have hz_eq_v : z = ‖z‖ • v := by
      rw [hv_def, smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]
    have hstrict_pos : ∀ X ∈ (K : Set E), X ≠ A_m →
        inner ℝ (X - A_m) u < 0 ∨ (inner ℝ (X - A_m) u = 0 ∧ inner ℝ (X - A_m) v < 0) := by
      intro X hXK hXA
      have hle_u : inner ℝ (X - A_m) u ≤ 0 := by
        rw [inner_sub_left]; linarith [hA_supp.2 X hXK]
      rcases lt_or_eq_of_le hle_u with hlt_u | heq_u
      · exact Or.inl hlt_u
      · refine Or.inr ⟨heq_u, ?_⟩
        have hX_face : X ∈ Convex.supportFaceSet (K : Set E) u :=
          ⟨hXK, fun y hyK ↦ by
            have heq_u' : inner ℝ X u - inner ℝ A_m u = 0 := by rwa [← inner_sub_left]
            have heq_Xu : inner ℝ X u = inner ℝ A_m u := sub_eq_zero.mp heq_u'
            rw [heq_Xu]; exact hA_supp.2 y hyK⟩
        have hXB_le : ‖X - B_m‖ ^ 2 ≤ ‖A_m - B_m‖ ^ 2 := by
          have h1 : ‖X - B_m‖ ≤ supportSlabDiam K u :=
            le_csSup (supportSlabDiam_set_bddAbove K u) ⟨X, hX_face, B_m, hB_supp, rfl⟩
          rw [← hAB_eq] at h1
          nlinarith [norm_nonneg (X - B_m), norm_nonneg (A_m - B_m)]
        let β : ℝ := inner ℝ (X - A_m) v
        let w : E := (X - A_m) - β • v
        have hwu : inner ℝ w u = 0 := by
          dsimp [w]
          rw [inner_sub_left, real_inner_smul_left, hvu, mul_zero, heq_u, sub_zero]
        have hwv : inner ℝ w v = 0 := by
          dsimp [w, β]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
            hv_norm]; ring
        have hXB_decomp : X - B_m = w + (c • u + (β + ‖z‖) • v) := by
          dsimp [w]
          have h1 : X - B_m = (X - A_m) + (A_m - B_m) := by abel_nf
          conv_lhs => rw [h1, ← hdecomp, hz_eq_v]
          module
        have hXB_sq : ‖X - B_m‖ ^ 2 = ‖w‖ ^ 2 + c ^ 2 + (β + ‖z‖) ^ 2 := by
          have horth1 : inner ℝ w (c • u + (β + ‖z‖) • v) = 0 := by
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hwu, hwv]; ring
          have horth2 : inner ℝ (c • u) ((β + ‖z‖) • v) = 0 := by
            rw [real_inner_smul_left, real_inner_smul_right, huv]; ring
          rw [hXB_decomp, norm_add_sq_real, horth1, norm_add_sq_real, horth2,
            norm_smul, norm_smul, hu_norm, hv_norm, Real.norm_of_nonneg (dirWidth_nonneg K u),
            Real.norm_eq_abs, mul_one, mul_one, sq_abs]
          ring
        rw [hXB_sq, hpyth] at hXB_le
        by_contra hβ_ge
        push Not at hβ_ge
        rcases lt_or_eq_of_le hβ_ge with hβ_pos | hβ0
        · nlinarith [sq_nonneg ‖w‖]
        · have hw0 : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖w‖]))
          have hXA0 : X - A_m = 0 := by
            change X - A_m - inner ℝ (X - A_m) v • v = 0 at hw0
            rw [← hβ0, zero_smul, sub_zero] at hw0
            exact hw0
          exact hXA (sub_eq_zero.mp hXA0)
    have hstrict_neg : ∀ Y ∈ (K : Set E), Y ≠ B_m →
        inner ℝ (Y - B_m) (-u) < 0 ∨ (inner ℝ (Y - B_m) (-u) = 0 ∧ inner ℝ (Y - B_m) (-v) < 0) := by
      intro Y hYK hYB
      have hle_u : inner ℝ (Y - B_m) (-u) ≤ 0 := by
        rw [inner_sub_left]; linarith [hB_supp.2 Y hYK]
      rcases lt_or_eq_of_le hle_u with hlt_u | heq_u
      · exact Or.inl hlt_u
      · refine Or.inr ⟨heq_u, ?_⟩
        have hY_face : Y ∈ Convex.supportFaceSet (K : Set E) (-u) :=
          ⟨hYK, fun y hyK ↦ by
            have heq_u' : inner ℝ Y (-u) - inner ℝ B_m (-u) = 0 := by rwa [← inner_sub_left]
            have heq_Yu : inner ℝ Y (-u) = inner ℝ B_m (-u) := sub_eq_zero.mp heq_u'
            rw [heq_Yu]; exact hB_supp.2 y hyK⟩
        have hYA_le : ‖A_m - Y‖ ^ 2 ≤ ‖A_m - B_m‖ ^ 2 := by
          have h1 : ‖A_m - Y‖ ≤ supportSlabDiam K u :=
            le_csSup (supportSlabDiam_set_bddAbove K u) ⟨A_m, hA_supp, Y, hY_face, rfl⟩
          rw [← hAB_eq] at h1
          nlinarith [norm_nonneg (A_m - Y), norm_nonneg (A_m - B_m)]
        let β : ℝ := inner ℝ (Y - B_m) (-v)
        let w : E := (Y - B_m) - β • (-v)
        have hwu : inner ℝ w (-u) = 0 := by
          dsimp [w]
          rw [inner_sub_left, real_inner_smul_left, heq_u, zero_sub, neg_eq_zero, mul_eq_zero]
          right
          rw [inner_neg_left, inner_neg_right, neg_neg]
          exact hvu
        have hwv : inner ℝ w (-v) = 0 := by
          dsimp [w, β]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
            norm_neg, hv_norm]; ring
        have hAY_decomp : A_m - Y = (-w) + (c • u + (β + ‖z‖) • v) := by
          dsimp [w]
          have h1 : A_m - Y = -(Y - B_m) + (A_m - B_m) := by abel_nf
          conv_lhs => rw [h1, ← hdecomp, hz_eq_v]
          module
        have hAY_sq : ‖A_m - Y‖ ^ 2 = ‖w‖ ^ 2 + c ^ 2 + (β + ‖z‖) ^ 2 := by
          have horth1 : inner ℝ (-w) (c • u + (β + ‖z‖) • v) = 0 := by
            rw [inner_neg_left, inner_add_right, real_inner_smul_right, real_inner_smul_right]
            have hwu' : inner ℝ w u = 0 := by
              have h1 := hwu; rw [inner_neg_right] at h1; linarith
            have hwv' : inner ℝ w v = 0 := by
              have h1 := hwv; rw [inner_neg_right] at h1; linarith
            rw [hwu', hwv']; ring
          have horth2 : inner ℝ (c • u) ((β + ‖z‖) • v) = 0 := by
            rw [real_inner_smul_left, real_inner_smul_right, huv]; ring
          rw [hAY_decomp, norm_add_sq_real, horth1, norm_add_sq_real, horth2,
            norm_neg, norm_smul, norm_smul, hu_norm, hv_norm,
            Real.norm_of_nonneg (dirWidth_nonneg K u), Real.norm_eq_abs, mul_one, mul_one, sq_abs]
          ring
        rw [hAY_sq, hpyth] at hYA_le
        by_contra hβ_ge
        push Not at hβ_ge
        rcases lt_or_eq_of_le hβ_ge with hβ_pos | hβ0
        · nlinarith [sq_nonneg ‖w‖]
        · have hw0 : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖w‖]))
          have hYB0 : Y - B_m = 0 := by
            change Y - B_m - inner ℝ (Y - B_m) (-v) • (-v) = 0 at hw0
            rw [← hβ0, zero_smul, sub_zero] at hw0
            exact hw0
          exact hYB (sub_eq_zero.mp hYB0)
    let γ : ℝ → E := fun θ ↦ Real.cos θ • u + Real.sin θ • v
    have hγ_sph : ∀ θ : ℝ, γ θ ∈ sphere (0 : E) 1 := fun θ ↦
      mem_sphere_zero_iff_norm.mpr
        (norm_cos_smul_add_sin_smul_of_norm_eq zero_le_one hu_norm hv_norm huv θ)
    let V : Finset E := hP.extremePoints_finite.toFinset
    have hV_coe : (V : Set E) = (K : Set E).extremePoints ℝ := Set.Finite.coe_toFinset _
    have hex_θA : ∀ X ∈ V.erase A_m, ∃ θX > 0, ∀ θ ∈ Ioo (0 : ℝ) θX,
        inner ℝ X (γ θ) < inner ℝ A_m (γ θ) := by
      intro X hX
      obtain ⟨hXA, hXV⟩ := Finset.mem_erase.mp hX
      have hXK : X ∈ (K : Set E) := (hV_coe ▸ Finset.mem_coe.mpr hXV).1
      rcases hstrict_pos X hXK hXA with hlt_u | ⟨heq_u, hlt_v⟩
      · have hcont : Continuous fun θ : ℝ ↦ inner ℝ (X - A_m) (γ θ) := by dsimp [γ]; fun_prop
        have h0 : inner ℝ (X - A_m) (γ 0) < 0 := by simpa [γ] using hlt_u
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0))
          (-inner ℝ (X - A_m) (γ 0) / 2) (by linarith)
        refine ⟨δ, hδ, fun θ hθ ↦ ?_⟩
        have h1 := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hθ.1]; exact hθ.2)
        rw [Real.dist_eq] at h1
        have hneg : inner ℝ (X - A_m) (γ θ) < 0 := by linarith [(abs_lt.mp h1).2]
        rw [inner_sub_left] at hneg; linarith
      · refine ⟨Real.pi / 2, by positivity, fun θ hθ ↦ ?_⟩
        have hsin : 0 < Real.sin θ :=
          Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
        have hneg : inner ℝ (X - A_m) (γ θ) < 0 := by
          dsimp [γ]
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
            heq_u, mul_zero, zero_add]
          exact mul_neg_of_pos_of_neg hsin hlt_v
        rw [inner_sub_left] at hneg; linarith
    have hex_θB : ∀ Y ∈ V.erase B_m, ∃ θY > 0, ∀ θ ∈ Ioo (0 : ℝ) θY,
        inner ℝ Y (-γ θ) < inner ℝ B_m (-γ θ) := by
      intro Y hY
      obtain ⟨hYB, hYV⟩ := Finset.mem_erase.mp hY
      have hYK : Y ∈ (K : Set E) := (hV_coe ▸ Finset.mem_coe.mpr hYV).1
      rcases hstrict_neg Y hYK hYB with hlt_u | ⟨heq_u, hlt_v⟩
      · have hcont : Continuous fun θ : ℝ ↦ inner ℝ (Y - B_m) (-γ θ) := by dsimp [γ]; fun_prop
        have h0 : inner ℝ (Y - B_m) (-γ 0) < 0 := by simpa [γ] using hlt_u
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0))
          (-inner ℝ (Y - B_m) (-γ 0) / 2) (by linarith)
        refine ⟨δ, hδ, fun θ hθ ↦ ?_⟩
        have h1 := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hθ.1]; exact hθ.2)
        rw [Real.dist_eq] at h1
        have hneg : inner ℝ (Y - B_m) (-γ θ) < 0 := by linarith [(abs_lt.mp h1).2]
        rw [inner_sub_left] at hneg; linarith
      · refine ⟨Real.pi / 2, by positivity, fun θ hθ ↦ ?_⟩
        have hsin : 0 < Real.sin θ :=
          Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
        have hneg : inner ℝ (Y - B_m) (-γ θ) < 0 := by
          dsimp [γ]
          have hneg_γ : -(Real.cos θ • u + Real.sin θ • v) =
              Real.cos θ • (-u) + Real.sin θ • (-v) := by module
          rw [hneg_γ, inner_add_right, real_inner_smul_right, real_inner_smul_right,
            heq_u, mul_zero, zero_add]
          exact mul_neg_of_pos_of_neg hsin hlt_v
        rw [inner_sub_left] at hneg; linarith
    choose θA hθA_pos hθA_lt using hex_θA
    choose θB hθB_pos hθB_lt using hex_θB
    have hθ_all : ∃ θ₀ > 0, ∀ θ ∈ Ioo (0 : ℝ) θ₀,
        Convex.supportFaceSet (K : Set E) (γ θ) = {A_m} ∧
        Convex.supportFaceSet (K : Set E) (-γ θ) = {B_m} := by
      have hA_sub : ∀ S : Finset E, S ⊆ V.erase A_m →
          ∃ θ₁ > 0, ∀ θ ∈ Ioo (0 : ℝ) θ₁, ∀ X ∈ S, inner ℝ X (γ θ) < inner ℝ A_m (γ θ) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; exact ⟨1, zero_lt_one, fun _ _ _ hX ↦ by simp at hX⟩
        | @insert a S _ ih =>
          intro hS_sub
          obtain ⟨θ₁, hθ₁, hS⟩ := ih (fun X hX ↦ hS_sub (Finset.mem_insert_of_mem hX))
          have ha_mem : a ∈ V.erase A_m := hS_sub (Finset.mem_insert_self a S)
          refine ⟨min θ₁ (θA a ha_mem), lt_min hθ₁ (hθA_pos a ha_mem), fun θ hθ X hX ↦ ?_⟩
          rcases Finset.mem_insert.mp hX with rfl | hXS
          · exact hθA_lt X ha_mem θ ⟨hθ.1, hθ.2.trans_le (min_le_right _ _)⟩
          · exact hS θ ⟨hθ.1, hθ.2.trans_le (min_le_left _ _)⟩ X hXS
      have hB_sub : ∀ S : Finset E, S ⊆ V.erase B_m →
          ∃ θ₂ > 0, ∀ θ ∈ Ioo (0 : ℝ) θ₂, ∀ Y ∈ S, inner ℝ Y (-γ θ) < inner ℝ B_m (-γ θ) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; exact ⟨1, zero_lt_one, fun _ _ _ hY ↦ by simp at hY⟩
        | @insert b S _ ih =>
          intro hS_sub
          obtain ⟨θ₂, hθ₂, hS⟩ := ih (fun Y hY ↦ hS_sub (Finset.mem_insert_of_mem hY))
          have hb_mem : b ∈ V.erase B_m := hS_sub (Finset.mem_insert_self b S)
          refine ⟨min θ₂ (θB b hb_mem), lt_min hθ₂ (hθB_pos b hb_mem), fun θ hθ Y hY ↦ ?_⟩
          rcases Finset.mem_insert.mp hY with rfl | hYS
          · exact hθB_lt Y hb_mem θ ⟨hθ.1, hθ.2.trans_le (min_le_right _ _)⟩
          · exact hS θ ⟨hθ.1, hθ.2.trans_le (min_le_left _ _)⟩ Y hYS
      obtain ⟨θ₁, hθ₁, h1⟩ := hA_sub (V.erase A_m) Finset.Subset.rfl
      obtain ⟨θ₂, hθ₂, h2⟩ := hB_sub (V.erase B_m) Finset.Subset.rfl
      refine ⟨min θ₁ θ₂, lt_min hθ₁ hθ₂, fun θ hθ ↦ ⟨?_, ?_⟩⟩
      · refine supportFaceSet_eq_singleton_of_extremePoints_lt hP hA_supp.1 fun X hX hXA ↦ ?_
        exact h1 θ ⟨hθ.1, hθ.2.trans_le (min_le_left _ _)⟩ X
          (Finset.mem_erase.mpr ⟨hXA, hP.extremePoints_finite.mem_toFinset.mpr hX⟩)
      · refine supportFaceSet_eq_singleton_of_extremePoints_lt hP hB_supp.1 fun Y hY hYB ↦ ?_
        exact h2 θ ⟨hθ.1, hθ.2.trans_le (min_le_right _ _)⟩ Y
          (Finset.mem_erase.mpr ⟨hYB, hP.extremePoints_finite.mem_toFinset.mpr hY⟩)
    obtain ⟨θ₀, hθ₀_pos, hθ₀_faces⟩ := hθ_all
    let θ_seq : ℕ → ℝ := fun k ↦ min (θ₀ / 2) ((1 : ℝ) / (k + 1))
    have hθ_seq_mem : ∀ k, θ_seq k ∈ Ioo (0 : ℝ) θ₀ := fun k ↦
      ⟨lt_min (half_pos hθ₀_pos) (by positivity),
       (min_le_left _ _).trans_lt (half_lt_self hθ₀_pos)⟩
    have hθ_seq_lim : Tendsto θ_seq atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (hθ_seq_mem k).1]
      refine (min_le_right _ _).trans_lt ?_
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr hk))
      linarith
    have hγ_cont : Continuous γ := by dsimp [γ]; fun_prop
    have hu_seq_lim : Tendsto (fun k ↦ γ (θ_seq k)) atTop (nhds u) := by
      have h1 : Tendsto (fun k ↦ γ (θ_seq k)) atTop (nhds (γ 0)) :=
        (hγ_cont.continuousAt (x := 0)).tendsto.comp hθ_seq_lim
      simpa [γ] using h1
    refine ⟨fun k ↦ γ (θ_seq k), fun k ↦ ?_, hu_seq_lim, ?_⟩
    · obtain ⟨hA_k, hB_k⟩ := hθ₀_faces (θ_seq k) (hθ_seq_mem k)
      exact mem_polytopeWidthRegSet_iff.mpr
        ⟨hγ_sph (θ_seq k), hA_k ▸ Set.subsingleton_singleton, hB_k ▸ Set.subsingleton_singleton⟩
    · have hp_eq_seq : ∀ k, localWidthLip K (γ (θ_seq k)) =
          Real.sqrt (supportSlabDiam K u ^ 2 - dirWidth K (γ (θ_seq k)) ^ 2) := by
        intro k
        obtain ⟨hA_k, hB_k⟩ := hθ₀_faces (θ_seq k) (hθ_seq_mem k)
        rw [localWidthLip_eq_of_singleton K hA_k hB_k, hAB_eq]
      simp only [hp_eq_seq]
      rw [localWidthLip_def]
      have hw_lim := ((continuous_dirWidth K).continuousAt (x := u)).tendsto.comp hu_seq_lim
      exact (tendsto_const_nhds.sub (hw_lim.pow 2)).sqrt

lemma finite_slerp_mem_submodule_rc {u v : sphere (0 : E) 1}
    (huv : 0 ≤ inner ℝ (u : E) (v : E)) {M : Submodule ℝ E} (huM : (u : E) ∉ M) :
    {t ∈ Icc (0 : ℝ) 1 | (Metric.slerp u v t : E) ∈ M}.Finite := by
  have hneg : u ≠ -v := by
    intro h
    have h1 := (Metric.inner_unitSphere_eq_neg_one_iff u v).2 h
    linarith
  refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ ?_
  by_contra hne
  set θ := Real.arccos (inner ℝ (u : E) (v : E))
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθ_pi2 : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 huv
  have hθ_ne : θ ≠ 0 := by
    intro hθz
    have huv1 : (u : E) = (v : E) := by
      have hc : inner ℝ (u : E) (v : E) = 1 := by
        have habs := abs_le.mp (abs_real_inner_le_norm (u : E) (v : E))
        have hu1 : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
        have hv1 : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
        rw [hu1, hv1, mul_one] at habs
        have := congrArg Real.cos hθz
        rwa [Real.cos_arccos (by linarith [habs.1]) (by linarith [habs.2]),
          Real.cos_zero] at this
      have hsq : ‖(u : E) - (v : E)‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.1 u.2, mem_sphere_zero_iff_norm.1 v.2, hc]
        ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    have hst₁ := ht₁.2
    have huv_sub : u = v := Subtype.ext huv1
    rw [huv_sub, Metric.slerp_self] at hst₁
    exact huM (huv1 ▸ hst₁)
  have hθ_lt_pi : θ < Real.pi := by linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθ0 (Ne.symm hθ_ne)) hθ_lt_pi
  have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
  have h1 := ht₁.2
  have h2 := ht₂.2
  rw [Metric.coe_slerp_of_ne_neg hneg t₁, Metric.slerpCoeff₀_eq_sin_div hθ_ne,
    Metric.slerpCoeff₁_eq_sin_div hθ_ne] at h1
  rw [Metric.coe_slerp_of_ne_neg hneg t₂, Metric.slerpCoeff₀_eq_sin_div hθ_ne,
    Metric.slerpCoeff₁_eq_sin_div hθ_ne] at h2
  let c₁ := Real.sin ((1 - t₁) * θ) / Real.sin θ
  let d₁ := Real.sin (t₁ * θ) / Real.sin θ
  let c₂ := Real.sin ((1 - t₂) * θ) / Real.sin θ
  let d₂ := Real.sin (t₂ * θ) / Real.sin θ
  have hlin : (c₁ * d₂ - c₂ * d₁) • (u : E) ∈ M := by
    have heq : (c₁ * d₂ - c₂ * d₁) • (u : E) =
        d₂ • (c₁ • (u : E) + d₁ • (v : E)) - d₁ • (c₂ • (u : E) + d₂ • (v : E)) := by module
    rw [heq]
    exact M.sub_mem (M.smul_mem d₂ h1) (M.smul_mem d₁ h2)
  have hdet_ne : c₁ * d₂ - c₂ * d₁ ≠ 0 := by
    have htrig : Real.sin ((1 - t₁) * θ) * Real.sin (t₂ * θ) -
        Real.sin ((1 - t₂) * θ) * Real.sin (t₁ * θ) =
        Real.sin θ * Real.sin ((t₂ - t₁) * θ) := by
      rw [show (1 - t₁) * θ = θ - t₁ * θ by ring, show (1 - t₂) * θ = θ - t₂ * θ by ring,
        show (t₂ - t₁) * θ = t₂ * θ - t₁ * θ by ring, Real.sin_sub, Real.sin_sub, Real.sin_sub]
      ring
    have hdet_eq : c₁ * d₂ - c₂ * d₁ = Real.sin ((t₂ - t₁) * θ) / Real.sin θ := by
      dsimp [c₁, d₁, c₂, d₂]
      rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, htrig, mul_div_mul_left _ _ hsin_ne]
    rw [hdet_eq, div_ne_zero_iff]
    refine ⟨?_, hsin_ne⟩
    have habs_lt : |(t₂ - t₁) * θ| < Real.pi := by
      rw [abs_mul, abs_of_nonneg hθ0]
      have h1 : |t₂ - t₁| ≤ 1 :=
        abs_sub_le_iff.2 ⟨by linarith [ht₂.1.2, ht₁.1.1], by linarith [ht₁.1.2, ht₂.1.1]⟩
      calc |t₂ - t₁| * θ ≤ 1 * θ := mul_le_mul_of_nonneg_right h1 hθ0
        _ < Real.pi := by simpa [one_mul] using hθ_lt_pi
    have harg_ne : (t₂ - t₁) * θ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (Ne.symm hne)) hθ_ne
    intro hsin0
    exact harg_ne (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [abs_lt.mp habs_lt])
      (abs_lt.mp habs_lt).2 |>.mp hsin0)
  exact huM (by
    have := M.smul_mem (c₁ * d₂ - c₂ * d₁)⁻¹ hlin
    rwa [smul_smul, inv_mul_cancel₀ hdet_ne, one_smul] at this)

lemma eventually_supportFaceSet_eq_singleton_rc {K : ConvexBody E}
    (hP : Convex.IsPolytope (K : Set E)) {u A : E}
    (hA : Convex.supportFaceSet (K : Set E) u = {A}) :
    ∀ᶠ v in nhds u, Convex.supportFaceSet (K : Set E) v = {A} := by
  classical
  have hA_mem : A ∈ Convex.supportFaceSet (K : Set E) u := by rw [hA]; exact mem_singleton A
  have hAK : A ∈ (K : Set E) := hA_mem.1
  let V : Finset E := hP.extremePoints_finite.toFinset
  have hV_coe : (V : Set E) = (K : Set E).extremePoints ℝ := Set.Finite.coe_toFinset _
  let V' : Finset E := V.erase A
  let U : Set E := {v : E | ∀ x ∈ V', inner ℝ x v < inner ℝ A v}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ x ∈ V', {v : E | inner ℝ x v < inner ℝ A v} := by ext v; simp [U]
    rw [heq]
    exact isOpen_biInter_finset fun x _ ↦
      isOpen_lt (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  have huU : u ∈ U := by
    intro x hx
    obtain ⟨hx_ne, hxV⟩ := Finset.mem_erase.mp hx
    have hxK : x ∈ (K : Set E) := (hV_coe ▸ Finset.mem_coe.mpr hxV).1
    have hx_not : x ∉ Convex.supportFaceSet (K : Set E) u := by rw [hA]; exact hx_ne
    refine lt_of_le_of_ne (hA_mem.2 x hxK) fun heq ↦ hx_not ⟨hxK, fun y hyK ↦ ?_⟩
    rw [heq]; exact hA_mem.2 y hyK
  filter_upwards [hU_open.mem_nhds huU] with v hvU
  refine supportFaceSet_eq_singleton_of_extremePoints_lt hP hAK fun x hx_ext hxA ↦ ?_
  exact hvU x (Finset.mem_erase.mpr ⟨hxA, hP.extremePoints_finite.mem_toFinset.mpr hx_ext⟩)

lemma exists_local_dirWidth_lip_of_isPolytope [FiniteDimensional ℝ E]
    {K : ConvexBody E} (hP : Convex.IsPolytope (K : Set E))
    {u : E} (hu : u ∈ sphere (0 : E) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w' ∈ sphere (0 : E) 1, ∀ w'' ∈ sphere (0 : E) 1,
      ‖w' - u‖ < δ → ‖w'' - u‖ < δ →
        |dirWidth K w' - dirWidth K w''| ≤
          (localWidthLip K u + ε) * Metric.projSphereDist w' w'' := by
  have husc := upperSemicontinuousOn_localWidthLip K u hu (localWidthLip K u + ε / 2) (by linarith)
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp husc)
  let C_pi : ℝ := Real.pi / (2 * Real.sqrt 2) + 1
  have hC_pos : 0 < C_pi := by positivity
  let δ : ℝ := min (δ₀ / (8 * C_pi)) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hfin_edges : {F : Set E | Convex.IsEdge (K : Set E) F}.Finite :=
    hP.finite_faces.subset fun _ h ↦ h.1
  let EdgeIdx := {F : Set E // Convex.IsEdge (K : Set E) F}
  have : Finite EdgeIdx := hfin_edges.to_subtype
  let M : EdgeIdx → Submodule ℝ E := fun F ↦ (vectorSpan ℝ F.1)ᗮ
  let H : Set E := ⋃ F : EdgeIdx, (M F : Set E)
  refine ⟨δ, hδ, fun w' hw' w'' hw'' dw' dw'' ↦ ?_⟩
  have hreg_pair : ∀ {a b : E} (ha_reg : a ∈ sphere (0 : E) 1 \ H) (hb_sph : b ∈ sphere (0 : E) 1),
      ‖a - u‖ < δ → ‖b - u‖ < δ →
      |dirWidth K a - dirWidth K b| ≤ (localWidthLip K u + ε) * Metric.projSphereDist a b := by
    intro a b ha_reg hb_sph da db
    let ua : sphere (0 : E) 1 := ⟨a, ha_reg.1⟩
    let vb : sphere (0 : E) 1 := ⟨b, hb_sph⟩
    have hab_nn : 0 ≤ inner ℝ a b := by
      have hdiff_ab : ‖a - b‖ < 1 / 2 := by
        calc ‖a - b‖ = ‖(a - u) - (b - u)‖ := by abel_nf
          _ ≤ ‖a - u‖ + ‖b - u‖ := norm_sub_le _ _
          _ < δ + δ := add_lt_add da db
          _ ≤ 1 / 4 + 1 / 4 := add_le_add (min_le_right _ _) (min_le_right _ _)
          _ = 1 / 2 := by norm_num
      have hsq : ‖a - b‖ ^ 2 < 1 := by nlinarith [norm_nonneg (a - b)]
      rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp ha_reg.1,
        mem_sphere_zero_iff_norm.mp hb_sph] at hsq
      linarith
    have hneg_ab : ua ≠ -vb := by
      intro h
      have h1 := (Metric.inner_unitSphere_eq_neg_one_iff ua vb).2 h
      linarith
    let F_exc : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | (Metric.slerp ua vb t : E) ∈ H}
    have hF_fin : F_exc.Finite := by
      have heq : F_exc = ⋃ F : EdgeIdx, {t ∈ Icc (0 : ℝ) 1 | (Metric.slerp ua vb t : E) ∈ M F} := by
        ext t; simp [F_exc, H]
      rw [heq]
      refine Set.finite_iUnion fun F ↦ finite_slerp_mem_submodule_rc hab_nn fun haM ↦ ha_reg.2 ?_
      exact mem_iUnion.mpr ⟨F, haM⟩
    have himg : ((fun t : ℝ ↦ (Metric.slerp ua vb t : E)) '' Icc 0 1) ⊆ sphere (0 : E) 1 := by
      rintro _ ⟨t, _, rfl⟩; exact (Metric.slerp ua vb t).2
    refine Metric.abs_sub_le_mul_projSphereDist_of_slerp_local_bound (u := ua) (v := vb) hab_nn
      ((continuous_dirWidth K).continuousOn.mono himg) hF_fin
      (by linarith [localWidthLip_nonneg K u]) ?_
    intro t ht η hη
    have ht_notH : (Metric.slerp ua vb t : E) ∉ H := fun htH ↦ ht.2 ⟨ht.1, htH⟩
    have ht_reg : (Metric.slerp ua vb t : E) ∈ polytopeWidthRegSet K :=
      sphere_sdiff_iUnion_edges_subset_polytopeWidthRegSet hP ⟨(Metric.slerp ua vb t).2, ht_notH⟩
    have ht_near_u : ‖(Metric.slerp ua vb t : E) - u‖ < δ₀ := by
      have hpdist_ab : Metric.projSphereDist a b < δ₀ / 4 := by
        have h1 := Metric.projSphereDist_le_pi_div_two_sqrt_two_mul_norm_sub ha_reg.1 hb_sph
        have hpi : Real.pi / (2 * Real.sqrt 2) ≤ C_pi := by dsimp [C_pi]; linarith
        have hnorm_lt : ‖a - b‖ < δ₀ / (4 * C_pi) := by
          calc ‖a - b‖ = ‖(a - u) - (b - u)‖ := by abel_nf
            _ ≤ ‖a - u‖ + ‖b - u‖ := norm_sub_le _ _
            _ < δ + δ := add_lt_add da db
            _ ≤ δ₀ / (8 * C_pi) + δ₀ / (8 * C_pi) := add_le_add (min_le_left _ _) (min_le_left _ _)
            _ = δ₀ / (4 * C_pi) := by ring_nf
        calc Metric.projSphereDist a b
            ≤ (Real.pi / (2 * Real.sqrt 2)) * ‖a - b‖ := h1
          _ ≤ C_pi * ‖a - b‖ := mul_le_mul_of_nonneg_right hpi (norm_nonneg _)
          _ < C_pi * (δ₀ / (4 * C_pi)) := mul_lt_mul_of_pos_left hnorm_lt hC_pos
          _ = δ₀ / 4 := by field_simp [hC_pos.ne']
      have hinner_st : 0 ≤ inner ℝ (Metric.slerp ua vb t : E) a := by
        have h1 := Metric.inner_slerp_left hneg_ab t
        have hθ0 : 0 ≤ Real.arccos (inner ℝ a b) := Real.arccos_nonneg _
        have hθ_pi2 : Real.arccos (inner ℝ a b) ≤ Real.pi / 2 :=
          Real.arccos_le_pi_div_two.2 hab_nn
        have hle_pi2 : t * Real.arccos (inner ℝ a b) ≤ Real.pi / 2 :=
          (mul_le_of_le_one_left hθ0 ht.1.2).trans hθ_pi2
        have hge_0 : 0 ≤ t * Real.arccos (inner ℝ (ua : E) (vb : E)) :=
          mul_nonneg ht.1.1 (Real.arccos_nonneg _)
        change 0 ≤ inner ℝ (Metric.slerp ua vb t : E) (ua : E)
        rw [h1]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle_pi2⟩
      have hnorm_st : ‖(Metric.slerp ua vb t : E) - a‖ ≤
          Metric.projSphereDist (Metric.slerp ua vb t : E) a :=
        Metric.norm_sub_le_projSphereDist_of_inner_nonneg
          (Metric.slerp ua vb t).2 ha_reg.1 hinner_st
      have hpdist_st : Metric.projSphereDist (Metric.slerp ua vb t : E) a ≤
          Metric.projSphereDist a b := by
        have h0 : (ua : E) = (Metric.slerp ua vb 0 : E) := by simp
        change Metric.projSphereDist (Metric.slerp ua vb t : E) (ua : E) ≤ _
        rw [h0, Metric.projSphereDist_slerp hab_nn ht.1 ⟨le_rfl, zero_le_one⟩, sub_zero,
          abs_of_nonneg ht.1.1]
        exact mul_le_of_le_one_left (Metric.projSphereDist_nonneg _ _) ht.1.2
      calc ‖(Metric.slerp ua vb t : E) - u‖
          = ‖((Metric.slerp ua vb t : E) - a) + (a - u)‖ := by abel_nf
        _ ≤ ‖(Metric.slerp ua vb t : E) - a‖ + ‖a - u‖ := norm_add_le _ _
        _ < δ₀ / 4 + δ₀ / 8 := add_lt_add (hnorm_st.trans_lt (hpdist_st.trans_lt hpdist_ab))
            (da.trans_le ((min_le_left _ _).trans (by
              have hC1 : 1 ≤ C_pi := by
                dsimp [C_pi]
                linarith [div_nonneg Real.pi_pos.le (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)]
              exact div_le_div_of_nonneg_left hδ₀.le (by positivity) (by linarith))))
        _ < δ₀ := by linarith
    have hp_lt : localWidthLip K (Metric.slerp ua vb t : E) < localWidthLip K u + ε / 2 :=
      hball₀ (by rw [dist_eq_norm]; exact ht_near_u) (Metric.slerp ua vb t).2
    obtain ⟨_, hw_pos_sub, hw_neg_sub⟩ := mem_polytopeWidthRegSet_iff.mp ht_reg
    obtain ⟨A, hA_mem⟩ :=
      Convex.supportFaceSet_nonempty K.isCompact K.nonempty (Metric.slerp ua vb t : E)
    obtain ⟨B, hB_mem⟩ :=
      Convex.supportFaceSet_nonempty K.isCompact K.nonempty (-(Metric.slerp ua vb t : E))
    have hA : Convex.supportFaceSet (K : Set E) (Metric.slerp ua vb t : E) = {A} :=
      Subset.antisymm (fun x hx ↦ mem_singleton_iff.mpr (@hw_pos_sub x hx A hA_mem))
        (singleton_subset_iff.mpr hA_mem)
    have hB : Convex.supportFaceSet (K : Set E) (-(Metric.slerp ua vb t : E)) = {B} :=
      Subset.antisymm (fun x hx ↦ mem_singleton_iff.mpr (@hw_neg_sub x hx B hB_mem))
        (singleton_subset_iff.mpr hB_mem)
    let w_t : E := (Metric.slerp ua vb t : E)
    have hw_t_norm : ‖w_t‖ = 1 := mem_sphere_zero_iff_norm.mp (Metric.slerp ua vb t).2
    have hA_supp : inner ℝ A w_t = K.innerSupportFun w_t :=
      ((Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun K w_t A).mp hA_mem).2
    have hB_supp : inner ℝ B (-w_t) = K.innerSupportFun (-w_t) :=
      ((Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun K (-w_t) B).mp hB_mem).2
    have hw_eq : dirWidth K w_t = inner ℝ (A - B) w_t := by
      rw [dirWidth_def, K.innerWidth_def, inner_sub_left, hA_supp, ← hB_supp, inner_neg_right]
      ring
    let c_t : ℝ := dirWidth K w_t
    let z_t : E := (A - B) - c_t • w_t
    have hzu_t : inner ℝ z_t w_t = 0 := by
      dsimp [z_t, c_t]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hw_t_norm, hw_eq]; ring
    have hdecomp_t : z_t + c_t • w_t = A - B := sub_add_cancel (A - B) (c_t • w_t)
    have hpyth_t : ‖A - B‖ ^ 2 = ‖z_t‖ ^ 2 + dirWidth K w_t ^ 2 := by
      have horth : inner ℝ z_t (c_t • w_t) = 0 := by rw [real_inner_smul_right, hzu_t, mul_zero]
      rw [← hdecomp_t, norm_add_sq_real, horth, norm_smul,
        Real.norm_of_nonneg (dirWidth_nonneg K w_t), hw_t_norm, mul_one]
      ring
    have hz_eq_t : ‖z_t‖ = localWidthLip K w_t := by
      rw [localWidthLip_eq_of_singleton K hA hB, hpyth_t, add_sub_cancel_right,
        Real.sqrt_sq (norm_nonneg z_t)]
    have hevA := eventually_supportFaceSet_eq_singleton_rc hP hA
    have hevB : ∀ᶠ y in nhds w_t, Convex.supportFaceSet (K : Set E) (-y) = {B} :=
      continuous_neg.continuousAt.eventually (eventually_supportFaceSet_eq_singleton_rc hP hB)
    have hw_near : ∀ᶠ y in nhds w_t, dirWidth K y = inner ℝ (A - B) y := by
      filter_upwards [hevA, hevB] with y hyA hyB
      have hAy : inner ℝ A y = K.innerSupportFun y :=
        ((Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun K y A).mp
          (hyA ▸ mem_singleton A)).2
      have hBy : inner ℝ B (-y) = K.innerSupportFun (-y) :=
        ((Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun K (-y) B).mp
          (hyB ▸ mem_singleton B)).2
      rw [dirWidth_def, K.innerWidth_def, inner_sub_left, hAy, ← hBy, inner_neg_right]
      ring
    have hev_p1 : ∀ᶠ p : E × E in nhds (w_t, w_t), dirWidth K p.1 = inner ℝ (A - B) p.1 :=
      (continuous_fst.continuousAt (x := (w_t, w_t))).tendsto.eventually hw_near
    have hev_p2 : ∀ᶠ p : E × E in nhds (w_t, w_t), dirWidth K p.2 = inner ℝ (A - B) p.2 :=
      (continuous_snd.continuousAt (x := (w_t, w_t))).tendsto.eventually hw_near
    have hdiff_t : ∀ᶠ p : E × E in nhdsWithin (w_t, w_t) (sphere (0 : E) 1 ×ˢ sphere (0 : E) 1),
        |dirWidth K p.1 - dirWidth K p.2| ≤
          (1 : ℝ) * 1 * |inner ℝ (z_t + c_t • w_t) (p.1 - p.2)| := by
      filter_upwards [nhdsWithin_le_nhds (hev_p1.and hev_p2)] with p hp
      rw [hp.1, hp.2, hdecomp_t, ← inner_sub_right, one_mul, one_mul]
    obtain ⟨δ_t, hδ_t, hlip_t⟩ := local_projSphereDist_bound_of_ortho_decomp
      continuousWithinAt_const (fun _ _ ↦ zero_le_one) hdiff_t η hη
    obtain ⟨δ_s, hδ_s, hball_s⟩ := Metric.continuousAt_iff.mp
      (Metric.continuousAt_coe_slerp hneg_ab t) δ_t hδ_t
    refine ⟨δ_s, hδ_s, fun t' ht' t'' ht'' d1 d2 ↦ ?_⟩
    have hw1 : ‖(Metric.slerp ua vb t' : E) - w_t‖ < δ_t := by
      have hd1 : dist (ua, vb, t') (ua, vb, t) < δ_s := by
        simpa [Prod.dist_eq, Real.dist_eq] using d1
      simpa [dist_eq_norm, w_t] using hball_s hd1
    have hw2 : ‖(Metric.slerp ua vb t'' : E) - w_t‖ < δ_t := by
      have hd2 : dist (ua, vb, t'') (ua, vb, t) < δ_s := by
        simpa [Prod.dist_eq, Real.dist_eq] using d2
      simpa [dist_eq_norm, w_t] using hball_s hd2
    refine (hlip_t (Metric.slerp ua vb t' : E) (Metric.slerp ua vb t').2
      (Metric.slerp ua vb t'' : E) (Metric.slerp ua vb t'').2 hw1 hw2).trans ?_
    rw [one_pow, one_mul, hz_eq_t]
    exact mul_le_mul_of_nonneg_right (by linarith) (Metric.projSphereDist_nonneg _ _)
  have hex_a : ∀ k : ℕ, ∃ a ∈ sphere (0 : E) 1 \ H,
      ‖a - w'‖ < min (δ - ‖w' - u‖) ((1 : ℝ) / ((k : ℝ) + 1)) := by
    intro k
    have hpos : (0 : ℝ) < min (δ - ‖w' - u‖) (1 / ((k : ℝ) + 1)) :=
      lt_min (sub_pos.mpr dw') (by positivity)
    exact exists_mem_sphere_sdiff_edges_close hP hw' hpos
  choose a ha_reg ha_dist using hex_a
  have ha_tend : Tendsto a atTop (nhds w') := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_eq_norm]
    refine (ha_dist k).trans_le ((min_le_right _ _).trans ?_)
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 < (k : ℝ) * η := (div_lt_iff₀ hη).mp (hN.trans_le (Nat.cast_le.mpr hk))
    linarith
  have ha_near_u : ∀ k, ‖a k - u‖ < δ := fun k ↦ by
    calc ‖a k - u‖ = ‖(a k - w') + (w' - u)‖ := by abel_nf
      _ ≤ ‖a k - w'‖ + ‖w' - u‖ := norm_add_le _ _
      _ < (δ - ‖w' - u‖) + ‖w' - u‖ :=
          add_lt_add_left ((ha_dist k).trans_le (min_le_left _ _)) _
      _ = δ := sub_add_cancel _ _
  have hlhs : Tendsto (fun k ↦ |dirWidth K (a k) - dirWidth K w''|) atTop
      (nhds |dirWidth K w' - dirWidth K w''|) :=
    ((((continuous_dirWidth K).continuousAt (x := w')).tendsto.comp ha_tend).sub
      tendsto_const_nhds).abs
  have hrhs : Tendsto (fun k ↦ (localWidthLip K u + ε) * Metric.projSphereDist (a k) w'') atTop
      (nhds ((localWidthLip K u + ε) * Metric.projSphereDist w' w'')) := by
    refine tendsto_const_nhds.mul ?_
    have hpair : Tendsto (fun k ↦ (a k, w'')) atTop (nhds (w', w'')) := by
      rw [nhds_prod_eq]; exact ha_tend.prodMk tendsto_const_nhds
    exact (Metric.continuous_projSphereDist.continuousAt (x := (w', w''))).tendsto.comp hpair
  exact le_of_tendsto_of_tendsto hlhs hrhs
    (Eventually.of_forall fun k ↦ hreg_pair (ha_reg k) hw'' (ha_near_u k) dw'')

end WidthRefinement

end Papers.arxiv_2406_12537
