module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faezeh Khodabandehlou, Christian Maes,
   Karel Netočný, "Affine relationships between steady currents", arXiv:2412.05019 (v2),
   https://arxiv.org/abs/2412.05019, DOI: https://doi.org/10.1088/1751-8121/adc8ea. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05019.AffineCurrents

/-!
# Mutual Linearity of Steady Currents and Quasipotential Representation

Formalizes Section 5 (`\label{mut}`, lines 651–709) of `arXiv:2412.05019v2` under standard Lean
axioms: the single-edge current-current susceptibility $\lambda^0(ab, (x,y))$, the stationary
distribution shift and mutual linearity of steady currents upon adding a single undirected edge,
the Poisson-equation quasipotential representation $V^0_{xy}(b) - V^0_{xy}(a) = \lambda^0(ab,
(x,y))$, and the multi-edge affine current relation.

## Main declarations

- `edgeSusceptibility`, `edgeSusceptibility_def`, `edgeSusceptibility_apply`,
  `edgeSusceptibility_antisymm_edge`, `edgeSusceptibility_antisymm_current`,
  `two_mul_channelSusceptibility_unit_eq_edgeSusceptibility`
- `stationaryDist_single_edge_eq`, `mutual_linearity_single_edge`
- `instantaneousCurrent`, `sum_instantaneousCurrent_mul_stationaryDist`, `IsQuasipotential`
- `forwardGenerator_mfpt_diff_eq_indicator_sub`, `quasipotential_diff_eq_edgeSusceptibility`,
  `mutual_linearity_quasipotential`
- `mutual_linearity_multi_edge`

## Source correspondence

`current_main.tex` (`arXiv:2412.05019v2`):
- Section 5: `stationaryDist_single_edge_eq`,
  `mutual_linearity_single_edge`, `edgeSusceptibility`,
  `instantaneousCurrent` (Eq. (5.6)), `IsQuasipotential` (Eq. (5.5)),
  `forwardGenerator_mfpt_diff_eq_indicator_sub`, `quasipotential_diff_eq_edgeSusceptibility`,
  `mutual_linearity_quasipotential`, and `mutual_linearity_multi_edge`
  (paragraph following Eq. (5.7)).

## Formalization Notes

In Section 5 (Eq. (5.7), line 702), the intermediate display writes
$V^0_{xy}(a) - V^0_{xy}(b) = \dots = \lambda^0(ab, (x, y))$ with the left-hand sign inverted,
whereas Eq. (5.4) states the true relation
$j(x, y) = j^0(x, y) + (V^0_{xy}(b) - V^0_{xy}(a))\,j(a, b)$; see
`README.md#formalization-notes`.
-/

public section

open scoped BigOperators
open Finset ProbabilityTheory

namespace Papers.arxiv_2412_05019

/-! ### 1. Single-Edge Current-Current Susceptibility -/

section EdgeSusceptibility

variable {V : Type*}

/-- Single-edge current-current susceptibility $\lambda^0(ab, (x,y))$ of the unperturbed
single-graph process, measuring the linear response of steady current
$j(x, y)$ to the current $j(a, b)$ carried by an added undirected edge $\{a, b\}$. -/
@[expose] def edgeSusceptibility
    (k₀ : V → V → ℝ) (ρ₀ : V → ℝ) (τ₀ : V → V → ℝ) (a b x y : V) : ℝ :=
  k₀ x y * ρ₀ x * (τ₀ a x - τ₀ b x) - k₀ y x * ρ₀ y * (τ₀ a y - τ₀ b y)

theorem edgeSusceptibility_def (k₀ : V → V → ℝ) (ρ₀ : V → ℝ) (τ₀ : V → V → ℝ) (a b x y : V) :
    edgeSusceptibility k₀ ρ₀ τ₀ a b x y =
      k₀ x y * ρ₀ x * (τ₀ a x - τ₀ b x) - k₀ y x * ρ₀ y * (τ₀ a y - τ₀ b y) := rfl

@[simp, grind =]
theorem edgeSusceptibility_apply (k₀ : V → V → ℝ) (ρ₀ : V → ℝ) (τ₀ : V → V → ℝ) (a b x y : V) :
    edgeSusceptibility k₀ ρ₀ τ₀ a b x y =
      k₀ x y * ρ₀ x * (τ₀ a x - τ₀ b x) - k₀ y x * ρ₀ y * (τ₀ a y - τ₀ b y) := rfl

theorem edgeSusceptibility_antisymm_edge (k₀ : V → V → ℝ) (ρ₀ : V → ℝ) (τ₀ : V → V → ℝ)
    (a b x y : V) :
    edgeSusceptibility k₀ ρ₀ τ₀ b a x y = -edgeSusceptibility k₀ ρ₀ τ₀ a b x y := by
  simp only [edgeSusceptibility_apply]
  ring

theorem edgeSusceptibility_antisymm_current (k₀ : V → V → ℝ) (ρ₀ : V → ℝ) (τ₀ : V → V → ℝ)
    (a b x y : V) :
    edgeSusceptibility k₀ ρ₀ τ₀ a b y x = -edgeSusceptibility k₀ ρ₀ τ₀ a b x y := by
  simp only [edgeSusceptibility_apply]
  ring

/-- Bridge between the one-channel multigraph susceptibility `channelSusceptibility` and the
single-graph edge susceptibility `edgeSusceptibility`: $2 \lambda^0_{()}(ab, (x, y)) =
\lambda^0(ab, (x, y))$. -/
theorem two_mul_channelSusceptibility_unit_eq_edgeSusceptibility
    (k₀ : V → V → ℝ) (ρ₀ : V → ℝ) (τ₀ : V → V → ℝ) (a b x y : V) :
    2 * channelSusceptibility (fun (_ : Unit) u v ↦ k₀ u v) ρ₀ τ₀ () a b x y =
      edgeSusceptibility k₀ ρ₀ τ₀ a b x y := by
  simp only [channelSusceptibility_apply, edgeSusceptibility_apply]
  ring

end EdgeSusceptibility

/-! ### 2. Single-Edge and Multi-Edge Mutual Linearity -/

section EdgePerturbation

variable {V : Type*}

private lemma swap_not_mem_undirected {u v : V} {e : V × V}
    (hne : (u, v) ≠ e ∧ (u, v) ≠ e.swap) :
    (v, u) ≠ e ∧ (v, u) ≠ e.swap := by
  rcases e with ⟨e1, e2⟩
  refine ⟨fun h ↦ hne.2 ?_, fun h ↦ hne.1 ?_⟩
  · exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1

private lemma sum_symmetric_supported_edges [Fintype V]
    (S : Finset (V × V)) (hS_symm : ∀ e₁ ∈ S, ∀ e₂ ∈ S, (e₁.1, e₁.2) ≠ (e₂.2, e₂.1))
    (Φ : V → V → ℝ) (hΦ_symm : ∀ u v : V, Φ v u = Φ u v)
    (hΦ_supp : ∀ u v : V, (∀ e ∈ S, (u, v) ≠ e ∧ (u, v) ≠ e.swap) → Φ u v = 0) :
    ∑ z : V, ∑ z' : V, Φ z z' = 2 * ∑ e ∈ S, Φ e.1 e.2 := by
  classical
  have hprod : ∑ z : V, ∑ z' : V, Φ z z' = ∑ p : V × V, Φ p.1 p.2 :=
    (Fintype.sum_prod_type fun p : V × V ↦ Φ p.1 p.2).symm
  let T : Finset (V × V) := S ∪ S.image Prod.swap
  have hT : ∑ p : V × V, Φ p.1 p.2 = ∑ p ∈ T, Φ p.1 p.2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ T) fun p _ hpT ↦ ?_
    refine hΦ_supp p.1 p.2 fun e he ↦ ⟨?_, ?_⟩
    · intro hpe
      have hp_mem : p ∈ S := by
        convert he using 1
      exact hpT (Finset.mem_union_left _ hp_mem)
    · intro hpes
      apply hpT
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, ?_⟩)
      exact Prod.ext (Prod.mk.inj hpes).1.symm (Prod.mk.inj hpes).2.symm
  have hdisj : Disjoint S (S.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro p hpS hpSwap
    obtain ⟨e₂, he₂, hpe₂⟩ := Finset.mem_image.mp hpSwap
    rcases p with ⟨p1, p2⟩
    rcases e₂ with ⟨a2, b2⟩
    exact hS_symm (p1, p2) hpS (a2, b2) he₂
      (Prod.ext (Prod.mk.inj hpe₂).1.symm (Prod.mk.inj hpe₂).2.symm)
  have himage : ∑ p ∈ S.image Prod.swap, Φ p.1 p.2 = ∑ e ∈ S, Φ e.2 e.1 := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_injective h)]
    rfl
  rw [hprod, hT]
  dsimp only [T]
  rw [Finset.sum_union hdisj, himage, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [hΦ_symm e.1 e.2]
  ring

/-- Stationary distribution shift upon adding a single undirected edge $\{a, b\}$ with
$k^0(a, b) = k^0(b, a) = 0$:
$\rho(x) = \rho^0(x) + \rho^0(x)[\tau^0(a, x) - \tau^0(b, x)]\,j(a, b)$. -/
theorem stationaryDist_single_edge_eq [Fintype V]
    {k₀ k : V → V → ℝ} {ρ₀ ρ : V → ℝ} {τ₀ : V → V → ℝ}
    {a b : V} (hab : a ≠ b)
    (hk₀_ab : k₀ a b = 0) (hk₀_ba : k₀ b a = 0)
    (hk : ∀ u v : V, (u, v) ≠ (a, b) → (u, v) ≠ (b, a) → k u v = k₀ u v)
    (hρ₀ : IsStationaryDist k₀ ρ₀) (hρ : IsStationaryDist k ρ)
    (hτ₀ : IsMeanFirstPassageTime k₀ τ₀) (x : V) :
    ρ x = ρ₀ x + ρ₀ x * (τ₀ a x - τ₀ b x) * totalCurrent k ρ a b := by
  classical
  let Φ : V → V → ℝ := fun z z' ↦ (τ₀ z x - τ₀ z' x) * perturbationCurrent k₀ k ρ z z'
  have hΦ_symm : ∀ u v : V, Φ v u = Φ u v := by
    intro u v
    change (τ₀ v x - τ₀ u x) * perturbationCurrent k₀ k ρ v u =
      (τ₀ u x - τ₀ v x) * perturbationCurrent k₀ k ρ u v
    rw [perturbationCurrent_antisymm]
    ring
  have hΦ_supp : ∀ u v : V,
      (∀ e ∈ ({(a, b)} : Finset (V × V)), (u, v) ≠ e ∧ (u, v) ≠ e.swap) → Φ u v = 0 := by
    intro u v huv
    have hab_uv := huv (a, b) (Finset.mem_singleton_self _)
    have hab_vu := swap_not_mem_undirected hab_uv
    have hkuv : k u v = k₀ u v := hk u v hab_uv.1 hab_uv.2
    have hkvu : k v u = k₀ v u := hk v u hab_vu.1 hab_vu.2
    change (τ₀ u x - τ₀ v x) * perturbationCurrent k₀ k ρ u v = 0
    simp [perturbationCurrent_apply, totalRatePerturbation_apply, hkuv, hkvu]
  have hS_symm : ∀ e₁ ∈ ({(a, b)} : Finset (V × V)),
      ∀ e₂ ∈ ({(a, b)} : Finset (V × V)), (e₁.1, e₁.2) ≠ (e₂.2, e₂.1) := by
    intro e₁ he₁ e₂ he₂ h
    rw [Finset.mem_singleton] at he₁ he₂
    subst he₁ he₂
    exact hab (Prod.mk.inj h).1
  have hsum : ∑ z : V, ∑ z' : V, Φ z z' = 2 * Φ a b := by
    simpa using sum_symmetric_supported_edges {(a, b)} hS_symm Φ hΦ_symm hΦ_supp
  rw [stationaryDist_perturbation_eq_half_diff hρ₀ hρ hτ₀ x]
  change ρ₀ x * (1 + (1 / 2 : ℝ) * ∑ z : V, ∑ z' : V, Φ z z') = _
  rw [hsum]
  change ρ₀ x * (1 + (1 / 2 : ℝ) * (2 * ((τ₀ a x - τ₀ b x) * perturbationCurrent k₀ k ρ a b))) = _
  rw [perturbationCurrent_eq_totalCurrent_of_eq_zero ρ hk₀_ab hk₀_ba]
  ring

/-- Mutual linearity of steady currents under a single added undirected edge $\{a, b\}$: for
every edge $(x, y) \notin \{(a, b), (b, a)\}$,
$j(x, y) = j^0(x, y) + \lambda^0(ab, (x, y))\,j(a, b)$. -/
theorem mutual_linearity_single_edge [Fintype V]
    {k₀ k : V → V → ℝ} {ρ₀ ρ : V → ℝ} {τ₀ : V → V → ℝ}
    {a b : V} (hab : a ≠ b)
    (hk₀_ab : k₀ a b = 0) (hk₀_ba : k₀ b a = 0)
    (hk : ∀ u v : V, (u, v) ≠ (a, b) → (u, v) ≠ (b, a) → k u v = k₀ u v)
    (hρ₀ : IsStationaryDist k₀ ρ₀) (hρ : IsStationaryDist k ρ)
    (hτ₀ : IsMeanFirstPassageTime k₀ τ₀)
    {x y : V} (hxy_ab : (x, y) ≠ (a, b)) (hxy_ba : (x, y) ≠ (b, a)) :
    totalCurrent k ρ x y =
      totalCurrent k₀ ρ₀ x y + edgeSusceptibility k₀ ρ₀ τ₀ a b x y * totalCurrent k ρ a b := by
  have hyx := swap_not_mem_undirected (e := (a, b)) ⟨hxy_ab, hxy_ba⟩
  simp only [totalCurrent_apply, edgeSusceptibility_apply,
    hk x y hxy_ab hxy_ba, hk y x hyx.1 hyx.2,
    stationaryDist_single_edge_eq hab hk₀_ab hk₀_ba hk hρ₀ hρ hτ₀ x,
    stationaryDist_single_edge_eq hab hk₀_ab hk₀_ba hk hρ₀ hρ hτ₀ y]
  ring

/-- Multi-edge affine current relation (Section 5, paragraph after Eq. (5.7)): if $S$ is a finite
set of distinct undirected edges on which $k^0$ vanishes in both directions and $k = k^0$ outside
$S$, then for every unperturbed edge $(x, y)$,
$j(x, y) = j^0(x, y) + \sum_{\{a, b\} \in S} \lambda^0(ab, (x, y))\,j(a, b)$. -/
theorem mutual_linearity_multi_edge [Fintype V]
    {k₀ k : V → V → ℝ} {ρ₀ ρ : V → ℝ} {τ₀ : V → V → ℝ}
    (S : Finset (V × V))
    (hS_symm : ∀ e₁ ∈ S, ∀ e₂ ∈ S, (e₁.1, e₁.2) ≠ (e₂.2, e₂.1))
    (hk₀_zero : ∀ e ∈ S, k₀ e.1 e.2 = 0 ∧ k₀ e.2 e.1 = 0)
    (hk : ∀ u v : V, (∀ e ∈ S, (u, v) ≠ e ∧ (u, v) ≠ e.swap) → k u v = k₀ u v)
    (hρ₀ : IsStationaryDist k₀ ρ₀) (hρ : IsStationaryDist k ρ)
    (hτ₀ : IsMeanFirstPassageTime k₀ τ₀)
    {x y : V} (hx : ∀ e ∈ S, (x, y) ≠ e ∧ (x, y) ≠ e.swap) :
    totalCurrent k ρ x y =
      totalCurrent k₀ ρ₀ x y +
        ∑ e ∈ S, edgeSusceptibility k₀ ρ₀ τ₀ e.1 e.2 x y * totalCurrent k ρ e.1 e.2 := by
  have hy : ∀ e ∈ S, (y, x) ≠ e ∧ (y, x) ≠ e.swap :=
    fun e he ↦ swap_not_mem_undirected (hx e he)
  let k₀' : Unit → V → V → ℝ := fun _ u v ↦ k₀ u v
  let k' : Unit → V → V → ℝ := fun _ u v ↦ k u v
  have htot₀ : totalRate k₀' = k₀ := by
    ext u v
    simp [k₀', totalRate_apply]
  have htot : totalRate k' = k := by
    ext u v
    simp [k', totalRate_apply]
  have hρ₀' : IsStationaryDist (totalRate k₀') ρ₀ := by simpa [htot₀] using hρ₀
  have hρ' : IsStationaryDist (totalRate k') ρ := by simpa [htot] using hρ
  have hτ₀' : IsMeanFirstPassageTime (totalRate k₀') τ₀ := by simpa [htot₀] using hτ₀
  have haff := channelCurrent_affine_relation hρ₀' hρ' hτ₀' () x y (hk x y hx) (hk y x hy)
  simp only [htot₀, htot] at haff
  have hc : channelCurrent k' ρ () x y = totalCurrent k ρ x y := rfl
  have hc₀ : channelCurrent k₀' ρ₀ () x y = totalCurrent k₀ ρ₀ x y := rfl
  rw [hc, hc₀] at haff
  let Φ : V → V → ℝ := fun z z' ↦
    channelSusceptibility k₀' ρ₀ τ₀ () z z' x y * perturbationCurrent k₀ k ρ z z'
  have hΦ_symm : ∀ u v : V, Φ v u = Φ u v := by
    intro u v
    change channelSusceptibility k₀' ρ₀ τ₀ () v u x y * perturbationCurrent k₀ k ρ v u =
      channelSusceptibility k₀' ρ₀ τ₀ () u v x y * perturbationCurrent k₀ k ρ u v
    rw [channelSusceptibility_antisymm_left, perturbationCurrent_antisymm]
    ring
  have hΦ_supp : ∀ u v : V,
      (∀ e ∈ S, (u, v) ≠ e ∧ (u, v) ≠ e.swap) → Φ u v = 0 := by
    intro u v huv
    have hvu : ∀ e ∈ S, (v, u) ≠ e ∧ (v, u) ≠ e.swap :=
      fun e he ↦ swap_not_mem_undirected (huv e he)
    change channelSusceptibility k₀' ρ₀ τ₀ () u v x y * perturbationCurrent k₀ k ρ u v = 0
    simp [perturbationCurrent_apply, totalRatePerturbation_apply, hk u v huv, hk v u hvu]
  have hsum : ∑ z : V, ∑ z' : V, Φ z z' = 2 * ∑ e ∈ S, Φ e.1 e.2 :=
    sum_symmetric_supported_edges S hS_symm Φ hΦ_symm hΦ_supp
  change totalCurrent k ρ x y = totalCurrent k₀ ρ₀ x y + ∑ z : V, ∑ z' : V, Φ z z' at haff
  rw [haff, hsum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun e he ↦ ?_
  change 2 * (channelSusceptibility k₀' ρ₀ τ₀ () e.1 e.2 x y *
    perturbationCurrent k₀ k ρ e.1 e.2) = _
  obtain ⟨he1, he2⟩ := hk₀_zero e he
  rw [perturbationCurrent_eq_totalCurrent_of_eq_zero ρ he1 he2,
    ← two_mul_channelSusceptibility_unit_eq_edgeSusceptibility k₀ ρ₀ τ₀ e.1 e.2 x y]
  dsimp only [k₀']
  ring

end EdgePerturbation

/-! ### 3. Quasipotential Representation -/

section Quasipotential

variable {V : Type*}

/-- Expected instantaneous current $n_{xy}(z)$ along the directed edge $(x, y)$ at state $z$
(Section 5, Eq. (5.6)): $k^0(x, y)$ at $z = x$, $-k^0(y, x)$ at $z = y$, and $0$ otherwise. -/
@[expose] def instantaneousCurrent [DecidableEq V] (k₀ : V → V → ℝ) (x y z : V) : ℝ :=
  (if z = x then k₀ x y else 0) - (if z = y then k₀ y x else 0)

theorem instantaneousCurrent_def [DecidableEq V] (k₀ : V → V → ℝ) (x y z : V) :
    instantaneousCurrent k₀ x y z =
      (if z = x then k₀ x y else 0) - (if z = y then k₀ y x else 0) := rfl

@[simp, grind =]
theorem instantaneousCurrent_apply [DecidableEq V] (k₀ : V → V → ℝ) (x y z : V) :
    instantaneousCurrent k₀ x y z =
      (if z = x then k₀ x y else 0) - (if z = y then k₀ y x else 0) := rfl

/-- The stationary expectation $\sum_z n_{xy}(z)\rho^0(z)$ equals the steady current
$j^0(x, y)$ (Section 5, line 693). -/
theorem sum_instantaneousCurrent_mul_stationaryDist [Fintype V] [DecidableEq V]
    (k₀ : V → V → ℝ) (ρ₀ : V → ℝ) (x y : V) :
    ∑ z : V, instantaneousCurrent k₀ x y z * ρ₀ z = totalCurrent k₀ ρ₀ x y := by
  simp only [instantaneousCurrent_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, totalCurrent_apply]

/-- Quasipotential $V^0 = V^0_{xy}$ for the edge $(x, y)$, characterized by the Poisson equation
$L^0 V^0(z) = j^0(x, y) - n_{xy}(z)$ and normalization $\sum_z \rho^0(z) V^0(z) = 0$
(Section 5, Eq. (5.5)). -/
@[expose] def IsQuasipotential [Fintype V] [DecidableEq V]
    (k₀ : V → V → ℝ) (ρ₀ : V → ℝ) (x y : V) (V₀ : V → ℝ) : Prop :=
  (∀ z : V, jumpGenerator k₀ V₀ z = totalCurrent k₀ ρ₀ x y - instantaneousCurrent k₀ x y z) ∧
    ∑ z : V, ρ₀ z * V₀ z = 0

theorem isQuasipotential_def [Fintype V] [DecidableEq V]
    (k₀ : V → V → ℝ) (ρ₀ : V → ℝ) (x y : V) (V₀ : V → ℝ) :
    IsQuasipotential k₀ ρ₀ x y V₀ =
      ((∀ z : V, jumpGenerator k₀ V₀ z = totalCurrent k₀ ρ₀ x y - instantaneousCurrent k₀ x y z) ∧
        ∑ z : V, ρ₀ z * V₀ z = 0) := rfl

@[simp, grind =]
theorem isQuasipotential_iff [Fintype V] [DecidableEq V]
    (k₀ : V → V → ℝ) (ρ₀ : V → ℝ) (x y : V) (V₀ : V → ℝ) :
    IsQuasipotential k₀ ρ₀ x y V₀ ↔
      (∀ z : V, jumpGenerator k₀ V₀ z = totalCurrent k₀ ρ₀ x y - instantaneousCurrent k₀ x y z) ∧
        ∑ z : V, ρ₀ z * V₀ z = 0 := Iff.rfl

theorem IsQuasipotential.jumpGenerator_eq [Fintype V] [DecidableEq V]
    {k₀ : V → V → ℝ} {ρ₀ : V → ℝ} {x y : V} {V₀ : V → ℝ}
    (hV₀ : IsQuasipotential k₀ ρ₀ x y V₀) (z : V) :
    jumpGenerator k₀ V₀ z = totalCurrent k₀ ρ₀ x y - instantaneousCurrent k₀ x y z :=
  hV₀.1 z

theorem IsQuasipotential.sum_mul_eq_zero [Fintype V] [DecidableEq V]
    {k₀ : V → V → ℝ} {ρ₀ : V → ℝ} {x y : V} {V₀ : V → ℝ}
    (hV₀ : IsQuasipotential k₀ ρ₀ x y V₀) :
    ∑ z : V, ρ₀ z * V₀ z = 0 :=
  hV₀.2

private lemma sum_stationaryDist_mul_mfpt_const [Fintype V]
    {k₀ : V → V → ℝ} {ρ₀ : V → ℝ} {τ₀ : V → V → ℝ}
    (hk₀ : HasNonnegOffDiag k₀) (hIrr : IsIrreducibleRate k₀)
    (hρ₀ : IsStationaryDist k₀ ρ₀) (hτ₀ : IsMeanFirstPassageTime k₀ τ₀) (a b : V) :
    ∑ w : V, ρ₀ w * τ₀ a w = ∑ w : V, ρ₀ w * τ₀ b w := by
  classical
  let K : V → ℝ := fun u ↦ ∑ w : V, ρ₀ w * τ₀ u w
  refine const_of_jumpGenerator_eq_zero_of_isIrreducibleRate hk₀ hIrr (f := K) (fun u ↦ ?_) a b
  have hlin : jumpGenerator k₀ K u =
      ∑ w : V, ρ₀ w * jumpGenerator k₀ (fun v ↦ τ₀ v w) u := by
    simp only [K, jumpGenerator_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [hlin]
  have hterm :
      ∑ w : V, ρ₀ w * jumpGenerator k₀ (fun v ↦ τ₀ v w) u =
        (∑ w : V, if w = u then ρ₀ w * (ρ₀ w)⁻¹ else 0) - ∑ w : V, ρ₀ w := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hτ₀.jumpGenerator_eq_all hρ₀ w u]
    by_cases hwu : w = u
    · subst hwu
      simp only [ite_true]
      ring
    · have huw : u ≠ w := Ne.symm hwu
      simp [hwu, huw]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    mul_inv_cancel₀ (hρ₀.ne_zero u), hρ₀.sum_eq_one, sub_self]

/-- Forward generator identity for $\nu(z) = \rho^0(z)[\tau^0(a, z) - \tau^0(b, z)]$ (Section 5,
line 700): $L_0^\dagger \nu(z) = \delta_{za} - \delta_{zb}$. -/
theorem forwardGenerator_mfpt_diff_eq_indicator_sub [Fintype V] [DecidableEq V]
    {k₀ : V → V → ℝ} {ρ₀ : V → ℝ} {τ₀ : V → V → ℝ}
    (hk₀ : HasNonnegOffDiag k₀) (hIrr : IsIrreducibleRate k₀)
    (hρ₀ : IsStationaryDist k₀ ρ₀) (hτ₀ : IsMeanFirstPassageTime k₀ τ₀)
    (a b z : V) :
    forwardGenerator k₀ (fun u ↦ ρ₀ u * (τ₀ a u - τ₀ b u)) z =
      (if z = a then 1 else 0) - (if z = b then 1 else 0) := by
  let ν : V → ℝ := fun u ↦ ρ₀ u * (τ₀ a u - τ₀ b u)
  let d : V → ℝ := fun u ↦
    forwardGenerator k₀ ν u - ((if u = a then 1 else 0) - (if u = b then 1 else 0))
  have hν_sum : ∑ u : V, ν u = 0 := by
    have hkemeny := sum_stationaryDist_mul_mfpt_const hk₀ hIrr hρ₀ hτ₀ a b
    have hrew : ∑ u : V, ν u = (∑ u : V, ρ₀ u * τ₀ a u) - ∑ u : V, ρ₀ u * τ₀ b u := by
      simp only [ν, mul_sub, Finset.sum_sub_distrib]
    linarith
  have hd_sum : ∑ u : V, d u = 0 := by
    simp only [d, Finset.sum_sub_distrib, sum_forwardGenerator_eq_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
  have hd_orth : ∀ w : V, ∑ u : V, τ₀ u w * d u = 0 := by
    intro w
    have h1 : ∑ u : V, τ₀ u w * forwardGenerator k₀ ν u = τ₀ a w - τ₀ b w := by
      rw [← sum_jumpGenerator_mul_eq_sum_mul_forwardGenerator]
      have hterm :
          ∑ u : V, jumpGenerator k₀ (fun v ↦ τ₀ v w) u * ν u =
            (∑ u : V, if u = w then (ρ₀ w)⁻¹ * ν u else 0) - ∑ u : V, ν u := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [hτ₀.jumpGenerator_eq_all hρ₀ w u]
        split_ifs <;> ring
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hν_sum, sub_zero]
      dsimp only [ν]
      rw [← mul_assoc, inv_mul_cancel₀ (hρ₀.ne_zero w), one_mul]
    have h2 :
        ∑ u : V, τ₀ u w * ((if u = a then 1 else 0) - (if u = b then 1 else 0)) =
          τ₀ a w - τ₀ b w := by
      simp [mul_sub, Finset.sum_sub_distrib, mul_ite]
    calc ∑ u : V, τ₀ u w * d u
        = (∑ u : V, τ₀ u w * forwardGenerator k₀ ν u) -
            ∑ u : V, τ₀ u w * ((if u = a then 1 else 0) - (if u = b then 1 else 0)) := by
          simp only [d, mul_sub, Finset.sum_sub_distrib]
      _ = 0 := by rw [h1, h2, sub_self]
  let g : V → ℝ := fun u ↦ ∑ w : V, d w * τ₀ u w
  have hg_gen : ∀ u : V, jumpGenerator k₀ g u = d u * (ρ₀ u)⁻¹ := by
    intro u
    have hlin : jumpGenerator k₀ g u =
        ∑ w : V, d w * jumpGenerator k₀ (fun v ↦ τ₀ v w) u := by
      simp only [g, jumpGenerator_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    rw [hlin]
    have hterm :
        ∑ w : V, d w * jumpGenerator k₀ (fun v ↦ τ₀ v w) u =
          (∑ w : V, if w = u then d w * (ρ₀ w)⁻¹ else 0) - ∑ w : V, d w := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [hτ₀.jumpGenerator_eq_all hρ₀ w u]
      by_cases hwu : w = u
      · subst hwu
        simp only [ite_true]
        ring
      · have huw : u ≠ w := Ne.symm hwu
        simp [hwu, huw]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hd_sum, sub_zero]
  have hd_eq : ∀ u : V, d u = ρ₀ u * jumpGenerator k₀ g u := by
    intro u
    rw [hg_gen u]
    calc d u = d u * ((ρ₀ u)⁻¹ * ρ₀ u) := by
          rw [inv_mul_cancel₀ (hρ₀.ne_zero u), mul_one]
      _ = ρ₀ u * (d u * (ρ₀ u)⁻¹) := by ring
  have hdg : ∑ u : V, d u * g u = 0 := by
    simp only [g, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    have hpull : ∑ u : V, d u * (d w * τ₀ u w) = d w * ∑ u : V, τ₀ u w * d u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ by ring
    rw [hpull, hd_orth w, mul_zero]
  have hquad0 : ∑ u : V, ρ₀ u * g u * jumpGenerator k₀ g u = 0 := by
    convert hdg using 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hd_eq u]
    ring
  have hsq0 : ∑ u : V, jumpGenerator k₀ (fun v ↦ g v * g v) u * ρ₀ u = 0 :=
    hρ₀.sum_jumpGenerator_mul_eq_zero (fun v ↦ g v * g v)
  have hdir : ∑ u : V, ∑ y : V, k₀ u y * ρ₀ u * ((g y - g u) * (g y - g u)) = 0 := by
    have hid :
        ∑ u : V, jumpGenerator k₀ (fun v ↦ g v * g v) u * ρ₀ u =
          (∑ u : V, ∑ y : V, k₀ u y * ρ₀ u * ((g y - g u) * (g y - g u))) +
            2 * ∑ u : V, ρ₀ u * g u * jumpGenerator k₀ g u := by
      simp only [jumpGenerator_apply, Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    linarith
  have houter_nonneg :
      ∀ u ∈ (Finset.univ : Finset V),
        0 ≤ ∑ y : V, k₀ u y * ρ₀ u * ((g y - g u) * (g y - g u)) := by
    intro u _
    refine Finset.sum_nonneg fun y _ ↦ ?_
    by_cases huy : u = y
    · subst huy
      simp
    · exact mul_nonneg (mul_nonneg (hk₀ huy) (hρ₀.pos u).le) (mul_self_nonneg _)
  have hstep : ∀ u y : V, 0 < k₀ u y → g y = g u := by
    intro u y huy
    have hu0 := (Finset.sum_eq_zero_iff_of_nonneg houter_nonneg).mp hdir u (Finset.mem_univ u)
    have hinner_nonneg :
        ∀ w ∈ (Finset.univ : Finset V), 0 ≤ k₀ u w * ρ₀ u * ((g w - g u) * (g w - g u)) := by
      intro w _
      by_cases huw : u = w
      · subst huw
        simp
      · exact mul_nonneg (mul_nonneg (hk₀ huw) (hρ₀.pos u).le) (mul_self_nonneg _)
    have hy0 := (Finset.sum_eq_zero_iff_of_nonneg hinner_nonneg).mp hu0 y (Finset.mem_univ y)
    have hdiff_sq : (g y - g u) * (g y - g u) = 0 :=
      (mul_eq_zero.mp hy0).resolve_left (mul_ne_zero huy.ne' (hρ₀.ne_zero u))
    exact sub_eq_zero.mp (mul_self_eq_zero.mp hdiff_sq)
  have hg_const : ∀ u y : V, g u = g y := by
    intro u y
    induction hIrr.2 u y with
    | refl => rfl
    | tail _ hstep' ih => exact ih.trans (hstep _ _ hstep').symm
  have hdz : d z = 0 := by
    rw [hd_eq z, jumpGenerator_apply]
    have hzero : ∑ y : V, k₀ z y * (g y - g z) = 0 :=
      Finset.sum_eq_zero fun y _ ↦ by rw [hg_const y z, sub_self, mul_zero]
    rw [hzero, mul_zero]
  change forwardGenerator k₀ ν z - ((if z = a then 1 else 0) - (if z = b then 1 else 0)) = 0 at hdz
  exact sub_eq_zero.mp hdz

/-- Quasipotential difference identity (Section 5, Eq. (5.4) `\label{val}`):
$V^0_{xy}(b) - V^0_{xy}(a) = \lambda^0(ab, (x, y))$. -/
theorem quasipotential_diff_eq_edgeSusceptibility [Fintype V] [DecidableEq V]
    {k₀ : V → V → ℝ} {ρ₀ : V → ℝ} {τ₀ : V → V → ℝ} {V₀ : V → ℝ}
    (hk₀ : HasNonnegOffDiag k₀) (hIrr : IsIrreducibleRate k₀)
    (hρ₀ : IsStationaryDist k₀ ρ₀) (hτ₀ : IsMeanFirstPassageTime k₀ τ₀)
    {x y : V} (hV₀ : IsQuasipotential k₀ ρ₀ x y V₀) (a b : V) :
    V₀ b - V₀ a = edgeSusceptibility k₀ ρ₀ τ₀ a b x y := by
  let ν : V → ℝ := fun u ↦ ρ₀ u * (τ₀ a u - τ₀ b u)
  have hν_sum : ∑ u : V, ν u = 0 := by
    have hkemeny := sum_stationaryDist_mul_mfpt_const hk₀ hIrr hρ₀ hτ₀ a b
    have hrew : ∑ u : V, ν u = (∑ u : V, ρ₀ u * τ₀ a u) - ∑ u : V, ρ₀ u * τ₀ b u := by
      simp only [ν, mul_sub, Finset.sum_sub_distrib]
    linarith
  have hpair1 :
      ∑ z : V, V₀ z * ((if z = a then 1 else 0) - (if z = b then 1 else 0)) = V₀ a - V₀ b := by
    simp [mul_sub, Finset.sum_sub_distrib, mul_ite]
  have hpair2 :
      ∑ z : V, V₀ z * ((if z = a then 1 else 0) - (if z = b then 1 else 0)) =
        -(edgeSusceptibility k₀ ρ₀ τ₀ a b x y) := by
    have hgen :
        ∑ z : V, V₀ z * ((if z = a then 1 else 0) - (if z = b then 1 else 0)) =
          ∑ z : V, V₀ z * forwardGenerator k₀ ν z := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [forwardGenerator_mfpt_diff_eq_indicator_sub hk₀ hIrr hρ₀ hτ₀ a b z]
    rw [hgen, ← sum_jumpGenerator_mul_eq_sum_mul_forwardGenerator]
    have hpois :
        ∑ z : V, jumpGenerator k₀ V₀ z * ν z =
          totalCurrent k₀ ρ₀ x y * ∑ z : V, ν z - ∑ z : V, instantaneousCurrent k₀ x y z * ν z := by
      simp only [hV₀.jumpGenerator_eq, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hpois, hν_sum, mul_zero, zero_sub]
    congr 1
    simp only [instantaneousCurrent_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, edgeSusceptibility_apply, ν]
    ring
  linarith

/-- Quasipotential form of mutual linearity:
$j(x, y) = j^0(x, y) + (V^0_{xy}(b) - V^0_{xy}(a))\,j(a, b)$. -/
theorem mutual_linearity_quasipotential [Fintype V] [DecidableEq V]
    {k₀ k : V → V → ℝ} {ρ₀ ρ : V → ℝ} {τ₀ : V → V → ℝ} {V₀ : V → ℝ}
    (hk₀ : HasNonnegOffDiag k₀) (hIrr : IsIrreducibleRate k₀)
    {a b : V} (hab : a ≠ b)
    (hk₀_ab : k₀ a b = 0) (hk₀_ba : k₀ b a = 0)
    (hk : ∀ u v : V, (u, v) ≠ (a, b) → (u, v) ≠ (b, a) → k u v = k₀ u v)
    (hρ₀ : IsStationaryDist k₀ ρ₀) (hρ : IsStationaryDist k ρ)
    (hτ₀ : IsMeanFirstPassageTime k₀ τ₀)
    {x y : V} (hxy_ab : (x, y) ≠ (a, b)) (hxy_ba : (x, y) ≠ (b, a))
    (hV₀ : IsQuasipotential k₀ ρ₀ x y V₀) :
    totalCurrent k ρ x y =
      totalCurrent k₀ ρ₀ x y + (V₀ b - V₀ a) * totalCurrent k ρ a b := by
  rw [mutual_linearity_single_edge hab hk₀_ab hk₀_ba hk hρ₀ hρ hτ₀ hxy_ab hxy_ba,
    quasipotential_diff_eq_edgeSusceptibility hk₀ hIrr hρ₀ hτ₀ hV₀ a b]

/-- Counterexample lemma for the intermediate sign inversion in Eq. (5.7) of `arXiv:2412.05019v2`:
whenever the susceptibility $\lambda^0(ab, (x, y))$ is nonzero, $V^0_{xy}(a) - V^0_{xy}(b) =
-\lambda^0(ab, (x, y)) \ne \lambda^0(ab, (x, y))$. -/
theorem quasipotential_diff_swap_ne [Fintype V] [DecidableEq V]
    {k₀ : V → V → ℝ} {ρ₀ : V → ℝ} {τ₀ : V → V → ℝ} {V₀ : V → ℝ}
    (hk₀ : HasNonnegOffDiag k₀) (hIrr : IsIrreducibleRate k₀)
    (hρ₀ : IsStationaryDist k₀ ρ₀) (hτ₀ : IsMeanFirstPassageTime k₀ τ₀)
    {x y : V} (hV₀ : IsQuasipotential k₀ ρ₀ x y V₀) (a b : V)
    (hne : edgeSusceptibility k₀ ρ₀ τ₀ a b x y ≠ 0) :
    V₀ a - V₀ b ≠ edgeSusceptibility k₀ ρ₀ τ₀ a b x y := by
  have hdiff := quasipotential_diff_eq_edgeSusceptibility hk₀ hIrr hρ₀ hτ₀ hV₀ a b
  intro heq
  apply hne
  linarith

end Quasipotential

end Papers.arxiv_2412_05019
