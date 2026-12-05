module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Khabaoui, K. El Fahri, J. H'michane, "A
   Note on the Ideals E^a Which Are Discrete", arXiv:2404.03668,
   https://arxiv.org/abs/2404.03668v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_03668/README.md.
-/

public import PaperLib.Algebra.VectorLattice.Band
public import PaperLib.Analysis.BanachLattice.Operators.BurkinshawDodds
public import PaperLib.Analysis.BanachLattice.Operators.RegularOperators
public import PaperLib.Analysis.Normed.BanachLattice.BandProjection
public import PaperLib.Analysis.Normed.BanachLattice.WeakCompactness
public import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic

import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Lwcc Operators, AM-Compact Operators, and Discrete Order-Continuous Ideals $E^a$

This module develops the foundational operator classes and characterizations underlying
H. Khabaoui, K. El Fahri, and J. H'michane, *"A note on the ideals $E^a$ which are discrete"*
(`arXiv:2404.03668v1`):

1. **L-weakly compactly continuous (`Lwcc`) and `AM`-compact operators**:
   - `Papers.arxiv_2404_03668.IsLwccOp`: a continuous linear operator `T : E →L[ℝ] F` from a
     real Banach lattice `E` to a normed space `F` is `Lwcc` if it maps every L-weakly compact
     weakly null sequence `(x_n)` in `E` to a norm-null sequence in `F`.
   - `Papers.arxiv_2404_03668.IsAMCompactOp`: a continuous linear operator `T : E →L[ℝ] F` is
     `AM`-compact if `closure (T '' Set.Icc a b)` is norm-compact in `F` for every order interval
     `Set.Icc a b` in `E`.
2. **Restriction characterization of `Lwcc` operators (Theorem 3.5 of [Khabaoui 2023])**:
   - `Papers.arxiv_2404_03668.exists_orderContinuousPart_approx_of_isLwcSet`: uniform
     approximation of bounded `Lwc`-sets in `E` by order intervals `[-u, u]` in the
     order-continuous ideal `E^a = NormedSpace.orderContinuousPart E`.
   - `Papers.arxiv_2404_03668.isLwccOp_iff_isAMCompactOp_restrict_orderContinuousPart`:
     `IsLwccOp T ↔ IsAMCompactOp (T.comp (NormedSpace.orderContinuousPart E).subtypeL)`.
   - `Papers.arxiv_2404_03668.isLwccOp_iff_isAMCompactOp_of_hasOrderContinuousNorm`: when `E`
     has order-continuous norm, `IsLwccOp T ↔ IsAMCompactOp T`.
3. **Discrete order-continuous ideals $E^a$ (Corollary 3.1 of [Khabaoui 2023])**:
   - `Papers.arxiv_2404_03668.isCompact_Icc_of_isAtomic_of_hasOrderContinuousNorm`: in an atomic
     real Banach lattice with order-continuous norm, every order interval `Set.Icc a b` is
     norm-compact.
   - `Papers.arxiv_2404_03668.isLwccOp_of_isAtomic_orderContinuousPart`: when
     `VectorLattice.IsAtomic (NormedSpace.orderContinuousPart E)`, every L-weakly compact
     weakly null sequence `(x_n)` in `E` is norm-null (so `(|x_n|)` is also norm-null, weakly
     null, and L-weakly compact), and every operator `T : E →L[ℝ] F` is `Lwcc`.
-/

public section

open BanachLattice Bornology Filter Function Metric NormedSpace PaperLib PaperLib.NormedSpace Set
  Topology
open scoped Pointwise

namespace Papers.arxiv_2404_03668

/-! ### Section 1: Weakly Null Sequences, `IsLwccOp`, and `IsAMCompactOp` -/

section OperatorDefs

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A continuous linear operator `T : E →L[ℝ] F` from a normed Riesz space `E` to a normed space
`F` is *L-weakly compactly continuous* (`Lwcc`, also called *almost L-weakly compact* in
[Khabaoui et al., 2023]) if `‖T (x n)‖ → 0` for every weakly null sequence `x : ℕ → E` whose range
`Set.range x` is an L-weakly compact set (`NormedSpace.IsLwcSet (Set.range x)`). -/
def IsLwccOp (T : E →L[ℝ] F) : Prop :=
  ∀ x : ℕ → E, NormedSpace.IsLwcSet (Set.range x) →
    Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) →
    Tendsto (fun n ↦ T (x n)) atTop (𝓝 0)

theorem isLwccOp_def (T : E →L[ℝ] F) :
    IsLwccOp T ↔
      ∀ x : ℕ → E, NormedSpace.IsLwcSet (Set.range x) →
        Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) →
        Tendsto (fun n ↦ T (x n)) atTop (𝓝 0) := Iff.rfl

@[simp, grind =]
theorem isLwccOp_iff {T : E →L[ℝ] F} :
    IsLwccOp T ↔
      ∀ x : ℕ → E, NormedSpace.IsLwcSet (Set.range x) →
        Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) →
        Tendsto (fun n ↦ T (x n)) atTop (𝓝 0) := Iff.rfl

/-- Norm-convergence characterization of `IsLwccOp`. -/
theorem isLwccOp_iff_tendsto_norm {T : E →L[ℝ] F} :
    IsLwccOp T ↔
      ∀ x : ℕ → E, NormedSpace.IsLwcSet (Set.range x) →
        Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) →
        Tendsto (fun n ↦ ‖T (x n)‖) atTop (𝓝 0) := by
  refine ⟨fun h x hx_lwc hx_weak ↦ tendsto_zero_iff_norm_tendsto_zero.mp (h x hx_lwc hx_weak),
    fun h x hx_lwc hx_weak ↦ tendsto_zero_iff_norm_tendsto_zero.mpr (h x hx_lwc hx_weak)⟩

/-- The zero operator is `Lwcc`. -/
theorem isLwccOp_zero : IsLwccOp (0 : E →L[ℝ] F) :=
  fun _ _ _ ↦ tendsto_const_nhds

/-- Every Dunford–Pettis operator (`ContinuousLinearMap.IsDunfordPettis`) is `Lwcc`. -/
theorem IsLwccOp.of_isDunfordPettis {T : E →L[ℝ] F} (hT : T.IsDunfordPettis) :
    IsLwccOp T :=
  fun _ _ hx_weak ↦ ContinuousLinearMap.isDunfordPettis_iff_tendsto_zero.mp hT hx_weak

/-- Post-composition of an `Lwcc` operator with any continuous linear map is `Lwcc`. -/
theorem IsLwccOp.comp_left {T : E →L[ℝ] F} (hT : IsLwccOp T) (S : F →L[ℝ] G) :
    IsLwccOp (S.comp T) :=
  fun x hx_lwc hx_weak ↦ by
    have h1 := (S.continuous.tendsto 0).comp (hT x hx_lwc hx_weak)
    rw [map_zero] at h1
    exact h1

/-- Addition of `Lwcc` operators is `Lwcc`. -/
theorem IsLwccOp.add {S T : E →L[ℝ] F} (hS : IsLwccOp S) (hT : IsLwccOp T) :
    IsLwccOp (S + T) :=
  fun x hx_lwc hx_weak ↦ by
    simpa using (hS x hx_lwc hx_weak).add (hT x hx_lwc hx_weak)

/-- Subtraction of `Lwcc` operators is `Lwcc`. -/
theorem IsLwccOp.sub {S T : E →L[ℝ] F} (hS : IsLwccOp S) (hT : IsLwccOp T) :
    IsLwccOp (S - T) :=
  fun x hx_lwc hx_weak ↦ by
    simpa using (hS x hx_lwc hx_weak).sub (hT x hx_lwc hx_weak)

/-- Scalar multiple of an `Lwcc` operator is `Lwcc`. -/
theorem IsLwccOp.smul {T : E →L[ℝ] F} (hT : IsLwccOp T) (c : ℝ) :
    IsLwccOp (c • T) :=
  fun x hx_lwc hx_weak ↦ by
    simpa using (hT x hx_lwc hx_weak).const_smul c

/-- A continuous linear operator `T : X →L[ℝ] Y` is *AM-compact* if it maps every order interval
`Set.Icc a b` in `X` to a relatively norm-compact subset of `Y`
(`IsCompact (closure (T '' Set.Icc a b))`). -/
def IsAMCompactOp {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) : Prop :=
  ∀ a b : X, IsCompact (_root_.closure (T '' Set.Icc a b))

theorem isAMCompactOp_def {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    IsAMCompactOp T ↔ ∀ a b : X, IsCompact (_root_.closure (T '' Set.Icc a b)) := Iff.rfl

@[simp, grind =]
theorem isAMCompactOp_iff {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {T : X →L[ℝ] Y} :
    IsAMCompactOp T ↔ ∀ a b : X, IsCompact (_root_.closure (T '' Set.Icc a b)) := Iff.rfl

/-- Symmetric order-interval characterization of `IsAMCompactOp`: an operator `T : E →L[ℝ] F` on a
normed Riesz space is `AM`-compact if and only if `closure (T '' Set.Icc (-u) u)` is compact for
every `0 ≤ u : E`. -/
theorem isAMCompactOp_iff_forall_nonneg_Icc_neg [IsOrderedAddMonoid E] {T : E →L[ℝ] F} :
    IsAMCompactOp T ↔ ∀ u : E, 0 ≤ u → IsCompact (_root_.closure (T '' Set.Icc (-u) u)) := by
  refine ⟨fun h u _ ↦ h (-u) u, fun h a b ↦ ?_⟩
  let u : E := |a| + |b|
  have hu0 : 0 ≤ u := add_nonneg (abs_nonneg a) (abs_nonneg b)
  have hsub : Set.Icc a b ⊆ Set.Icc (-u) u := fun x ⟨hax, hxb⟩ ↦ by
    have h1 : -u ≤ a := by
      dsimp [u]
      rw [neg_add]
      exact (add_le_of_nonpos_right (neg_nonpos.mpr (abs_nonneg b))).trans
        (neg_le.mp (neg_le_abs a))
    have h2 : b ≤ u :=
      (le_abs_self b).trans (le_add_of_nonneg_left (abs_nonneg a))
    exact ⟨h1.trans hax, hxb.trans h2⟩
  exact (h u hu0).of_isClosed_subset isClosed_closure
    (closure_mono (Set.image_mono hsub))

end OperatorDefs

/-! ### Section 2: Theorem 3.5 of [Khabaoui 2023] (`IsLwccOp` vs `IsAMCompactOp` on $E^a$) -/

section Theorem35Khabaoui

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
  [PosSMulMono ℝ E] [HasSolidNorm E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma abs_sub_inf_sup_neg_le_posPart {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] (x u : G) : |x - ((x ⊓ u) ⊔ (-u))| ≤ (|x| - u)⁺ := by
  refine sup_le ?_ ?_
  · calc x - ((x ⊓ u) ⊔ (-u)) ≤ x - (x ⊓ u) := sub_le_sub_left le_sup_left x
      _ = (x - u)⁺ := by rw [sub_inf, sub_self, sup_comm, posPart_def]
      _ ≤ (|x| - u)⁺ := sup_le_sup_right (sub_le_sub_right (le_abs_self x) u) 0
  · rw [neg_sub]
    calc ((x ⊓ u) ⊔ (-u)) - x ≤ (x ⊔ (-u)) - x :=
          sub_le_sub_right (sup_le_sup_right inf_le_left (-u)) x
      _ ≤ (-x - u)⁺ := sub_le_iff_le_add.mpr (sup_le
          (le_add_of_nonneg_left (posPart_nonneg _))
          (by
            have h1 : -x - u ≤ (-x - u)⁺ := le_posPart _
            calc -u = (-x - u) + x := by abel
              _ ≤ (-x - u)⁺ + x := add_le_add_left h1 x))
      _ ≤ (|x| - u)⁺ := sup_le_sup_right (sub_le_sub_right (neg_le_abs x) u) 0

/-- **Meyer-Nieberg Order-Interval Approximation of Bounded `Lwc`-Sets**: for every norm-bounded
`Lwc`-subset `A` of a real Banach lattice `E` and every `ε > 0`, there exists a nonnegative element
`u ∈ NormedSpace.orderContinuousPart E` such that `‖(|x| - u.1)⁺‖ ≤ ε` and
`‖x - ((x ⊓ u.1) ⊔ (-u.1))‖ ≤ ε` for all `x ∈ A`. -/
theorem exists_orderContinuousPart_approx_of_isLwcSet [CompleteSpace E] {A : Set E}
    (hA : NormedSpace.IsLwcSet A) (hbdd : Bornology.IsBounded A) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : NormedSpace.orderContinuousPart E, 0 ≤ u ∧
      (∀ x ∈ A, ‖(|x| - u.1)⁺‖ ≤ ε) ∧
      (∀ x ∈ A, ‖x - ((x ⊓ u.1) ⊔ (-u.1))‖ ≤ ε) := by
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right M₀ 0
  have hAM : ∀ x ∈ A, ‖x‖ ≤ M := fun x hx ↦ (hM₀ x hx).trans (le_max_left M₀ 0)
  let Ea := NormedSpace.orderContinuousPart E
  have hAE : A ⊆ (Ea : Set E) := hA.subset_orderContinuousPart
  have hex_u : ∃ u : Ea, 0 ≤ u ∧ ∀ x ∈ A, ‖(|x| - u.1)⁺‖ ≤ ε := by
    by_contra hno
    push Not at hno
    let δ : ℝ := ε / (2 * M + 2)
    have hδ : 0 < δ := div_pos hε (by positivity)
    let C : ℕ → ℝ := fun n ↦ (Nat.ceil (δ⁻¹ * (2 : ℝ) ^ n) : ℝ) + 1
    have hCpos : ∀ n, 0 < C n := fun n ↦ by dsimp [C]; positivity
    have hCge : ∀ n, δ⁻¹ * (2 : ℝ) ^ n ≤ C n := fun n ↦ by
      dsimp [C]; linarith [Nat.le_ceil (δ⁻¹ * (2 : ℝ) ^ n)]
    have hstep : ∀ (n : ℕ) (s : {s : Ea // 0 ≤ s}), ∃ x ∈ A, ε < ‖(|x| - (C n • s.1).1)⁺‖ :=
      fun n s ↦ hno (C n • s.1) (smul_nonneg (hCpos n).le s.2)
    let nxt : ∀ (n : ℕ) (s : {s : Ea // 0 ≤ s}), E := fun n s ↦ Classical.choose (hstep n s)
    have hnxt_mem : ∀ n s, nxt n s ∈ A := fun n s ↦ (Classical.choose_spec (hstep n s)).1
    have hnxt_norm : ∀ n s, ε < ‖(|nxt n s| - (C n • s.1).1)⁺‖ :=
      fun n s ↦ (Classical.choose_spec (hstep n s)).2
    let state : ℕ → {s : Ea // 0 ≤ s} := Nat.rec ⟨0, le_rfl⟩ fun n prev ↦
      ⟨prev.1 + ⟨|nxt n prev|, isOrderIdeal_orderContinuousPart.abs_mem
        (hAE (hnxt_mem n prev))⟩, add_nonneg prev.2 (abs_nonneg _)⟩
    let x : ℕ → E := fun n ↦ nxt n (state n)
    have hstate_sum : ∀ n, ((state n).1 : E) = ∑ j ∈ Finset.range n, |x j| := fun n ↦ by
      induction n with
      | zero => simp [state]
      | succ n ih =>
        change ((state n).1 : E) + |x n| = _
        rw [ih, Finset.sum_range_succ]
    let y : ℕ → E := fun n ↦ |x n|
    have hy0 : ∀ n, 0 ≤ y n := fun n ↦ abs_nonneg (x n)
    have hyM : ∀ n, ‖y n‖ ≤ M := fun n ↦ (norm_abs_eq_norm _).trans_le (hAM _ (hnxt_mem n _))
    obtain ⟨ht, hd_bounds, hd_disj, _, hd_upper⟩ :=
      exists_disjointify_seq hy0 hM hyM hδ hCpos hCge
    let t : ℕ → E := fun n ↦ ∑' k : ℕ, ((1 / 2 : ℝ) ^ (n + 1 + k)) • y (n + 1 + k)
    let d : ℕ → E := fun n ↦ (y n - C n • (∑ j ∈ Finset.range n, y j) - δ • t n)⁺
    have hdA : ∀ n, d n ∈ LatticeOrderedAddCommGroup.solidClosure A := fun n ↦
      ⟨x n, hnxt_mem n _, (abs_of_nonneg (hd_bounds n).1).trans_le (hd_bounds n).2⟩
    have hd_big : ∀ n, ε / 2 ≤ ‖d n‖ := fun n ↦ by
      have h1 : ε < ‖(y n - C n • (∑ j ∈ Finset.range n, y j))⁺‖ := by
        simpa [y, x, hstate_sum n] using hnxt_norm n (state n)
      have h2 : ‖(y n - C n • (∑ j ∈ Finset.range n, y j))⁺‖ ≤ ‖d n‖ + δ * M := by
        have hu := (norm_le_norm_of_nonneg_of_le (posPart_nonneg _) (hd_upper n)).trans
          (norm_add_le _ _)
        rw [norm_smul, Real.norm_of_nonneg hδ.le] at hu
        exact hu.trans (add_le_add_right (mul_le_mul_of_nonneg_left (ht n).2 hδ.le) _)
      have hδM : δ * M < ε / 2 := by
        dsimp [δ]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * M + 2)]
        linarith
      linarith
    have hge : ε / 2 ≤ 0 := ge_of_tendsto' (hA d hdA hd_disj) hd_big
    linarith
  obtain ⟨u, hu0, hu_pos⟩ := hex_u
  refine ⟨u, hu0, hu_pos, fun x hxA ↦ ?_⟩
  rw [← norm_abs_eq_norm]
  exact (norm_le_norm_of_nonneg_of_le (abs_nonneg _)
    (abs_sub_inf_sup_neg_le_posPart x u.1)).trans (hu_pos x hxA)

/-- If `y : ℕ → F` is weakly null (`toWeakSpace ℝ F (y n) → 0`) and `Set.range y` has compact
closure in `F`, then `y n → 0` in norm in `F`. -/
private lemma tendsto_zero_of_isCompact_closure_range_of_weakNull {y : ℕ → F}
    (hcpt : IsCompact (_root_.closure (Set.range y)))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ F (y n)) atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  rw [Filter.frequently_atTop] at hfreq
  have hstep : ∀ N : ℕ, ∃ k > N, ε ≤ dist (y k) 0 := fun N ↦ by
    obtain ⟨k, hk, hdist⟩ := hfreq (N + 1)
    exact ⟨k, by omega, hdist⟩
  choose nxt hnxt_gt hnxt_dist using hstep
  let pre : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ nxt prev
  let φ : ℕ → ℕ := fun n ↦ nxt (pre n)
  have hpre_succ : ∀ n, pre (n + 1) = φ n := fun _ ↦ rfl
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ by
    dsimp [φ]
    rw [hpre_succ]
    exact hnxt_gt (φ n)
  have hφ_dist : ∀ n, ε ≤ dist (y (φ n)) 0 := fun n ↦ hnxt_dist (pre n)
  obtain ⟨z, _, ψ, hψ_strict, hψ_lim⟩ :=
    hcpt.isSeqCompact (fun n ↦ subset_closure (mem_range_self (φ n)))
  have hw1 : Tendsto (fun n ↦ toWeakSpace ℝ F (y (φ (ψ n)))) atTop (𝓝 (toWeakSpace ℝ F z)) :=
    ((toWeakSpaceCLM ℝ F).continuous.tendsto z).comp hψ_lim
  have hw2 : Tendsto (fun n ↦ toWeakSpace ℝ F (y (φ (ψ n)))) atTop (𝓝 0) :=
    hweak.comp (hφ_strict.comp hψ_strict).tendsto_atTop
  have hz0 : z = 0 := (toWeakSpace ℝ F).injective (tendsto_nhds_unique hw1 hw2)
  subst hz0
  have hdist0 : Tendsto (fun n ↦ dist (y (φ (ψ n))) 0) atTop (𝓝 (dist (0 : F) 0)) :=
    hψ_lim.dist tendsto_const_nhds
  rw [dist_self] at hdist0
  have hge : ε ≤ 0 := ge_of_tendsto' hdist0 fun n ↦ hφ_dist (ψ n)
  linarith

/-- **Theorem 3.5 of [Khabaoui et al., 2023]**: a continuous linear operator `T : E →L[ℝ] F` from a
real Banach lattice `E` to a Banach space `F` is `Lwcc` if and only if its restriction
`T.comp (NormedSpace.orderContinuousPart E).subtypeL` to the order-continuous ideal
`E^a = NormedSpace.orderContinuousPart E` is `AM`-compact. -/
theorem isLwccOp_iff_isAMCompactOp_restrict_orderContinuousPart
    [CompleteSpace E] [CompleteSpace F] (T : E →L[ℝ] F) :
    IsLwccOp T ↔ IsAMCompactOp (T.comp (NormedSpace.orderContinuousPart E).subtypeL) := by
  let Ea := NormedSpace.orderContinuousPart E
  rw [isAMCompactOp_iff_forall_nonneg_Icc_neg]
  refine ⟨fun hLwcc u hu0 ↦ ?_, fun hAM x hx_lwc hx_weak ↦ ?_⟩
  · refine isCompact_iff_isSeqCompact.mpr fun y hy ↦ ?_
    have hy_dense : ∀ n, ∃ x : Ea, x ∈ Set.Icc (-u) u ∧
        dist (T x.1) (y n) < (1 / 2 : ℝ) ^ n := fun n ↦ by
      obtain ⟨w, ⟨x, hxIcc, rfl⟩, hdist⟩ :=
        Metric.mem_closure_iff.mp (hy n) ((1 / 2 : ℝ) ^ n) (by positivity)
      exact ⟨x, hxIcc, by simpa [dist_comm] using hdist⟩
    choose x hxIcc hx_dist using hy_dense
    obtain ⟨x₀, hx₀Icc, φ, hφ_strict, hφ_weak⟩ :=
      exists_subseq_weakTendsto_of_mem_Icc_of_hasOrderContinuousNorm hxIcc
    let z : ℕ → E := fun n ↦ (x (φ n) - x₀).1
    have hz_lwc : NormedSpace.IsLwcSet (Set.range z) := by
      have hsub : Set.range z ⊆ Subtype.val '' (Set.Icc (-(2 • u)) (2 • u) : Set Ea) := by
        rintro _ ⟨n, rfl⟩
        refine ⟨x (φ n) - x₀, ⟨?_, ?_⟩, rfl⟩
        · calc -(2 • u) = -u - u := by rw [two_nsmul, neg_add, sub_eq_add_neg]
            _ ≤ x (φ n) - x₀ := sub_le_sub (hxIcc (φ n)).1 hx₀Icc.2
        · calc x (φ n) - x₀ ≤ u - (-u) := sub_le_sub (hxIcc (φ n)).2 hx₀Icc.1
            _ = 2 • u := by rw [sub_neg_eq_add, two_nsmul]
      have hIcc_lwc : NormedSpace.IsLwcSet
          (Subtype.val '' (Set.Icc (-(2 • u)) (2 • u) : Set Ea)) := by
        rw [isLwcSet_iff_nonneg]
        intro d hd0 hd_mem hd_disj
        have hd_le : ∀ n, |d n| ≤ |(2 • u).1| := fun n ↦ by
          obtain ⟨_, ⟨w, ⟨hw1, hw2⟩, rfl⟩, hdw⟩ := hd_mem n
          have hw_abs : |w.1| ≤ (2 • u).1 := by
            refine sup_le hw2 ?_
            have h1 : -(2 • u).1 ≤ w.1 := hw1
            exact neg_le.mp h1
          exact hdw.trans (hw_abs.trans (le_abs_self _))
        exact (2 • u).2 d hd_disj hd_le
      exact hIcc_lwc.subset hsub
    have hz_weak : Tendsto (fun n ↦ toWeakSpace ℝ E (z n)) atTop (𝓝 0) := by
      have hsub_weak : Tendsto (fun n ↦ toWeakSpace ℝ Ea (x (φ n) - x₀)) atTop (𝓝 0) := by
        have h1 := hφ_weak.sub (tendsto_const_nhds (x := toWeakSpace ℝ Ea x₀))
        rw [sub_self] at h1
        exact h1.congr fun n ↦ (map_sub (toWeakSpace ℝ Ea) (x (φ n)) x₀).symm
      have hmap := ((WeakSpace.map Ea.subtypeL).continuous.tendsto 0).comp hsub_weak
      rw [map_zero] at hmap
      exact hmap
    have hTz_lim : Tendsto (fun n ↦ T (z n)) atTop (𝓝 0) := hLwcc z hz_lwc hz_weak
    have hTx_lim : Tendsto (fun n ↦ T (x (φ n)).1) atTop (𝓝 (T x₀.1)) := by
      have h1 := hTz_lim.add (tendsto_const_nhds (x := T x₀.1))
      simpa [z, map_sub, sub_add_cancel] using h1
    have hdiff_zero : Tendsto (fun n ↦ y (φ n) - T (x (φ n)).1) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hpow0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (hpow0.comp hφ_strict.tendsto_atTop)
      rw [← dist_eq_norm, dist_comm]
      exact (hx_dist (φ n)).le
    have hy_lim : Tendsto (y ∘ φ) atTop (𝓝 (T x₀.1)) := by
      have h1 := hTx_lim.add hdiff_zero
      rw [add_zero] at h1
      exact h1.congr fun n ↦ add_sub_cancel (T (x (φ n)).1) (y (φ n))
    exact ⟨T x₀.1, subset_closure ⟨x₀, hx₀Icc, rfl⟩, φ, hφ_strict, hy_lim⟩
  · have hbdd : Bornology.IsBounded (Set.range x) := by
      have hx0 : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E 0)) := by
        simpa using hx_weak
      exact hx0.isBounded_range_of_toWeakSpace
    have htb : TotallyBounded (Set.range (fun n ↦ T (x n))) := by
      rw [Metric.totallyBounded_iff]
      intro ε hε
      have hδ : 0 < ε / (2 * (‖T‖ + 1)) := div_pos hε (by positivity)
      obtain ⟨u, hu0, _, hu_approx⟩ :=
        exists_orderContinuousPart_approx_of_isLwcSet hx_lwc hbdd hδ
      have hK_tb : TotallyBounded ((T.comp Ea.subtypeL) '' Set.Icc (-u) u) :=
        (hAM u hu0).totallyBounded.subset subset_closure
      obtain ⟨t, ht_fin, ht_cov⟩ :=
        Metric.totallyBounded_iff.mp hK_tb (ε / 2) (half_pos hε)
      refine ⟨t, ht_fin, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hxE : x n ∈ Ea := hx_lwc.subset_orderContinuousPart (mem_range_self n)
      let xEa : Ea := ⟨x n, hxE⟩
      let wEa : Ea := (xEa ⊓ u) ⊔ (-u)
      have hwIcc : wEa ∈ Set.Icc (-u) u :=
        ⟨le_sup_right, sup_le inf_le_right (neg_le_self hu0)⟩
      have hw_img : T wEa.1 ∈ (T.comp Ea.subtypeL) '' Set.Icc (-u) u :=
        ⟨wEa, hwIcc, rfl⟩
      obtain ⟨c, hct, hwc⟩ := mem_iUnion₂.mp (ht_cov hw_img)
      refine mem_iUnion₂.mpr ⟨c, hct, ?_⟩
      rw [mem_ball] at hwc ⊢
      have hdist1 : dist (T (x n)) (T wEa.1) < ε / 2 := by
        rw [dist_eq_norm, ← map_sub]
        calc ‖T (x n - wEa.1)‖ ≤ ‖T‖ * ‖x n - wEa.1‖ := T.le_opNorm _
          _ ≤ ‖T‖ * (ε / (2 * (‖T‖ + 1))) :=
              mul_le_mul_of_nonneg_left (hu_approx (x n) (mem_range_self n)) (norm_nonneg T)
          _ < (‖T‖ + 1) * (ε / (2 * (‖T‖ + 1))) :=
              mul_lt_mul_of_pos_right (lt_add_one ‖T‖) hδ
          _ = ε / 2 := by
              have hpos : ‖T‖ + 1 ≠ 0 := by positivity
              field_simp [hpos]
      exact (dist_triangle (T (x n)) (T wEa.1) c).trans_lt (by linarith)
    have hcpt : IsCompact (_root_.closure (Set.range (fun n ↦ T (x n)))) :=
      isCompact_iff_totallyBounded_isComplete.mpr ⟨htb.closure, isClosed_closure.isComplete⟩
    have hT_weak : Tendsto (fun n ↦ toWeakSpace ℝ F (T (x n))) atTop (𝓝 0) := by
      have h1 := ((WeakSpace.map T).continuous.tendsto 0).comp hx_weak
      rw [map_zero] at h1
      exact h1
    exact tendsto_zero_of_isCompact_closure_range_of_weakNull hcpt hT_weak

/-- In a real Banach lattice `E` with order-continuous norm, every element belongs to
`NormedSpace.orderContinuousPart E`. -/
theorem mem_orderContinuousPart_of_hasOrderContinuousNorm [HasOrderContinuousNorm E] (x : E) :
    x ∈ NormedSpace.orderContinuousPart E :=
  isLwcSet_singleton_iff_mem_orderContinuousPart.mp
    (isLwcSet_singleton_of_hasOrderContinuousNorm x)

/-- When a real Banach lattice `E` has order-continuous norm (`HasOrderContinuousNorm E`), an
operator `T : E →L[ℝ] F` into a Banach space `F` is `Lwcc` if and only if it is `AM`-compact. -/
theorem isLwccOp_iff_isAMCompactOp_of_hasOrderContinuousNorm
    [CompleteSpace E] [CompleteSpace F] [HasOrderContinuousNorm E]
    (T : E →L[ℝ] F) :
    IsLwccOp T ↔ IsAMCompactOp T := by
  rw [isLwccOp_iff_isAMCompactOp_restrict_orderContinuousPart,
    isAMCompactOp_iff_forall_nonneg_Icc_neg, isAMCompactOp_iff_forall_nonneg_Icc_neg]
  let Ea := NormedSpace.orderContinuousPart E
  refine ⟨fun h u hu0 ↦ ?_, fun h u hu0 ↦ ?_⟩
  · let uEa : Ea := ⟨u, mem_orderContinuousPart_of_hasOrderContinuousNorm u⟩
    have himg : T '' Set.Icc (-u) u = (T.comp Ea.subtypeL) '' Set.Icc (-uEa) uEa := by
      ext y; simp only [mem_image, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, mem_orderContinuousPart_of_hasOrderContinuousNorm x⟩, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.1, hx, rfl⟩
    rw [himg]
    exact h uEa hu0
  · have himg : (T.comp Ea.subtypeL) '' Set.Icc (-u) u = T '' Set.Icc (-u.1) u.1 := by
      ext y; simp only [mem_image, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x.1, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, mem_orderContinuousPart_of_hasOrderContinuousNorm x⟩, hx, rfl⟩
    rw [himg]
    exact h u.1 hu0

end Theorem35Khabaoui

/-! ### Section 3: Corollary 3.1 of [Khabaoui 2023] (Discrete Order-Continuous Ideals $E^a$) -/

section DiscreteOrderContinuousPart

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [Lattice G]
  [IsOrderedAddMonoid G] [PosSMulMono ℝ G] [HasSolidNorm G] [CompleteSpace G]

omit [CompleteSpace G] in
/-- In a real Banach lattice `G` with order-continuous norm, for any `0 ≤ a : G` and `0 ≤ v : G`,
the principal band projection `principalBandProj ha v` is a component of `v`
(`BanachLattice.IsComponent v (principalBandProj ha v)`). -/
private lemma isComponent_principalBandProj [HasOrderContinuousNorm G]
    {a v : G} (ha : 0 ≤ a) (hv : 0 ≤ v) :
    BanachLattice.IsComponent v (principalBandProj ha v) := by
  let c : G := principalBandProj ha v
  have hc0 : 0 ≤ c := principalBandProj_nonneg ha hv
  have hcv : c ≤ v := principalBandProj_le ha hv
  refine ⟨hc0, hcv, le_antisymm ?_ (le_inf hc0 (sub_nonneg.mpr hcv))⟩
  have hlim := tendsto_principalBandProj_of_nonneg ha hv
  have hle_c : ∀ n : ℕ, v ⊓ n • a ≤ c := fun n ↦
    ge_of_tendsto hlim <| Filter.eventually_atTop.mpr
      ⟨n, fun m hm ↦ inf_le_inf_left v (nsmul_le_nsmul_left ha hm)⟩
  let d : G := (v - c) ⊓ a
  have hd0 : 0 ≤ d := le_inf (sub_nonneg.mpr hcv) ha
  have hstep : ∀ n : ℕ, (v ⊓ n • a) + d ≤ v ⊓ (n + 1) • a := fun n ↦ by
    refine le_inf ?_ ?_
    · calc (v ⊓ n • a) + d ≤ c + (v - c) := add_le_add (hle_c n) inf_le_left
        _ = v := add_sub_cancel c v
    · rw [succ_nsmul]
      exact add_le_add inf_le_right inf_le_right
  have hd_zero : d = 0 := by
    have hadd_lim : Tendsto (fun n : ℕ ↦ (v ⊓ n • a) + d) atTop (𝓝 (c + d)) :=
      hlim.add tendsto_const_nhds
    have hsucc_lim : Tendsto (fun n : ℕ ↦ v ⊓ (n + 1) • a) atTop (𝓝 c) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    have hcd_le : c + d ≤ c :=
      le_of_tendsto_of_tendsto hadd_lim hsucc_lim (Filter.Eventually.of_forall hstep)
    exact le_antisymm (by simpa using sub_le_sub_right hcd_le c) hd0
  have hdisj_n : ∀ n : ℕ, (v ⊓ n • a) ⊓ (v - c) = 0 := fun n ↦ by
    refine le_antisymm ?_ (le_inf (le_inf hv (nsmul_nonneg ha n)) (sub_nonneg.mpr hcv))
    calc (v ⊓ n • a) ⊓ (v - c) ≤ (n • a) ⊓ (v - c) := inf_le_inf_right _ inf_le_right
      _ = (v - c) ⊓ n • a := inf_comm _ _
      _ = 0 := BanachLattice.inf_nsmul_eq_zero (sub_nonneg.mpr hcv) ha hd_zero n
  have hdiff_lim : Tendsto (fun n : ℕ ↦ ‖c - (v ⊓ n • a)‖) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := c)).sub hlim
    rw [sub_self] at h1
    exact tendsto_zero_iff_norm_tendsto_zero.mp h1
  have hbound : ∀ n : ℕ, ‖c ⊓ (v - c)‖ ≤ ‖c - (v ⊓ n • a)‖ := fun n ↦ by
    have hinf_le : c ⊓ (v - c) ≤ c - (v ⊓ n • a) := by
      have h1 : c ⊓ (v - c) ≤ ((v ⊓ n • a) + (c - (v ⊓ n • a))) ⊓ (v - c) :=
        inf_le_inf (add_sub_cancel (v ⊓ n • a) c).symm.le le_rfl
      have h2 : ((v ⊓ n • a) + (c - (v ⊓ n • a))) ⊓ (v - c) ≤
          (v ⊓ n • a) ⊓ (v - c) + (c - (v ⊓ n • a)) ⊓ (v - c) :=
        BanachLattice.add_inf_le_add_inf (le_inf hv (nsmul_nonneg ha n))
          (sub_nonneg.mpr (hle_c n)) (sub_nonneg.mpr hcv)
      rw [hdisj_n n, zero_add] at h2
      exact (h1.trans h2).trans inf_le_left
    exact norm_le_norm_of_nonneg_of_le (le_inf hc0 (sub_nonneg.mpr hcv)) hinf_le
  have hnorm0 : ‖c ⊓ (v - c)‖ ≤ 0 := ge_of_tendsto' hdiff_lim hbound
  exact (norm_le_zero_iff.mp hnorm0).le

omit [HasSolidNorm G] [CompleteSpace G] in
private lemma isAtom_smul_of_pos {a : G} (ha : VectorLattice.IsAtom a) (ha0 : 0 ≤ a)
    {r : ℝ} (hr : 0 < r) :
    VectorLattice.IsAtom (r • a) := by
  have hra0 : 0 ≤ r • a := smul_nonneg hr.le ha0
  refine ⟨smul_ne_zero hr.ne' ha.1, fun x y hx hxu hy hyu hxy ↦ ?_⟩
  have hinv : 0 < r⁻¹ := inv_pos.mpr hr
  have hx' : r⁻¹ • x ≤ |a| := by
    rw [abs_of_nonneg hra0] at hxu
    rw [abs_of_nonneg ha0]
    have h1 := smul_le_smul_of_nonneg_left hxu hinv.le
    rwa [inv_smul_smul₀ hr.ne'] at h1
  have hy' : r⁻¹ • y ≤ |a| := by
    rw [abs_of_nonneg hra0] at hyu
    rw [abs_of_nonneg ha0]
    have h1 := smul_le_smul_of_nonneg_left hyu hinv.le
    rwa [inv_smul_smul₀ hr.ne'] at h1
  have hdisj' : VectorLattice.Disjoint (r⁻¹ • x) (r⁻¹ • y) :=
    VectorLattice.disjoint_smul_left r⁻¹ (VectorLattice.disjoint_smul_right r⁻¹ hxy)
  rcases ha.2 (smul_nonneg hinv.le hx) hx' (smul_nonneg hinv.le hy) hy' hdisj' with hx0 | hy0
  · exact Or.inl ((smul_eq_zero.mp hx0).resolve_left hinv.ne')
  · exact Or.inr ((smul_eq_zero.mp hy0).resolve_left hinv.ne')

omit [CompleteSpace G] in
/-- In a real Banach lattice `G` with order-continuous norm, if `a` is an atom with `0 < a ≤ v`,
then `c := principalBandProj ha.le v` is a positive atom and a component of `v` whose symmetric
order interval `Set.Icc (-c) c` is norm-compact. -/
private lemma exists_isComponent_isCompact_Icc_of_isAtom [HasOrderContinuousNorm G]
    {a v : G} (ha_pos : 0 < a) (hav : a ≤ v) (ha_atom : VectorLattice.IsAtom a) :
    ∃ c : G, 0 < c ∧ BanachLattice.IsComponent v c ∧ IsCompact (Set.Icc (-c) c) := by
  have hv0 : 0 ≤ v := ha_pos.le.trans hav
  let c : G := principalBandProj ha_pos.le v
  have hc_comp : BanachLattice.IsComponent v c := isComponent_principalBandProj ha_pos.le hv0
  have ha_le_c : a ≤ c := by
    have hlim := tendsto_principalBandProj_of_nonneg ha_pos.le hv0
    refine ge_of_tendsto hlim <| Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    exact le_inf hav ((one_nsmul a).symm.le.trans (nsmul_le_nsmul_left ha_pos.le hn))
  have hc_pos : 0 < c := ha_pos.trans_le ha_le_c
  have hn_span : ∀ n : ℕ, ∃ r : ℝ, 0 ≤ r ∧ v ⊓ n • a = r • a := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨0, le_rfl, by simp [inf_eq_right.mpr hv0]⟩
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hna_atom : VectorLattice.IsAtom ((n : ℝ) • a) :=
        isAtom_smul_of_pos ha_atom ha_pos.le hn_pos
      have hna0 : 0 ≤ (n : ℝ) • a := smul_nonneg hn_pos.le ha_pos.le
      have hle : v ⊓ n • a ≤ (n : ℝ) • a := by
        rw [Nat.cast_smul_eq_nsmul]; exact inf_le_right
      obtain ⟨t, ht0, _, ht_eq⟩ := VectorLattice.eq_smul_of_nonneg_le_of_isAtom hna_atom hna0
        (le_inf hv0 (nsmul_nonneg ha_pos.le n)) hle
      exact ⟨t * (n : ℝ), mul_nonneg ht0 hn_pos.le, by rw [ht_eq, smul_smul]⟩
  choose r hr0 hr_eq using hn_span
  have ha_norm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_pos.ne'
  have hr_cauchy : CauchySeq r := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hlim := tendsto_principalBandProj_of_nonneg ha_pos.le hv0
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε * ‖a‖) (mul_pos hε ha_norm_pos)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have hdist := hN m hm k hk
    rw [dist_eq_norm, hr_eq m, hr_eq k, ← sub_smul, norm_smul, Real.norm_eq_abs,
      ← Real.dist_eq] at hdist
    exact (mul_lt_mul_iff_left₀ ha_norm_pos).mp hdist
  obtain ⟨r₀, hr₀_lim⟩ := CompleteSpace.complete hr_cauchy
  have hr₀_nonneg : 0 ≤ r₀ := ge_of_tendsto' hr₀_lim hr0
  have hc_eq_smul : c = r₀ • a := by
    have hlim1 : Tendsto (fun n : ℕ ↦ v ⊓ n • a) atTop (𝓝 c) :=
      tendsto_principalBandProj_of_nonneg ha_pos.le hv0
    have hlim2 : Tendsto (fun n : ℕ ↦ v ⊓ n • a) atTop (𝓝 (r₀ • a)) :=
      (Filter.Tendsto.smul_const hr₀_lim a).congr fun n ↦ (hr_eq n).symm
    exact tendsto_nhds_unique hlim1 hlim2
  have hr₀_ne : r₀ ≠ 0 := fun h0 ↦ hc_pos.ne' (by simp [hc_eq_smul, h0])
  have hr₀_pos : 0 < r₀ := lt_of_le_of_ne hr₀_nonneg hr₀_ne.symm
  have hc_atom : VectorLattice.IsAtom c :=
    hc_eq_smul ▸ isAtom_smul_of_pos ha_atom ha_pos.le hr₀_pos
  have hc_cpt : IsCompact (Set.Icc (-c) c) := by
    rw [VectorLattice.Icc_neg_self_of_isAtom hc_atom hc_comp.1]
    exact isCompact_Icc.image (continuous_id.smul continuous_const)
  exact ⟨c, hc_pos, hc_comp, hc_cpt⟩

/-- In an atomic (`discrete`) real Banach lattice `G` with order-continuous norm, every order
interval `Set.Icc a b` is norm-compact. -/
theorem isCompact_Icc_of_isAtomic_of_hasOrderContinuousNorm
    [hOC : HasOrderContinuousNorm G] (hAtom : VectorLattice.IsAtomic G) (a b : G) :
    IsCompact (Set.Icc a b) := by
  suffices hsymm : ∀ u : G, 0 ≤ u → IsCompact (Set.Icc (-u) u) by
    let u : G := |a| + |b|
    have hu0 : 0 ≤ u := add_nonneg (abs_nonneg a) (abs_nonneg b)
    have hsub : Set.Icc a b ⊆ Set.Icc (-u) u := fun x ⟨hax, hxb⟩ ↦ by
      have h1 : -u ≤ a := by
        dsimp [u]; rw [neg_add]
        exact (add_le_of_nonpos_right (neg_nonpos.mpr (abs_nonneg b))).trans
          (neg_le.mp (neg_le_abs a))
      have h2 : b ≤ u := (le_abs_self b).trans (le_add_of_nonneg_left (abs_nonneg a))
      exact ⟨h1.trans hax, hxb.trans h2⟩
    exact (hsymm u hu0).of_isClosed_subset isClosed_Icc hsub
  intro u hu
  let S : Set G := {e : G | BanachLattice.IsComponent u e ∧ IsCompact (Set.Icc (-e) e)}
  have h0S : (0 : G) ∈ S := ⟨BanachLattice.isComponent_zero hu, by simp⟩
  have hSne : S.Nonempty := ⟨0, h0S⟩
  have hSnonneg : ∀ e ∈ S, 0 ≤ e := fun _ he ↦ he.1.1
  have hSdir : DirectedOn (· ≤ ·) S := fun e₁ he₁ e₂ he₂ ↦ by
    refine ⟨e₁ ⊔ e₂, ⟨he₁.1.sup_comp he₂.1, ?_⟩, le_sup_left, le_sup_right⟩
    have hsub : Set.Icc (-(e₁ ⊔ e₂)) (e₁ ⊔ e₂) ⊆ Set.Icc (-e₁) e₁ + Set.Icc (-e₂) e₂ := by
      intro x ⟨hx1, hx2⟩
      have hx_abs : |x| ≤ e₁ ⊔ e₂ := sup_le hx2 (neg_le.mp hx1)
      let x₁ : G := (x ⊓ e₁) ⊔ (-e₁)
      have hx₁_mem : x₁ ∈ Set.Icc (-e₁) e₁ :=
        ⟨le_sup_right, sup_le inf_le_right (neg_le_self he₁.1.1)⟩
      let x₂ : G := x - x₁
      have hx₂_abs : |x₂| ≤ e₂ := by
        have h1 := abs_sub_inf_sup_neg_le_posPart x e₁
        have h2 : (|x| - e₁)⁺ ≤ e₂ := by
          refine sup_le ?_ he₂.1.1
          calc |x| - e₁ ≤ (e₁ ⊔ e₂) - e₁ := sub_le_sub_right hx_abs e₁
            _ ≤ (e₁ + e₂) - e₁ := sub_le_sub_right
                (sup_le (le_add_of_nonneg_right he₂.1.1) (le_add_of_nonneg_left he₁.1.1)) e₁
            _ = e₂ := add_sub_cancel_left e₁ e₂
        exact h1.trans h2
      have hx₂_mem : x₂ ∈ Set.Icc (-e₂) e₂ :=
        ⟨neg_le.mp ((neg_le_abs x₂).trans hx₂_abs), (le_abs_self x₂).trans hx₂_abs⟩
      exact ⟨x₁, hx₁_mem, x₂, hx₂_mem, add_sub_cancel x₁ x⟩
    exact (he₁.2.add he₂.2).of_isClosed_subset isClosed_Icc hsub
  obtain ⟨e₀, he₀lim⟩ := hOC.exists_tendsto hSne hSnonneg hSdir ⟨u, fun _ he ↦ he.1.2.1⟩
  have : Nonempty S := hSne.to_subtype
  have : IsDirectedOrder S := ⟨fun a b ↦ by
    obtain ⟨c, hc, hac, hbc⟩ := hSdir a.1 a.2 b.1 b.2; exact ⟨⟨c, hc⟩, hac, hbc⟩⟩
  have he₀lub : IsLUB S e₀ := by
    have h1 := isLUB_of_tendsto_atTop (f := (Subtype.val : S → G)) (fun _ _ h ↦ h) he₀lim
    rwa [Subtype.range_coe] at h1
  have he₀_comp : BanachLattice.IsComponent u e₀ := by
    have h0 : 0 ≤ e₀ := he₀lub.1 h0S
    have hle : e₀ ≤ u := he₀lub.2 fun _ he ↦ he.1.2.1
    refine ⟨h0, hle, le_antisymm ?_ (le_inf h0 (sub_nonneg.mpr hle))⟩
    have hdiff_lim : Tendsto (fun e : S ↦ ‖e₀ - e.1‖) atTop (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := e₀)).sub he₀lim
      rw [sub_self] at h1
      exact tendsto_zero_iff_norm_tendsto_zero.mp h1
    have hbound : ∀ e : S, ‖e₀ ⊓ (u - e₀)‖ ≤ ‖e₀ - e.1‖ := fun e ↦ by
      have he_le : e.1 ≤ e₀ := he₀lub.1 e.2
      have hinf_le : e₀ ⊓ (u - e₀) ≤ e₀ - e.1 := by
        have h1 : e₀ ⊓ (u - e₀) ≤ (e.1 + (e₀ - e.1)) ⊓ (u - e.1) :=
          inf_le_inf (add_sub_cancel e.1 e₀).symm.le (sub_le_sub_left he_le u)
        have h2 : (e.1 + (e₀ - e.1)) ⊓ (u - e.1) ≤ e.1 ⊓ (u - e.1) + (e₀ - e.1) ⊓ (u - e.1) :=
          BanachLattice.add_inf_le_add_inf e.2.1.1 (sub_nonneg.mpr he_le)
            (sub_nonneg.mpr e.2.1.2.1)
        rw [e.2.1.2.2, zero_add] at h2
        exact (h1.trans h2).trans inf_le_left
      exact norm_le_norm_of_nonneg_of_le (le_inf h0 (sub_nonneg.mpr hle)) hinf_le
    have hnorm0 : ‖e₀ ⊓ (u - e₀)‖ ≤ 0 := ge_of_tendsto' hdiff_lim hbound
    exact (norm_le_zero_iff.mp hnorm0).le
  have he₀_cpt : IsCompact (Set.Icc (-e₀) e₀) := by
    refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_, isClosed_Icc.isComplete⟩
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨e, he_dist⟩ :=
      Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp he₀lim (ε / 2) (half_pos hε))
    have hdist_e : ‖e₀ - e.1‖ < ε / 2 := by
      simpa [dist_eq_norm, norm_sub_rev] using he_dist e le_rfl
    obtain ⟨t, ht_fin, ht_cov⟩ :=
      Metric.totallyBounded_iff.mp e.2.2.totallyBounded (ε / 2) (half_pos hε)
    refine ⟨t, ht_fin, fun x ⟨hx1, hx2⟩ ↦ ?_⟩
    have hx_abs : |x| ≤ e₀ := sup_le hx2 (neg_le.mp hx1)
    let y : G := (x ⊓ e.1) ⊔ (-e.1)
    have hy_mem : y ∈ Set.Icc (-e.1) e.1 :=
      ⟨le_sup_right, sup_le inf_le_right (neg_le_self e.2.1.1)⟩
    obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.mp (ht_cov hy_mem)
    refine mem_iUnion₂.mpr ⟨z, hzt, ?_⟩
    rw [mem_ball] at hyz ⊢
    have hxy : dist x y < ε / 2 := by
      rw [dist_eq_norm, ← norm_abs_eq_norm]
      have h1 : |x - y| ≤ e₀ - e.1 :=
        (abs_sub_inf_sup_neg_le_posPart x e.1).trans
          (sup_le (sub_le_sub_right hx_abs e.1) (sub_nonneg.mpr (he₀lub.1 e.2)))
      exact (norm_le_norm_of_nonneg_of_le (abs_nonneg _) h1).trans_lt hdist_e
    exact (dist_triangle x y z).trans_lt ((add_lt_add hxy hyz).trans_eq (add_halves ε))
  have he₀_eq_u : e₀ = u := by
    by_contra hne
    have hpos : 0 < u - e₀ := lt_of_le_of_ne (sub_nonneg.mpr he₀_comp.2.1)
      (sub_ne_zero.mpr (Ne.symm hne)).symm
    obtain ⟨a, ha_pos, ha_le, ha_atom⟩ := hAtom (u - e₀) hpos
    obtain ⟨c, hc_pos, hc_comp, hc_cpt⟩ :=
      exists_isComponent_isCompact_Icc_of_isAtom ha_pos ha_le ha_atom
    have hc_u : BanachLattice.IsComponent u c :=
      (he₀_comp.sub_self_comp hu).trans hc_comp
    have hc_S : c ∈ S := ⟨hc_u, hc_cpt⟩
    have hc_le_e₀ : c ≤ e₀ := he₀lub.1 hc_S
    have hc_le_inf : c ≤ e₀ ⊓ (u - e₀) := le_inf hc_le_e₀ hc_comp.2.1
    rw [he₀_comp.2.2] at hc_le_inf
    exact not_lt_of_ge hc_le_inf hc_pos
  rwa [← he₀_eq_u]

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
  [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Corollary 3.1 of [Khabaoui et al., 2023] (norm convergence of Lwc weakly null sequences)**:
if `E^a = NormedSpace.orderContinuousPart E` is discrete (`VectorLattice.IsAtomic`), then every
L-weakly compact weakly null sequence `x : ℕ → E` converges to `0` in norm (`‖x n‖ → 0`). -/
theorem tendsto_norm_of_isLwcSet_of_weakNull_of_isAtomic_orderContinuousPart
    (hAtom : VectorLattice.IsAtomic (NormedSpace.orderContinuousPart E))
    {x : ℕ → E} (hx_lwc : NormedSpace.IsLwcSet (Set.range x))
    (hx_weak : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 0) := by
  rw [← tendsto_zero_iff_norm_tendsto_zero]
  have hId : IsLwccOp (ContinuousLinearMap.id ℝ E) := by
    rw [isLwccOp_iff_isAMCompactOp_restrict_orderContinuousPart,
      isAMCompactOp_iff_forall_nonneg_Icc_neg]
    intro u _
    have himg : ((ContinuousLinearMap.id ℝ E).comp
        (NormedSpace.orderContinuousPart E).subtypeL) '' Set.Icc (-u) u =
        Subtype.val '' Set.Icc (-u) u := by
      ext y; simp
    rw [himg]
    have hcpt : IsCompact (Subtype.val '' Set.Icc (-u) u) :=
      (isCompact_Icc_of_isAtomic_of_hasOrderContinuousNorm hAtom (-u) u).image
        continuous_subtype_val
    rwa [hcpt.isClosed.closure_eq]
  exact hId x hx_lwc hx_weak

/-- **Corollary 3.1 of [Khabaoui et al., 2023] (modulus of Lwc weakly null sequences)**: if
`E^a = NormedSpace.orderContinuousPart E` is discrete (`VectorLattice.IsAtomic`), then for every
L-weakly compact weakly null sequence `x : ℕ → E`, the modulus sequence `fun n ↦ |x n|` is also
L-weakly compact, norm-null, and weakly null. -/
theorem isLwcSet_and_weakNull_abs_of_isAtomic_orderContinuousPart
    (hAtom : VectorLattice.IsAtomic (NormedSpace.orderContinuousPart E))
    {x : ℕ → E} (hx_lwc : NormedSpace.IsLwcSet (Set.range x))
    (hx_weak : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0)) :
    NormedSpace.IsLwcSet (Set.range fun n ↦ |x n|) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E |x n|) atTop (𝓝 0) := by
  refine ⟨?_, ?_⟩
  · intro d hd hd_disj
    refine hx_lwc d (fun n ↦ ?_) hd_disj
    obtain ⟨_, ⟨k, rfl⟩, hle⟩ := hd n
    exact ⟨x k, mem_range_self k, by simpa only [abs_abs] using hle⟩
  · have hnorm : Tendsto (fun n ↦ ‖|x n|‖) atTop (𝓝 0) := by
      simpa only [norm_abs_eq_norm] using
        tendsto_norm_of_isLwcSet_of_weakNull_of_isAtomic_orderContinuousPart hAtom hx_lwc hx_weak
    have hzero : Tendsto (fun n ↦ |x n|) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    exact ((toWeakSpaceCLM ℝ E).continuous.tendsto 0).comp hzero

/-- **Corollary 3.1 of [Khabaoui et al., 2023] (universal `Lwcc` property)**: if
`E^a = NormedSpace.orderContinuousPart E` is discrete (`VectorLattice.IsAtomic`), then every
continuous linear operator `T : E →L[ℝ] F` into any normed space `F` is `Lwcc`. -/
theorem isLwccOp_of_isAtomic_orderContinuousPart
    (hAtom : VectorLattice.IsAtomic (NormedSpace.orderContinuousPart E))
    (T : E →L[ℝ] F) : IsLwccOp T := by
  intro x hx_lwc hx_weak
  have hx_zero : Tendsto x atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_norm_of_isLwcSet_of_weakNull_of_isAtomic_orderContinuousPart hAtom hx_lwc hx_weak)
  have h1 := (T.continuous.tendsto 0).comp hx_zero
  rw [map_zero] at h1
  exact h1

end DiscreteOrderContinuousPart

end Papers.arxiv_2404_03668

end
