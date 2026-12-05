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

public import Papers.arxiv_2404_03668.Defs

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Order.ConditionallyCompleteLattice.Defs

/-!
# Adjoint and Dominated AM-Compactness for Regular Operators

This module formalizes two classical operator-theoretic results cited in the proofs of Theorem 1.1
and Theorem 1.2 of H. Khabaoui, K. El Fahri, and J. H'michane,
*"A note on the ideals $E^a$ which are discrete"* (`arXiv:2404.03668v1`):

1. **Adjoint `AM`-compactness for regular operators (Meyer-Nieberg, Proposition 3.7.23)**:
   - `Papers.arxiv_2404_03668.isLwccOp_of_isAMCompactOp`: every `AM`-compact operator
     `T : E →L[ℝ] F` from a real Banach lattice `E` into a Banach space `F` is `Lwcc`.
   - `Papers.arxiv_2404_03668.isAMCompactOp_of_isRegularOp_of_isAMCompactOp_dualMap`: if `E` and
     `F` are real Banach lattices, `F` has order-continuous norm, `T : E →L[ℝ] F` is regular, and
     its dual adjoint `OrderedDual.dualMap T` is `AM`-compact, then `T` is `AM`-compact.
2. **Dominated `AM`-compactness (Aqzzouz–Nouira–Zraoula, Theorem 2.10)**:
   - `Papers.arxiv_2404_03668.isAMCompactOp_of_nonneg_of_le_of_hasOrderContinuousNorm`: if `G` is
     a normed Riesz space, `F` is a real Banach lattice with order-continuous norm,
     `S, T : G →L[ℝ] F` satisfy `0 ≤ S ≤ T` on the positive cone of `G`, and `T` is `AM`-compact,
     then `S` is `AM`-compact.
-/

public section

open BanachLattice Bornology Filter Function Metric NormedSpace PaperLib PaperLib.NormedSpace Set
  Topology
open scoped Pointwise

namespace Papers.arxiv_2404_03668

/-! ### Section 1: Internal Lattice Helpers -/

section LatticeHelpers

private lemma abs_sub_inf_sup_neg_le_posPart {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] (x u : G) : |x - ((x ⊓ u) ⊔ (-u))| ≤ (|x| - u)⁺ := by
  refine sup_le ?_ ?_
  · calc x - ((x ⊓ u) ⊔ (-u)) ≤ x - (x ⊓ u) := sub_le_sub_left le_sup_left x
      _ = (x - u)⁺ := by rw [sub_inf, sub_self, sup_comm, posPart_def]
      _ ≤ (|x| - u)⁺ := sup_le_sup_right (sub_le_sub_right (le_abs_self x) u) 0
  · rw [neg_sub]
    calc ((x ⊓ u) ⊔ (-u)) - x ≤ (x ⊔ (-u)) - x :=
          sub_le_sub_right (sup_le_sup_right inf_le_left (-u)) x
      _ ≤ (-x - u)⁺ := sub_le_iff_le_add.mpr (sup_le (le_add_of_nonneg_left (posPart_nonneg _))
          (by calc -u = (-x - u) + x := by abel
                _ ≤ (-x - u)⁺ + x := add_le_add_left (le_posPart _) x))
      _ ≤ (|x| - u)⁺ := sup_le_sup_right (sub_le_sub_right (neg_le_abs x) u) 0

private lemma abs_sum_le_sum_abs {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {ι : Type*} (s : Finset ι) (f : ι → G) :
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (abs_add_le (f a) (∑ i ∈ s, f i)).trans (add_le_add le_rfl ih)

private lemma monotone_of_map_nonneg {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E] [IsOrderedAddMonoid E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [PartialOrder F] [IsOrderedAddMonoid F]
    {T : E →L[ℝ] F} (hT : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) : Monotone T := fun _ _ hab ↦ by
  have h := hT (sub_nonneg.mpr hab); rwa [map_sub, sub_nonneg] at h

private lemma abs_map_le_map_abs_of_nonneg {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    {T : E →L[ℝ] F} (hT : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) (x : E) : |T x| ≤ T |x| := by
  have hmono := monotone_of_map_nonneg hT
  exact sup_le (hmono (le_abs_self x)) (by rw [← map_neg]; exact hmono (neg_le_abs x))

end LatticeHelpers

/-! ### Section 2: Adjoint AM-Compactness for Regular Operators (Meyer-Nieberg Prop. 3.7.23) -/

section AdjointAMCompact

/-- Every `AM`-compact operator `T : E →L[ℝ] F` from a real Banach lattice `E` into a Banach space
`F` is `Lwcc`. -/
theorem isLwccOp_of_isAMCompactOp
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {T : E →L[ℝ] F} (hT : IsAMCompactOp T) :
    IsLwccOp T := by
  rw [isLwccOp_iff_isAMCompactOp_restrict_orderContinuousPart, isAMCompactOp_iff]
  intro a b
  have hsub : (T.comp (NormedSpace.orderContinuousPart E).subtypeL) '' Set.Icc a b ⊆
      T '' Set.Icc a.1 b.1 := by rintro _ ⟨x, hx, rfl⟩; exact ⟨x.1, hx, rfl⟩
  exact (isAMCompactOp_iff.mp hT a.1 b.1).of_isClosed_subset isClosed_closure (closure_mono hsub)

/-- **Dodds–Fremlin dual order-interval approximation lemma**: in a real Banach lattice `F` with
order-continuous norm, for every `0 ≤ v : F` and `ε > 0`, there exists `0 ≤ ψ : OrderedDual F`
such that `OrderedDual.ofOrderedDual (|φ| - ψ)⁺ v ≤ ε` and
`|OrderedDual.ofOrderedDual (φ - ((φ ⊓ ψ) ⊔ (-ψ))) y| ≤ ε` for all
`φ ∈ Metric.closedBall (0 : OrderedDual F) 1` and `y ∈ Set.Icc (-v) v`. -/
private lemma exists_orderedDual_approx_of_hasOrderContinuousNorm
    {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] [HasOrderContinuousNorm F]
    {v : F} (hv : 0 ≤ v) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : OrderedDual F, 0 ≤ ψ ∧
      (∀ φ ∈ Metric.closedBall (0 : OrderedDual F) 1,
        OrderedDual.ofOrderedDual (|φ| - ψ)⁺ v ≤ ε) ∧
      (∀ φ ∈ Metric.closedBall (0 : OrderedDual F) 1,
        ∀ y ∈ Set.Icc (-v) v,
          |OrderedDual.ofOrderedDual (φ - ((φ ⊓ ψ) ⊔ (-ψ))) y| ≤ ε) := by
  let A : Set F := Set.Icc (-v) v
  let B : Set (OrderedDual F) := Metric.closedBall (0 : OrderedDual F) 1
  have hAne : A.Nonempty := ⟨0, neg_nonpos.mpr hv, hv⟩
  have hAbdd : Bornology.IsBounded A := isBounded_iff_forall_norm_le.mpr ⟨‖v‖, fun y ⟨hy1, hy2⟩ ↦ by
    rw [← norm_abs_eq_norm]
    exact norm_le_norm_of_nonneg_of_le (abs_nonneg y) (sup_le hy2 (neg_le.mp hy1))⟩
  have hBne : B.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hA_lwc : NormedSpace.IsLwcSet A :=
    NormedSpace.isLwcSet_Icc_of_hasOrderContinuousNorm (-v) v
  have hA_unif : ∀ a : ℕ → F, (∀ n, a n ∈ LatticeOrderedAddCommGroup.solidClosure A) →
      (∀ m n, m ≠ n → VectorLattice.Disjoint (a m) (a n)) →
      ∀ η > 0, ∃ N, ∀ n ≥ N, ∀ b ∈ B, |OrderedDual.ofOrderedDual b (a n)| < η := by
    intro a ha ha_disj η hη
    obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp (hA_lwc a ha ha_disj) η hη)
    refine ⟨N, fun n hn b hb ↦ ?_⟩
    have han : ‖a n‖ < η := by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN n hn
    have hb1 : ‖b‖ ≤ 1 := by simpa [B] using hb
    calc |OrderedDual.ofOrderedDual b (a n)|
        = ‖OrderedDual.ofOrderedDual b (a n)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖b‖ * ‖a n‖ := (OrderedDual.ofOrderedDual b).le_opNorm (a n)
      _ ≤ 1 * ‖a n‖ := mul_le_mul_of_nonneg_right hb1 (norm_nonneg _)
      _ < η := by linarith
  have hB_unif :=
    (NormedSpace.burkinshaw_dodds hAne hAbdd hBne Metric.isBounded_closedBall).mp hA_unif
  have hd_tendsto : ∀ d : ℕ → OrderedDual F, (∀ n, 0 ≤ d n) →
      (∀ n, d n ∈ LatticeOrderedAddCommGroup.solidClosure B) →
      (∀ m n, m ≠ n → VectorLattice.Disjoint (d m) (d n)) →
      Tendsto (fun n ↦ OrderedDual.ofOrderedDual (d n) v) atTop (𝓝 0) := by
    intro d hd0 hdB hd_disj
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨N, hN⟩ := hB_unif d hdB hd_disj η hη
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hvA : v ∈ A := ⟨(neg_nonpos.mpr hv).trans hv, le_rfl⟩
    simpa [Real.dist_eq, abs_of_nonneg (hd0 n v hv)] using hN n hn v hvA
  have hex_ψ : ∃ ψ : OrderedDual F, 0 ≤ ψ ∧
      ∀ φ ∈ B, OrderedDual.ofOrderedDual (|φ| - ψ)⁺ v ≤ ε := by
    by_contra hno; push Not at hno
    let δ : ℝ := ε / (2 * ‖v‖ + 2)
    have hδ : 0 < δ := div_pos hε (by positivity)
    let C : ℕ → ℝ := fun n ↦ (Nat.ceil (δ⁻¹ * (2 : ℝ) ^ n) : ℝ) + 1
    have hCpos : ∀ n, 0 < C n := fun n ↦ by dsimp [C]; positivity
    have hCge : ∀ n, δ⁻¹ * (2 : ℝ) ^ n ≤ C n := fun n ↦ by
      dsimp [C]; linarith [Nat.le_ceil (δ⁻¹ * (2 : ℝ) ^ n)]
    have hstep : ∀ (n : ℕ) (s : {s : OrderedDual F // 0 ≤ s}),
        ∃ φ ∈ B, ε < OrderedDual.ofOrderedDual (|φ| - C n • s.1)⁺ v :=
      fun n s ↦ hno (C n • s.1) (smul_nonneg (hCpos n).le s.2)
    let nxt : ∀ (n : ℕ) (s : {s : OrderedDual F // 0 ≤ s}), OrderedDual F :=
      fun n s ↦ Classical.choose (hstep n s)
    have hnxt_mem : ∀ n s, nxt n s ∈ B := fun n s ↦ (Classical.choose_spec (hstep n s)).1
    have hnxt_val : ∀ n s, ε < OrderedDual.ofOrderedDual (|nxt n s| - C n • s.1)⁺ v :=
      fun n s ↦ (Classical.choose_spec (hstep n s)).2
    let state : ℕ → {s : OrderedDual F // 0 ≤ s} := Nat.rec ⟨0, le_rfl⟩ fun n prev ↦
      ⟨prev.1 + |nxt n prev|, add_nonneg prev.2 (abs_nonneg _)⟩
    let φSeq : ℕ → OrderedDual F := fun n ↦ nxt n (state n)
    have hstate_sum : ∀ n, (state n).1 = ∑ j ∈ Finset.range n, |φSeq j| := fun n ↦ by
      induction n with
      | zero => simp [state]
      | succ n ih => change (state n).1 + |φSeq n| = _; rw [ih, Finset.sum_range_succ]
    let y : ℕ → OrderedDual F := fun n ↦ |φSeq n|
    have hy0 : ∀ n, 0 ≤ y n := fun n ↦ abs_nonneg (φSeq n)
    have hy1 : ∀ n, ‖y n‖ ≤ 1 := fun n ↦ by
      rw [norm_abs_eq_norm]; simpa [B] using hnxt_mem n (state n)
    obtain ⟨ht, hd_bounds, hd_disj, _, hd_upper⟩ :=
      exists_disjointify_seq hy0 zero_le_one hy1 hδ hCpos hCge
    let t : ℕ → OrderedDual F :=
      fun n ↦ ∑' k : ℕ, ((1 / 2 : ℝ) ^ (n + 1 + k)) • y (n + 1 + k)
    let d : ℕ → OrderedDual F :=
      fun n ↦ (y n - C n • (∑ j ∈ Finset.range n, y j) - δ • t n)⁺
    have hdB : ∀ n, d n ∈ LatticeOrderedAddCommGroup.solidClosure B := fun n ↦
      ⟨φSeq n, hnxt_mem n (state n), (abs_of_nonneg (hd_bounds n).1).trans_le (hd_bounds n).2⟩
    have hd_big : ∀ n, ε / 2 ≤ OrderedDual.ofOrderedDual (d n) v := fun n ↦ by
      have h1 : ε < OrderedDual.ofOrderedDual (y n - C n • (∑ j ∈ Finset.range n, y j))⁺ v := by
        simpa [y, φSeq, hstate_sum n] using hnxt_val n (state n)
      have h2 : OrderedDual.ofOrderedDual (y n - C n • (∑ j ∈ Finset.range n, y j))⁺ v ≤
          OrderedDual.ofOrderedDual (d n) v + δ * ‖v‖ := by
        have hu := hd_upper n v hv
        rw [map_add, add_apply, map_smul, smul_apply, smul_eq_mul] at hu
        have htv : OrderedDual.ofOrderedDual (t n) v ≤ ‖v‖ :=
          (Real.le_norm_self _).trans (((OrderedDual.ofOrderedDual (t n)).le_opNorm v).trans
            ((mul_le_mul_of_nonneg_right (ht n).2 (norm_nonneg v)).trans_eq (one_mul ‖v‖)))
        exact hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left htv hδ.le))
      have hδv : δ * ‖v‖ < ε / 2 := by
        dsimp [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ‖v‖ + 2)]
        linarith
      linarith
    have hge : ε / 2 ≤ 0 :=
      ge_of_tendsto' (hd_tendsto d (fun n ↦ (hd_bounds n).1) hdB hd_disj) hd_big
    linarith
  obtain ⟨ψ, hψ0, hψ_pos⟩ := hex_ψ
  refine ⟨ψ, hψ0, hψ_pos, fun φ hφ y ⟨hy1, hy2⟩ ↦ ?_⟩
  let g : OrderedDual F := φ - ((φ ⊓ ψ) ⊔ (-ψ))
  have hy_abs : |y| ≤ v := sup_le hy2 (neg_le.mp hy1)
  have h1 : |OrderedDual.ofOrderedDual g y| ≤ OrderedDual.ofOrderedDual |g| |y| :=
    OrderedDual.abs_apply_le_abs_apply g y
  have h2 : OrderedDual.ofOrderedDual |g| |y| ≤ OrderedDual.ofOrderedDual |g| v := by
    have h := OrderedDual.nonneg_iff.mp (abs_nonneg g) _ (sub_nonneg.mpr hy_abs)
    rw [map_sub] at h; linarith
  have h3 : OrderedDual.ofOrderedDual |g| v ≤ OrderedDual.ofOrderedDual (|φ| - ψ)⁺ v :=
    abs_sub_inf_sup_neg_le_posPart φ ψ v hv
  exact (h1.trans (h2.trans h3)).trans (hψ_pos φ hφ)

/-- **Proposition 3.7.23 of Meyer-Nieberg [Mey]**: if `E` and `F` are real Banach lattices, `F` has
order-continuous norm, `T : E →L[ℝ] F` is regular, and its dual adjoint `OrderedDual.dualMap T` is
`AM`-compact, then `T` is `AM`-compact. -/
theorem isAMCompactOp_of_isRegularOp_of_isAMCompactOp_dualMap
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] [HasOrderContinuousNorm F]
    {T : E →L[ℝ] F} (hT_reg : T.IsRegularOp)
    (hT_dual : IsAMCompactOp (OrderedDual.dualMap T)) :
    IsAMCompactOp T := by
  rw [isAMCompactOp_iff_forall_nonneg_Icc_neg]
  intro u hu0
  obtain ⟨T₁, T₂, hT₁, hT₂, hT_eq⟩ := hT_reg
  let v : F := T₁ u + T₂ u
  have hv0 : 0 ≤ v := add_nonneg (hT₁ hu0) (hT₂ hu0)
  have hT_Icc : ∀ x ∈ Set.Icc (-u) u, |T x| ≤ v := fun x ⟨hx1, hx2⟩ ↦ by
    have hx_abs : |x| ≤ u := sup_le hx2 (neg_le.mp hx1)
    have h1 := (abs_map_le_map_abs_of_nonneg hT₁ x).trans (monotone_of_map_nonneg hT₁ hx_abs)
    have h2 := (abs_map_le_map_abs_of_nonneg hT₂ x).trans (monotone_of_map_nonneg hT₂ hx_abs)
    rw [hT_eq, sub_apply, sub_eq_add_neg]
    calc |T₁ x + -T₂ x| ≤ |T₁ x| + |-T₂ x| := abs_add_le _ _
      _ = |T₁ x| + |T₂ x| := by rw [abs_neg]
      _ ≤ T₁ u + T₂ u := add_le_add h1 h2
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨TotallyBounded.closure ?_,
    isClosed_closure.isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨ψ, hψ0, _, hψ_approx⟩ :=
    exists_orderedDual_approx_of_hasOrderContinuousNorm (v := 2 • v)
      (nsmul_nonneg hv0 2) (ε := ε / 4) (by positivity)
  have hK_tb : TotallyBounded (OrderedDual.dualMap T '' Set.Icc (-ψ) ψ) :=
    (isAMCompactOp_iff.mp hT_dual (-ψ) ψ).totallyBounded.subset subset_closure
  let δ : ℝ := ε / (4 * (2 * ‖u‖ + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨s, hs_fin, hs_cov⟩ := Metric.totallyBounded_iff.mp hK_tb δ hδ
  have : Finite s := hs_fin.to_subtype
  have : Fintype s := Fintype.ofFinite s
  let Φ : E → (s → ℝ) := fun x f ↦ OrderedDual.ofOrderedDual f.1 x
  have hΦ_tb : TotallyBounded (Φ '' Set.Icc (-u) u) := by
    let box : Set (s → ℝ) :=
      Set.pi Set.univ fun f : s ↦ Set.Icc (-(‖f.1‖ * ‖u‖)) (‖f.1‖ * ‖u‖)
    refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).totallyBounded.subset (s₁ := _) (s₂ := box) ?_
    rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩ f -
    have hx_norm : ‖x‖ ≤ ‖u‖ := by
      rw [← norm_abs_eq_norm]
      exact norm_le_norm_of_nonneg_of_le (abs_nonneg x) (sup_le hx2 (neg_le.mp hx1))
    exact abs_le.mp ((Real.norm_eq_abs _ ▸ (OrderedDual.ofOrderedDual f.1).le_opNorm x).trans
      (mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)))
  obtain ⟨w, hw_fin, hw_cov⟩ := Metric.totallyBounded_iff.mp hΦ_tb (ε / 8) (by positivity)
  let w' : Set (s → ℝ) := {c ∈ w | ∃ x ∈ Set.Icc (-u) u, dist (Φ x) c < ε / 8}
  have hw'_fin : w'.Finite := hw_fin.subset fun _ h ↦ h.1
  have : Finite w' := hw'_fin.to_subtype
  let xChoice : w' → E := fun c ↦ Classical.choose c.2.2
  have hxChoice_mem : ∀ c : w', xChoice c ∈ Set.Icc (-u) u :=
    fun c ↦ (Classical.choose_spec c.2.2).1
  have hxChoice_dist : ∀ c : w', dist (Φ (xChoice c)) c.1 < ε / 8 :=
    fun c ↦ (Classical.choose_spec c.2.2).2
  refine ⟨Set.range (fun c : w' ↦ T (xChoice c)), Set.finite_range _, ?_⟩
  rintro _ ⟨x, hxIcc, rfl⟩
  obtain ⟨c, hcw, hxc⟩ := mem_iUnion₂.mp (hw_cov ⟨x, hxIcc, rfl⟩)
  rw [mem_ball] at hxc
  let c' : w' := ⟨c, hcw, x, hxIcc, hxc⟩
  let z : E := xChoice c'
  have hzIcc : z ∈ Set.Icc (-u) u := hxChoice_mem c'
  refine mem_iUnion₂.mpr ⟨T z, ⟨c', rfl⟩, ?_⟩
  rw [mem_ball, dist_eq_norm, ← map_sub]
  have hΦ_xz : ∀ f : s, |OrderedDual.ofOrderedDual f.1 (x - z)| < ε / 4 := fun f ↦ by
    have hdist_Φ : dist (Φ x) (Φ z) < ε / 4 := calc
      dist (Φ x) (Φ z) ≤ dist (Φ x) c + dist c (Φ z) := dist_triangle _ _ _
      _ = dist (Φ x) c + dist (Φ z) c := by rw [dist_comm c (Φ z)]
      _ < ε / 8 + ε / 8 := add_lt_add hxc (hxChoice_dist c')
      _ = ε / 4 := by ring
    have heq : OrderedDual.ofOrderedDual f.1 (x - z) = (Φ x - Φ z) f := by dsimp [Φ]; rw [map_sub]
    rw [heq, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm (Φ x - Φ z) f).trans_lt (dist_eq_norm (Φ x) (Φ z) ▸ hdist_Φ)
  obtain ⟨g, hg_norm, hg_eval⟩ := exists_dual_vector'' (𝕜 := ℝ) (T (x - z))
  have hg_eval' : g (T (x - z)) = ‖T (x - z)‖ := by simpa using hg_eval
  let φ : OrderedDual F := OrderedDual.toOrderedDual g
  have hφB : φ ∈ Metric.closedBall (0 : OrderedDual F) 1 := by
    rwa [mem_closedBall_zero_iff, OrderedDual.norm_toOrderedDual]
  let φ' : OrderedDual F := (φ ⊓ ψ) ⊔ (-ψ)
  have hφ'Icc : φ' ∈ Set.Icc (-ψ) ψ := ⟨le_sup_right, sup_le inf_le_right (neg_le_self hψ0)⟩
  have hTxz_Icc : T (x - z) ∈ Set.Icc (-(2 • v)) (2 • v) := by
    have habs : |T (x - z)| ≤ 2 • v := by
      rw [map_sub, sub_eq_add_neg, two_nsmul]
      calc |T x + -T z| ≤ |T x| + |-T z| := abs_add_le _ _
        _ = |T x| + |T z| := by rw [abs_neg]
        _ ≤ v + v := add_le_add (hT_Icc x hxIcc) (hT_Icc z hzIcc)
    exact ⟨neg_le.mp ((neg_le_abs _).trans habs), (le_abs_self _).trans habs⟩
  have herr1 : |OrderedDual.ofOrderedDual (φ - φ') (T (x - z))| ≤ ε / 4 :=
    hψ_approx φ hφB (T (x - z)) hTxz_Icc
  obtain ⟨f, hfs, hf_dist⟩ := mem_iUnion₂.mp (hs_cov ⟨φ', hφ'Icc, rfl⟩)
  rw [mem_ball, dist_eq_norm] at hf_dist
  have hxz_norm : ‖x - z‖ ≤ 2 * ‖u‖ := by
    have hx_norm : ‖x‖ ≤ ‖u‖ := norm_abs_eq_norm x ▸ norm_le_norm_of_nonneg_of_le (abs_nonneg x)
      (sup_le hxIcc.2 (neg_le.mp hxIcc.1))
    have hz_norm : ‖z‖ ≤ ‖u‖ := norm_abs_eq_norm z ▸ norm_le_norm_of_nonneg_of_le (abs_nonneg z)
      (sup_le hzIcc.2 (neg_le.mp hzIcc.1))
    exact (norm_sub_le x z).trans ((add_le_add hx_norm hz_norm).trans_eq (two_mul ‖u‖).symm)
  have herr2 : |OrderedDual.ofOrderedDual (OrderedDual.dualMap T φ' - f) (x - z)| < ε / 4 := by
    calc |OrderedDual.ofOrderedDual (OrderedDual.dualMap T φ' - f) (x - z)|
        = ‖OrderedDual.ofOrderedDual (OrderedDual.dualMap T φ' - f) (x - z)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ‖OrderedDual.dualMap T φ' - f‖ * ‖x - z‖ :=
          (OrderedDual.ofOrderedDual (OrderedDual.dualMap T φ' - f)).le_opNorm (x - z)
      _ ≤ δ * (2 * ‖u‖) := mul_le_mul hf_dist.le hxz_norm (norm_nonneg _) hδ.le
      _ < δ * (2 * ‖u‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one (2 * ‖u‖)) hδ
      _ = ε / 4 := by
          dsimp [δ]; have hpos : (2 * ‖u‖ + 1) ≠ 0 := by positivity
          field_simp [hpos]
  have herr3 : |OrderedDual.ofOrderedDual f (x - z)| < ε / 4 := hΦ_xz ⟨f, hfs⟩
  have hdecomp : ‖T (x - z)‖ =
      OrderedDual.ofOrderedDual (φ - φ') (T (x - z)) +
        OrderedDual.ofOrderedDual (OrderedDual.dualMap T φ' - f) (x - z) +
        OrderedDual.ofOrderedDual f (x - z) := by
    rw [← hg_eval']
    change OrderedDual.ofOrderedDual φ (T (x - z)) = _
    simp only [map_sub, sub_apply, OrderedDual.dualMap_apply]; ring
  linarith [(abs_le.mp herr1).2, (abs_lt.mp herr2).2, (abs_lt.mp herr3).2]

end AdjointAMCompact

/-! ### Section 3: Dominated AM-Compact Operators (Aqzzouz–Nouira–Zraoula Thm. 2.10) -/

section DominatedAMCompact

/-- Every real Banach lattice `F` with order-continuous norm is Dedekind complete
(`ConditionallyCompleteLattice F`). -/
@[instance_reducible]
private noncomputable def conditionallyCompleteLatticeOfHasOrderContinuousNorm
    {F : Type*} [NormedAddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
    [HasSolidNorm F] [HasOrderContinuousNorm F] : ConditionallyCompleteLattice F := by
  classical
  have hex : ∀ (s : Set F), BddAbove s → s.Nonempty → ∃ u : F, IsLUB s u := by
    intro s ⟨b, hb⟩ ⟨s₀, hs₀⟩
    let D : Set F := {d : F | ∃ (t : Finset F) (ht : t.Nonempty),
      (↑t : Set F) ⊆ s ∧ s₀ ∈ t ∧ d = t.sup' ht id - s₀}
    have hDne : D.Nonempty := ⟨0, {s₀}, Finset.singleton_nonempty s₀, by simp [hs₀],
      Finset.mem_singleton_self s₀, by simp⟩
    have hDnonneg : ∀ d ∈ D, 0 ≤ d := by
      rintro _ ⟨t, ht, _, hs₀t, rfl⟩; exact sub_nonneg.mpr (Finset.le_sup' id hs₀t)
    have hDdir : DirectedOn (· ≤ ·) D := by
      rintro _ ⟨t₁, ht₁, hsub₁, hs₀₁, rfl⟩ _ ⟨t₂, ht₂, hsub₂, _, rfl⟩
      have ht₁₂ : (t₁ ∪ t₂).Nonempty := ht₁.mono Finset.subset_union_left
      refine ⟨(t₁ ∪ t₂).sup' ht₁₂ id - s₀,
        ⟨t₁ ∪ t₂, ht₁₂, by rw [Finset.coe_union]; exact Set.union_subset hsub₁ hsub₂,
          Finset.mem_union_left t₂ hs₀₁, rfl⟩,
        sub_le_sub_right (Finset.sup'_mono id Finset.subset_union_left ht₁) s₀,
        sub_le_sub_right (Finset.sup'_mono id Finset.subset_union_right ht₂) s₀⟩
    have hDbdd : BddAbove D := ⟨b - s₀, by
      rintro _ ⟨t, ht, hsub, _, rfl⟩
      exact sub_le_sub_right (Finset.sup'_le ht id fun x hx ↦ hb (hsub hx)) s₀⟩
    obtain ⟨d₀, hd₀lim⟩ := HasOrderContinuousNorm.exists_tendsto hDne hDnonneg hDdir hDbdd
    have : Nonempty D := hDne.to_subtype
    have : IsDirectedOrder D := ⟨fun x y ↦ by
      obtain ⟨c, hc, hxc, hyc⟩ := hDdir x.1 x.2 y.1 y.2; exact ⟨⟨c, hc⟩, hxc, hyc⟩⟩
    have hd₀lub : IsLUB D d₀ := by
      have h1 := isLUB_of_tendsto_atTop (f := (Subtype.val : D → F)) (fun _ _ h ↦ h) hd₀lim
      rwa [Subtype.range_coe] at h1
    refine ⟨d₀ + s₀, fun x hxs ↦ ?_, fun c hc ↦ ?_⟩
    · let t₀ : Finset F := {x, s₀}
      have ht₀ : t₀.Nonempty := Finset.insert_nonempty x {s₀}
      have hmem : t₀.sup' ht₀ id - s₀ ∈ D := ⟨t₀, ht₀, by
        intro z hz; simp only [t₀, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption, by simp [t₀], rfl⟩
      have h1 : x - s₀ ≤ t₀.sup' ht₀ id - s₀ :=
        sub_le_sub_right (Finset.le_sup' id (Finset.mem_insert_self x {s₀})) s₀
      exact sub_le_iff_le_add.mp (h1.trans (hd₀lub.1 hmem))
    · suffices hd₀ : d₀ ≤ c - s₀ from le_sub_iff_add_le.mp hd₀
      refine hd₀lub.2 ?_; rintro _ ⟨t, ht, hsub, _, rfl⟩
      exact sub_le_sub_right (Finset.sup'_le ht id fun x hx ↦ hc (hsub hx)) s₀
  let supSetF : SupSet F :=
    ⟨fun s ↦ if h : BddAbove s ∧ s.Nonempty then (hex s h.1 h.2).choose else 0⟩
  exact @conditionallyCompleteLatticeOfLatticeOfsSup F _ supSetF fun s hbdd hne ↦ by
    have h : BddAbove s ∧ s.Nonempty := ⟨hbdd, hne⟩
    change IsLUB s (if h : BddAbove s ∧ s.Nonempty then (hex s h.1 h.2).choose else 0)
    split_ifs; exact (hex s hbdd hne).choose_spec

/-- **Aliprantis–Burkinshaw Lemma 5.8 lattice-group identity**: in any lattice-ordered abelian group
`L`, if `A : ℕ → L` satisfies `0 ≤ A 0` and `B k := (A (k + 1))⁺ + (A k)⁻`, then
`(Finset.range (r + 1)).inf' _ B ≤ (A (r + 1))⁺` for every `r : ℕ`. -/
private lemma inf'_range_posPart_add_negPart_le {L : Type*} [AddCommGroup L] [Lattice L]
    [IsOrderedAddMonoid L] {A : ℕ → L} (hA0 : 0 ≤ A 0) (r : ℕ) :
    (Finset.range (r + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩
      (fun k ↦ (A (k + 1))⁺ + (A k)⁻) ≤ (A (r + 1))⁺ := by
  let B : ℕ → L := fun k ↦ (A (k + 1))⁺ + (A k)⁻
  induction r with
  | zero =>
    have h0 : (A 0)⁻ = 0 := negPart_eq_zero.mpr hA0
    simp [h0]
  | succ r ih =>
    have hrange : Finset.range (r + 2) = insert (r + 1) (Finset.range (r + 1)) :=
      Finset.range_add_one
    have hne : (Finset.range (r + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩
    have hinf_eq : (Finset.range (r + 2)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ B =
        ((Finset.range (r + 1)).inf' hne B) ⊓ B (r + 1) := by
      simp only [hrange, Finset.inf'_insert hne B, inf_comm]
    rw [hinf_eq]
    calc ((Finset.range (r + 1)).inf' hne B) ⊓ B (r + 1)
        ≤ (A (r + 1))⁺ ⊓ ((A (r + 2))⁺ + (A (r + 1))⁻) := inf_le_inf_right _ ih
      _ ≤ (A (r + 1))⁺ ⊓ (A (r + 2))⁺ + (A (r + 1))⁺ ⊓ (A (r + 1))⁻ :=
          BanachLattice.inf_add_le_add_inf (posPart_nonneg _) (posPart_nonneg _) (negPart_nonneg _)
      _ ≤ (A (r + 2))⁺ + 0 :=
          add_le_add inf_le_right (posPart_inf_negPart_eq_zero (A (r + 1))).le
      _ = (A (r + 2))⁺ := add_zero _

/-- Multi-fold decomposition set associated to `P : ℕ → OrderBoundedLinearMap ℝ G F`, `m : ℕ`,
and `u : G`. -/
private def multiDecompSet {G F : Type*} [AddCommGroup G] [Lattice G]
    [Module ℝ G] [AddCommGroup F] [PartialOrder F] [Module ℝ F]
    (P : ℕ → OrderBoundedLinearMap ℝ G F) (m : ℕ) (u : G) : Set F :=
  {w : F | ∃ uSeq : ℕ → G, (∀ k < m, 0 ≤ uSeq k) ∧
    ∑ k ∈ Finset.range m, uSeq k = u ∧ w = ∑ k ∈ Finset.range m, P k (uSeq k)}

/-- **Multi-fold Kantorovich infimum formula**: for every `r : ℕ` and `0 ≤ u : G`, the evaluation
`((Finset.range (r + 1)).inf' _ P) u` is the greatest lower bound of `multiDecompSet P (r + 1) u`.
-/
private lemma isGLB_multiDecompSet {G F : Type*}
    [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] [Module ℝ G] [PosSMulMono ℝ G]
    [AddCommGroup F] [ConditionallyCompleteLattice F] [IsOrderedAddMonoid F]
    [Module ℝ F] [PosSMulMono ℝ F]
    (P : ℕ → OrderBoundedLinearMap ℝ G F) (r : ℕ) :
    ∀ {u : G}, 0 ≤ u →
      IsGLB (multiDecompSet P (r + 1) u)
        (((Finset.range (r + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩ P) u) := by
  induction r with
  | zero =>
    intro u hu
    have hsingle :
        (Finset.range (0 + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos 0)⟩ P = P 0 :=
      Finset.inf'_singleton P
    rw [hsingle]
    refine ⟨?_, fun c hc ↦ hc ⟨fun _ ↦ u, fun _ _ ↦ hu, by simp, by simp⟩⟩
    rintro _ ⟨uSeq, _, hsum, rfl⟩
    rw [Finset.range_one, Finset.sum_singleton] at hsum ⊢; rw [hsum]
  | succ r ih =>
    intro u hu
    have hne : (Finset.range (r + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩
    let I_r : OrderBoundedLinearMap ℝ G F := (Finset.range (r + 1)).inf' hne P
    have hrange : Finset.range (r + 2) = insert (r + 1) (Finset.range (r + 1)) :=
      Finset.range_add_one
    have hinf_eq : (Finset.range (r + 2)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ P =
        I_r ⊓ P (r + 1) := by simp only [I_r, hrange, Finset.inf'_insert hne P, inf_comm]
    rw [hinf_eq]
    have hbin := OrderBoundedLinearMap.isGLB_inf_apply I_r (P (r + 1)) hu
    refine ⟨?_, fun c hc ↦ hbin.2 ?_⟩
    · rintro _ ⟨uSeq, hu0, hsum, rfl⟩
      let y : G := ∑ k ∈ Finset.range (r + 1), uSeq k
      let z : G := uSeq (r + 1)
      have hy0 : 0 ≤ y := Finset.sum_nonneg fun k hk ↦
        hu0 k (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))
      have hz0 : 0 ≤ z := hu0 (r + 1) (Nat.lt_succ_self (r + 1))
      have hyz : y + z = u := by simpa only [y, z, Finset.sum_range_succ] using hsum
      have h1 : (I_r ⊓ P (r + 1)) u ≤ I_r y + P (r + 1) z := hbin.1 ⟨y, z, hy0, hz0, hyz, rfl⟩
      have h2 : I_r y ≤ ∑ k ∈ Finset.range (r + 1), P k (uSeq k) :=
        (ih hy0).1 ⟨uSeq, fun k hk ↦ hu0 k (Nat.lt_succ_of_lt hk), rfl, rfl⟩
      rw [Finset.sum_range_succ _ (r + 1)]
      exact h1.trans (add_le_add h2 le_rfl)
    · rintro _ ⟨y, z, hy0, hz0, hyz, rfl⟩
      rw [← sub_le_iff_le_add]
      refine (ih hy0).2 ?_
      rintro _ ⟨uSeq, hu0, hsum, rfl⟩
      rw [sub_le_iff_le_add]
      let uSeq' : ℕ → G := fun k ↦ if k = r + 1 then z else uSeq k
      have hsum_u' : ∑ k ∈ Finset.range (r + 1), uSeq' k = y := by
        rw [← hsum]
        exact Finset.sum_congr rfl fun k hk ↦ by simp [uSeq', (Finset.mem_range.mp hk).ne]
      have hsum_P' : ∑ k ∈ Finset.range (r + 1), P k (uSeq' k) =
          ∑ k ∈ Finset.range (r + 1), P k (uSeq k) :=
        Finset.sum_congr rfl fun k hk ↦ by simp [uSeq', (Finset.mem_range.mp hk).ne]
      refine hc ⟨uSeq', fun k hk ↦ ?_, ?_, ?_⟩
      · dsimp [uSeq']; split_ifs with h
        · exact hz0
        · exact hu0 k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) h)
      · rw [Finset.sum_range_succ _ (r + 1), hsum_u']; simpa [uSeq'] using hyz
      · rw [Finset.sum_range_succ _ (r + 1), hsum_P']; simp [uSeq']

/-- Two-element infimum realization via a principal band projection in a real Banach lattice `F`
with order-continuous norm: `P a + (id - P) b = a ⊓ b`. -/
private lemma exists_bandProj_binary_inf
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [HasOrderContinuousNorm F]
    (a b : F) :
    ∃ P : F →L[ℝ] F,
      (∀ ⦃z : F⦄, 0 ≤ z → 0 ≤ P z) ∧
      (∀ ⦃z : F⦄, 0 ≤ z → 0 ≤ (ContinuousLinearMap.id ℝ F - P) z) ∧
      P a + (ContinuousLinearMap.id ℝ F - P) b = a ⊓ b := by
  have he : 0 ≤ (b - a)⁺ := posPart_nonneg (b - a)
  let P : F →L[ℝ] F := BanachLattice.principalBandProj he
  refine ⟨P, fun _ hz ↦ BanachLattice.principalBandProj_nonneg he hz,
    fun _ hz ↦ sub_nonneg.mpr (BanachLattice.principalBandProj_le he hz), ?_⟩
  have ha_sub : a - a ⊓ b = (b - a)⁻ := by
    rw [sub_inf, sub_self, sup_comm, ← neg_sub b a, ← negPart_def]
  have hb_sub : b - a ⊓ b = (b - a)⁺ := by rw [sub_inf, sub_self, posPart_def]
  have hPa : P (a - a ⊓ b) = 0 := by
    refine BanachLattice.principalBandProj_eq_zero_of_inf_eq_zero he
      (sub_nonneg.mpr inf_le_left) ?_
    rw [ha_sub, inf_comm]; exact posPart_inf_negPart_eq_zero (b - a)
  have hPb : P (b - a ⊓ b) = b - a ⊓ b := hb_sub ▸ BanachLattice.principalBandProj_self he
  rw [map_sub] at hPa hPb
  calc P a + (ContinuousLinearMap.id ℝ F - P) b
      = P (a ⊓ b) + (b - P b) := by rw [sub_eq_zero.mp hPa]; rfl
    _ = b - (P b - P (a ⊓ b)) := by abel
    _ = b - (b - a ⊓ b) := by rw [hPb]
    _ = a ⊓ b := sub_sub_cancel b (a ⊓ b)

/-- Finite-infimum realization by a partition of the identity into positive continuous linear
operators `Q y : F →L[ℝ] F` (`y ∈ s`). -/
private lemma exists_bandProj_partition_finset_inf
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [HasOrderContinuousNorm F]
    (s : Finset F) (hs : s.Nonempty) :
    ∃ Q : F → (F →L[ℝ] F),
      (∀ y ∈ s, ∀ ⦃z : F⦄, 0 ≤ z → 0 ≤ Q y z) ∧
      ∑ y ∈ s, Q y = ContinuousLinearMap.id ℝ F ∧
      ∑ y ∈ s, Q y y = s.inf' hs id := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a s' ha ih =>
    by_cases hs' : s'.Nonempty
    · obtain ⟨Q', hQ'_pos, hQ'_sum, hQ'_inf⟩ := ih hs'
      obtain ⟨P, hP_pos, hIdP_pos, hP_inf⟩ := exists_bandProj_binary_inf a (s'.inf' hs' id)
      let Q : F → (F →L[ℝ] F) := fun y ↦
        if y = a then P else (ContinuousLinearMap.id ℝ F - P).comp (Q' y)
      have hQ_on_s' : ∀ y ∈ s', Q y = (ContinuousLinearMap.id ℝ F - P).comp (Q' y) :=
        fun y hy ↦ by have hya : y ≠ a := fun h ↦ ha (h ▸ hy); simp [Q, hya]
      refine ⟨Q, ?_, ?_, ?_⟩
      · intro y hy z hz
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · simpa [Q] using hP_pos hz
        · rw [hQ_on_s' y hy']; exact hIdP_pos (hQ'_pos y hy' hz)
      · rw [Finset.sum_insert ha]
        have hQa : Q a = P := by simp [Q]
        have hsum_s' : ∑ y ∈ s', Q y =
            (ContinuousLinearMap.id ℝ F - P).comp (∑ y ∈ s', Q' y) := by
          trans ∑ y ∈ s', (ContinuousLinearMap.id ℝ F - P).comp (Q' y)
          · exact Finset.sum_congr rfl fun y hy ↦ hQ_on_s' y hy
          · ext x; simp only [FunLike.coe_sum, Finset.sum_apply,
              ContinuousLinearMap.comp_apply, map_sum]
        rw [hQa, hsum_s', hQ'_sum, ContinuousLinearMap.comp_id, add_sub_cancel]
      · rw [Finset.sum_insert ha, Finset.inf'_insert hs' id]
        have hQa : Q a a = P a := by simp [Q]
        have hsum_s' : ∑ y ∈ s', Q y y =
            (ContinuousLinearMap.id ℝ F - P) (∑ y ∈ s', Q' y y) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun y hy ↦ by rw [hQ_on_s' y hy]; rfl
        rw [hQa, hsum_s', hQ'_inf]; exact hP_inf
    · rw [Finset.not_nonempty_iff_eq_empty] at hs'; subst hs'
      exact ⟨fun _ ↦ ContinuousLinearMap.id ℝ F, fun _ _ _ hz ↦ hz, by simp, by simp⟩

/-- Riesz order-interval decomposition along a finite sum `∑ k ∈ Finset.range m, uSeq k`. -/
private lemma exists_abs_le_sum_decomp {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] (m : ℕ) {uSeq : ℕ → G} (hu : ∀ k < m, 0 ≤ uSeq k)
    {x : G} (hx : |x| ≤ ∑ k ∈ Finset.range m, uSeq k) :
    ∃ xSeq : ℕ → G, (∀ k < m, |xSeq k| ≤ uSeq k) ∧
      ∑ k ∈ Finset.range m, xSeq k = x := by
  induction m generalizing x with
  | zero =>
    have hx0 : x = 0 := by
      rw [Finset.range_zero, Finset.sum_empty] at hx
      exact le_antisymm ((le_abs_self x).trans hx) (neg_nonpos.mp ((neg_le_abs x).trans hx))
    exact ⟨fun _ ↦ 0, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim, by simp [hx0]⟩
  | succ m ih =>
    rw [Finset.sum_range_succ] at hx
    have hum : 0 ≤ uSeq m := hu m (Nat.lt_succ_self m)
    have hU : 0 ≤ ∑ k ∈ Finset.range m, uSeq k :=
      Finset.sum_nonneg fun k hk ↦ hu k (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))
    let z : G := (x ⊓ uSeq m) ⊔ (-uSeq m)
    have hz_abs : |z| ≤ uSeq m :=
      sup_le (sup_le inf_le_right (neg_le_self hum)) (neg_le.mp le_sup_right)
    have hxz_abs : |x - z| ≤ ∑ k ∈ Finset.range m, uSeq k :=
      (abs_sub_inf_sup_neg_le_posPart x (uSeq m)).trans (sup_le (sub_le_iff_le_add.mpr hx) hU)
    obtain ⟨xSeq', hx'_le, hx'_sum⟩ := ih (fun k hk ↦ hu k (Nat.lt_succ_of_lt hk)) hxz_abs
    let xSeq : ℕ → G := fun k ↦ if k = m then z else xSeq' k
    have hsum' : ∑ k ∈ Finset.range m, xSeq k = x - z := by
      rw [← hx'_sum]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [xSeq, (Finset.mem_range.mp hk).ne]
    refine ⟨xSeq, fun k hk ↦ ?_, by rw [Finset.sum_range_succ, hsum']; simp [xSeq]⟩
    dsimp [xSeq]; split_ifs with hkm
    · subst hkm; exact hz_abs
    · exact hx'_le k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkm)

private lemma isAMCompactOp_of_nonneg_of_le_aux
    {G F : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Lattice G] [IsOrderedAddMonoid G]
    [PosSMulMono ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ConditionallyCompleteLattice F]
    [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    [HasOrderContinuousNorm F]
    {S T : G →L[ℝ] F} (hST : ∀ ⦃x : G⦄, 0 ≤ x → 0 ≤ S x ∧ S x ≤ T x) (hT : IsAMCompactOp T) :
    IsAMCompactOp S := by
  classical
  rw [isAMCompactOp_iff_forall_nonneg_Icc_neg]
  intro u hu0
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨TotallyBounded.closure ?_,
    isClosed_closure.isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  let n₀ : ℕ := Nat.ceil (3 * ‖T u‖ / ε)
  let m : ℕ := n₀ + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_bound : (1 / (m : ℝ)) * ‖T u‖ < ε / 3 := by
    rw [one_div, inv_mul_lt_iff₀ hm_pos]
    have h1 := (div_le_iff₀ hε).mp (Nat.le_ceil (3 * ‖T u‖ / ε))
    have h2 : (n₀ : ℝ) * (ε / 3) < (m : ℝ) * (ε / 3) :=
      mul_lt_mul_of_pos_right (by dsimp [m]; push_cast; linarith) (by positivity)
    linarith
  let S_ob : OrderBoundedLinearMap ℝ G F := OrderBoundedLinearMap.ofPositiveLinearMap
    (PositiveLinearMap.mk₀ S.toLinearMap fun _ hx ↦ (hST hx).1)
  let T_ob : OrderBoundedLinearMap ℝ G F := OrderBoundedLinearMap.ofPositiveLinearMap
    (PositiveLinearMap.mk₀ T.toLinearMap fun _ hx ↦ (hST hx).1.trans (hST hx).2)
  have hS_ob0 : 0 ≤ S_ob := OrderBoundedLinearMap.ofPositiveLinearMap_nonneg _
  have hT_ob0 : 0 ≤ T_ob := OrderBoundedLinearMap.ofPositiveLinearMap_nonneg _
  have hST_ob : S_ob ≤ T_ob := fun _ hx ↦ (hST hx).2
  let A : ℕ → OrderBoundedLinearMap ℝ G F := fun k ↦ S_ob - ((k : ℝ) / (m : ℝ)) • T_ob
  let B : ℕ → OrderBoundedLinearMap ℝ G F := fun k ↦ (A (k + 1))⁺ + (A k)⁻
  have hB0 : ∀ k, 0 ≤ B k := fun _ ↦ add_nonneg (posPart_nonneg _) (negPart_nonneg _)
  have hA0 : 0 ≤ A 0 := by simpa [A] using hS_ob0
  have hAm : (A m)⁺ = 0 := by
    have h1 : A m = S_ob - T_ob := by dsimp [A]; rw [div_self hm_pos.ne', one_smul]
    exact posPart_eq_zero.mpr (h1 ▸ sub_nonpos.mpr hST_ob)
  have hinf_B : (Finset.range m).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n₀)⟩ B = 0 :=
    le_antisymm ((inf'_range_posPart_add_negPart_le hA0 n₀).trans_eq hAm)
      (Finset.le_inf' _ _ fun k _ ↦ hB0 k)
  have habs_A : ∀ k, |A k| ≤ B k + (1 / (m : ℝ)) • T_ob := fun k ↦ by
    have hdiff : A k = A (k + 1) + (1 / (m : ℝ)) • T_ob := by
      dsimp [A]; push_cast; rw [add_div, add_smul, sub_add_eq_sub_sub, sub_add_cancel]
    have hd0 : 0 ≤ (1 / (m : ℝ)) • T_ob := smul_nonneg (by positivity) hT_ob0
    have hpos_le : (A k)⁺ ≤ (A (k + 1))⁺ + (1 / (m : ℝ)) • T_ob :=
      hdiff ▸ sup_le (add_le_add (le_posPart _) le_rfl) (add_nonneg (posPart_nonneg _) hd0)
    calc |A k| = (A k)⁺ + (A k)⁻ := (posPart_add_negPart (A k)).symm
      _ ≤ ((A (k + 1))⁺ + (1 / (m : ℝ)) • T_ob) + (A k)⁻ := add_le_add hpos_le le_rfl
      _ = B k + (1 / (m : ℝ)) • T_ob := by dsimp [B]; abel
  have hglb_D : IsGLB (multiDecompSet B m u) 0 := by
    have h1 := isGLB_multiDecompSet B n₀ hu0; rwa [hinf_B, zero_apply] at h1
  let D_fin : Set F := {z : F | ∃ (s : Finset F) (hs : s.Nonempty),
    (↑s : Set F) ⊆ multiDecompSet B m u ∧ z = s.inf' hs id}
  have hD_ne : (multiDecompSet B m u).Nonempty := by
    refine ⟨B 0 u, fun k ↦ if k = 0 then u else 0, fun k _ ↦ ?_, by simp [m], ?_⟩
    · dsimp; split_ifs <;> [exact hu0; exact le_rfl]
    · symm; rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0; simp [hk0]
      · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos n₀))).elim
  obtain ⟨w₀, hw₀⟩ := hD_ne
  have hD_fin_ne : D_fin.Nonempty :=
    ⟨w₀, {w₀}, Finset.singleton_nonempty w₀, by simp [hw₀], (Finset.inf'_singleton id).symm⟩
  have hD_fin_dir : DirectedOn (· ≥ ·) D_fin := by
    rintro _ ⟨s₁, hs₁, hsub₁, rfl⟩ _ ⟨s₂, hs₂, hsub₂, rfl⟩
    have hs₁₂ : (s₁ ∪ s₂).Nonempty := hs₁.mono Finset.subset_union_left
    exact ⟨(s₁ ∪ s₂).inf' hs₁₂ id,
      ⟨s₁ ∪ s₂, hs₁₂, by rw [Finset.coe_union]; exact Set.union_subset hsub₁ hsub₂, rfl⟩,
      Finset.inf'_mono id Finset.subset_union_left hs₁,
      Finset.inf'_mono id Finset.subset_union_right hs₂⟩
  have hD_fin_glb : IsGLB D_fin 0 :=
    ⟨by rintro _ ⟨s, hs, hsub, rfl⟩; exact Finset.le_inf' hs id fun w hw ↦ hglb_D.1 (hsub hw),
      fun c hc ↦ hglb_D.2 fun w hw ↦
        hc ⟨{w}, Finset.singleton_nonempty w, by simp [hw], (Finset.inf'_singleton id).symm⟩⟩
  have hinf_norm := (hasOrderContinuousNorm_iff_forall_isGLB_zero.mp ‹HasOrderContinuousNorm F›)
    hD_fin_ne hD_fin_dir hD_fin_glb
  have hlt : sInf ((fun z : F ↦ ‖z‖) '' D_fin) < ε / 3 := by rw [hinf_norm]; positivity
  obtain ⟨_, ⟨_, ⟨s, hs, hs_sub, rfl⟩, rfl⟩, hs_norm⟩ :=
    exists_lt_of_csInf_lt (hD_fin_ne.image _) hlt
  obtain ⟨Q, hQ_pos, hQ_sum, hQ_inf⟩ := exists_bandProj_partition_finset_inf s hs
  choose uSeq huSeq0 huSeq_sum huSeq_val using fun y : s ↦ hs_sub y.2
  let K : Set F := _root_.closure (T '' Set.Icc (-u) u)
  let Idx := s × Finset.range m
  let W : Set (Idx → F) := Set.pi Set.univ fun _ : Idx ↦ K
  have hW_cpt : IsCompact W := isCompact_univ_pi fun _ ↦ isAMCompactOp_iff.mp hT (-u) u
  let Ψ : (Idx → F) → F := fun w ↦
    ∑ y ∈ s.attach, ∑ k ∈ (Finset.range m).attach, ((k.1 : ℝ) / (m : ℝ)) • Q y.1 (w (y, k))
  have hΨ_cont : Continuous Ψ := by dsimp [Ψ]; fun_prop
  have hΨW_tb : TotallyBounded (Ψ '' W) := (hW_cpt.image hΨ_cont).totallyBounded
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hΨW_tb (ε / 3) (by positivity)
  refine ⟨t, ht_fin, ?_⟩
  rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
  have hx_abs : |x| ≤ u := sup_le hx2 (neg_le.mp hx1)
  choose xSeq hxSeq_le hxSeq_sum using fun y : s ↦
    exists_abs_le_sum_decomp m (huSeq0 y) (huSeq_sum y ▸ hx_abs)
  let w : Idx → F := fun p ↦ T (xSeq p.1 p.2.1)
  have hwW : w ∈ W := by
    rintro ⟨y, k⟩ -
    refine subset_closure ⟨xSeq y k.1, ?_, rfl⟩
    have h1 : |xSeq y k.1| ≤ u := (hxSeq_le y k.1 (Finset.mem_range.mp k.2)).trans
      ((Finset.single_le_sum (fun j hj ↦ huSeq0 y j (Finset.mem_range.mp hj)) k.2).trans_eq
        (huSeq_sum y))
    exact ⟨neg_le.mp ((neg_le_abs _).trans h1), (le_abs_self _).trans h1⟩
  obtain ⟨c, hct, hwc⟩ := mem_iUnion₂.mp (ht_cov ⟨w, hwW, rfl⟩)
  refine mem_iUnion₂.mpr ⟨c, hct, ?_⟩
  rw [mem_ball] at hwc ⊢
  have hSx_eq : S x = ∑ y ∈ s.attach, ∑ k ∈ (Finset.range m).attach,
      Q y.1 (S (xSeq y k.1)) := by
    calc S x = (∑ y ∈ s, Q y) (S x) := by rw [hQ_sum]; rfl
      _ = ∑ y ∈ s, Q y (S x) := by simp only [FunLike.coe_sum, Finset.sum_apply]
      _ = ∑ y ∈ s.attach, Q y.1 (S x) := (Finset.sum_attach s fun y ↦ Q y (S x)).symm
      _ = ∑ y ∈ s.attach, ∑ k ∈ (Finset.range m).attach, Q y.1 (S (xSeq y k.1)) :=
          Finset.sum_congr rfl fun y _ ↦ by
            conv_lhs => rw [← hxSeq_sum y, map_sum, map_sum]
            exact (Finset.sum_attach (Finset.range m) fun k ↦ Q y.1 (S (xSeq y k))).symm
  have hdiff_abs : |S x - Ψ w| ≤ s.inf' hs id + (1 / (m : ℝ)) • T u := by
    have hdiff_eq : S x - Ψ w =
        ∑ y ∈ s.attach, ∑ k ∈ (Finset.range m).attach, Q y.1 (A k.1 (xSeq y k.1)) := by
      rw [hSx_eq]; dsimp [Ψ, w]
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [A, S_ob, T_ob]; rw [← map_smul, ← map_sub]; rfl
    rw [hdiff_eq]
    calc |∑ y ∈ s.attach, ∑ k ∈ (Finset.range m).attach, Q y.1 (A k.1 (xSeq y k.1))|
        ≤ ∑ y ∈ s.attach, |∑ k ∈ (Finset.range m).attach, Q y.1 (A k.1 (xSeq y k.1))| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ s.attach, ∑ k ∈ (Finset.range m).attach, |Q y.1 (A k.1 (xSeq y k.1))| :=
          Finset.sum_le_sum fun y _ ↦ abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ s.attach, ∑ k ∈ (Finset.range m).attach,
            (Q y.1 (B k.1 (uSeq y k.1)) + (1 / (m : ℝ)) • Q y.1 (T (uSeq y k.1))) := by
          refine Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          have hQy := hQ_pos y.1 y.2
          have h1 := abs_map_le_map_abs_of_nonneg hQy (A k.1 (xSeq y k.1))
          have h2 : |A k.1 (xSeq y k.1)| ≤ |A k.1| (uSeq y k.1) :=
            (OrderBoundedLinearMap.abs_apply_le_abs_abs (A k.1) (xSeq y k.1)).trans
              (OrderBoundedLinearMap.monotone_of_nonneg (abs_nonneg (A k.1))
                (hxSeq_le y k.1 (Finset.mem_range.mp k.2)))
          have h3 : |A k.1| (uSeq y k.1) ≤ B k.1 (uSeq y k.1) + (1 / (m : ℝ)) • T (uSeq y k.1) :=
            habs_A k.1 (huSeq0 y k.1 (Finset.mem_range.mp k.2))
          have h4 := monotone_of_map_nonneg hQy (h2.trans h3)
          rw [map_add, map_smul] at h4; exact h1.trans h4
      _ = ∑ y ∈ s.attach, (Q y.1 y.1 + (1 / (m : ℝ)) • Q y.1 (T u)) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_add_distrib, Finset.sum_attach (Finset.range m)
              (fun k ↦ Q y.1 (B k (uSeq y k))),
            Finset.sum_attach (Finset.range m)
              (fun k ↦ (1 / (m : ℝ)) • Q y.1 (T (uSeq y k))),
            ← map_sum, ← huSeq_val y, ← Finset.smul_sum, ← map_sum, ← map_sum, huSeq_sum y]
      _ = s.inf' hs id + (1 / (m : ℝ)) • T u := by
          rw [Finset.sum_add_distrib, Finset.sum_attach s (fun y ↦ Q y y), hQ_inf,
            Finset.sum_attach s (fun y ↦ (1 / (m : ℝ)) • Q y (T u)), ← Finset.smul_sum]
          congr 2
          calc ∑ y ∈ s, Q y (T u) = (∑ y ∈ s, Q y) (T u) := by
                simp only [FunLike.coe_sum, Finset.sum_apply]
            _ = T u := by rw [hQ_sum]; rfl
  have hdist1 : dist (S x) (Ψ w) < ε / 3 + ε / 3 := by
    rw [dist_eq_norm, ← norm_abs_eq_norm]
    have h1 := norm_le_norm_of_nonneg_of_le (abs_nonneg _) hdiff_abs
    have h2 : ‖s.inf' hs id + (1 / (m : ℝ)) • T u‖ ≤
        ‖s.inf' hs id‖ + (1 / (m : ℝ)) * ‖T u‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (h1.trans h2).trans_lt (add_lt_add hs_norm hm_bound)
  exact (dist_triangle (S x) (Ψ w) c).trans_lt (by linarith)

/-- **Theorem 2.10 of Aqzzouz–Nouira–Zraoula [Zra]**: if `G` is a normed Riesz space, `F` is a real
Banach lattice with order-continuous norm, `S, T : G →L[ℝ] F` satisfy `0 ≤ S ≤ T` on the positive
cone of `G`, and `T` is `AM`-compact, then `S` is `AM`-compact. -/
theorem isAMCompactOp_of_nonneg_of_le_of_hasOrderContinuousNorm
    {G F : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Lattice G] [IsOrderedAddMonoid G]
    [PosSMulMono ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] [HasOrderContinuousNorm F]
    {S T : G →L[ℝ] F}
    (hST : ∀ ⦃x : G⦄, 0 ≤ x → 0 ≤ S x ∧ S x ≤ T x)
    (hT : IsAMCompactOp T) :
    IsAMCompactOp S := by
  let cclF : ConditionallyCompleteLattice F :=
    conditionallyCompleteLatticeOfHasOrderContinuousNorm
  exact @isAMCompactOp_of_nonneg_of_le_aux G F _ _ _ _ _ _ _ cclF _ _ _ _ _ S T hST hT

end DominatedAMCompact

end Papers.arxiv_2404_03668

end
