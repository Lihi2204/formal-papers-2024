module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, Nazife Erkurşun-Özcan,
   Svetlana Gorokhova, "d-Operators in Banach Lattices", arXiv:2401.08792,
   https://arxiv.org/abs/2401.08792. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08792.Defs

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Quotient
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Separable Limited Sets and Grothendieck's Approximation Lemma

Supporting functional-analytic results used in Emelyanov, Erkurşun-Özcan, and Gorokhova,
*d-Operators in Banach Lattices* (`arXiv:2401.08792`), formalized under standard Lean axioms:

1. **Separable Banach spaces**: coincidence of limited sets and relatively compact sets (used
   in Example 3).
2. **Grothendieck-type approximation lemma (Lemma 1)**: preservation of relative compactness,
   relative weak compactness, (almost) limitedness, and (almost) Dunford–Pettisness under
   arbitrarily tight `ε B_X` approximations.

## Main declarations

- `Papers.arxiv_2401_08792.isLimitedSet_iff_isCompact_closure_of_separableSpace`
- `Papers.arxiv_2401_08792.grothendieck_isCompact_closure`
- `Papers.arxiv_2401_08792.grothendieck_isCompact_closure_toWeakSpace`
- `Papers.arxiv_2401_08792.grothendieck_isLimitedSet`,
  `Papers.arxiv_2401_08792.grothendieck_isAlmostLimitedSet`
- `Papers.arxiv_2401_08792.grothendieck_isDunfordPettisSet`,
  `Papers.arxiv_2401_08792.grothendieck_isAlmostDunfordPettisSet`

## Source correspondence (`main.tex`, Sections 1 and 3)

- Section 1 & Section 3:
  `isLimitedSet_iff_isCompact_closure_of_separableSpace`
- Section 3, Lemma 1:
  `grothendieck_isCompact_closure`, `grothendieck_isCompact_closure_toWeakSpace`,
  `grothendieck_isLimitedSet`, `grothendieck_isAlmostLimitedSet`,
  `grothendieck_isDunfordPettisSet`, `grothendieck_isAlmostDunfordPettisSet`

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2401_08792

/-! ### Part 1: Separable Banach Spaces — Limited Sets Coincide with Relatively Compact Sets -/

section SeparableLimited

/-- In a separable Banach space, limited sets coincide with relatively compact sets. -/
theorem isLimitedSet_iff_isCompact_closure_of_separableSpace {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y]
    {A : Set Y} :
    IsLimitedSet A ↔ IsCompact (closure A) := by
  refine ⟨fun hA ↦ ?_, isLimitedSet_of_isCompact_closure⟩
  have hAcl := isLimitedSet_iff.mp hA.closure
  by_cases hAne : (closure A).Nonempty
  · have _ : Nonempty Y := ⟨hAne.some⟩
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq Y
    let E (n : ℕ) : Submodule ℝ Y :=
      Submodule.span ℝ (d '' ((Finset.range (n + 1) : Finset ℕ) : Set ℕ))
    have hE_fd (n : ℕ) : FiniteDimensional ℝ (E n) :=
      FiniteDimensional.span_of_finite ℝ
        (((Finset.range (n + 1)).finite_toSet).image d)
    obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hAcl.1
    let R : ℝ := max R₀ 1
    by_cases happrox : ∀ ε > (0 : ℝ), ∃ n : ℕ, ∀ x ∈ closure A, ∃ v ∈ E n, ‖x - v‖ < ε
    · refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_, isClosed_closure.isComplete⟩
      refine Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_
      obtain ⟨n, hn⟩ := happrox (ε / 2) (half_pos hε)
      have _ := hE_fd n
      have hball_comp : IsCompact (Metric.closedBall (0 : E n) (R + ε / 2 + 1)) :=
        isCompact_closedBall _ _
      obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hball_comp.totallyBounded
        (ε / 2) (half_pos hε)
      refine ⟨t.image Subtype.val, ht_fin.image _, fun x hx ↦ ?_⟩
      obtain ⟨v, hvE, hxv⟩ := hn x hx
      let vE : E n := ⟨v, hvE⟩
      have hv_norm : ‖vE‖ ≤ R + ε / 2 + 1 := by
        change ‖v‖ ≤ R + ε / 2 + 1
        calc ‖v‖ = ‖x - (x - v)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖x‖ + ‖x - v‖ := norm_sub_le _ _
          _ ≤ R + ε / 2 := add_le_add ((hR₀ x hx).trans (le_max_left R₀ 1)) hxv.le
          _ ≤ R + ε / 2 + 1 := by linarith
      obtain ⟨w, hwt, hvw⟩ := mem_iUnion₂.mp (ht_cov (by
        simpa [Metric.mem_closedBall, dist_zero_right] using hv_norm))
      refine mem_iUnion₂.mpr ⟨(w : Y), mem_image_of_mem _ hwt, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hvw ⊢
      calc ‖x - (w : Y)‖ = ‖(x - v) + (v - (w : Y))‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖x - v‖ + ‖v - (w : Y)‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hxv hvw
        _ = ε := add_halves ε
    · push Not at happrox
      obtain ⟨ε, hε, hfar⟩ := happrox
      choose x hxA hxfar using hfar
      have hex_f (n : ℕ) : ∃ f : StrongDual ℝ Y, ‖f‖ ≤ 1 ∧ ε ≤ f (x n) ∧
          ∀ v ∈ E n, f v = 0 := by
        have hq_norm : ε ≤ ‖(E n).mkQL (x n)‖ := by
          rw [(E n).norm_mkQL_apply]
          exact (Metric.le_infDist ⟨0, (E n).zero_mem⟩).mpr fun v hvE ↦ by
            rw [dist_eq_norm]; exact hxfar n v hvE
        obtain ⟨g, hg_norm, hg_apply⟩ := exists_dual_vector'' ℝ ((E n).mkQL (x n))
        refine ⟨g.comp (E n).mkQL, ?_, ?_, fun v hvE ↦ ?_⟩
        · calc ‖g.comp (E n).mkQL‖ ≤ ‖g‖ * ‖(E n).mkQL‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ 1 * 1 := mul_le_mul hg_norm (E n).norm_mkQL_le (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        · rw [ContinuousLinearMap.comp_apply, hg_apply, RCLike.ofReal_real_eq_id, id_eq]
          exact hq_norm
        · simp [ContinuousLinearMap.comp_apply, Submodule.mkQL_apply,
            (Submodule.Quotient.mk_eq_zero (E n)).mpr hvE]
      choose f hf_norm hfx hfE using hex_f
      have hfw0 : Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (f n)) Filter.atTop (nhds 0) := by
        refine tendsto_iff_forall_eval_tendsto_topDualPairing.mpr fun z ↦ ?_
        change Filter.Tendsto (fun n ↦ f n z) Filter.atTop (nhds 0)
        rw [Metric.tendsto_atTop]; intro δ hδ
        obtain ⟨k, hk⟩ := Metric.mem_closure_range_iff.mp (hd.closure_eq ▸ mem_univ z) δ hδ
        refine ⟨k, fun n hn ↦ ?_⟩
        have hdk : d k ∈ E n := Submodule.subset_span
          ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)), rfl⟩
        have hfn : f n z = f n (z - d k) := by
          rw [map_sub, hfE n (d k) hdk, sub_zero]
        rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs, hfn]
        calc ‖f n (z - d k)‖ ≤ ‖f n‖ * ‖z - d k‖ := (f n).le_opNorm _
          _ ≤ 1 * ‖z - d k‖ := mul_le_mul_of_nonneg_right (hf_norm n) (norm_nonneg _)
          _ = dist z (d k) := by rw [one_mul, dist_eq_norm]
          _ < δ := hk
      obtain ⟨N, hN⟩ := tendstoUniformlyZeroOn_iff.mp (hAcl.2 f hfw0) ε hε
      have hlt := hN N le_rfl (x N) (hxA N)
      rw [Real.norm_eq_abs] at hlt
      exact False.elim (((hfx N).trans (le_abs_self _)).not_gt hlt)
  · rw [Set.not_nonempty_iff_eq_empty] at hAne
    rw [hAne]
    exact isCompact_empty

end SeparableLimited

/-! ### Part 2: Grothendieck-Type Approximation Lemma (Lemma 1) -/

section GrothendieckLemma

private lemma isBounded_of_approx_isBounded {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] {A : Set X}
    (h : ∀ ε > (0 : ℝ),
      ∃ Aε : Set X, Bornology.IsBounded Aε ∧ A ⊆ Aε + ε • Metric.closedBall 0 1) :
    Bornology.IsBounded A := by
  obtain ⟨A₁, hA₁, hsub⟩ := h 1 zero_lt_one
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hA₁
  refine isBounded_iff_forall_norm_le.mpr ⟨C + 1, fun x hx ↦ ?_⟩
  obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := hsub hx
  rw [Metric.mem_closedBall, dist_zero_right] at hb
  calc ‖a + (1 : ℝ) • b‖ ≤ ‖a‖ + ‖b‖ := by rw [one_smul]; exact norm_add_le a b
    _ ≤ C + 1 := add_le_add (hC a ha) hb

/-- **Grothendieck-type Lemma 1(i)**: if `A` is approximated within `ε B_X` for every `ε > 0` by
relatively compact sets `Aε`, then `A` is relatively compact. -/
theorem grothendieck_isCompact_closure {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {A : Set X}
    (h : ∀ ε > (0 : ℝ),
      ∃ Aε : Set X, IsCompact (closure Aε) ∧ A ⊆ Aε + ε • Metric.closedBall 0 1) :
    IsCompact (closure A) := by
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨totallyBounded_closure.mpr ?_,
    isClosed_closure.isComplete⟩
  refine Metric.totallyBounded_iff.mpr fun r hr ↦ ?_
  obtain ⟨Aε, hAε, hsub⟩ := h (r / 2) (half_pos hr)
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    (Metric.totallyBounded_iff.mp (hAε.totallyBounded.subset subset_closure)) (r / 2) (half_pos hr)
  refine ⟨t, ht_fin, fun x hx ↦ ?_⟩
  obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := hsub hx
  obtain ⟨y, hyt, hay⟩ := mem_iUnion₂.mp (ht_cov ha)
  refine mem_iUnion₂.mpr ⟨y, hyt, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hb
  rw [Metric.mem_ball] at hay ⊢
  calc dist (a + (r / 2) • b) y ≤ dist (a + (r / 2) • b) a + dist a y := dist_triangle _ _ _
    _ = ‖(r / 2) • b‖ + dist a y := by rw [dist_eq_norm, add_sub_cancel_left]
    _ = (r / 2) * ‖b‖ + dist a y := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    _ ≤ (r / 2) * 1 + dist a y := by gcongr
    _ < r / 2 + r / 2 := by linarith
    _ = r := add_halves r

/-- **Grothendieck-type Lemma 1(ii)**: if `A` is approximated within `ε B_X` for every `ε > 0` by
relatively weakly compact sets `Aε`, then `A` is relatively weakly compact. -/
theorem grothendieck_isCompact_closure_toWeakSpace {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {A : Set X}
    (h : ∀ ε > (0 : ℝ), ∃ Aε : Set X,
      IsCompact (closure (toWeakSpace ℝ X '' Aε)) ∧ A ⊆ Aε + ε • Metric.closedBall 0 1) :
    IsCompact (closure (toWeakSpace ℝ X '' A)) := by
  have hAbdd : Bornology.IsBounded A := isBounded_of_approx_isBounded fun ε hε ↦ by
    obtain ⟨Aε, hAε, hsub⟩ := h ε hε
    exact ⟨Aε, hAε.isBounded_toWeakSpace_preimage.subset
      (preimage_mono subset_closure |>.trans' (subset_preimage_image _ _)), hsub⟩
  refine NormedSpace.isCompact_closure_weakSpace_of_isBounded ℝ X _
    (by simpa [preimage_image_eq _ (toWeakSpace ℝ X).injective] using hAbdd) ?_
  intro φ hφ
  let J := NormedSpace.inclusionInDoubleDualLi ℝ (E := X)
  let Jw := NormedSpace.inclusionInDoubleDualWeak ℝ X
  have hrange : Set.range (NormedSpace.inclusionInDoubleDual ℝ X) = Set.range J := rfl
  rw [← WeakDual.toWeakDual_toStrongDual φ,
    NormedSpace.toWeakDual_mem_range_inclusionInDoubleDualWeak_iff, hrange,
    ← J.isometry.isUniformInducing.isComplete_range.isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨Aε, hAε, hsub⟩ := h (ε / 2) (half_pos hε)
  let Kε : Set (WeakDual ℝ (StrongDual ℝ X)) := closure (Jw '' (toWeakSpace ℝ X '' Aε))
  have hJw_cont : Continuous Jw := Jw.continuous
  have hKε_sub : Kε ⊆ Jw '' closure (toWeakSpace ℝ X '' Aε) :=
    closure_minimal (image_mono subset_closure) (hAε.image hJw_cont).isClosed
  have hKε_comp : IsCompact Kε :=
    (hAε.image hJw_cont).of_isClosed_subset isClosed_closure hKε_sub
  let Bdd : Set (WeakDual ℝ (StrongDual ℝ X)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) (ε / 2)
  have hBdd_comp : IsCompact Bdd := WeakDual.isCompact_closedBall 0 (ε / 2)
  have hsum_comp : IsCompact (Kε + Bdd) := hKε_comp.add hBdd_comp
  have hφ_mem : φ ∈ Kε + Bdd := by
    refine closure_minimal ?_ hsum_comp.isClosed hφ
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := hsub hx
    rw [map_add, map_add]
    have haK : Jw (toWeakSpace ℝ X a) ∈ Kε :=
      subset_closure (mem_image_of_mem _ (mem_image_of_mem _ ha))
    refine Set.add_mem_add haK ?_
    simp only [Bdd, mem_preimage, NormedSpace.inclusionInDoubleDualWeak_apply,
      StrongDual.toStrongDual_toWeakDual, Metric.mem_closedBall, dist_zero_right] at hb ⊢
    calc ‖NormedSpace.inclusionInDoubleDual ℝ X ((ε / 2) • b)‖ = ‖(ε / 2) • b‖ :=
          (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_map ((ε / 2) • b)
      _ = (ε / 2) * ‖b‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hb (half_pos hε).le
      _ = ε / 2 := mul_one (ε / 2)
  obtain ⟨ψ, hψK, η, hηB, hφeq⟩ := hφ_mem
  obtain ⟨w, -, hψw⟩ := hKε_sub hψK
  let x : X := (toWeakSpace ℝ X).symm w
  have hwx : toWeakSpace ℝ X x = w := (toWeakSpace ℝ X).apply_symm_apply w
  refine ⟨J x, mem_range_self x, ?_⟩
  rw [dist_eq_norm, ← hφeq]
  have hψ_eq : WeakDual.toStrongDual ψ = J x := by
    rw [← hψw, ← hwx, NormedSpace.inclusionInDoubleDualWeak_apply,
      StrongDual.toStrongDual_toWeakDual]
    rfl
  have hdiff : WeakDual.toStrongDual (ψ + η) - J x = WeakDual.toStrongDual η := by
    rw [map_add, hψ_eq, add_sub_cancel_left]
  rw [hdiff]
  simp only [Bdd, mem_preimage, Metric.mem_closedBall, dist_zero_right] at hηB
  linarith

private lemma tendstoUniformlyZeroOn_of_approx {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {A : Set X} {g : ℕ → StrongDual ℝ X}
    (hbdd : Bornology.IsBounded (Set.range g))
    (h : ∀ ε > (0 : ℝ), ∃ Aε : Set X,
      TendstoUniformlyZeroOn (fun n y ↦ g n y) Aε ∧ A ⊆ Aε + ε • Metric.closedBall 0 1) :
    TendstoUniformlyZeroOn (fun n y ↦ g n y) A := by
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let M : ℝ := max M₀ 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hgM (n : ℕ) : ‖g n‖ ≤ M := (hM₀ (g n) (mem_range_self n)).trans (le_max_left M₀ 1)
  rw [tendstoUniformlyZeroOn_iff]
  intro ε hε
  obtain ⟨Aδ, hAδ, hsub⟩ := h (ε / (2 * M)) (by positivity)
  obtain ⟨N, hN⟩ := tendstoUniformlyZeroOn_iff.mp hAδ (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn x hx ↦ ?_⟩
  obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := hsub hx
  rw [Metric.mem_closedBall, dist_zero_right] at hb
  have h1 : ‖g n a‖ < ε / 2 := hN n hn a ha
  have h2 : ‖g n ((ε / (2 * M)) • b)‖ ≤ ε / 2 := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc (ε / (2 * M)) * ‖g n b‖ ≤ (ε / (2 * M)) * (‖g n‖ * ‖b‖) :=
          mul_le_mul_of_nonneg_left ((g n).le_opNorm b) (by positivity)
      _ ≤ (ε / (2 * M)) * (M * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hgM n) hb (norm_nonneg b) hMpos.le) (by positivity)
      _ = ε / 2 := by field_simp
  rw [map_add]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- **Grothendieck-type Lemma 1(iii)** (limited case): if `A` is approximated within `ε B_X` for
every `ε > 0` by limited sets `Aε`, then `A` is limited. -/
theorem grothendieck_isLimitedSet {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {A : Set X}
    (h : ∀ ε > (0 : ℝ), ∃ Aε : Set X, IsLimitedSet Aε ∧ A ⊆ Aε + ε • Metric.closedBall 0 1) :
    IsLimitedSet A := by
  rw [isLimitedSet_iff]
  refine ⟨isBounded_of_approx_isBounded fun ε hε ↦
    let ⟨Aε, hAε, hsub⟩ := h ε hε; ⟨Aε, hAε.isBounded, hsub⟩, fun f hf ↦ ?_⟩
  have hbdd : Bornology.IsBounded (Set.range f) :=
    (WeakDual.isBounded_iff_isVonNBounded.mpr
      (hf.isCompact_insert_range.isVonNBounded ℝ)).subset (subset_insert _ _)
  exact tendstoUniformlyZeroOn_of_approx hbdd fun ε hε ↦
    let ⟨Aε, hAε, hsub⟩ := h ε hε; ⟨Aε, (isLimitedSet_iff.mp hAε).2 f hf, hsub⟩

/-- **Grothendieck-type Lemma 1(iii)** (almost limited case): if `A` is approximated within `ε B_F`
for every `ε > 0` by almost limited sets `Aε`, then `A` is almost limited. -/
theorem grothendieck_isAlmostLimitedSet {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [Lattice F]
    [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] {A : Set F}
    (h : ∀ ε > (0 : ℝ),
      ∃ Aε : Set F, IsAlmostLimitedSet Aε ∧ A ⊆ Aε + ε • Metric.closedBall 0 1) :
    IsAlmostLimitedSet A := by
  rw [isAlmostLimitedSet_iff]
  refine ⟨isBounded_of_approx_isBounded fun ε hε ↦
    let ⟨Aε, hAε, hsub⟩ := h ε hε; ⟨Aε, hAε.isBounded, hsub⟩, fun f hd hf ↦ ?_⟩
  have hbdd : Bornology.IsBounded (Set.range fun n ↦ OrderedDual.ofOrderedDual (f n)) :=
    (WeakDual.isBounded_iff_isVonNBounded.mpr
      (hf.isCompact_insert_range.isVonNBounded ℝ)).subset (subset_insert _ _)
  exact tendstoUniformlyZeroOn_of_approx hbdd fun ε hε ↦
    let ⟨Aε, hAε, hsub⟩ := h ε hε; ⟨Aε, (isAlmostLimitedSet_iff.mp hAε).2 f hd hf, hsub⟩

/-- **Grothendieck-type Lemma 1(iv)** (Dunford–Pettis case): if `A` is approximated within `ε B_X`
for every `ε > 0` by Dunford–Pettis sets `Aε`, then `A` is a Dunford–Pettis set. -/
theorem grothendieck_isDunfordPettisSet {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {A : Set X}
    (h : ∀ ε > (0 : ℝ),
      ∃ Aε : Set X, IsDunfordPettisSet Aε ∧ A ⊆ Aε + ε • Metric.closedBall 0 1) :
    IsDunfordPettisSet A := by
  rw [isDunfordPettisSet_iff]
  refine ⟨isBounded_of_approx_isBounded fun ε hε ↦
    let ⟨Aε, hAε, hsub⟩ := h ε hε; ⟨Aε, hAε.isBounded, hsub⟩, fun f hf ↦ ?_⟩
  have hf0 : Filter.Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ X) (f n))
      Filter.atTop (nhds (toWeakSpace ℝ (StrongDual ℝ X) 0)) := by rwa [map_zero]
  exact tendstoUniformlyZeroOn_of_approx hf0.isBounded_range_of_toWeakSpace fun ε hε ↦
    let ⟨Aε, hAε, hsub⟩ := h ε hε; ⟨Aε, (isDunfordPettisSet_iff.mp hAε).2 f hf, hsub⟩

/-- **Grothendieck-type Lemma 1(iv)** (almost Dunford–Pettis case): if `A` is approximated within
`ε B_F` for every `ε > 0` by almost Dunford–Pettis sets `Aε`, then `A` is an almost
Dunford–Pettis set. -/
theorem grothendieck_isAlmostDunfordPettisSet {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] {A : Set F}
    (h : ∀ ε > (0 : ℝ), ∃ Aε : Set F,
      IsAlmostDunfordPettisSet Aε ∧ A ⊆ Aε + ε • Metric.closedBall 0 1) :
    IsAlmostDunfordPettisSet A := by
  rw [isAlmostDunfordPettisSet_iff]
  refine ⟨isBounded_of_approx_isBounded fun ε hε ↦
    let ⟨Aε, hAε, hsub⟩ := h ε hε; ⟨Aε, hAε.isBounded, hsub⟩, fun f hd hf ↦ ?_⟩
  have hf0 : Filter.Tendsto
      (fun n ↦ toWeakSpace ℝ (StrongDual ℝ F) (OrderedDual.ofOrderedDual (f n)))
      Filter.atTop (nhds (toWeakSpace ℝ (StrongDual ℝ F) 0)) := by rwa [map_zero]
  exact tendstoUniformlyZeroOn_of_approx hf0.isBounded_range_of_toWeakSpace fun ε hε ↦
    let ⟨Aε, hAε, hsub⟩ := h ε hε; ⟨Aε, (isAlmostDunfordPettisSet_iff.mp hAε).2 f hd hf, hsub⟩

end GrothendieckLemma

end Papers.arxiv_2401_08792
