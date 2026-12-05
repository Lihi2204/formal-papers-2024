module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timur Oikhberg, Mary Angelica Tursi,
   "Lattice renormings of $C_0(X)$ spaces", arXiv:2405.11148 (v1), https://arxiv.org/abs/2405.11148.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11148.SOTConvergence
public import PaperLib.Topology.ContinuousMap.LatticeIsomorphism.Bounded
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.UnitInterval

import PaperLib.Topology.ContinuousMap.Cocompact.Density

/-!
# Errata Counterexamples on Locally Compact Polish Spaces

Compiling genuine-carrier counterexamples on locally compact Polish metric spaces inside
`Papers.arxiv_2405_11148` for three unguarded statements in Timur Oikhberg and Mary Angelica
Tursi, *Lattice renormings of $C_0(X)$ spaces* (`arXiv:2405.11148v1`):

1. **Erratum #1a (`\label{p:characterize-SOT-convergence}` `(→)(3)`, Sec. 2, L318–328)**:
   `ErratumOnePoint ≃ (WithTop ℕ) ⊕ ℕ` and `erratumOneSeq` (`‖erratumOneSeq n‖ = 1`,
   `‖(erratumOneSeq n)⁻¹‖ = n + 1`), showing SOT convergence with bounded forward norms need not
   imply inverse compact thickening (`exists_tendsto_sot_bddAbove_not_compactThickening`).
2. **Erratum #1b (`\label{p:characterize-SOT-convergence}` `"Consequently"`, Sec. 2, L334–335)**:
   `erratumOneBSeq _ := 2 • 1` on `unitInterval`, showing bounded forward/inverse norms, local
   equicontinuity of inverses, and uniform homeomorphism convergence do not imply SOT convergence
   without weight convergence
   (`exists_not_tendsto_sot_of_locallyEquicontinuous_inv_without_weight`).
3. **Erratum #2 (`\label{p:isomorphisms of Cb}` corollary, Sec. 6, L2083)**:
   `ErratumTwoPoint ≃ ℕ × Bool × [0, 1]` and `erratumTwoGroup` on `ErratumTwoPoint →ᵇ ℝ`, an
   uncountable discrete relatively `C_b`-SOT-closed isometric group with locally equicontinuous
   weights/homeomorphisms and nowhere-dense 2-point orbits that admits no topological embedding
   into `LatticeIsometry (RenormedLattice N hN)` (`not_isDisplayableOn_erratumTwoGroup`,
   `not_exists_isEmbedding_renormedLattice_erratumTwoGroup`).

## Source correspondence & errata

- `\label{p:characterize-SOT-convergence}` (`arXiv:2405.11148v1`, Sec. 2, L318–335):
  `ErratumOnePoint`, `erratumOneSeq`, `erratumOneBSeq` refute the unguarded `(→)(3)` and
  `"Consequently"` claims; sharp repaired statements are proved in `SOTConvergence.lean`.
- `\label{p:isomorphisms of Cb}` (`arXiv:2405.11148v1`, Sec. 6, L2083): `ErratumTwoPoint` and
  `erratumTwoGroup` refute the unguarded `C_b(X)` displayability corollary.
-/

@[expose] public section

namespace Papers.arxiv_2405_11148

open Filter Metric Set TopologicalSpace UniformSpace
open scoped Topology Uniformity ZeroAtInfty ZeroAtInftyContinuousMap BoundedContinuousFunction

/-! ### 1. Unbounded inverses violate the inverse-thickening condition -/

section ErratumOneA

/-- Locally compact Polish ultrametric carrier `(ℕ ∪ {∞}) ⊔ ℕ` witnessing that SOT convergence
with uniformly bounded forward operator norms need not imply inverse compact thickening. -/
inductive ErratumOnePoint : Type
  | inl : WithTop ℕ → ErratumOnePoint
  | inr : ℕ → ErratumOnePoint
  deriving DecidableEq

namespace ErratumOnePoint

/-- Canonical bijection `ErratumOnePoint ≃ (WithTop ℕ) ⊕ ℕ`. -/
def equivSum : ErratumOnePoint ≃ (WithTop ℕ) ⊕ ℕ where
  toFun | inl x => Sum.inl x | inr a => Sum.inr a
  invFun | Sum.inl x => inl x | Sum.inr a => inr a
  left_inv | inl _ => rfl | inr _ => rfl
  right_inv | Sum.inl _ => rfl | Sum.inr _ => rfl

/-- `ErratumOnePoint` is countable. -/
instance instCountable : Countable ErratumOnePoint :=
  Function.Injective.countable equivSum.injective

/-- Injection into `EquicontinuousRequiredPoint` sending `inl x ↦ inl x`, `inr a ↦ inr (a, 0)`. -/
def toEquic : ErratumOnePoint → EquicontinuousRequiredPoint
  | inl x => .inl x | inr a => .inr (a, 0)

lemma toEquic_injective : Function.Injective toEquic := by
  rintro (_ | _) (_ | _) h <;> cases h <;> rfl

/-- Ultrametric `MetricSpace` structure on `ErratumOnePoint` induced from
`EquicontinuousRequiredPoint`. -/
noncomputable instance instMetricSpace : MetricSpace ErratumOnePoint :=
  MetricSpace.induced toEquic toEquic_injective inferInstance

lemma isometry_toEquic : Isometry toEquic := Isometry.of_dist_eq fun _ _ ↦ rfl

@[simp] theorem dist_inl_coe_inl_coe {m n : ℕ} (hmn : m ≠ n) :
    dist (inl m) (inl n) = (2 : ℝ)⁻¹ ^ min m n :=
  EquicontinuousRequiredPoint.dist_inl_coe_inl_coe hmn
@[simp] theorem dist_inl_coe_inl_top (m : ℕ) : dist (inl m) (inl ⊤) = (2 : ℝ)⁻¹ ^ m :=
  EquicontinuousRequiredPoint.dist_inl_coe_inl_top m
@[simp] theorem dist_inl_top_inl_coe (m : ℕ) : dist (inl ⊤) (inl m) = (2 : ℝ)⁻¹ ^ m :=
  EquicontinuousRequiredPoint.dist_inl_top_inl_coe m
@[simp] theorem dist_inl_inr (x : WithTop ℕ) (a : ℕ) : dist (inl x) (inr a) = 1 := rfl
@[simp] theorem dist_inr_inl (a : ℕ) (x : WithTop ℕ) : dist (inr a) (inl x) = 1 := rfl
@[simp] theorem dist_inr_inr_of_ne {a b : ℕ} (hab : a ≠ b) : dist (inr a) (inr b) = 1 :=
  EquicontinuousRequiredPoint.dist_inr_inr_of_ne (fun h ↦ hab (congrArg Prod.fst h))

/-- `Set.range toEquic` is closed in `EquicontinuousRequiredPoint`. -/
theorem isClosed_range_toEquic : IsClosed (Set.range toEquic) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; rintro (x | a) hq
  · exact absurd ⟨.inl x, rfl⟩ hq
  · exact ⟨_, Set.singleton_subset_iff.mpr hq,
      EquicontinuousRequiredPoint.isOpen_singleton_inr a, rfl⟩

/-- `ErratumOnePoint` is locally compact. -/
instance instLocallyCompactSpace : LocallyCompactSpace ErratumOnePoint :=
  (Topology.IsClosedEmbedding.mk isometry_toEquic.isEmbedding
    isClosed_range_toEquic).locallyCompactSpace

/-- Every point `inr a` is isolated in `ErratumOnePoint`. -/
theorem isOpen_singleton_inr (a : ℕ) : IsOpen ({inr a} : Set ErratumOnePoint) := by
  have h : ({inr a} : Set ErratumOnePoint) = toEquic ⁻¹' {.inr (a, 0)} := by
    ext p; cases p <;> simp [toEquic]
  exact h ▸ isometry_toEquic.continuous.isOpen_preimage _
    (EquicontinuousRequiredPoint.isOpen_singleton_inr (a, 0))

/-- Every finite point `inl k` is isolated in `ErratumOnePoint`. -/
theorem isOpen_singleton_inl_coe (k : ℕ) : IsOpen ({inl k} : Set ErratumOnePoint) := by
  have h : ({inl k} : Set ErratumOnePoint) = toEquic ⁻¹' {.inl k} := by
    ext p; cases p <;> simp [toEquic]
  exact h ▸ isometry_toEquic.continuous.isOpen_preimage _
    (EquicontinuousRequiredPoint.isOpen_singleton_inl_coe k)

/-- `Set.range inl` is compact in `ErratumOnePoint`. -/
theorem isCompact_range_inl : IsCompact (Set.range inl) := by
  have h : toEquic '' Set.range inl = Set.range EquicontinuousRequiredPoint.inl := by
    ext q; constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨inl x, ⟨x, rfl⟩, rfl⟩
  exact isometry_toEquic.isEmbedding.isCompact_iff.mpr
    (h ▸ EquicontinuousRequiredPoint.isCompact_range_inl)

/-- `ErratumOnePoint` is complete in its ultrametric. -/
instance instCompleteSpace : CompleteSpace ErratumOnePoint := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  by_cases htop : ∀ M : ℕ, ∀ᶠ m in atTop, dist (u m) (inl ⊤) < (2 : ℝ)⁻¹ ^ M
  · refine ⟨inl ⊤, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htop M)
    exact ⟨N, fun m hm ↦ (hN m hm).trans hM⟩
  · push Not at htop; obtain ⟨M, hfreq⟩ := htop
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ((2 : ℝ)⁻¹ ^ M) (by positivity)
    obtain ⟨m₀, hm₀N, hm₀_ge⟩ := Filter.frequently_atTop.mp hfreq N
    have hiso : ∀ q : ErratumOnePoint, dist (u m₀) q < (2 : ℝ)⁻¹ ^ M → q = u m₀ := fun q hq ↦ by
      by_contra hne
      have hge : (2 : ℝ)⁻¹ ^ M ≤ dist (u m₀) q := by
        rcases hpm₀ : u m₀ with x | a
        · induction x using EquicontinuousRequiredPoint.withTop_nat_cases with
          | ht => rw [hpm₀, dist_self] at hm₀_ge; exact absurd hm₀_ge (not_le_of_gt (by positivity))
          | hc k =>
            have hk : k ≤ M := by
              rw [hpm₀, dist_inl_coe_inl_top] at hm₀_ge; by_contra hlt
              linarith [pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)
                (not_le.mp hlt)]
            have hpow : (2 : ℝ)⁻¹ ^ M ≤ (2 : ℝ)⁻¹ ^ k :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) hk
            rcases q with y | b
            · induction y using EquicontinuousRequiredPoint.withTop_nat_cases with
              | ht => rw [dist_inl_coe_inl_top]; exact hpow
              | hc j =>
                rw [dist_inl_coe_inl_coe (fun heq ↦ hne (by simp [hpm₀, heq]))]
                exact hpow.trans (pow_le_pow_of_le_one (by positivity) (by norm_num)
                  (min_le_left k j))
            · rw [dist_inl_inr]; exact pow_le_one₀ (by positivity) (by norm_num)
        · rcases q with y | b
          · rw [dist_inr_inl]; exact pow_le_one₀ (by positivity) (by norm_num)
          · rw [dist_inr_inr_of_ne (fun heq ↦ hne (by simp [hpm₀, heq]))]
            exact pow_le_one₀ (by positivity) (by norm_num)
      linarith
    refine ⟨u m₀, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    exact (hiso (u m) (hN m₀ hm₀N m hm)).symm

/-- `ErratumOnePoint` is separable. -/
instance instSeparableSpace : SeparableSpace ErratumOnePoint :=
  ⟨⟨Set.univ, Set.countable_univ, dense_univ⟩⟩

/-- `ErratumOnePoint` is a Polish space. -/
instance instPolishSpace : PolishSpace ErratumOnePoint := inferInstance

/-- Every compact subset of `ErratumOnePoint` avoids `inr k` for sufficiently large `k`. -/
theorem exists_nat_forall_ge_notMem_inr_of_isCompact
    {K : Set ErratumOnePoint} (hK : IsCompact K) : ∃ N₀ : ℕ, ∀ k ≥ N₀, inr k ∉ K := by
  obtain ⟨N₀, hN₀⟩ := EquicontinuousRequiredPoint.exists_nat_forall_ge_notMem_inr_of_isCompact
    (hK.image isometry_toEquic.continuous)
  exact ⟨N₀, fun k hk hinr ↦ hN₀ k hk 0 ⟨inr k, hinr, rfl⟩⟩

lemma continuous_of_continuousAt_top {Y : Type*} [TopologicalSpace Y]
    {f : ErratumOnePoint → Y} (hf : ContinuousAt f (inl ⊤)) : Continuous f := by
  rw [continuous_iff_continuousAt]; rintro (x | a)
  · induction x using EquicontinuousRequiredPoint.withTop_nat_cases with
    | ht => exact hf
    | hc k =>
      exact EquicontinuousRequiredPoint.continuousAt_of_isOpen_singleton
        (isOpen_singleton_inl_coe k)
  · exact EquicontinuousRequiredPoint.continuousAt_of_isOpen_singleton (isOpen_singleton_inr a)

/-- Forward map of the `n`-th shifting homeomorphism on `ErratumOnePoint`. -/
def phiFun (n : ℕ) : ErratumOnePoint → ErratumOnePoint
  | inl none => inl ⊤
  | inl (some k) => if n ≤ k then inl ((k + 1 : ℕ) : WithTop ℕ) else inl (k : WithTop ℕ)
  | inr k => if k < n then inr k else if k = n then inl (n : WithTop ℕ) else inr (k - 1)

/-- Inverse map of the `n`-th shifting homeomorphism on `ErratumOnePoint`. -/
def psiFun (n : ℕ) : ErratumOnePoint → ErratumOnePoint
  | inl none => inl ⊤
  | inl (some k) =>
    if n < k then inl ((k - 1 : ℕ) : WithTop ℕ) else if k = n then inr n else inl k
  | inr k => if n ≤ k then inr (k + 1) else inr k

@[simp] lemma phiFun_inl_coe (n k : ℕ) :
    phiFun n (inl k) = if n ≤ k then inl (k + 1 : ℕ) else inl k := by
  rw [← ENat.some_eq_natCast]; rfl
@[simp] lemma psiFun_inl_coe (n k : ℕ) :
    psiFun n (inl k) = if n < k then inl (k - 1 : ℕ) else if k = n then inr n else inl k := by
  rw [← ENat.some_eq_natCast]; rfl

lemma psiFun_phiFun (n : ℕ) (p : ErratumOnePoint) : psiFun n (phiFun n p) = p := by
  rcases p with x | k
  · induction x using EquicontinuousRequiredPoint.withTop_nat_cases with
    | ht => rfl
    | hc k =>
      simp only [phiFun_inl_coe]; split_ifs
      · simp only [psiFun_inl_coe, show n < k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
      · simp only [psiFun_inl_coe, show ¬ n < k by omega, show k ≠ n by omega, ↓reduceIte]
  · simp only [phiFun]; split_ifs with h1 h2
    · simp only [psiFun, show ¬ n ≤ k by omega, ↓reduceIte]
    · simp only [psiFun_inl_coe, lt_irrefl, ↓reduceIte, h2]
    · simp only [psiFun, show n ≤ k - 1 by omega, ↓reduceIte, Nat.sub_add_cancel (by omega : 1 ≤ k)]

lemma phiFun_psiFun (n : ℕ) (q : ErratumOnePoint) : phiFun n (psiFun n q) = q := by
  rcases q with x | k
  · induction x using EquicontinuousRequiredPoint.withTop_nat_cases with
    | ht => rfl
    | hc k =>
      simp only [psiFun_inl_coe]; split_ifs with hnk hkn
      · simp only [phiFun_inl_coe, show n ≤ k - 1 by omega, ↓reduceIte,
          Nat.sub_add_cancel (by omega : 1 ≤ k)]
      · simp only [phiFun, lt_irrefl, ↓reduceIte, hkn]
      · simp only [phiFun_inl_coe, show ¬ n ≤ k by omega, ↓reduceIte]
  · simp only [psiFun]; split_ifs
    · simp only [phiFun, show ¬ k + 1 < n by omega, show k + 1 ≠ n by omega, ↓reduceIte,
        Nat.add_sub_cancel]
    · simp only [phiFun, show k < n by omega, ↓reduceIte]

lemma continuous_phiFun (n : ℕ) : Continuous (phiFun n) := by
  refine continuous_of_continuousAt_top (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨(2 : ℝ)⁻¹ ^ M, by positivity, fun p hp ↦ ?_⟩
  rcases p with x | k
  · induction x using EquicontinuousRequiredPoint.withTop_nat_cases with
    | ht => simpa [phiFun] using hε
    | hc k =>
      rw [dist_inl_coe_inl_top] at hp
      have hMk := EquicontinuousRequiredPoint.lt_of_pow_half_lt hp
      change dist (phiFun n (inl k)) (inl ⊤) < ε; rw [phiFun_inl_coe]; split_ifs
      · rw [dist_inl_coe_inl_top]
        exact (pow_le_pow_of_le_one (by positivity) (by norm_num)
          (by omega : M ≤ k + 1)).trans_lt hM
      · rw [dist_inl_coe_inl_top]; exact hp.trans hM
  · linarith [dist_inr_inl k ⊤, (pow_le_one₀ (by positivity) (by norm_num) : (2 : ℝ)⁻¹ ^ M ≤ 1)]

lemma continuous_psiFun (n : ℕ) : Continuous (psiFun n) := by
  refine continuous_of_continuousAt_top (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨(2 : ℝ)⁻¹ ^ (max M n + 1), by positivity, fun p hp ↦ ?_⟩
  rcases p with x | k
  · induction x using EquicontinuousRequiredPoint.withTop_nat_cases with
    | ht => simpa [psiFun] using hε
    | hc k =>
      rw [dist_inl_coe_inl_top] at hp
      have hNk := EquicontinuousRequiredPoint.lt_of_pow_half_lt hp
      change dist (psiFun n (inl k)) (inl ⊤) < ε
      simp only [psiFun_inl_coe, show n < k by omega, ↓reduceIte, dist_inl_coe_inl_top]
      exact (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : M ≤ k - 1)).trans_lt hM
  · linarith [dist_inr_inl k ⊤,
      (pow_le_one₀ (by positivity) (by norm_num) : (2 : ℝ)⁻¹ ^ (max M n + 1) ≤ 1)]

end ErratumOnePoint

/-- Homeomorphism of `ErratumOnePoint` shifting `inl k` (`k ≥ n`) up by `1` and sending `inr n`
to `inl n`. -/
def erratumOneHomeomorph (n : ℕ) : ErratumOnePoint ≃ₜ ErratumOnePoint where
  toFun := ErratumOnePoint.phiFun n
  invFun := ErratumOnePoint.psiFun n
  left_inv := ErratumOnePoint.psiFun_phiFun n
  right_inv := ErratumOnePoint.phiFun_psiFun n
  continuous_toFun := ErratumOnePoint.continuous_phiFun n
  continuous_invFun := ErratumOnePoint.continuous_psiFun n

@[simp] theorem erratumOneHomeomorph_inl_top (n : ℕ) :
    erratumOneHomeomorph n (.inl ⊤) = .inl ⊤ := rfl
@[simp] theorem erratumOneHomeomorph_inl_coe (n k : ℕ) :
    erratumOneHomeomorph n (.inl k) = if n ≤ k then .inl (k + 1 : ℕ) else .inl k :=
  ErratumOnePoint.phiFun_inl_coe n k
@[simp] theorem erratumOneHomeomorph_inr (n k : ℕ) :
    erratumOneHomeomorph n (.inr k) =
      if k < n then .inr k else if k = n then .inl n else .inr (k - 1) := rfl
@[simp] theorem erratumOneHomeomorph_symm_inl_coe (n : ℕ) :
    (erratumOneHomeomorph n).symm (.inl n) = .inr n := by
  change ErratumOnePoint.psiFun n (.inl n) = _; simp

/-- Weight `ErratumOnePoint →ᵇ ℝ` taking `((n : ℝ) + 1)⁻¹` at `.inr n` and `1` elsewhere. -/
noncomputable def erratumOneWeight (n : ℕ) : ErratumOnePoint →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p ↦ if p = .inr n then ((n : ℝ) + 1)⁻¹ else 1)
    (ErratumOnePoint.continuous_of_continuousAt_top <| by
      refine (continuousAt_const (y := (1 : ℝ))).congr (Filter.eventually_of_mem
        (Metric.ball_mem_nhds (ErratumOnePoint.inl ⊤) (by norm_num : (0 : ℝ) < 1 / 2))
        fun p hp ↦ ?_)
      have hne : p ≠ .inr n := fun h ↦ by
        subst h; rw [Metric.mem_ball, ErratumOnePoint.dist_inr_inl] at hp; linarith
      simp [hne])
    1 fun p ↦ by
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      · norm_num

@[simp] theorem erratumOneWeight_apply (n : ℕ) (p : ErratumOnePoint) :
    erratumOneWeight n p = if p = .inr n then ((n : ℝ) + 1)⁻¹ else 1 := rfl

/-- Uniform positive lower bound `((n : ℝ) + 1)⁻¹ ≤ erratumOneWeight n p`. -/
theorem erratumOneWeight_ge (n : ℕ) (p : ErratumOnePoint) :
    ((n : ℝ) + 1)⁻¹ ≤ erratumOneWeight n p := by
  rw [erratumOneWeight_apply]; split_ifs
  · exact le_rfl
  · exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

@[simp] theorem norm_erratumOneWeight (n : ℕ) : ‖erratumOneWeight n‖ = 1 := by
  refine le_antisymm ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun p ↦ ?_)
    (by simpa using (erratumOneWeight n).norm_coe_le_norm (.inl ⊤))
  rw [erratumOneWeight_apply]; split_ifs
  · rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  · norm_num

/-- Sequence in `LatticeEquiv C₀(ErratumOnePoint, ℝ)` converging to `1` in SOT with unit
forward operator norms and unbounded inverse operator norms. -/
noncomputable def erratumOneSeq (n : ℕ) : LatticeEquiv C₀(ErratumOnePoint, ℝ) :=
  weightedBCFLatticeEquiv (erratumOneHomeomorph n) (erratumOneWeight n)
    ⟨((n : ℝ) + 1)⁻¹, by positivity, erratumOneWeight_ge n⟩

@[simp] theorem erratumOneSeq_apply (n : ℕ) (f : C₀(ErratumOnePoint, ℝ)) (p : ErratumOnePoint) :
    erratumOneSeq n f p = erratumOneWeight n p * f (erratumOneHomeomorph n p) := rfl
@[simp] theorem latticeHomeomorph_erratumOneSeq (n : ℕ) :
    (erratumOneSeq n).latticeHomeomorph = erratumOneHomeomorph n :=
  LatticeEquiv.latticeHomeomorph_weightedBCFLatticeEquiv _ _ _
@[simp] theorem latticeWeight_erratumOneSeq (n : ℕ) :
    (erratumOneSeq n).latticeWeight = erratumOneWeight n :=
  LatticeEquiv.latticeWeight_weightedBCFLatticeEquiv _ _ _

/-- Each `erratumOneSeq n` has operator norm `1`. -/
@[simp] theorem opNorm_erratumOneSeq (n : ℕ) :
    ‖((erratumOneSeq n).toContinuousLinearEquiv :
        C₀(ErratumOnePoint, ℝ) →L[ℝ] C₀(ErratumOnePoint, ℝ))‖ = 1 := by
  rw [(erratumOneSeq n).opNorm_eq_norm_latticeWeight, latticeWeight_erratumOneSeq,
    norm_erratumOneWeight]

/-- The forward operator norms `‖erratumOneSeq n‖` are uniformly bounded above. -/
theorem bddAbove_opNorm_erratumOneSeq :
    BddAbove (Set.range fun n ↦ ‖((erratumOneSeq n).toContinuousLinearEquiv :
        C₀(ErratumOnePoint, ℝ) →L[ℝ] C₀(ErratumOnePoint, ℝ))‖) :=
  ⟨1, Set.forall_mem_range.mpr fun n ↦ (opNorm_erratumOneSeq n).le⟩

/-- Each inverse `(erratumOneSeq n)⁻¹` has operator norm `n + 1`. -/
theorem opNorm_inv_erratumOneSeq (n : ℕ) :
    ‖((erratumOneSeq n)⁻¹.toContinuousLinearEquiv :
        C₀(ErratumOnePoint, ℝ) →L[ℝ] C₀(ErratumOnePoint, ℝ))‖ = (n : ℝ) + 1 := by
  rw [(erratumOneSeq n)⁻¹.opNorm_eq_norm_latticeWeight]
  refine le_antisymm ((BoundedContinuousFunction.norm_le (by positivity)).mpr fun p ↦ ?_) ?_
  · have hw_pos : 0 < erratumOneWeight n ((erratumOneHomeomorph n).symm p) :=
      lt_of_lt_of_le (by positivity) (erratumOneWeight_ge n _)
    rw [LatticeEquiv.latticeWeight_inv_apply, latticeWeight_erratumOneSeq,
      latticeHomeomorph_erratumOneSeq, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos)]
    exact (inv_anti₀ (by positivity) (erratumOneWeight_ge n _)).trans_eq (inv_inv _)
  · have hpt := (erratumOneSeq n)⁻¹.latticeWeight.norm_coe_le_norm (.inl n)
    rw [LatticeEquiv.latticeWeight_inv_apply, latticeHomeomorph_erratumOneSeq,
      erratumOneHomeomorph_symm_inl_coe, latticeWeight_erratumOneSeq, erratumOneWeight_apply] at hpt
    simpa only [↓reduceIte, inv_inv, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)] using hpt

/-- The inverse operator norms `‖(erratumOneSeq n)⁻¹‖` are not bounded above. -/
theorem not_bddAbove_opNorm_inv_erratumOneSeq :
    ¬ BddAbove (Set.range fun n ↦ ‖((erratumOneSeq n)⁻¹.toContinuousLinearEquiv :
        C₀(ErratumOnePoint, ℝ) →L[ℝ] C₀(ErratumOnePoint, ℝ))‖) := by
  rintro ⟨M, hM⟩; obtain ⟨n, hn⟩ := exists_nat_gt M
  have hle := hM ⟨n, rfl⟩; dsimp only at hle; rw [opNorm_inv_erratumOneSeq] at hle; linarith

/-- The sequence `erratumOneSeq` converges to `1` in the strong operator topology. -/
theorem tendsto_sot_erratumOneSeq :
    Tendsto erratumOneSeq atTop (𝓝 (1 : LatticeEquiv C₀(ErratumOnePoint, ℝ))) := by
  rw [LatticeEquiv.tendsto_sot_iff]; intro f; rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨L, hL_comp, hL_ball⟩ := Filter.mem_cocompact.mp
    (Metric.tendsto_nhds.mp f.zero_at_infty' (ε / 3) (by positivity))
  have hL_lt : ∀ x, x ∉ L → |f x| < ε / 3 := fun x hx ↦ by
    have hx' := hL_ball hx; change dist (f x) 0 < ε / 3 at hx'
    simpa only [dist_zero_right, Real.norm_eq_abs] using hx'
  obtain ⟨N₀, hN₀⟩ := ErratumOnePoint.exists_nat_forall_ge_notMem_inr_of_isCompact hL_comp
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (ZeroAtInftyContinuousMap.uniformContinuous f) (ε / 3) (by positivity)
  obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2 : ℝ)⁻¹ < 1)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (3 * ‖f‖ / ε)
  refine Filter.eventually_atTop.mpr ⟨max N₀ (max N₁ N₂), fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn₁ : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn₂ : N₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hnorm_div : ‖f‖ / ((n : ℝ) + 1) < ε / 3 := by
    have hmul : 3 * ‖f‖ < ((n : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp
      (lt_of_lt_of_le hN₂ (by linarith [Nat.cast_le (α := ℝ).mpr hn₂]))
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (by linarith)
  refine lt_of_le_of_lt ((ZeroAtInftyContinuousMap.norm_le (by positivity : 0 ≤ 2 * ε / 3)).mpr
    fun p ↦ ?_) (by linarith)
  change |erratumOneSeq n f p - f p| ≤ 2 * ε / 3; rw [erratumOneSeq_apply]
  rcases p with x | k
  · induction x using EquicontinuousRequiredPoint.withTop_nat_cases with
    | ht => simp only [erratumOneWeight_apply, reduceCtorEq, ↓reduceIte,
        erratumOneHomeomorph_inl_top, one_mul, sub_self, abs_zero]; positivity
    | hc k =>
      have hw : erratumOneWeight n (.inl k) = 1 := by simp
      rw [hw, one_mul, erratumOneHomeomorph_inl_coe]; split_ifs with hnk
      · have hd : dist (ErratumOnePoint.inl (k + 1 : ℕ)) (.inl k) < δ := by
          rw [ErratumOnePoint.dist_inl_coe_inl_coe (by omega), min_eq_right (Nat.le_succ k)]
          exact (pow_le_pow_of_le_one (by positivity) (by norm_num) (hn₁.trans hnk)).trans_lt hN₁
        exact (huc hd).le.trans (by linarith)
      · rw [sub_self, abs_zero]; positivity
  · by_cases hkn : k < n
    · have hne : ErratumOnePoint.inr k ≠ .inr n := fun h ↦ by cases h; omega
      simp only [erratumOneWeight_apply, hne, ↓reduceIte, one_mul, erratumOneHomeomorph_inr, hkn,
        sub_self, abs_zero]; positivity
    · by_cases hkeq : k = n
      · subst hkeq; simp only [erratumOneWeight_apply, ↓reduceIte, erratumOneHomeomorph_inr,
          lt_irrefl]
        have hf_inl : |((k : ℝ) + 1)⁻¹ * f (.inl k)| ≤ ‖f‖ / ((k : ℝ) + 1) := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹), inv_mul_eq_div]
          exact div_le_div_of_nonneg_right
            (ZeroAtInftyContinuousMap.norm_coe_le_norm f (.inl k)) (by positivity)
        exact ((abs_sub _ _).trans (add_le_add hf_inl (hL_lt _ (hN₀ k hn₀)).le)).trans
          (by linarith)
      · have hw : erratumOneWeight n (.inr k) = 1 := by
          simp [show ErratumOnePoint.inr k ≠ .inr n from fun h ↦ by cases h; exact hkeq rfl]
        rw [hw, one_mul, erratumOneHomeomorph_inr]; simp only [hkn, hkeq, ↓reduceIte]
        exact ((abs_sub _ _).trans (add_le_add (hL_lt _ (hN₀ (k - 1) (by omega))).le
          (hL_lt _ (hN₀ k (by omega))).le)).trans (by linarith)

/-- On the compact set `Set.range ErratumOnePoint.inl`, the inverse thickening condition at
`ε = 1 / 2` fails for every `n : ℕ`. -/
theorem not_condition_three_erratumOneSeq :
    ∀ n : ℕ, ∃ t ∈ Set.range ErratumOnePoint.inl, ∀ k ∈ Set.range ErratumOnePoint.inl,
      (1 / 2 : ℝ) < dist ((erratumOneSeq n).latticeHomeomorph.symm t)
        ((1 : LatticeEquiv C₀(ErratumOnePoint, ℝ)).latticeHomeomorph.symm k) := by
  intro n; refine ⟨.inl n, ⟨n, rfl⟩, ?_⟩; rintro _ ⟨x, rfl⟩
  rw [latticeHomeomorph_erratumOneSeq, erratumOneHomeomorph_symm_inl_coe,
    LatticeEquiv.latticeHomeomorph_one, Homeomorph.refl_symm, Homeomorph.refl_apply, id_eq,
    ErratumOnePoint.dist_inr_inl]; norm_num

/-- The `compactThickening` formulation of inverse-homeomorphism containment fails on
`Set.range ErratumOnePoint.inl` at `ε = 1 / 2`. -/
theorem not_compactThickening_symm_erratumOneSeq :
    ¬ (∀ K : Set ErratumOnePoint, IsCompact K → ∀ ε > 0, ∀ᶠ n in atTop,
      (erratumOneSeq n).latticeHomeomorph.symm '' K ⊆
        compactThickening
          ((1 : LatticeEquiv C₀(ErratumOnePoint, ℝ)).latticeHomeomorph.symm '' K) ε) := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (h (Set.range ErratumOnePoint.inl) ErratumOnePoint.isCompact_range_inl (1 / 2) (by norm_num))
  obtain ⟨t, ht, hdist⟩ := not_condition_three_erratumOneSeq N
  obtain ⟨_, ⟨k, hk, rfl⟩, hle⟩ := hN N le_rfl (mem_image_of_mem _ ht)
  linarith [hdist k hk]

/-- Bundled witness that SOT convergence with uniformly bounded forward operator norms on a locally
compact Polish metric space does not imply inverse compact thickening without an inverse-norm
bound. -/
theorem exists_tendsto_sot_bddAbove_not_compactThickening :
    ∃ (u : ℕ → LatticeEquiv C₀(ErratumOnePoint, ℝ)) (g : LatticeEquiv C₀(ErratumOnePoint, ℝ)),
      BddAbove (Set.range fun n ↦ ‖((u n).toContinuousLinearEquiv :
          C₀(ErratumOnePoint, ℝ) →L[ℝ] C₀(ErratumOnePoint, ℝ))‖) ∧
      Tendsto u atTop (𝓝 g) ∧
      ¬ (∀ K : Set ErratumOnePoint, IsCompact K → ∀ ε > 0, ∀ᶠ n in atTop,
        (u n).latticeHomeomorph.symm '' K ⊆
          compactThickening (g.latticeHomeomorph.symm '' K) ε) :=
  ⟨erratumOneSeq, 1, bddAbove_opNorm_erratumOneSeq, tendsto_sot_erratumOneSeq,
    not_compactThickening_symm_erratumOneSeq⟩

end ErratumOneA

/-! ### 2. Necessity of weight convergence under local equicontinuity -/

section ErratumOneB

private noncomputable def unitIntervalConstOne : C₀(unitInterval, ℝ) where
  toFun _ := 1
  continuous_toFun := continuous_const
  zero_at_infty' := by simp [cocompact_eq_bot]

@[simp] private lemma unitIntervalConstOne_apply (x : unitInterval) :
    unitIntervalConstOne x = 1 := rfl

private lemma norm_const_unitInterval (c : ℝ) :
    ‖BoundedContinuousFunction.const unitInterval c‖ = |c| :=
  le_antisymm ((BoundedContinuousFunction.norm_le (abs_nonneg c)).mpr fun _ ↦ by
    rw [BoundedContinuousFunction.const_apply, Real.norm_eq_abs])
    (by simpa only [BoundedContinuousFunction.const_apply, Real.norm_eq_abs] using
      (BoundedContinuousFunction.const unitInterval c).norm_coe_le_norm 0)

/-- Constant sequence `2 • 1` in `LatticeEquiv C₀(unitInterval, ℝ)` witnessing that uniform
weight convergence on compacts cannot be omitted even with bounded forward/inverse norms and
locally equicontinuous inverse homeomorphisms. -/
noncomputable def erratumOneBSeq : ℕ → LatticeEquiv C₀(unitInterval, ℝ) := fun _ ↦
  weightedBCFLatticeEquiv (Homeomorph.refl unitInterval)
    (BoundedContinuousFunction.const unitInterval 2) ⟨2, zero_lt_two, fun _ ↦ le_rfl⟩

@[simp] theorem erratumOneBSeq_apply (n : ℕ) (f : C₀(unitInterval, ℝ)) (x : unitInterval) :
    erratumOneBSeq n f x = 2 * f x := rfl
@[simp] theorem latticeHomeomorph_erratumOneBSeq (n : ℕ) :
    (erratumOneBSeq n).latticeHomeomorph = Homeomorph.refl unitInterval :=
  LatticeEquiv.latticeHomeomorph_weightedBCFLatticeEquiv _ _ _
@[simp] theorem latticeWeight_erratumOneBSeq (n : ℕ) :
    (erratumOneBSeq n).latticeWeight = BoundedContinuousFunction.const unitInterval 2 :=
  LatticeEquiv.latticeWeight_weightedBCFLatticeEquiv _ _ _

/-- Each `erratumOneBSeq n` has operator norm `2`. -/
@[simp] theorem opNorm_erratumOneBSeq (n : ℕ) :
    ‖((erratumOneBSeq n).toContinuousLinearEquiv :
        C₀(unitInterval, ℝ) →L[ℝ] C₀(unitInterval, ℝ))‖ = 2 := by
  rw [(erratumOneBSeq n).opNorm_eq_norm_latticeWeight, latticeWeight_erratumOneBSeq,
    norm_const_unitInterval]; norm_num

/-- The forward operator norms `‖erratumOneBSeq n‖` are uniformly bounded above. -/
theorem bddAbove_opNorm_erratumOneBSeq :
    BddAbove (Set.range fun n ↦ ‖((erratumOneBSeq n).toContinuousLinearEquiv :
        C₀(unitInterval, ℝ) →L[ℝ] C₀(unitInterval, ℝ))‖) :=
  ⟨2, Set.forall_mem_range.mpr fun n ↦ (opNorm_erratumOneBSeq n).le⟩

/-- Each inverse `(erratumOneBSeq n)⁻¹` has operator norm `1 / 2`. -/
theorem opNorm_inv_erratumOneBSeq (n : ℕ) :
    ‖((erratumOneBSeq n)⁻¹.toContinuousLinearEquiv :
        C₀(unitInterval, ℝ) →L[ℝ] C₀(unitInterval, ℝ))‖ = 1 / 2 := by
  rw [(erratumOneBSeq n)⁻¹.opNorm_eq_norm_latticeWeight]
  have hwt : (erratumOneBSeq n)⁻¹.latticeWeight =
      BoundedContinuousFunction.const unitInterval (1 / 2 : ℝ) := by
    ext x; rw [LatticeEquiv.latticeWeight_inv_apply, latticeWeight_erratumOneBSeq]; norm_num
  rw [hwt, norm_const_unitInterval]; norm_num

/-- The inverse operator norms `‖(erratumOneBSeq n)⁻¹‖` are uniformly bounded above. -/
theorem bddAbove_opNorm_inv_erratumOneBSeq :
    BddAbove (Set.range fun n ↦ ‖((erratumOneBSeq n)⁻¹.toContinuousLinearEquiv :
        C₀(unitInterval, ℝ) →L[ℝ] C₀(unitInterval, ℝ))‖) :=
  ⟨1 / 2, Set.forall_mem_range.mpr fun n ↦ (opNorm_inv_erratumOneBSeq n).le⟩

/-- The inverse homeomorphisms `(erratumOneBSeq n).latticeHomeomorph.symm` are locally
equicontinuous on `unitInterval`. -/
theorem isLocallyEquicontinuous_symm_erratumOneBSeq :
    IsLocallyEquicontinuous
      (fun n (x : unitInterval) ↦ (erratumOneBSeq n).latticeHomeomorph.symm x) := by
  rw [isLocallyEquicontinuous_iff_metric]; refine fun _ _ ε hε ↦ ⟨ε, hε, fun x _ y _ hxy n ↦ ?_⟩
  simpa only [latticeHomeomorph_erratumOneBSeq, Homeomorph.refl_symm, Homeomorph.refl_apply,
    id_eq] using hxy

/-- The homeomorphisms `(erratumOneBSeq n).latticeHomeomorph` converge uniformly on compacts. -/
theorem tendstoUniformlyOn_homeomorph_erratumOneBSeq (K : Set unitInterval) (_ : IsCompact K) :
    TendstoUniformlyOn (fun n x ↦ (erratumOneBSeq n).latticeHomeomorph x)
      (1 : LatticeEquiv C₀(unitInterval, ℝ)).latticeHomeomorph atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  exact Filter.eventually_atTop.mpr ⟨0, fun n _ x _ ↦ by simp [hε]⟩

/-- Weight convergence fails for `erratumOneBSeq` against `1`. -/
theorem not_tendstoUniformlyOn_weight_erratumOneBSeq :
    ¬ TendstoUniformlyOn (fun n x ↦ (erratumOneBSeq n).latticeWeight x)
      (1 : LatticeEquiv C₀(unitInterval, ℝ)).latticeWeight atTop Set.univ := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp h 1 zero_lt_one)
  have h0 := hN N le_rfl (0 : unitInterval) (Set.mem_univ 0)
  simp only [latticeWeight_erratumOneBSeq, LatticeEquiv.latticeWeight_one,
    BoundedContinuousFunction.const_apply, FunLike.coe_one, Pi.one_apply, Real.dist_eq] at h0
  norm_num at h0

/-- The sequence `erratumOneBSeq` does not converge to `1` in SOT. -/
theorem not_tendsto_sot_erratumOneBSeq :
    ¬ Tendsto erratumOneBSeq atTop (𝓝 (1 : LatticeEquiv C₀(unitInterval, ℝ))) := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp ((LatticeEquiv.tendsto_sot_iff.mp h) unitIntervalConstOne) 1
      zero_lt_one)
  have hpt := (ZeroAtInftyContinuousMap.norm_coe_le_norm
    (erratumOneBSeq N unitIntervalConstOne -
      (1 : LatticeEquiv C₀(unitInterval, ℝ)) unitIntervalConstOne) 0).trans_lt
    (by simpa only [dist_eq_norm] using hN N le_rfl)
  change |erratumOneBSeq N unitIntervalConstOne 0 -
    (1 : LatticeEquiv C₀(unitInterval, ℝ)) unitIntervalConstOne 0| < 1 at hpt
  rw [erratumOneBSeq_apply, LatticeEquiv.one_apply, unitIntervalConstOne_apply] at hpt
  norm_num at hpt

/-- Bundled witness that boundedness of forward/inverse norms, local equicontinuity of inverse
homeomorphisms, and uniform convergence of homeomorphisms on compacts do not imply SOT convergence
without uniform weight convergence. -/
theorem exists_not_tendsto_sot_of_locallyEquicontinuous_inv_without_weight :
    ∃ (u : ℕ → LatticeEquiv C₀(unitInterval, ℝ)) (g : LatticeEquiv C₀(unitInterval, ℝ)),
      BddAbove (Set.range fun n ↦ ‖((u n).toContinuousLinearEquiv :
          C₀(unitInterval, ℝ) →L[ℝ] C₀(unitInterval, ℝ))‖) ∧
      BddAbove (Set.range fun n ↦ ‖((u n)⁻¹.toContinuousLinearEquiv :
          C₀(unitInterval, ℝ) →L[ℝ] C₀(unitInterval, ℝ))‖) ∧
      IsLocallyEquicontinuous (fun n (x : unitInterval) ↦ (u n).latticeHomeomorph.symm x) ∧
      (∀ K : Set unitInterval, IsCompact K →
        TendstoUniformlyOn (fun n x ↦ (u n).latticeHomeomorph x) g.latticeHomeomorph atTop K) ∧
      ¬ Tendsto u atTop (𝓝 g) :=
  ⟨erratumOneBSeq, 1, bddAbove_opNorm_erratumOneBSeq, bddAbove_opNorm_inv_erratumOneBSeq,
    isLocallyEquicontinuous_symm_erratumOneBSeq, tendstoUniformlyOn_homeomorph_erratumOneBSeq,
    not_tendsto_sot_erratumOneBSeq⟩

end ErratumOneB

/-! ### 3. Non-displayability of a `C_b(X)`-SOT closed bounded group -/

section ErratumTwo

/-- Locally compact Polish space `ℕ × Bool × [0, 1]` used to construct an uncountable discrete
relatively `C_b`-SOT-closed subgroup of `LatticeEquiv (ErratumTwoPoint →ᵇ ℝ)`. -/
@[ext]
structure ErratumTwoPoint : Type where
  /-- Component index in `ℕ`. -/
  idx : ℕ
  /-- Two-point orbit coordinate in `Bool`. -/
  flag : Bool
  /-- Interval coordinate in `[0, 1]`. -/
  coord : unitInterval

namespace ErratumTwoPoint

/-- Embedding `ErratumTwoPoint → ℝ × ℝ × unitInterval` sending `(n, b, t) ↦ (n, 1_b, t)`. -/
def toProd (p : ErratumTwoPoint) : ℝ × ℝ × unitInterval :=
  (p.idx, if p.flag then 1 else 0, p.coord)

lemma toProd_injective : Function.Injective toProd := by
  rintro ⟨i₁, b₁, c₁⟩ ⟨i₂, b₂, c₂⟩ h
  simp only [toProd, Prod.mk.injEq, Nat.cast_inj] at h
  rcases h with ⟨rfl, hb, rfl⟩; cases b₁ <;> cases b₂ <;> simp at hb <;> rfl

/-- Product metric space structure on `ErratumTwoPoint` induced from `ℝ × ℝ × unitInterval`. -/
noncomputable instance instMetricSpace : MetricSpace ErratumTwoPoint :=
  MetricSpace.induced toProd toProd_injective inferInstance

lemma isometry_toProd : Isometry toProd := Isometry.of_dist_eq fun _ _ ↦ rfl

/-- Explicit product-metric formula on `ErratumTwoPoint`. -/
theorem dist_eq (p q : ErratumTwoPoint) :
    dist p q = max |(p.idx : ℝ) - q.idx|
      (max |(if p.flag then (1 : ℝ) else 0) - if q.flag then 1 else 0|
        (dist p.coord q.coord)) := rfl

/-- `Set.range toProd` is closed in `ℝ × ℝ × unitInterval`. -/
theorem isClosed_range_toProd : IsClosed (Set.range toProd) := by
  have hrange : Set.range toProd =
      (Set.range (Nat.cast : ℕ → ℝ)) ×ˢ ({(0 : ℝ), 1} : Set ℝ) ×ˢ Set.univ := by
    ext ⟨x, y, t⟩; simp only [Set.mem_range, Set.mem_prod, Set.mem_univ, and_true,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨n, b, c⟩, h⟩; simp only [toProd, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; refine ⟨⟨n, rfl⟩, ?_⟩; cases b <;> simp
    · rintro ⟨⟨n, rfl⟩, rfl | rfl⟩; exacts [⟨⟨n, false, t⟩, rfl⟩, ⟨⟨n, true, t⟩, rfl⟩]
  rw [hrange]
  exact Nat.isClosedEmbedding_coe_real.isClosed_range.prod
    ((({(0 : ℝ), 1} : Set ℝ).toFinite.isClosed).prod isClosed_univ)

lemma isClosedEmbedding_toProd : Topology.IsClosedEmbedding toProd :=
  ⟨isometry_toProd.isEmbedding, isClosed_range_toProd⟩

/-- `ErratumTwoPoint` is locally compact. -/
instance instLocallyCompactSpace : LocallyCompactSpace ErratumTwoPoint :=
  isClosedEmbedding_toProd.locallyCompactSpace

/-- `ErratumTwoPoint` is complete. -/
instance instCompleteSpace : CompleteSpace ErratumTwoPoint := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete
    (isometry_toProd.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨p, rfl⟩ := isClosed_range_toProd.mem_of_tendsto hq
    (Filter.Eventually.of_forall fun n ↦ ⟨u n, rfl⟩)
  exact ⟨p, (isometry_toProd.tendsto_nhds_iff (g := u) (b := p)).mpr hq⟩

/-- `ErratumTwoPoint` is separable. -/
instance instSeparableSpace : SeparableSpace ErratumTwoPoint :=
  have : SecondCountableTopology ErratumTwoPoint :=
    isometry_toProd.isEmbedding.secondCountableTopology
  inferInstance

/-- `ErratumTwoPoint` is a Polish space. -/
instance instPolishSpace : PolishSpace ErratumTwoPoint := isClosedEmbedding_toProd.polishSpace

lemma dist_unitInterval_le_one (a b : unitInterval) : dist a b ≤ 1 := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_le_iff]
  constructor <;> linarith [a.2.1, a.2.2, b.2.1, b.2.2]

/-- Canonical fiber map `[0, 1] → ErratumTwoPoint` at `(n, b)`. -/
def fiberMap (n : ℕ) (b : Bool) (t : unitInterval) : ErratumTwoPoint := ⟨n, b, t⟩

/-- `ErratumTwoPoint` has no isolated points (`PerfectSpace ErratumTwoPoint`). -/
theorem perfectSpace : PerfectSpace ErratumTwoPoint := by
  rw [perfectSpace_iff_forall_not_isolated]; intro p; rw [Filter.neBot_iff]; intro hbot
  rw [← Filter.empty_mem_iff_bot, nhdsWithin, Filter.mem_inf_principal] at hbot
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.mem_of_superset hbot (fun _ h ↦ by by_contra hne; exact h hne) :
      ({p} : Set ErratumTwoPoint) ∈ 𝓝 p)
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
  have hne_pt : ∀ b : unitInterval, dist b p.coord < ε → b ≠ p.coord → False := fun b hlt hne ↦ by
    have hmem : fiberMap p.idx p.flag b ∈ Metric.ball p ε := by
      simpa only [Metric.mem_ball, dist_eq, fiberMap, sub_self, abs_zero,
        max_eq_right dist_nonneg, max_self] using hlt
    exact hne (congrArg ErratumTwoPoint.coord (hball hmem))
  by_cases ha : (p.coord : ℝ) < 1 / 2
  · exact hne_pt ⟨p.coord + δ, by linarith [p.coord.2.1], by linarith⟩
      (by rw [Subtype.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
          linarith [min_le_left (ε / 2) (1 / 2)])
      (fun h ↦ by have hc := congrArg Subtype.val h; linarith)
  · exact hne_pt ⟨p.coord - δ, by linarith, by linarith [p.coord.2.2]⟩
      (by rw [Subtype.dist_eq, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
          linarith [min_le_left (ε / 2) (1 / 2)])
      (fun h ↦ by have hc := congrArg Subtype.val h; linarith)

/-- Every finite subset of `ErratumTwoPoint` is nowhere dense. -/
theorem isNowhereDense_of_finite {S : Set ErratumTwoPoint} (hS : S.Finite) : IsNowhereDense S := by
  have _ := perfectSpace
  rw [hS.isClosed.isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]; intro p hp
  have hopen : IsOpen ({p} : Set ErratumTwoPoint) := by
    have heq : ({p} : Set ErratumTwoPoint) = interior S \ (S \ {p}) := by
      ext q; simp only [Set.mem_singleton_iff, Set.mem_sdiff]; constructor
      · rintro rfl; exact ⟨hp, fun h ↦ h.2 rfl⟩
      · rintro ⟨hq1, hq2⟩; by_contra hne; exact hq2 ⟨interior_subset hq1, hne⟩
    exact heq ▸ isOpen_interior.sdiff (hS.subset Set.sdiff_subset).isClosed
  have hempty : (∅ : Set ErratumTwoPoint) ∈ 𝓝[≠] p := by
    rw [nhdsWithin, Filter.mem_inf_principal]
    exact Filter.mem_of_superset (hopen.mem_nhds (Set.mem_singleton p)) fun _ hz hne ↦ hne hz
  exact absurd (Filter.empty_mem_iff_bot.mp hempty) (PerfectSpace.not_isolated p).ne

end ErratumTwoPoint

/-- Isometric involution of `ErratumTwoPoint` flipping `flag` on fibers with `σ idx = true`. -/
noncomputable def erratumTwoFlipIso (σ : ℕ → Bool) : ErratumTwoPoint ≃ᵢ ErratumTwoPoint where
  toFun p := ⟨p.idx, xor p.flag (σ p.idx), p.coord⟩
  invFun p := ⟨p.idx, xor p.flag (σ p.idx), p.coord⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    simp only [ErratumTwoPoint.dist_eq]
    by_cases hidx : p.idx = q.idx
    · rw [hidx]
      have hflag : |(if xor p.flag (σ q.idx) then (1 : ℝ) else 0) -
          if xor q.flag (σ q.idx) then 1 else 0| =
          |(if p.flag then (1 : ℝ) else 0) - if q.flag then 1 else 0| := by
        cases p.flag <;> cases q.flag <;> cases σ q.idx <;> norm_num
      rw [hflag]
    · have hge : (1 : ℝ) ≤ |(p.idx : ℝ) - q.idx| := by
        have : (1 : ℤ) ≤ |(p.idx : ℤ) - q.idx| :=
          Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hidx))
        exact_mod_cast this
      have hb1 : |(if xor p.flag (σ p.idx) then (1 : ℝ) else 0) -
          if xor q.flag (σ q.idx) then 1 else 0| ≤ 1 := by
        cases xor p.flag (σ p.idx) <;> cases xor q.flag (σ q.idx) <;> norm_num
      have hb2 : |(if p.flag then (1 : ℝ) else 0) - if q.flag then 1 else 0| ≤ 1 := by
        cases p.flag <;> cases q.flag <;> norm_num
      have hc := ErratumTwoPoint.dist_unitInterval_le_one p.coord q.coord
      rw [max_eq_left (max_le hb1 hc |>.trans hge), max_eq_left (max_le hb2 hc |>.trans hge)]

/-- Homeomorphism of `ErratumTwoPoint` induced by `σ : ℕ → Bool`. -/
noncomputable def erratumTwoFlipHomeomorph (σ : ℕ → Bool) : ErratumTwoPoint ≃ₜ ErratumTwoPoint :=
  (erratumTwoFlipIso σ).toHomeomorph

@[simp] theorem erratumTwoFlipHomeomorph_apply (σ : ℕ → Bool) (p : ErratumTwoPoint) :
    erratumTwoFlipHomeomorph σ p = ⟨p.idx, xor p.flag (σ p.idx), p.coord⟩ := rfl
@[simp] theorem erratumTwoFlipHomeomorph_symm (σ : ℕ → Bool) :
    (erratumTwoFlipHomeomorph σ).symm = erratumTwoFlipHomeomorph σ := rfl

/-- Isometric lattice automorphism `f ↦ f ∘ erratumTwoFlipHomeomorph σ` on
`ErratumTwoPoint →ᵇ ℝ`. -/
noncomputable def erratumTwoFlipBCF (σ : ℕ → Bool) : LatticeEquiv (ErratumTwoPoint →ᵇ ℝ) :=
  let φ : C(ErratumTwoPoint, ErratumTwoPoint) :=
    ⟨erratumTwoFlipHomeomorph σ, (erratumTwoFlipHomeomorph σ).continuous⟩
  let L : (ErratumTwoPoint →ᵇ ℝ) →ₗ[ℝ] (ErratumTwoPoint →ᵇ ℝ) :=
    { toFun := fun f ↦ f.compContinuous φ
      map_add' := fun _ _ ↦ by ext p; rfl
      map_smul' := fun _ _ ↦ by ext p; rfl }
  let cL := L.mkContinuous 1 fun f ↦
    (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p ↦
      (one_mul ‖f‖).symm ▸ f.norm_coe_le_norm (φ p)
  { toContinuousLinearEquiv :=
      { toLinearEquiv :=
          { toFun := cL, invFun := cL
            left_inv := fun f ↦ by ext p; simp [cL, L, φ]
            right_inv := fun f ↦ by ext p; simp [cL, L, φ]
            map_add' := cL.map_add, map_smul' := cL.map_smul }
        continuous_toFun := cL.continuous, continuous_invFun := cL.continuous }
    map_sup' := fun _ _ ↦ by ext p; rfl }

@[simp] theorem erratumTwoFlipBCF_apply (σ : ℕ → Bool) (f : ErratumTwoPoint →ᵇ ℝ)
    (p : ErratumTwoPoint) :
    erratumTwoFlipBCF σ f p = f ⟨p.idx, xor p.flag (σ p.idx), p.coord⟩ := rfl

/-- Every `erratumTwoFlipBCF σ` preserves the supremum norm on `ErratumTwoPoint →ᵇ ℝ`. -/
theorem erratumTwoFlipBCF_norm_map (σ : ℕ → Bool) (f : ErratumTwoPoint →ᵇ ℝ) :
    ‖erratumTwoFlipBCF σ f‖ = ‖f‖ := by
  refine le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun p ↦
      f.norm_coe_le_norm _) ((BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun p ↦ ?_)
  have hpt := (erratumTwoFlipBCF σ f).norm_coe_le_norm ⟨p.idx, xor p.flag (σ p.idx), p.coord⟩
  simpa only [erratumTwoFlipBCF_apply, Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using hpt

@[simp] theorem erratumTwoFlipBCF_false : erratumTwoFlipBCF (fun _ ↦ false) = 1 := by
  ext f p; simp
@[simp] theorem erratumTwoFlipBCF_mul (σ τ : ℕ → Bool) :
    erratumTwoFlipBCF σ * erratumTwoFlipBCF τ =
      erratumTwoFlipBCF (fun n ↦ xor (σ n) (τ n)) := by ext f p; simp
@[simp] theorem erratumTwoFlipBCF_inv (σ : ℕ → Bool) :
    (erratumTwoFlipBCF σ)⁻¹ = erratumTwoFlipBCF σ := by apply inv_eq_of_mul_eq_one_left; simp

/-- Subgroup of `LatticeEquiv (ErratumTwoPoint →ᵇ ℝ)` generated by componentwise `Bool`-flips. -/
noncomputable def erratumTwoGroup : Subgroup (LatticeEquiv (ErratumTwoPoint →ᵇ ℝ)) where
  carrier := Set.range erratumTwoFlipBCF
  one_mem' := ⟨fun _ ↦ false, erratumTwoFlipBCF_false⟩
  mul_mem' := by rintro _ _ ⟨σ, rfl⟩ ⟨τ, rfl⟩; exact ⟨_, (erratumTwoFlipBCF_mul σ τ).symm⟩
  inv_mem' := by rintro _ ⟨σ, rfl⟩; exact ⟨σ, erratumTwoFlipBCF_inv σ⟩

@[simp] theorem mem_erratumTwoGroup_iff {T : LatticeEquiv (ErratumTwoPoint →ᵇ ℝ)} :
    T ∈ erratumTwoGroup ↔ ∃ σ : ℕ → Bool, erratumTwoFlipBCF σ = T := Iff.rfl

/-- Every element of `erratumTwoGroup` is a surjective linear isometry on `ErratumTwoPoint →ᵇ ℝ`. -/
theorem erratumTwoGroup_isometry {g : LatticeEquiv (ErratumTwoPoint →ᵇ ℝ)}
    (hg : g ∈ erratumTwoGroup) (f : ErratumTwoPoint →ᵇ ℝ) : ‖g f‖ = ‖f‖ := by
  obtain ⟨σ, rfl⟩ := hg; exact erratumTwoFlipBCF_norm_map σ f

/-- Every element of `erratumTwoGroup` has `latticeWeight = 1` on `ErratumTwoPoint →ᵇ ℝ`. -/
theorem erratumTwoGroup_latticeWeight_eq_one {g : LatticeEquiv (ErratumTwoPoint →ᵇ ℝ)}
    (hg : g ∈ erratumTwoGroup) :
    BoundedContinuousFunction.latticeWeight g.toContinuousLinearEquiv.toLinearEquiv g.map_sup' =
      1 := by
  obtain ⟨σ, rfl⟩ := hg; ext p
  rw [BoundedContinuousFunction.latticeWeight_eq_apply_one]
  change erratumTwoFlipBCF σ 1 p = 1; simp

/-- Every element of `erratumTwoGroup` has operator norm `1`. -/
theorem erratumTwoGroup_opNorm_eq_one {g : LatticeEquiv (ErratumTwoPoint →ᵇ ℝ)}
    (hg : g ∈ erratumTwoGroup) :
    ‖(g.toContinuousLinearEquiv : (ErratumTwoPoint →ᵇ ℝ) →L[ℝ] (ErratumTwoPoint →ᵇ ℝ))‖ = 1 := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
      rw [one_mul]; exact (erratumTwoGroup_isometry hg f).le) ?_
  have h1 := (g.toContinuousLinearEquiv :
    (ErratumTwoPoint →ᵇ ℝ) →L[ℝ] (ErratumTwoPoint →ᵇ ℝ)).le_opNorm (1 : ErratumTwoPoint →ᵇ ℝ)
  have hnorm1 : ‖(1 : ErratumTwoPoint →ᵇ ℝ)‖ = 1 := le_antisymm
    ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun _ ↦ by simp)
    (by simpa using (1 : ErratumTwoPoint →ᵇ ℝ).norm_coe_le_norm ⟨0, false, 0⟩)
  change ‖g 1‖ ≤ _ * _ at h1
  rw [erratumTwoGroup_isometry hg 1, hnorm1, mul_one] at h1; exact h1

private lemma bcf_latticeHomeomorph_of_eq {T : LatticeEquiv (ErratumTwoPoint →ᵇ ℝ)}
    {σ : ℕ → Bool} (hT : erratumTwoFlipBCF σ = T) :
    BoundedContinuousFunction.latticeHomeomorph T.toContinuousLinearEquiv.toLinearEquiv
      T.map_sup' = erratumTwoFlipHomeomorph σ := by
  refine Homeomorph.ext fun z ↦ ?_
  let y := BoundedContinuousFunction.latticeHomeomorph
    T.toContinuousLinearEquiv.toLinearEquiv T.map_sup' z
  let x := erratumTwoFlipHomeomorph σ z
  change y = x; by_contra hne
  let f : ErratumTwoPoint →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun w ↦ min (dist w x) 1) ((continuous_id.dist continuous_const).min continuous_const)
    1 fun w ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min dist_nonneg zero_le_one)]; exact min_le_right _ _
  have hTf := BoundedContinuousFunction.apply_eq_latticeWeight_mul
    T.toContinuousLinearEquiv.toLinearEquiv T.map_sup' f z
  have hwt : BoundedContinuousFunction.latticeWeight T.toContinuousLinearEquiv.toLinearEquiv
      T.map_sup' z = 1 := by
    rw [BoundedContinuousFunction.latticeWeight_eq_apply_one]; change T 1 z = 1; rw [← hT]; simp
  have hlhs : T f z = 0 := by rw [← hT]; change f x = 0; simp [f, x]
  have hfy : 0 < f y := lt_min (dist_pos.mpr hne) zero_lt_one
  change T f z = _ * f y at hTf; rw [hwt, one_mul, hlhs] at hTf; linarith

/-- Underlying homeomorphism of `erratumTwoFlipBCF σ` on `ErratumTwoPoint`. -/
theorem erratumTwoFlipBCF_latticeHomeomorph (σ : ℕ → Bool) :
    BoundedContinuousFunction.latticeHomeomorph
        (erratumTwoFlipBCF σ).toContinuousLinearEquiv.toLinearEquiv
        (erratumTwoFlipBCF σ).map_sup' = erratumTwoFlipHomeomorph σ :=
  bcf_latticeHomeomorph_of_eq rfl

private lemma continuous_of_fiber_const {α : Type*} [TopologicalSpace α]
    (f : ErratumTwoPoint → α) (hf : ∀ p q, p.idx = q.idx → p.flag = q.flag → f p = f q) :
    Continuous f := by
  rw [continuous_iff_continuousAt]; intro p
  refine (continuousAt_const (y := f p)).congr (Filter.eventually_of_mem
    (Metric.ball_mem_nhds p zero_lt_one) fun q hq ↦ ?_)
  have hlt : dist q p < 1 := Metric.mem_ball.mp hq; rw [ErratumTwoPoint.dist_eq] at hlt
  have hi : q.idx = p.idx := by
    by_contra hne
    have hge : (1 : ℝ) ≤ |(q.idx : ℝ) - p.idx| := by
      have : (1 : ℤ) ≤ |(q.idx : ℤ) - p.idx| :=
        Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hne))
      exact_mod_cast this
    linarith [le_max_left |(q.idx : ℝ) - p.idx|
      (max |(if q.flag then (1 : ℝ) else 0) - if p.flag then 1 else 0| (dist q.coord p.coord))]
  have hf' : q.flag = p.flag := by
    have hlt2 := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hlt
    cases hqf : q.flag <;> cases hpf : p.flag <;> simp_all
  exact (hf q p hi hf').symm

private noncomputable def compIndicatorFn (n : ℕ) : ErratumTwoPoint →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun p ↦ if p.idx = n ∧ p.flag then 1 else 0)
    (continuous_of_fiber_const _ fun _ _ hi hf ↦ by simp [hi, hf])
    1 fun p ↦ by split_ifs <;> norm_num

@[simp] private lemma compIndicatorFn_apply (n : ℕ) (p : ErratumTwoPoint) :
    compIndicatorFn n p = if p.idx = n ∧ p.flag then 1 else 0 := rfl

private noncomputable def flagIndicatorFn : ErratumTwoPoint →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun p ↦ if p.flag then 1 else 0)
    (continuous_of_fiber_const _ fun _ _ _ hf ↦ by simp [hf])
    1 fun p ↦ by split_ifs <;> norm_num

@[simp] private lemma flagIndicatorFn_apply (p : ErratumTwoPoint) :
    flagIndicatorFn p = if p.flag then 1 else 0 := rfl

private lemma erratumTwoFlipBCF_flag_eq_of_near {σ τ : ℕ → Bool} {n : ℕ}
    (h : |(erratumTwoFlipBCF σ (compIndicatorFn n)) ⟨n, false, 0⟩ -
      (erratumTwoFlipBCF τ (compIndicatorFn n)) ⟨n, false, 0⟩| < 1) : σ n = τ n := by
  simp only [erratumTwoFlipBCF_apply, compIndicatorFn_apply, Bool.false_xor, true_and] at h
  cases hσ : σ n <;> cases hτ : τ n <;> simp_all

/-- `erratumTwoGroup` is relatively SOT-closed in `LatticeEquiv (ErratumTwoPoint →ᵇ ℝ)`. -/
theorem isClosed_erratumTwoGroup :
    IsClosed (erratumTwoGroup : Set (LatticeEquiv (ErratumTwoPoint →ᵇ ℝ))) := by
  rw [← closure_subset_iff_isClosed]; intro T hT
  have hev : ∀ (f : ErratumTwoPoint →ᵇ ℝ) (p : ErratumTwoPoint),
      Continuous (fun S : LatticeEquiv (ErratumTwoPoint →ᵇ ℝ) ↦ S f p) := fun f p ↦
    (continuous_eval_const (F := ErratumTwoPoint →ᵇ ℝ) p).comp
      (continuous_eval_const (F := LatticeEquiv (ErratumTwoPoint →ᵇ ℝ)) f)
  have hex_coord : ∀ n : ℕ, ∃ τ : ℕ → Bool,
      |(erratumTwoFlipBCF τ (compIndicatorFn n)) ⟨n, false, 0⟩ -
        T (compIndicatorFn n) ⟨n, false, 0⟩| < 1 / 2 := fun n ↦ by
    obtain ⟨_, hSU, τ, rfl⟩ := mem_closure_iff.mp hT
      {S | |S (compIndicatorFn n) ⟨n, false, 0⟩ - T (compIndicatorFn n) ⟨n, false, 0⟩| < 1 / 2}
      (isOpen_lt ((hev (compIndicatorFn n) ⟨n, false, 0⟩).sub continuous_const).abs
        continuous_const)
      (by change |T _ _ - T _ _| < 1 / 2; simp)
    exact ⟨τ, hSU⟩
  choose τ₀ hτ₀ using hex_coord
  let σ : ℕ → Bool := fun n ↦ τ₀ n n
  refine ⟨σ, LatticeEquiv.ext fun f ↦ BoundedContinuousFunction.ext fun p ↦
    eq_of_forall_dist_le fun ε hε ↦ ?_⟩
  let n : ℕ := p.idx
  obtain ⟨_, ⟨hSU₁, hSU₂⟩, τ, rfl⟩ := mem_closure_iff.mp hT
    ({S | |S (compIndicatorFn n) ⟨n, false, 0⟩ - T (compIndicatorFn n) ⟨n, false, 0⟩| < 1 / 2} ∩
      {S | |S f p - T f p| < ε})
    ((isOpen_lt ((hev (compIndicatorFn n) ⟨n, false, 0⟩).sub continuous_const).abs
      continuous_const).inter (isOpen_lt ((hev f p).sub continuous_const).abs continuous_const))
    ⟨by change |T _ _ - T _ _| < 1 / 2; simp, by change |T f p - T f p| < ε; simpa⟩
  have hdiff : |(erratumTwoFlipBCF σ (compIndicatorFn n)) ⟨n, false, 0⟩ -
      (erratumTwoFlipBCF τ (compIndicatorFn n)) ⟨n, false, 0⟩| < 1 := by
    have hσ_eq : (erratumTwoFlipBCF σ (compIndicatorFn n)) ⟨n, false, 0⟩ =
        (erratumTwoFlipBCF (τ₀ n) (compIndicatorFn n)) ⟨n, false, 0⟩ := by simp [σ]
    rw [hσ_eq]
    have htri := abs_sub_le ((erratumTwoFlipBCF (τ₀ n) (compIndicatorFn n)) ⟨n, false, 0⟩)
      (T (compIndicatorFn n) ⟨n, false, 0⟩)
      ((erratumTwoFlipBCF τ (compIndicatorFn n)) ⟨n, false, 0⟩)
    rw [abs_sub_comm (T _ _) (erratumTwoFlipBCF τ _ _)] at htri
    linarith [hτ₀ n, show |erratumTwoFlipBCF τ (compIndicatorFn n) ⟨n, false, 0⟩ -
      T (compIndicatorFn n) ⟨n, false, 0⟩| < 1 / 2 from hSU₁]
  have hpt_eq : erratumTwoFlipBCF σ f p = erratumTwoFlipBCF τ f p := by
    simp only [erratumTwoFlipBCF_apply, show p.idx = n from rfl,
      erratumTwoFlipBCF_flag_eq_of_near hdiff]
  rw [hpt_eq, Real.dist_eq]
  exact (show |erratumTwoFlipBCF τ f p - T f p| < ε from hSU₂).le

/-- The weight family of `erratumTwoGroup` is locally equicontinuous (identically `1`). -/
theorem isLocallyEquicontinuous_weight_erratumTwoGroup :
    IsLocallyEquicontinuous (fun g : erratumTwoGroup ↦
      ((BoundedContinuousFunction.latticeWeight g.1.toContinuousLinearEquiv.toLinearEquiv
        g.1.map_sup' : ErratumTwoPoint →ᵇ ℝ) : ErratumTwoPoint → ℝ)) := by
  rw [isLocallyEquicontinuous_iff_metric]
  refine fun _ _ ε hε ↦ ⟨1, zero_lt_one, fun x _ y _ _ g ↦ ?_⟩
  rw [erratumTwoGroup_latticeWeight_eq_one g.2]; simpa using hε

/-- The homeomorphism family of `erratumTwoGroup` is locally equicontinuous (all isometries). -/
theorem isLocallyEquicontinuous_homeomorph_erratumTwoGroup :
    IsLocallyEquicontinuous (fun g : erratumTwoGroup ↦
      (BoundedContinuousFunction.latticeHomeomorph g.1.toContinuousLinearEquiv.toLinearEquiv
        g.1.map_sup' : ErratumTwoPoint → ErratumTwoPoint)) := by
  rw [isLocallyEquicontinuous_iff_metric]; refine fun _ _ ε hε ↦ ⟨ε, hε, fun x _ y _ hxy g ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := g.2; rw [bcf_latticeHomeomorph_of_eq hσ]
  change dist (erratumTwoFlipIso σ x) (erratumTwoFlipIso σ y) < ε
  rwa [(erratumTwoFlipIso σ).dist_eq]

/-- Every orbit of `erratumTwoGroup` on `ErratumTwoPoint` has at most 2 points and is nowhere
dense. -/
theorem isNowhereDense_orbit_erratumTwoGroup (x : ErratumTwoPoint) :
    IsNowhereDense (Set.range fun g : erratumTwoGroup ↦
      BoundedContinuousFunction.latticeHomeomorph g.1.toContinuousLinearEquiv.toLinearEquiv
        g.1.map_sup' x) := by
  have hsub : (Set.range fun g : erratumTwoGroup ↦
      BoundedContinuousFunction.latticeHomeomorph g.1.toContinuousLinearEquiv.toLinearEquiv
        g.1.map_sup' x) ⊆ ({x, ⟨x.idx, !x.flag, x.coord⟩} : Set ErratumTwoPoint) := by
    rintro _ ⟨g, rfl⟩; obtain ⟨σ, hσ⟩ := g.2; dsimp only
    rw [bcf_latticeHomeomorph_of_eq hσ, erratumTwoFlipHomeomorph_apply]
    cases σ x.idx <;> simp
  exact (ErratumTwoPoint.isNowhereDense_of_finite
    (Set.Finite.insert x (Set.finite_singleton _))).mono hsub

/-- `erratumTwoFlipBCF : (ℕ → Bool) → LatticeEquiv (ErratumTwoPoint →ᵇ ℝ)` is injective. -/
theorem erratumTwoFlipBCF_injective : Function.Injective erratumTwoFlipBCF := by
  intro σ τ h; funext n
  have hval : erratumTwoFlipBCF σ flagIndicatorFn ⟨n, false, 0⟩ =
      erratumTwoFlipBCF τ flagIndicatorFn ⟨n, false, 0⟩ := by rw [h]
  simp only [erratumTwoFlipBCF_apply, flagIndicatorFn_apply, Bool.false_xor] at hval
  cases hσ : σ n <;> cases hτ : τ n <;> simp_all

/-- `erratumTwoGroup` is discrete in the `C_b(ErratumTwoPoint, ℝ)` strong operator topology. -/
instance discreteTopology_erratumTwoGroup : DiscreteTopology erratumTwoGroup := by
  rw [discreteTopology_iff_isOpen_singleton]; intro g
  have hev : Continuous (fun h : erratumTwoGroup ↦ h.1 flagIndicatorFn) :=
    (continuous_eval_const (F := LatticeEquiv (ErratumTwoPoint →ᵇ ℝ)) flagIndicatorFn).comp
      continuous_subtype_val
  have hEq : (fun h : erratumTwoGroup ↦ h.1 flagIndicatorFn) ⁻¹'
      Metric.ball (g.1 flagIndicatorFn) (1 / 2) = {g} := by
    ext h; simp only [Set.mem_preimage, Metric.mem_ball, Set.mem_singleton_iff]
    refine ⟨fun hlt ↦ ?_, fun heq ↦ by subst heq; simp⟩
    obtain ⟨σ, hσ⟩ := g.2; obtain ⟨τ, hτ⟩ := h.2
    have hfun : τ = σ := by
      funext n
      have hpt : |erratumTwoFlipBCF τ flagIndicatorFn ⟨n, false, 0⟩ -
          erratumTwoFlipBCF σ flagIndicatorFn ⟨n, false, 0⟩| < 1 / 2 := by
        rw [hτ, hσ, ← Real.norm_eq_abs]
        exact (BoundedContinuousFunction.norm_coe_le_norm
          (h.1 flagIndicatorFn - g.1 flagIndicatorFn) ⟨n, false, 0⟩).trans_lt
          (by simpa only [dist_eq_norm] using hlt)
      simp only [erratumTwoFlipBCF_apply, flagIndicatorFn_apply, Bool.false_xor] at hpt
      cases hτn : τ n <;> cases hσn : σ n <;> simp_all <;> norm_num at hpt
    exact Subtype.ext (by rw [← hτ, ← hσ, hfun])
  exact hEq ▸ Metric.isOpen_ball.preimage hev

/-- `erratumTwoGroup` is uncountable. -/
theorem not_countable_erratumTwoGroup : ¬ Countable erratumTwoGroup := by
  classical
  intro hc
  have hcb : Countable (ℕ → Bool) := Function.Injective.countable
    (f := fun σ ↦ (⟨erratumTwoFlipBCF σ, ⟨σ, rfl⟩⟩ : erratumTwoGroup))
    fun _ _ h ↦ erratumTwoFlipBCF_injective (congrArg Subtype.val h)
  obtain ⟨f, hf⟩ := @exists_injective_nat (ℕ → Bool) hcb
  let δ : ℕ → Bool := fun n ↦ if h : ∃ σ : ℕ → Bool, f σ = n then !(Classical.choose h n) else false
  have hval : δ (f δ) = !(δ (f δ)) := by
    have h0 : δ (f δ) =
        if h : ∃ σ : ℕ → Bool, f σ = f δ then !(Classical.choose h (f δ)) else false := rfl
    split_ifs at h0 with hn
    · rw [hf (Classical.choose_spec hn)] at h0; exact h0
    · exact False.elim (hn ⟨δ, rfl⟩)
  cases h0 : δ (f δ) <;> rw [h0] at hval <;> cases hval

/-- `erratumTwoGroup` is not second countable under the `C_b`-SOT topology. -/
theorem not_secondCountable_erratumTwoGroup : ¬ SecondCountableTopology erratumTwoGroup := by
  intro _
  let B := countableBasis erratumTwoGroup
  have hB_basis : IsTopologicalBasis B := isBasis_countableBasis erratumTwoGroup
  have hB_count : B.Countable := countable_countableBasis erratumTwoGroup
  choose U hUB hgU hUsub using fun g : erratumTwoGroup ↦
    hB_basis.mem_nhds_iff.mp ((isOpen_discrete {g}).mem_nhds rfl)
  have hU_inj : Function.Injective U := fun g₁ g₂ heq ↦
    Set.mem_singleton_iff.mp (hUsub g₂ (heq ▸ hgU g₁))
  exact not_countable_erratumTwoGroup <|
    @Function.Injective.countable erratumTwoGroup B hB_count.to_subtype
      (fun g ↦ (⟨U g, hUB g⟩ : B)) fun g₁ g₂ h ↦ hU_inj (congrArg Subtype.val h)

/-- No map from `erratumTwoGroup` into a second-countable space is a topological embedding. -/
theorem not_isEmbedding_of_secondCountable_erratumTwoGroup {Y : Type*} [TopologicalSpace Y]
    [SecondCountableTopology Y] (f : erratumTwoGroup → Y) : ¬ Topology.IsEmbedding f :=
  fun hf ↦ not_secondCountable_erratumTwoGroup hf.secondCountableTopology

/-- For every equivalent lattice norm `N` on `C₀(ErratumTwoPoint, ℝ)`, there is no topological
embedding of `erratumTwoGroup` into `LatticeIsometry (RenormedLattice N hN)`. -/
theorem not_exists_isEmbedding_renormedLattice_erratumTwoGroup
    (N : Seminorm ℝ C₀(ErratumTwoPoint, ℝ)) (hN : IsLatticeEquivNorm N)
    (f : erratumTwoGroup → LatticeIsometry (RenormedLattice N hN)) :
    ¬ Topology.IsEmbedding f :=
  not_isEmbedding_of_secondCountable_erratumTwoGroup f

/-- `erratumTwoGroup` cannot be displayed on `C₀(ErratumTwoPoint, ℝ)` despite being isometric,
relatively `C_b`-SOT-closed, locally equicontinuous, and having nowhere-dense 2-point orbits. -/
theorem not_isDisplayableOn_erratumTwoGroup :
    ¬ IsDisplayableOn erratumTwoGroup C₀(ErratumTwoPoint, ℝ) := by
  rintro ⟨ρ, hfaith, _⟩; exact not_isEmbedding_of_secondCountable_erratumTwoGroup ρ hfaith

/-- Restricting elements of `erratumTwoGroup` to `C₀(ErratumTwoPoint, ℝ)` gives a continuous
injective group homomorphism into `LatticeIsometry C₀(ErratumTwoPoint, ℝ)` (which fails to be a
homeomorphic embedding). -/
theorem erratumTwoGroup_exists_continuous_injective_hom_c0 :
    ∃ ψ : erratumTwoGroup →ₜ* LatticeIsometry C₀(ErratumTwoPoint, ℝ),
      Function.Injective ψ ∧
      ∀ (g : erratumTwoGroup) (f : C₀(ErratumTwoPoint, ℝ)),
        (g.1 f.toBCF) = (ψ g f).toBCF := by
  classical
  let chooseSig : erratumTwoGroup → (ℕ → Bool) := fun g ↦ Classical.choose g.2
  have hchooseSig : ∀ g : erratumTwoGroup, erratumTwoFlipBCF (chooseSig g) = g.1 :=
    fun g ↦ Classical.choose_spec g.2
  let ψMon : erratumTwoGroup →* LatticeIsometry C₀(ErratumTwoPoint, ℝ) :=
    { toFun := fun g ↦ compHomeomorphLatticeIsometry (erratumTwoFlipHomeomorph (chooseSig g))
      map_one' := by
        ext f p
        have hsig : chooseSig 1 = fun _ ↦ false :=
          erratumTwoFlipBCF_injective ((hchooseSig 1).trans erratumTwoFlipBCF_false.symm)
        simp [hsig]
      map_mul' := fun g h ↦ by
        ext f p
        have hsig := erratumTwoFlipBCF_injective <| (hchooseSig (g * h)).trans
          (by rw [Subgroup.coe_mul, ← hchooseSig g, ← hchooseSig h, erratumTwoFlipBCF_mul])
        simp [hsig] }
  refine ⟨⟨ψMon, continuous_of_discreteTopology⟩, fun g h hgh ↦ ?_, fun g f ↦ ?_⟩
  · have hsig : chooseSig g = chooseSig h := by
      funext n
      obtain ⟨v, hvn, hv0⟩ := ZeroAtInftyContinuousMap.exists_apply_eq_one_apply_eq_zero (𝕜 := ℝ)
        (x := (⟨n, true, 0⟩ : ErratumTwoPoint)) (y := ⟨n, false, 0⟩)
        (fun h ↦ Bool.noConfusion (congrArg ErratumTwoPoint.flag h))
      have hval : ψMon g v ⟨n, false, 0⟩ = ψMon h v ⟨n, false, 0⟩ :=
        congrArg (fun T : LatticeIsometry C₀(ErratumTwoPoint, ℝ) ↦ T v ⟨n, false, 0⟩) hgh
      change v ⟨n, xor false (chooseSig g n), 0⟩ = v ⟨n, xor false (chooseSig h n), 0⟩ at hval
      cases hg : chooseSig g n <;> cases hh : chooseSig h n <;> simp_all
    exact Subtype.ext (by rw [← hchooseSig g, ← hchooseSig h, hsig])
  · ext p; change g.1 f.toBCF p = (ψMon g f) p; rw [← hchooseSig g]; rfl

end ErratumTwo

end Papers.arxiv_2405_11148

end
