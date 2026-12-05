module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Remarks on Fixed Point
   Assertions in Digital Topology, 9", arXiv:2410.23459 (v1), https://arxiv.org/abs/2410.23459.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.WeakContraction
public import Papers.arxiv_2410_23459.Preliminaries

/-!
# Common Fixed Points, Weak Compatibility, and Linear Digital Structure

Formalization of Sections 6, 7, and 8 of Laurence Boxer, *Remarks on Fixed Point Assertions in
Digital Topology, 9*, arXiv:2410.23459v1 (`10-30-24.tex`,
lines 1526–2306), reusing canonical `PaperLib` carriers:
- `Function.WeaklyCompatible` (`PaperLib.Topology.FixedPoint.WeakContraction`)
- `SimpleGraph.digitalGridGraph`, `SimpleGraph.IsDigitalConnected`,
  `SimpleGraph.DigitalContinuous`, `SimpleGraph.AdjOrEq`
- `Metric.IsUniformlyDiscreteSpace`.

## Main declarations

- **Weakly commutative mappings and Saluja-type common fixed points
  (`Papers.arxiv_2410_23459`)**: `IsWeaklyCommutative`, `IsWeaklyCommutative.symm`,
  `IsWeaklyCommutative.of_commute`, `existsUnique_commonFixedPt_of_isWeaklyCommutative`,
  `existsUnique_commonFixedPt_saluja_euclidean`,
  `existsUnique_commonFixedPt_saluja_euclidean_ambient`, `salujaWitnessSet`, `salujaWitnessJ`,
  `salujaWitnessK`, `salujaWitness_existsUnique_commonFixedPt`.
- **Weakly compatible mappings and Proposition `\label{SalJhade22-2.15}` critique/repair**:
  `IsWeaklyCompatibleAllQuantified`, `eq_of_forall_coincidence`,
  `isWeaklyCompatibleAllQuantified_always`, `IsWeaklyCommutative.weaklyCompatible`,
  `exists_not_weaklyCompatible`, `unique_commonFixedPt_of_weaklyCompatible_of_unique_poc`,
  `exists_unique_poc_not_commonFixedPt_of_weaklyCompatibleAllQuantified`,
  `exists_weaklyCompatible_coincidence_ne_comp`.
- **Four-map commuting contractions, `L = M` collapse, and non-integer formulas**:
  `existsUnique_commonFixedPt_four_of_isUniformlyDiscreteSpace`,
  `existsUnique_commonFixedPt_four_euclidean`,
  `existsUnique_commonFixedPt_four_euclidean_ambient`, `fourMapWitnessSet`, `fourMapWitnessJ`,
  `fourMapWitnessK`, `fourMapWitnessL`, `fourMapWitnessM`,
  `fourMapWitness_existsUnique_commonFixedPt`, `eq_of_forall_dist_le_mul_dist_same`,
  `eq_and_const_of_digitalGridGraph_one_lpMetricSpace`,
  `eq_and_const_of_digitalGridGraph_one_lpDist`,
  `eq_and_const_of_digitalGridGraph_one_shortestPathMetricSpace`,
  `half_notMem_range_intCast`, `add_one_div_three_zero_notMem_range_intCast`,
  `two_mul_add_one_div_four_notMem_range_intCast`.
- **Linear digital structure and odd-argument non-integrality**: `nsmul_diamond_eq`,
  `exists_pos_nat_mul_notMem_Icc`, `exists_mem_Icc_add_notMem_Icc`,
  `eq_singleton_zero_of_diamond_icc`, `eq_singleton_zero_of_nonempty_of_diamond_icc`,
  `odd_div_two_add_three_notMem_range_intCast`.

## Source correspondence

- Section 6, lines 1533–1666 (`\label{weaklyCommutIneq}`, `\label{SalujaThm3}`,
  `\label{SalIneq}`, `\label{improvedSaluja}`): `IsWeaklyCommutative`,
  `IsWeaklyCommutative.of_commute`, `existsUnique_commonFixedPt_of_isWeaklyCommutative`,
  `existsUnique_commonFixedPt_saluja_euclidean`,
  `existsUnique_commonFixedPt_saluja_euclidean_ambient`, `salujaWitnessSet`, `salujaWitnessJ`,
  `salujaWitnessK`, `salujaWitness_existsUnique_commonFixedPt`.
- Subsection 7.1, lines 1679–1697: bibliographic citation table.
- Subsection 7.2, lines 1700–1776 (`\label{weaklyCompat}`, `\label{SalJhade22-2.15}`,
  `\label{weaklyCompatEq}`): `IsWeaklyCompatibleAllQuantified`, `eq_of_forall_coincidence`,
  `isWeaklyCompatibleAllQuantified_always`, `IsWeaklyCommutative.weaklyCompatible`,
  `exists_not_weaklyCompatible`, `unique_commonFixedPt_of_weaklyCompatible_of_unique_poc`,
  `exists_unique_poc_not_commonFixedPt_of_weaklyCompatibleAllQuantified`,
  `exists_weaklyCompatible_coincidence_ne_comp`.
- Subsection 7.3, lines 1782–1988 (`\label{SalJhade3.1}`, `\label{improvedSalJhade3.1}`,
  `\label{SJ3.1IneqForImproved}`, `\label{L=M}`):
  `existsUnique_commonFixedPt_four_of_isUniformlyDiscreteSpace`,
  `existsUnique_commonFixedPt_four_euclidean`,
  `existsUnique_commonFixedPt_four_euclidean_ambient`, `fourMapWitnessSet`, `fourMapWitnessJ`,
  `fourMapWitnessK`, `fourMapWitnessL`, `fourMapWitnessM`,
  `fourMapWitness_existsUnique_commonFixedPt`, `eq_of_forall_dist_le_mul_dist_same`,
  `eq_and_const_of_digitalGridGraph_one_lpMetricSpace`,
  `eq_and_const_of_digitalGridGraph_one_lpDist`,
  `eq_and_const_of_digitalGridGraph_one_shortestPathMetricSpace`.
- Subsection 7.4, lines 2024–2038 (non-integer example functions): `half_notMem_range_intCast`,
  `add_one_div_three_zero_notMem_range_intCast`, `two_mul_add_one_div_four_notMem_range_intCast`.
- Subsection 7.5, lines 2039–2107 (`\label{SJ3.4}`, `\label{SJ3.5triv}`): prose critique of
  literature assertions whose proofs rely on the unproved Assertion 7.2 (`\label{SalJhade22-2.15}`).
- Subsections 8.1–8.2, lines 2140–2216: bibliographic citation table and prose critique of undefined
  symbols (`f(F, t_n)`, `f_{F, \alpha_n}`, `\tilde{\mu}`).
- Subsections 8.3–8.4, lines 2217–2306 (`\label{diamondLinearity}`, Example 1 non-integrality):
  `nsmul_diamond_eq`, `exists_pos_nat_mul_notMem_Icc`, `exists_mem_Icc_add_notMem_Icc`,
  `eq_singleton_zero_of_diamond_icc`, `eq_singleton_zero_of_nonempty_of_diamond_icc`,
  `odd_div_two_add_three_notMem_range_intCast`.

## Formalization notes

- Standing nonemptiness is made explicit via `[Nonempty X]` / `F.Nonempty` (notational typos in
  lines 1538, 1581, 1616, and 1896 of `10-30-24.tex` are resolved cleanly following the source
  proofs, and `\begin{comment}` blocks are excluded).
-/

public section

namespace Papers.arxiv_2410_23459

open scoped ENNReal

private lemma isDigitallyContinuousOn_fin1_pair_collapse {a b c d c' : Fin 1 → ℤ}
    {f : (Fin 1 → ℤ) → (Fin 1 → ℤ)} (hab : |a 0 - b 0| = 1)
    (hac : |a 0 - c 0| ≠ 1) (had : |a 0 - d 0| ≠ 1)
    (hbc : |b 0 - c 0| ≠ 1) (hbd : |b 0 - d 0| ≠ 1)
    (hfa : f a = a) (hfb : f b = b) (hfc : f c = c') (hfd : f d = c')
    (hc' : c' ∈ ({a, b, c, d} : Set (Fin 1 → ℤ))) :
    IsDigitallyContinuousOn (SimpleGraph.digitalGridGraph 1 1) {a, b, c, d} f := by
  rw [isDigitallyContinuousOn_iff]
  have hab_adj : (SimpleGraph.digitalGridGraph 1 1).Adj a b := by
    rw [digitalGridGraph_one_adj_iff_sum_abs, Fin.sum_univ_one]; exact hab
  refine ⟨?_, ?_⟩
  · rintro x hx
    rcases hx with hx | hx | hx | hx <;> rw [hx]
    · rw [hfa]; exact Or.inl rfl
    · rw [hfb]; exact Or.inr (Or.inl rfl)
    · rw [hfc]; exact hc'
    · rw [hfd]; exact hc'
  · rintro x hx y hy hadj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rw [digitalGridGraph_one_adj_iff_sum_abs, Fin.sum_univ_one] at hadj
    rcases hx with hx | hx | hx | hx <;> rw [hx] at hadj ⊢ <;>
      rcases hy with hy | hy | hy | hy <;> rw [hy] at hadj ⊢ <;>
      simp only [hfa, hfb, hfc, hfd]
    all_goals first
      | exact SimpleGraph.adjOrEq_iff.mpr (Or.inr rfl)
      | exact SimpleGraph.adjOrEq_iff.mpr (Or.inl hab_adj)
      | exact SimpleGraph.adjOrEq_iff.mpr (Or.inl hab_adj.symm)
      | exact absurd hadj hac
      | exact absurd hadj had
      | exact absurd hadj hbc
      | exact absurd hadj hbd
      | (rw [abs_sub_comm] at hadj; first
          | exact absurd hadj hac
          | exact absurd hadj had
          | exact absurd hadj hbc
          | exact absurd hadj hbd)

/-! ### 1. Weakly Commutative Mappings and Saluja-Type Common Fixed Points -/

section WeaklyCommutative

private lemma isEventuallyConstant_of_dist_succ_le_mul {X : Type*} [MetricSpace X]
    (hX : Metric.IsUniformlyDiscreteSpace X) {v : ℕ → X} {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c < 1)
    (hstep : ∀ n : ℕ, dist (v (n + 1)) (v (n + 2)) ≤ c * dist (v n) (v (n + 1))) :
    IsEventuallyConstant v := by
  have hgeom : ∀ n : ℕ, dist (v n) (v (n + 1)) ≤ dist (v 0) (v 1) * c ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      calc dist (v (n + 1)) (v (n + 2))
          ≤ c * dist (v n) (v (n + 1)) := hstep n
        _ ≤ c * (dist (v 0) (v 1) * c ^ n) := mul_le_mul_of_nonneg_left ih hc₀
        _ = dist (v 0) (v 1) * c ^ (n + 1) := by ring
  exact isEventuallyConstant_of_cauchySeq hX
    (cauchySeq_of_le_geometric c (dist (v 0) (v 1)) hc₁ hgeom)

private lemma eq_of_dist_le_mul_self {X : Type*} [MetricSpace X] {x y : X} {c : ℝ} (hc : c < 1)
    (h : dist x y ≤ c * dist x y) : x = y := by
  have h0 : (0 : ℝ) ≤ dist x y := dist_nonneg
  have hle : dist x y ≤ 0 := by nlinarith
  exact dist_le_zero.mp hle

/-- Two self-maps `S` and `T` on a pseudometric space are weakly commutative if
`dist (S (T x)) (T (S x)) ≤ dist (S x) (T x)` for every `x`. -/
@[expose] def IsWeaklyCommutative {X : Type*} [PseudoMetricSpace X] (S T : X → X) : Prop :=
  ∀ x : X, dist (S (T x)) (T (S x)) ≤ dist (S x) (T x)

theorem isWeaklyCommutative_def {X : Type*} [PseudoMetricSpace X] (S T : X → X) :
    IsWeaklyCommutative S T = ∀ x : X, dist (S (T x)) (T (S x)) ≤ dist (S x) (T x) := rfl

@[simp, grind =] theorem isWeaklyCommutative_iff {X : Type*} [PseudoMetricSpace X] {S T : X → X} :
    IsWeaklyCommutative S T ↔ ∀ x : X, dist (S (T x)) (T (S x)) ≤ dist (S x) (T x) := Iff.rfl

/-- Symmetry of `IsWeaklyCommutative`. -/
theorem IsWeaklyCommutative.symm {X : Type*} [PseudoMetricSpace X] {S T : X → X}
    (h : IsWeaklyCommutative S T) : IsWeaklyCommutative T S := fun x ↦ by
  rw [dist_comm (T (S x)) (S (T x)), dist_comm (T x) (S x)]
  exact h x

/-- Commuting self-maps on a pseudometric space are weakly commutative. -/
theorem IsWeaklyCommutative.of_commute {X : Type*} [PseudoMetricSpace X] {S T : X → X}
    (h : Function.Commute S T) : IsWeaklyCommutative S T := fun x ↦ by
  rw [h x, dist_self]
  exact dist_nonneg

/-- On a nonempty uniformly discrete metric space, any weakly commutative pair `J, K : X → X` with
`Set.range J ⊆ Set.range K` satisfying
`dist (J u) (J q) ≤ ξ₁ * dist (K u) (K q) + ξ₂ * dist (K u) (J u) + ξ₃ * dist (K q) (J q)` for
nonnegative constants `ξ₁, ξ₂, ξ₃` with `ξ₁ + ξ₂ + ξ₃ < 1` has a unique common fixed point. -/
theorem existsUnique_commonFixedPt_of_isWeaklyCommutative {X : Type*} [MetricSpace X] [Nonempty X]
    (hX : Metric.IsUniformlyDiscreteSpace X) {J K : X → X} (hJK : Set.range J ⊆ Set.range K)
    (hwc : IsWeaklyCommutative J K) {ξ₁ ξ₂ ξ₃ : ℝ} (hξ₁ : 0 ≤ ξ₁) (hξ₂ : 0 ≤ ξ₂) (hξ₃ : 0 ≤ ξ₃)
    (hsum : ξ₁ + ξ₂ + ξ₃ < 1)
    (hineq : ∀ u q : X,
      dist (J u) (J q) ≤ ξ₁ * dist (K u) (K q) + ξ₂ * dist (K u) (J u) + ξ₃ * dist (K q) (J q)) :
    ∃! x : X, J x = x ∧ K x = x := by
  classical
  have h1ξ₂ : 0 < 1 - ξ₂ := by linarith [hξ₁, hξ₃, hsum]
  have hξ₁_lt : ξ₁ < 1 := by linarith [hξ₂, hξ₃, hsum]
  let c : ℝ := (ξ₁ + ξ₃) / (1 - ξ₂)
  have hc₀ : 0 ≤ c := div_nonneg (add_nonneg hξ₁ hξ₃) h1ξ₂.le
  have hc₁ : c < 1 := (div_lt_one h1ξ₂).mpr (by linarith [hsum])
  let u₀ : X := Classical.arbitrary X
  have hex : ∀ x : X, ∃ y : X, K y = J x := fun x ↦ hJK ⟨x, rfl⟩
  let u : ℕ → X := Nat.rec u₀ fun _ prev ↦ (hex prev).choose
  have hu_spec : ∀ n : ℕ, K (u (n + 1)) = J (u n) := fun n ↦ (hex (u n)).choose_spec
  let v : ℕ → X := fun n ↦ K (u n)
  have hv_step : ∀ n : ℕ, dist (v (n + 1)) (v (n + 2)) ≤ c * dist (v n) (v (n + 1)) := fun n ↦ by
    have hraw := hineq (u (n + 1)) (u n)
    have hJu1 : J (u (n + 1)) = v (n + 2) := (hu_spec (n + 1)).symm
    have hJu0 : J (u n) = v (n + 1) := (hu_spec n).symm
    change dist (J (u (n + 1))) (J (u n)) ≤
      ξ₁ * dist (v (n + 1)) (v n) + ξ₂ * dist (v (n + 1)) (J (u (n + 1))) +
        ξ₃ * dist (v n) (J (u n)) at hraw
    rw [hJu1, hJu0, dist_comm (v (n + 2)) (v (n + 1)), dist_comm (v (n + 1)) (v n)] at hraw
    rw [show c * dist (v n) (v (n + 1)) = ((ξ₁ + ξ₃) * dist (v n) (v (n + 1))) / (1 - ξ₂) by
      exact div_mul_eq_mul_div _ _ _, le_div_iff₀ h1ξ₂]
    linarith
  obtain ⟨N, hN⟩ := isEventuallyConstant_iff_exists_ge.mp
    (isEventuallyConstant_of_dist_succ_le_mul hX hc₀ hc₁ hv_step)
  let a : X := v N
  have hKuN : K (u N) = a := rfl
  have hJuN : J (u N) = a := (hu_spec N).symm.trans (hN (N + 1) (Nat.le_succ N))
  have hJa_eq_Ka : J a = K a := by
    apply dist_le_zero.mp
    calc dist (J a) (K a)
        = dist (J (K (u N))) (K (J (u N))) := by rw [hKuN, hJuN]
      _ ≤ dist (J (u N)) (K (u N)) := hwc (u N)
      _ = 0 := by rw [hJuN, hKuN, dist_self]
  have hJJa_eq_KJa : J (J a) = K (J a) := by
    apply dist_le_zero.mp
    calc dist (J (J a)) (K (J a))
        = dist (J (K a)) (K (J a)) := by rw [hJa_eq_Ka]
      _ ≤ dist (J a) (K a) := hwc a
      _ = 0 := by rw [hJa_eq_Ka, dist_self]
  have hJa_fix : J (J a) = J a := by
    symm
    apply eq_of_dist_le_mul_self hξ₁_lt
    calc dist (J a) (J (J a))
        ≤ ξ₁ * dist (K a) (K (J a)) + ξ₂ * dist (K a) (J a) +
            ξ₃ * dist (K (J a)) (J (J a)) := hineq a (J a)
      _ = ξ₁ * dist (J a) (J (J a)) := by
          rw [← hJa_eq_Ka, ← hJJa_eq_KJa, dist_self, dist_self]
          ring
  have hKa_fix : K (J a) = J a := hJJa_eq_KJa.symm.trans hJa_fix
  refine ⟨J a, ⟨hJa_fix, hKa_fix⟩, fun y ⟨hJy, hKy⟩ ↦ ?_⟩
  apply eq_of_dist_le_mul_self hξ₁_lt
  calc dist y (J a)
      = dist (J y) (J (J a)) := by rw [hJy, hJa_fix]
    _ ≤ ξ₁ * dist (K y) (K (J a)) + ξ₂ * dist (K y) (J y) +
          ξ₃ * dist (K (J a)) (J (J a)) := hineq y (J a)
    _ = ξ₁ * dist y (J a) := by
        rw [hKy, hJy, hKa_fix, hJa_fix, dist_self, dist_self]
        ring

/-- Euclidean digital-image specialization of `existsUnique_commonFixedPt_of_isWeaklyCommutative`
on a nonempty digital image `F : Set (Fin n → ℤ)` without requiring digital continuity of `K`. -/
theorem existsUnique_commonFixedPt_saluja_euclidean {n : ℕ} {F : Set (Fin n → ℤ)}
    (hF : F.Nonempty) {J K : F → F} (hJK : Set.range J ⊆ Set.range K)
    (hwc : @IsWeaklyCommutative F (euclideanMetricSpace F).toPseudoMetricSpace J K)
    {ξ₁ ξ₂ ξ₃ : ℝ} (hξ₁ : 0 ≤ ξ₁) (hξ₂ : 0 ≤ ξ₂) (hξ₃ : 0 ≤ ξ₃) (hsum : ξ₁ + ξ₂ + ξ₃ < 1)
    (hineq : ∀ u q : F,
      @Dist.dist F (euclideanMetricSpace F).toDist (J u) (J q) ≤
        ξ₁ * @Dist.dist F (euclideanMetricSpace F).toDist (K u) (K q) +
          ξ₂ * @Dist.dist F (euclideanMetricSpace F).toDist (K u) (J u) +
          ξ₃ * @Dist.dist F (euclideanMetricSpace F).toDist (K q) (J q)) :
    ∃! x : F, J x = x ∧ K x = x :=
  @existsUnique_commonFixedPt_of_isWeaklyCommutative F (euclideanMetricSpace F) hF.to_subtype
    (isUniformlyDiscreteSpace_euclideanMetricSpace F) J K hJK hwc ξ₁ ξ₂ ξ₃ hξ₁ hξ₂ hξ₃ hsum hineq

/-- Ambient digital-image common fixed point theorem on `(F, κ)` under the Euclidean metric for a
self-map `J` of `F` and a `κ`-continuous self-map `K` of `F`. -/
theorem existsUnique_commonFixedPt_saluja_euclidean_ambient {n : ℕ}
    {κ : SimpleGraph (Fin n → ℤ)} {F : Set (Fin n → ℤ)} (hF : F.Nonempty)
    {J K : (Fin n → ℤ) → (Fin n → ℤ)} (hJ : Set.MapsTo J F F)
    (hK : IsDigitallyContinuousOn κ F K) (hJK : J '' F ⊆ K '' F)
    (hwc : ∀ x ∈ F, dist (toEuclidean (J (K x))) (toEuclidean (K (J x))) ≤
      dist (toEuclidean (J x)) (toEuclidean (K x)))
    {ξ₁ ξ₂ ξ₃ : ℝ} (hξ₁ : 0 ≤ ξ₁) (hξ₂ : 0 ≤ ξ₂) (hξ₃ : 0 ≤ ξ₃) (hsum : ξ₁ + ξ₂ + ξ₃ < 1)
    (hineq : ∀ u ∈ F, ∀ q ∈ F, dist (toEuclidean (J u)) (toEuclidean (J q)) ≤
      ξ₁ * dist (toEuclidean (K u)) (toEuclidean (K q)) +
        ξ₂ * dist (toEuclidean (K u)) (toEuclidean (J u)) +
        ξ₃ * dist (toEuclidean (K q)) (toEuclidean (J q))) :
    ∃! x : Fin n → ℤ, x ∈ F ∧ J x = x ∧ K x = x := by
  have hKmaps : Set.MapsTo K F F := (isDigitallyContinuousOn_iff.mp hK).1
  let J' : F → F := hJ.restrict J F F
  let K' : F → F := hKmaps.restrict K F F
  have hrange : Set.range J' ⊆ Set.range K' := by
    rintro _ ⟨u, rfl⟩; obtain ⟨v, hvF, hv_eq⟩ := hJK ⟨u.1, u.2, rfl⟩
    exact ⟨⟨v, hvF⟩, Subtype.ext hv_eq⟩
  have hwc' : @IsWeaklyCommutative F (euclideanMetricSpace F).toPseudoMetricSpace J' K' :=
    fun x ↦ by
      rw [euclideanMetricSpace_dist_toEuclidean, euclideanMetricSpace_dist_toEuclidean]
      exact hwc x.1 x.2
  have hineq' : ∀ u q : F,
      @Dist.dist F (euclideanMetricSpace F).toDist (J' u) (J' q) ≤
        ξ₁ * @Dist.dist F (euclideanMetricSpace F).toDist (K' u) (K' q) +
          ξ₂ * @Dist.dist F (euclideanMetricSpace F).toDist (K' u) (J' u) +
          ξ₃ * @Dist.dist F (euclideanMetricSpace F).toDist (K' q) (J' q) :=
    fun u q ↦ by
      simp only [euclideanMetricSpace_dist_toEuclidean]; exact hineq u.1 u.2 q.1 q.2
  obtain ⟨x₀, ⟨hJx₀, hKx₀⟩, huniq⟩ := existsUnique_commonFixedPt_saluja_euclidean hF hrange hwc'
    hξ₁ hξ₂ hξ₃ hsum hineq'
  refine ⟨x₀.1, ⟨x₀.2, congrArg Subtype.val hJx₀, congrArg Subtype.val hKx₀⟩, ?_⟩
  rintro y ⟨hyF, hJy, hKy⟩
  exact congrArg Subtype.val (huniq ⟨y, hyF⟩ ⟨Subtype.ext hJy, Subtype.ext hKy⟩)

/-- Four-point 1D digital image `{![0], ![1], ![4], ![5]}` witnessing non-vacuity of the Saluja-type
weakly commutative common fixed point theorems with non-constant `J` and non-identity
$c_1$-continuous `K`. -/
@[expose] def salujaWitnessSet : Set (Fin 1 → ℤ) := {![0], ![1], ![4], ![5]}
theorem salujaWitnessSet_def : salujaWitnessSet = {![0], ![1], ![4], ![5]} := rfl

/-- Non-constant witness map `J` on `Fin 1 → ℤ` sending `0, 1 ↦ 0` and `4, 5 ↦ 1`. -/
@[expose] def salujaWitnessJ (x : Fin 1 → ℤ) : Fin 1 → ℤ := if x 0 ≤ 1 then ![0] else ![1]
theorem salujaWitnessJ_def (x : Fin 1 → ℤ) :
    salujaWitnessJ x = if x 0 ≤ 1 then ![0] else ![1] := rfl
@[simp, grind =] theorem salujaWitnessJ_apply (x : Fin 1 → ℤ) :
    salujaWitnessJ x 0 = if x 0 ≤ 1 then 0 else 1 := by rw [salujaWitnessJ_def]; split_ifs <;> rfl

/-- Non-identity $c_1$-continuous witness map `K` on `Fin 1 → ℤ` sending `0 ↦ 0`, `1 ↦ 1`, and
`4, 5 ↦ 4`. -/
@[expose] def salujaWitnessK (x : Fin 1 → ℤ) : Fin 1 → ℤ :=
  if x 0 ≤ 0 then ![0] else if x 0 ≤ 1 then ![1] else ![4]
theorem salujaWitnessK_def (x : Fin 1 → ℤ) :
    salujaWitnessK x = if x 0 ≤ 0 then ![0] else if x 0 ≤ 1 then ![1] else ![4] := rfl
@[simp, grind =] theorem salujaWitnessK_apply (x : Fin 1 → ℤ) :
    salujaWitnessK x 0 = if x 0 ≤ 0 then 0 else if x 0 ≤ 1 then 1 else 4 := by
  rw [salujaWitnessK_def]; split_ifs <;> rfl

private lemma dist_toEuclidean_fin1 (x y : Fin 1 → ℤ) :
    dist (toEuclidean x) (toEuclidean y) = |(x 0 : ℝ) - (y 0 : ℝ)| := by
  rw [toEuclidean_def, toEuclidean_def, PiLp.dist_eq_of_L2, Fin.sum_univ_one]
  simp only [toLp_apply, Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]

/-- `salujaWitnessJ` maps `salujaWitnessSet` into itself. -/
theorem mapsTo_salujaWitnessJ : Set.MapsTo salujaWitnessJ salujaWitnessSet salujaWitnessSet := by
  rintro x (rfl | rfl | rfl | rfl) <;> simp [salujaWitnessJ_def, salujaWitnessSet_def]

/-- `salujaWitnessK` is $c_1$-continuous on `salujaWitnessSet`. -/
theorem isDigitallyContinuousOn_salujaWitnessK :
    IsDigitallyContinuousOn (SimpleGraph.digitalGridGraph 1 1) salujaWitnessSet salujaWitnessK := by
  rw [salujaWitnessSet_def]
  exact isDigitallyContinuousOn_fin1_pair_collapse (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inr (Or.inr (Or.inl rfl)))

/-- `salujaWitnessK` belongs to `digitalContinuousSet`, `salujaWitnessJ` is non-constant on
`salujaWitnessSet`, `salujaWitnessK` is not the identity on `salujaWitnessSet`, `J '' F ⊂ K '' F`
is strict, and all hypotheses of `existsUnique_commonFixedPt_saluja_euclidean_ambient` hold
jointly with `ξ₁ = 1 / 3` and `ξ₂ = ξ₃ = 0`, yielding `![0]` as the unique common fixed point. -/
theorem salujaWitness_existsUnique_commonFixedPt :
    salujaWitnessK ∈ digitalContinuousSet (SimpleGraph.digitalGridGraph 1 1) salujaWitnessSet ∧
      (∃ x ∈ salujaWitnessSet, ∃ y ∈ salujaWitnessSet, salujaWitnessJ x ≠ salujaWitnessJ y) ∧
      (∃ x ∈ salujaWitnessSet, salujaWitnessK x ≠ x) ∧
      salujaWitnessJ '' salujaWitnessSet ⊂ salujaWitnessK '' salujaWitnessSet ∧
      (∃! x : Fin 1 → ℤ, x ∈ salujaWitnessSet ∧ salujaWitnessJ x = x ∧ salujaWitnessK x = x) := by
  have hKcont := isDigitallyContinuousOn_salujaWitnessK
  have hsub : salujaWitnessJ '' salujaWitnessSet ⊆ salujaWitnessK '' salujaWitnessSet := by
    rintro _ ⟨x, rfl | rfl | rfl | rfl, rfl⟩
    · exact ⟨![0], Or.inl rfl, by decide⟩
    · exact ⟨![0], Or.inl rfl, by decide⟩
    · exact ⟨![1], Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨![1], Or.inr (Or.inl rfl), by decide⟩
  have hssub : salujaWitnessJ '' salujaWitnessSet ⊂ salujaWitnessK '' salujaWitnessSet := by
    refine ⟨hsub, fun hrev ↦ ?_⟩
    obtain ⟨x, rfl | rfl | rfl | rfl, hxeq⟩ := hrev ⟨![4], Or.inr (Or.inr (Or.inl rfl)), rfl⟩ <;>
      { have hx0 := congrArg (fun v : Fin 1 → ℤ ↦ v 0) hxeq; simp at hx0 }
  have hwc : ∀ x ∈ salujaWitnessSet,
      dist (toEuclidean (salujaWitnessJ (salujaWitnessK x)))
        (toEuclidean (salujaWitnessK (salujaWitnessJ x))) ≤
        dist (toEuclidean (salujaWitnessJ x)) (toEuclidean (salujaWitnessK x)) := by
    rintro x (rfl | rfl | rfl | rfl) <;>
      simp only [dist_toEuclidean_fin1, salujaWitnessJ_apply, salujaWitnessK_apply] <;> norm_num
  have hineq : ∀ u ∈ salujaWitnessSet, ∀ q ∈ salujaWitnessSet,
      dist (toEuclidean (salujaWitnessJ u)) (toEuclidean (salujaWitnessJ q)) ≤
        (1 / 3 : ℝ) * dist (toEuclidean (salujaWitnessK u)) (toEuclidean (salujaWitnessK q)) +
          0 * dist (toEuclidean (salujaWitnessK u)) (toEuclidean (salujaWitnessJ u)) +
          0 * dist (toEuclidean (salujaWitnessK q)) (toEuclidean (salujaWitnessJ q)) := by
    rintro u (rfl | rfl | rfl | rfl) q (rfl | rfl | rfl | rfl) <;>
      simp only [dist_toEuclidean_fin1, salujaWitnessJ_apply, salujaWitnessK_apply] <;> norm_num
  refine ⟨mem_digitalContinuousSet_iff.mpr hKcont,
    ⟨![0], Or.inl rfl, ![4], Or.inr (Or.inr (Or.inl rfl)), fun h ↦ by
      have := congrArg (fun v : Fin 1 → ℤ ↦ v 0) h; simp at this⟩,
    ⟨![5], Or.inr (Or.inr (Or.inr rfl)), fun h ↦ by
      have := congrArg (fun v : Fin 1 → ℤ ↦ v 0) h; simp at this⟩,
    hssub, existsUnique_commonFixedPt_saluja_euclidean_ambient ⟨![0], Or.inl rfl⟩
      mapsTo_salujaWitnessJ hKcont hsub hwc (by norm_num) (le_refl 0) (le_refl 0) (by norm_num)
      hineq⟩

end WeaklyCommutative

/-! ### 2. Weakly Compatible Mappings and Proposition `\label{SalJhade22-2.15}` -/

section WeaklyCompatible

/-- Verbatim all-quantified wording of weak compatibility (`\label{weaklyCompat}`): if `S x = T x`
for all `x : X`, then `S (T x) = T (S x)` for all `x : X`. -/
@[expose] def IsWeaklyCompatibleAllQuantified {X : Type*} (S T : X → X) : Prop :=
  (∀ x : X, S x = T x) → ∀ x : X, S (T x) = T (S x)
theorem isWeaklyCompatibleAllQuantified_def {X : Type*} (S T : X → X) :
    IsWeaklyCompatibleAllQuantified S T =
      ((∀ x : X, S x = T x) → ∀ x : X, S (T x) = T (S x)) := rfl
@[simp, grind =] theorem isWeaklyCompatibleAllQuantified_iff {X : Type*} {S T : X → X} :
    IsWeaklyCompatibleAllQuantified S T ↔
      ((∀ x : X, S x = T x) → ∀ x : X, S (T x) = T (S x)) := Iff.rfl

/-- The antecedent `∀ x : X, S x = T x` of `IsWeaklyCompatibleAllQuantified` forces `S = T`. -/
theorem eq_of_forall_coincidence {X : Type*} {S T : X → X} (h : ∀ x : X, S x = T x) : S = T :=
  funext h

/-- Because `∀ x, S x = T x` implies `S = T`, `IsWeaklyCompatibleAllQuantified S T` holds
unconditionally for every pair of self-maps `S, T : X → X`. -/
theorem isWeaklyCompatibleAllQuantified_always {X : Type*} (S T : X → X) :
    IsWeaklyCompatibleAllQuantified S T := fun h x ↦ by rw [eq_of_forall_coincidence h]

/-- On a metric space, every weakly commutative pair of self-maps is Jungck weakly compatible
(`Function.WeaklyCompatible`). -/
theorem IsWeaklyCommutative.weaklyCompatible {X : Type*} [MetricSpace X] {S T : X → X}
    (h : IsWeaklyCommutative S T) : Function.WeaklyCompatible S T := fun x hx ↦
  dist_le_zero.mp ((h x).trans_eq (by rw [hx, dist_self]))

/-- Explicit lattice self-maps witnessing that `Function.WeaklyCompatible` is strictly stronger than
`IsWeaklyCompatibleAllQuantified`. -/
theorem exists_not_weaklyCompatible :
    ∃ S T : (Fin 1 → ℤ) → (Fin 1 → ℤ),
      IsWeaklyCompatibleAllQuantified S T ∧ ¬ Function.WeaklyCompatible S T := by
  refine ⟨fun x ↦ if x 0 = 0 then ![1] else ![0], fun _ ↦ ![1],
    isWeaklyCompatibleAllQuantified_always _ _, fun h ↦ ?_⟩
  have h0 := congrArg (fun v : Fin 1 → ℤ ↦ v 0) (h ![0] rfl); simp at h0

/-- Valid Abbas–Jungck proposition (repair of `\label{SalJhade22-2.15}`): if `J, K : X → X` are
Jungck weakly compatible (`Function.WeaklyCompatible J K`) and `η` is the unique point of
coincidence of `J` and `K` (`J σ = η`, `K σ = η`, and every coincidence value equals `η`), then
`η` is the unique common fixed point of `J` and `K`. -/
theorem unique_commonFixedPt_of_weaklyCompatible_of_unique_poc {X : Type*} {J K : X → X}
    (hwc : Function.WeaklyCompatible J K) {σ η : X} (hJσ : J σ = η) (hKσ : K σ = η)
    (huniq : ∀ y z : X, J y = K y → K y = z → z = η) :
    J η = η ∧ K η = η ∧ ∀ w : X, J w = w ∧ K w = w → w = η := by
  have hcoinc : J η = K η := by
    calc J η = J (K σ) := by rw [hKσ]
      _ = K (J σ) := hwc σ (hJσ.trans hKσ.symm)
      _ = K η := by rw [hJσ]
  have hKη : K η = η := huniq η (K η) hcoinc rfl
  have hJη : J η = η := hcoinc.trans hKη
  exact ⟨hJη, hKη, fun w ⟨hJw, hKw⟩ ↦ huniq w w (hJw.trans hKw.symm) hKw⟩

/-- Counterexample showing that without `Function.WeaklyCompatible` (under the flawed
`IsWeaklyCompatibleAllQuantified` definition `\label{weaklyCompat}`), a unique point of
coincidence `J σ = K σ = η` (`\label{weaklyCompatEq}`) need not be a common fixed point of
`J` and `K` (`\label{SalJhade22-2.15}`). -/
theorem exists_unique_poc_not_commonFixedPt_of_weaklyCompatibleAllQuantified :
    ∃ (J K : Fin 2 → Fin 2) (σ η : Fin 2),
      IsWeaklyCompatibleAllQuantified J K ∧
        J σ = η ∧ K σ = η ∧ (∀ y z : Fin 2, J y = K y → K y = z → z = η) ∧
        ¬ (J η = η ∧ K η = η) := by
  let J : Fin 2 → Fin 2 := ![1, 0]
  let K : Fin 2 → Fin 2 := ![1, 1]
  refine ⟨J, K, 0, 1, isWeaklyCompatibleAllQuantified_always J K, rfl, rfl, ?_, by decide⟩
  intro y z hy hz
  fin_cases y
  · exact hz.symm
  · exfalso; revert hy; decide

/-- Even for Jungck weakly compatible maps `J, K` with `J σ = K σ = η`, weak compatibility alone
gives only `J (K σ) = K (J σ)` and does not imply `J σ = J (K σ)` (`10-30-24.tex:1757-1766`) when
the point of coincidence is not unique. -/
theorem exists_weaklyCompatible_coincidence_ne_comp :
    ∃ (J K : Fin 2 → Fin 2) (σ η : Fin 2),
      Function.WeaklyCompatible J K ∧ J σ = η ∧ K σ = η ∧ J σ ≠ J (K σ) :=
  ⟨![1, 0], ![1, 0], 0, 1, fun _ _ ↦ rfl, rfl, rfl, by decide⟩

end WeaklyCompatible

/-! ### 3. Four-Map Commuting Contractions, `L = M` Collapse, and Non-Integer Examples -/

section FourMapContractions

/-- On a nonempty uniformly discrete metric space `F`, four self-maps `J, K, L, M : F → F`
satisfying `Set.range J ⊆ Set.range M`, `Set.range K ⊆ Set.range L`, `Function.Commute J L`,
`Function.Commute K M`, and `dist (J u) (K q) ≤ ξ * dist (L u) (M q)` for some `0 < ξ < 1` admit a
unique common fixed point. -/
theorem existsUnique_commonFixedPt_four_of_isUniformlyDiscreteSpace {F : Type*} [MetricSpace F]
    [Nonempty F] (hF : Metric.IsUniformlyDiscreteSpace F) {J K L M : F → F}
    (hJM : Set.range J ⊆ Set.range M) (hKL : Set.range K ⊆ Set.range L) {ξ : ℝ}
    (hξ₀ : 0 < ξ) (hξ₁ : ξ < 1) (hineq : ∀ u q : F, dist (J u) (K q) ≤ ξ * dist (L u) (M q))
    (hJL : Function.Commute J L) (hKM : Function.Commute K M) :
    ∃! σ : F, J σ = σ ∧ K σ = σ ∧ L σ = σ ∧ M σ = σ := by
  classical
  let u₀ : F := Classical.arbitrary F
  have hexM : ∀ x : F, ∃ y : F, M y = J x := fun x ↦ hJM ⟨x, rfl⟩
  have hexL : ∀ x : F, ∃ y : F, L y = K x := fun x ↦ hKL ⟨x, rfl⟩
  let pair : ℕ → F × F := Nat.rec (u₀, (hexM u₀).choose) fun _ prev ↦
    let nextEven := (hexL prev.2).choose
    (nextEven, (hexM nextEven).choose)
  let uEven : ℕ → F := fun n ↦ (pair n).1
  let uOdd : ℕ → F := fun n ↦ (pair n).2
  have hMJ : ∀ n : ℕ, M (uOdd n) = J (uEven n) := fun n ↦ by
    cases n with
    | zero => exact (hexM u₀).choose_spec
    | succ n => exact (hexM (hexL (pair n).2).choose).choose_spec
  have hLK : ∀ n : ℕ, L (uEven (n + 1)) = K (uOdd n) := fun n ↦ (hexL (pair n).2).choose_spec
  let q : ℕ → F := fun k ↦ if k % 2 = 0 then J (uEven (k / 2)) else K (uOdd (k / 2))
  have hq_even : ∀ n : ℕ, q (2 * n) = J (uEven n) := fun n ↦ by
    simp [q, Nat.mul_div_right n two_pos]
  have hq_odd : ∀ n : ℕ, q (2 * n + 1) = K (uOdd n) := fun n ↦ by
    have hmod : (2 * n + 1) % 2 = 1 := by omega
    have hdiv : (2 * n + 1) / 2 = n := by omega
    simp [q, hmod, hdiv]
  have hq_step : ∀ k : ℕ, dist (q (k + 1)) (q (k + 2)) ≤ ξ * dist (q k) (q (k + 1)) := fun k ↦ by
    rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
    · have h2n2 : 2 * n + 2 = 2 * (n + 1) := by omega
      rw [hq_odd n, h2n2, hq_even (n + 1), hq_even n, dist_comm (K (uOdd n)) (J (uEven (n + 1)))]
      calc dist (J (uEven (n + 1))) (K (uOdd n))
          ≤ ξ * dist (L (uEven (n + 1))) (M (uOdd n)) := hineq (uEven (n + 1)) (uOdd n)
        _ = ξ * dist (J (uEven n)) (K (uOdd n)) := by
            rw [hLK n, hMJ n, dist_comm]
    · have h1 : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
      have h2 : 2 * n + 1 + 2 = 2 * (n + 1) + 1 := by omega
      rw [h1, h2, hq_even (n + 1), hq_odd (n + 1), hq_odd n]
      calc dist (J (uEven (n + 1))) (K (uOdd (n + 1)))
          ≤ ξ * dist (L (uEven (n + 1))) (M (uOdd (n + 1))) := hineq (uEven (n + 1)) (uOdd (n + 1))
        _ = ξ * dist (K (uOdd n)) (J (uEven (n + 1))) := by rw [hLK n, hMJ (n + 1)]
  obtain ⟨N, hN⟩ := isEventuallyConstant_iff_exists_ge.mp
    (isEventuallyConstant_of_dist_succ_le_mul hF hξ₀.le hξ₁ hq_step)
  let σ : F := q N
  let m : ℕ := N + 1
  have hJ_m : J (uEven m) = σ := (hq_even m).symm.trans (hN (2 * m) (by omega))
  have hM_m : M (uOdd m) = σ := (hMJ m).trans hJ_m
  have hK_m : K (uOdd m) = σ := (hq_odd m).symm.trans (hN (2 * m + 1) (by omega))
  have hL_m : L (uEven m) = σ :=
    (hLK N).trans ((hq_odd N).symm.trans (hN (2 * N + 1) (by omega)))
  have hJσ_eq_Lσ : J σ = L σ :=
    (congrArg J hL_m.symm).trans ((hJL (uEven m)).trans (congrArg L hJ_m))
  have hKσ_eq_Mσ : K σ = M σ :=
    (congrArg K hM_m.symm).trans ((hKM (uOdd m)).trans (congrArg M hK_m))
  have hM_fix : M σ = σ :=
    (eq_of_dist_le_mul_self hξ₁ (by
      calc dist σ (M σ) = dist (J (uEven m)) (K σ) := by rw [hJ_m, hKσ_eq_Mσ]
        _ ≤ ξ * dist (L (uEven m)) (M σ) := hineq (uEven m) σ
        _ = ξ * dist σ (M σ) := by rw [hL_m])).symm
  have hK_fix : K σ = σ := hKσ_eq_Mσ.trans hM_fix
  have hL_fix : L σ = σ :=
    eq_of_dist_le_mul_self hξ₁ (by
      calc dist (L σ) σ = dist (J σ) (K (uOdd m)) := by rw [hJσ_eq_Lσ, hK_m]
        _ ≤ ξ * dist (L σ) (M (uOdd m)) := hineq σ (uOdd m)
        _ = ξ * dist (L σ) σ := by rw [hM_m])
  have hJ_fix : J σ = σ := hJσ_eq_Lσ.trans hL_fix
  refine ⟨σ, ⟨hJ_fix, hK_fix, hL_fix, hM_fix⟩, fun σ' ⟨hJ', hK', hL', hM'⟩ ↦
    eq_of_dist_le_mul_self hξ₁ ?_⟩
  calc dist σ' σ = dist (J σ') (K σ) := by rw [hJ', hK_fix]
    _ ≤ ξ * dist (L σ') (M σ) := hineq σ' σ
    _ = ξ * dist σ' σ := by rw [hL', hM_fix]

/-- Euclidean digital-image specialization of
`existsUnique_commonFixedPt_four_of_isUniformlyDiscreteSpace` on a nonempty `F : Set (Fin n → ℤ)`
without requiring completeness or digital continuity hypotheses. -/
theorem existsUnique_commonFixedPt_four_euclidean {n : ℕ} {F : Set (Fin n → ℤ)}
    (hF : F.Nonempty) {J K L M : F → F} (hJM : Set.range J ⊆ Set.range M)
    (hKL : Set.range K ⊆ Set.range L) {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ < 1)
    (hineq : ∀ u q : F,
      @Dist.dist F (euclideanMetricSpace F).toDist (J u) (K q) ≤
        ξ * @Dist.dist F (euclideanMetricSpace F).toDist (L u) (M q))
    (hJL : Function.Commute J L) (hKM : Function.Commute K M) :
    ∃! σ : F, J σ = σ ∧ K σ = σ ∧ L σ = σ ∧ M σ = σ :=
  @existsUnique_commonFixedPt_four_of_isUniformlyDiscreteSpace F (euclideanMetricSpace F)
    hF.to_subtype (isUniformlyDiscreteSpace_euclideanMetricSpace F) J K L M hJM hKL ξ hξ₀ hξ₁
    hineq hJL hKM

/-- Ambient Euclidean digital-image common fixed point theorem for four maps `J, K, L, M` on
`(F, Υ)` where `J, K` map `F` into `F` and `L, M` are `Υ`-continuous on `F`. -/
theorem existsUnique_commonFixedPt_four_euclidean_ambient {n : ℕ}
    {Υ : SimpleGraph (Fin n → ℤ)} {F : Set (Fin n → ℤ)} (hF : F.Nonempty)
    {J K L M : (Fin n → ℤ) → (Fin n → ℤ)} (hJ : Set.MapsTo J F F) (hK : Set.MapsTo K F F)
    (hL : IsDigitallyContinuousOn Υ F L) (hM : IsDigitallyContinuousOn Υ F M)
    (hJM : J '' F ⊆ M '' F) (hKL : K '' F ⊆ L '' F) {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ < 1)
    (hineq : ∀ u ∈ F, ∀ q ∈ F,
      dist (toEuclidean (J u)) (toEuclidean (K q)) ≤
        ξ * dist (toEuclidean (L u)) (toEuclidean (M q)))
    (hJL : ∀ x ∈ F, J (L x) = L (J x)) (hKM : ∀ x ∈ F, K (M x) = M (K x)) :
    ∃! σ : Fin n → ℤ, σ ∈ F ∧ J σ = σ ∧ K σ = σ ∧ L σ = σ ∧ M σ = σ := by
  have hLmaps : Set.MapsTo L F F := (isDigitallyContinuousOn_iff.mp hL).1
  have hMmaps : Set.MapsTo M F F := (isDigitallyContinuousOn_iff.mp hM).1
  let J' : F → F := hJ.restrict J F F
  let K' : F → F := hK.restrict K F F
  let L' : F → F := hLmaps.restrict L F F
  let M' : F → F := hMmaps.restrict M F F
  have hJM' : Set.range J' ⊆ Set.range M' := by
    rintro _ ⟨u, rfl⟩; obtain ⟨v, hvF, hv_eq⟩ := hJM ⟨u.1, u.2, rfl⟩
    exact ⟨⟨v, hvF⟩, Subtype.ext hv_eq⟩
  have hKL' : Set.range K' ⊆ Set.range L' := by
    rintro _ ⟨u, rfl⟩; obtain ⟨v, hvF, hv_eq⟩ := hKL ⟨u.1, u.2, rfl⟩
    exact ⟨⟨v, hvF⟩, Subtype.ext hv_eq⟩
  have hineq' : ∀ u q : F,
      @Dist.dist F (euclideanMetricSpace F).toDist (J' u) (K' q) ≤
        ξ * @Dist.dist F (euclideanMetricSpace F).toDist (L' u) (M' q) :=
    fun u q ↦ by
      simp only [euclideanMetricSpace_dist_toEuclidean]; exact hineq u.1 u.2 q.1 q.2
  have hJL' : Function.Commute J' L' := fun x ↦ Subtype.ext (hJL x.1 x.2)
  have hKM' : Function.Commute K' M' := fun x ↦ Subtype.ext (hKM x.1 x.2)
  obtain ⟨σ₀, ⟨hJσ, hKσ, hLσ, hMσ⟩, huniq⟩ := existsUnique_commonFixedPt_four_euclidean hF hJM'
    hKL' hξ₀ hξ₁ hineq' hJL' hKM'
  refine ⟨σ₀.1, ⟨σ₀.2, congrArg Subtype.val hJσ, congrArg Subtype.val hKσ,
    congrArg Subtype.val hLσ, congrArg Subtype.val hMσ⟩, ?_⟩
  rintro y ⟨hyF, hJy, hKy, hLy, hMy⟩
  exact congrArg Subtype.val
    (huniq ⟨y, hyF⟩ ⟨Subtype.ext hJy, Subtype.ext hKy, Subtype.ext hLy, Subtype.ext hMy⟩)

/-- Four-point 1D digital image `{![0], ![1], ![4], ![8]}` witnessing non-vacuity of the four-map
commuting contraction theorem with non-constant `J, K` and distinct $c_1$-continuous `L ≠ M`. -/
@[expose] def fourMapWitnessSet : Set (Fin 1 → ℤ) := {![0], ![1], ![4], ![8]}
theorem fourMapWitnessSet_def : fourMapWitnessSet = {![0], ![1], ![4], ![8]} := rfl

/-- Non-constant witness map `J` on `Fin 1 → ℤ` sending `0, 1 ↦ 0` and `4, 8 ↦ 1`. -/
@[expose] def fourMapWitnessJ (x : Fin 1 → ℤ) : Fin 1 → ℤ := if x 0 ≤ 1 then ![0] else ![1]
theorem fourMapWitnessJ_def (x : Fin 1 → ℤ) :
    fourMapWitnessJ x = if x 0 ≤ 1 then ![0] else ![1] := rfl
@[simp, grind =] theorem fourMapWitnessJ_apply (x : Fin 1 → ℤ) :
    fourMapWitnessJ x 0 = if x 0 ≤ 1 then 0 else 1 := by
  rw [fourMapWitnessJ_def]; split_ifs <;> rfl

/-- Non-constant witness map `K` on `Fin 1 → ℤ` sending `0, 1 ↦ 0` and `4, 8 ↦ 1`. -/
@[expose] def fourMapWitnessK (x : Fin 1 → ℤ) : Fin 1 → ℤ := if x 0 ≤ 1 then ![0] else ![1]
theorem fourMapWitnessK_def (x : Fin 1 → ℤ) :
    fourMapWitnessK x = if x 0 ≤ 1 then ![0] else ![1] := rfl
@[simp, grind =] theorem fourMapWitnessK_apply (x : Fin 1 → ℤ) :
    fourMapWitnessK x 0 = if x 0 ≤ 1 then 0 else 1 := by
  rw [fourMapWitnessK_def]; split_ifs <;> rfl

/-- $c_1$-continuous witness map `L` on `Fin 1 → ℤ` sending `0 ↦ 0`, `1 ↦ 1`, and `4, 8 ↦ 4`. -/
@[expose] def fourMapWitnessL (x : Fin 1 → ℤ) : Fin 1 → ℤ :=
  if x 0 ≤ 0 then ![0] else if x 0 ≤ 1 then ![1] else ![4]
theorem fourMapWitnessL_def (x : Fin 1 → ℤ) :
    fourMapWitnessL x = if x 0 ≤ 0 then ![0] else if x 0 ≤ 1 then ![1] else ![4] := rfl
@[simp, grind =] theorem fourMapWitnessL_apply (x : Fin 1 → ℤ) :
    fourMapWitnessL x 0 = if x 0 ≤ 0 then 0 else if x 0 ≤ 1 then 1 else 4 := by
  rw [fourMapWitnessL_def]; split_ifs <;> rfl

/-- $c_1$-continuous witness map `M` on `Fin 1 → ℤ` sending `0 ↦ 0`, `1 ↦ 1`, and `4, 8 ↦ 8`. -/
@[expose] def fourMapWitnessM (x : Fin 1 → ℤ) : Fin 1 → ℤ :=
  if x 0 ≤ 0 then ![0] else if x 0 ≤ 1 then ![1] else ![8]
theorem fourMapWitnessM_def (x : Fin 1 → ℤ) :
    fourMapWitnessM x = if x 0 ≤ 0 then ![0] else if x 0 ≤ 1 then ![1] else ![8] := rfl
@[simp, grind =] theorem fourMapWitnessM_apply (x : Fin 1 → ℤ) :
    fourMapWitnessM x 0 = if x 0 ≤ 0 then 0 else if x 0 ≤ 1 then 1 else 8 := by
  rw [fourMapWitnessM_def]; split_ifs <;> rfl

/-- `fourMapWitnessL` is $c_1$-continuous on `fourMapWitnessSet`. -/
theorem isDigitallyContinuousOn_fourMapWitnessL :
    IsDigitallyContinuousOn (SimpleGraph.digitalGridGraph 1 1)
      fourMapWitnessSet fourMapWitnessL := by
  rw [fourMapWitnessSet_def]
  exact isDigitallyContinuousOn_fin1_pair_collapse (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inr (Or.inr (Or.inl rfl)))

/-- `fourMapWitnessM` is $c_1$-continuous on `fourMapWitnessSet`. -/
theorem isDigitallyContinuousOn_fourMapWitnessM :
    IsDigitallyContinuousOn (SimpleGraph.digitalGridGraph 1 1)
      fourMapWitnessSet fourMapWitnessM := by
  rw [fourMapWitnessSet_def]
  exact isDigitallyContinuousOn_fin1_pair_collapse (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inr (Or.inr (Or.inr rfl)))

/-- Joint non-vacuity of the four-map contraction hypotheses on `fourMapWitnessSet`: `J` is
non-constant on `fourMapWitnessSet`, `L` and `M` are distinct $c_1$-continuous self-maps, all
containment, commutativity, and contraction (`ξ = 1 / 3`) hypotheses hold simultaneously, and `![0]`
is the unique common fixed point. -/
theorem fourMapWitness_existsUnique_commonFixedPt :
    fourMapWitnessL ∈ digitalContinuousSet (SimpleGraph.digitalGridGraph 1 1) fourMapWitnessSet ∧
      fourMapWitnessM ∈
        digitalContinuousSet (SimpleGraph.digitalGridGraph 1 1) fourMapWitnessSet ∧
      (∃ x ∈ fourMapWitnessSet, ∃ y ∈ fourMapWitnessSet, fourMapWitnessJ x ≠ fourMapWitnessJ y) ∧
      (∃ x ∈ fourMapWitnessSet, fourMapWitnessL x ≠ fourMapWitnessM x) ∧
      (∃! σ : Fin 1 → ℤ, σ ∈ fourMapWitnessSet ∧ fourMapWitnessJ σ = σ ∧
        fourMapWitnessK σ = σ ∧ fourMapWitnessL σ = σ ∧ fourMapWitnessM σ = σ) := by
  have hJmaps : Set.MapsTo fourMapWitnessJ fourMapWitnessSet fourMapWitnessSet := by
    rintro x (rfl | rfl | rfl | rfl) <;> simp [fourMapWitnessJ_def, fourMapWitnessSet_def]
  have hKmaps : Set.MapsTo fourMapWitnessK fourMapWitnessSet fourMapWitnessSet := by
    rintro x (rfl | rfl | rfl | rfl) <;> simp [fourMapWitnessK_def, fourMapWitnessSet_def]
  have hJM : fourMapWitnessJ '' fourMapWitnessSet ⊆ fourMapWitnessM '' fourMapWitnessSet := by
    rintro _ ⟨x, rfl | rfl | rfl | rfl, rfl⟩ <;>
      first | exact ⟨![0], Or.inl rfl, by decide⟩ | exact ⟨![1], Or.inr (Or.inl rfl), by decide⟩
  have hKL : fourMapWitnessK '' fourMapWitnessSet ⊆ fourMapWitnessL '' fourMapWitnessSet := by
    rintro _ ⟨x, rfl | rfl | rfl | rfl, rfl⟩ <;>
      first | exact ⟨![0], Or.inl rfl, by decide⟩ | exact ⟨![1], Or.inr (Or.inl rfl), by decide⟩
  have hineq : ∀ u ∈ fourMapWitnessSet, ∀ q ∈ fourMapWitnessSet,
      dist (toEuclidean (fourMapWitnessJ u)) (toEuclidean (fourMapWitnessK q)) ≤
        (1 / 3 : ℝ) * dist (toEuclidean (fourMapWitnessL u)) (toEuclidean (fourMapWitnessM q)) := by
    rintro u (rfl | rfl | rfl | rfl) q (rfl | rfl | rfl | rfl) <;>
      simp only [dist_toEuclidean_fin1, fourMapWitnessJ_apply, fourMapWitnessK_apply,
        fourMapWitnessL_apply, fourMapWitnessM_apply] <;> norm_num
  have hJL : ∀ x ∈ fourMapWitnessSet,
      fourMapWitnessJ (fourMapWitnessL x) = fourMapWitnessL (fourMapWitnessJ x) := by
    rintro x (rfl | rfl | rfl | rfl) <;> decide
  have hKM : ∀ x ∈ fourMapWitnessSet,
      fourMapWitnessK (fourMapWitnessM x) = fourMapWitnessM (fourMapWitnessK x) := by
    rintro x (rfl | rfl | rfl | rfl) <;> decide
  refine ⟨mem_digitalContinuousSet_iff.mpr isDigitallyContinuousOn_fourMapWitnessL,
    mem_digitalContinuousSet_iff.mpr isDigitallyContinuousOn_fourMapWitnessM,
    ⟨![0], Or.inl rfl, ![4], Or.inr (Or.inr (Or.inl rfl)), fun h ↦ by
      have := congrArg (fun v : Fin 1 → ℤ ↦ v 0) h; simp at this⟩,
    ⟨![4], Or.inr (Or.inr (Or.inl rfl)), fun h ↦ by
      have := congrArg (fun v : Fin 1 → ℤ ↦ v 0) h; simp at this⟩,
    existsUnique_commonFixedPt_four_euclidean_ambient ⟨![0], Or.inl rfl⟩ hJmaps hKmaps
      isDigitallyContinuousOn_fourMapWitnessL isDigitallyContinuousOn_fourMapWitnessM hJM hKL
      (by norm_num) (by norm_num) hineq hJL hKM⟩

/-- On any metric space `F`, if `dist (J u) (K q) ≤ ξ * dist (L u) (L q)` holds for all `u, q : F`
(the `L = M` case), then `J = K`. -/
theorem eq_of_forall_dist_le_mul_dist_same {F : Type*} [MetricSpace F] {J K L : F → F} {ξ : ℝ}
    (hineq : ∀ u q : F, dist (J u) (K q) ≤ ξ * dist (L u) (L q)) : J = K :=
  funext fun u ↦ dist_le_zero.mp ((hineq u u).trans_eq (by rw [dist_self, mul_zero]))

private lemma dist_lpMetricSpace_le_one_of_digitalGridGraph_one_adjOrEq {n : ℕ} (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {F : Set (Fin n → ℤ)} {a b : F}
    (h : (SimpleGraph.digitalGridGraph n 1).AdjOrEq a.1 b.1) :
    @Dist.dist F (lpMetricSpace p F).toDist a b ≤ 1 := by
  rcases SimpleGraph.adjOrEq_iff.mp h with hadj | heq
  · rw [dist_lpMetricSpace_eq_one_of_digitalGridGraph_one p hadj]
  · rw [Subtype.ext heq, lpMetricSpace_dist_eq, dist_self]; exact zero_le_one

private lemma lpDist_le_one_of_digitalGridGraph_one_adjOrEq {n : ℕ} {p : ℝ} (hp : 0 < p)
    {x y : Fin n → ℤ} (h : (SimpleGraph.digitalGridGraph n 1).AdjOrEq x y) : lpDist p x y ≤ 1 := by
  rcases SimpleGraph.adjOrEq_iff.mp h with hadj | rfl
  · rw [lpDist_eq_one_of_digitalGridGraph_one hp hadj]
  · rw [lpDist_def]
    simp only [sub_self, abs_zero, Real.zero_rpow hp.ne', Finset.sum_const_zero]
    rw [Real.zero_rpow (one_div_ne_zero hp.ne')]
    exact zero_le_one

private lemma dist_shortestPathMetricSpace_le_one_of_adjOrEq {α : Type*} {κ : SimpleGraph α}
    {F : Set α} (hconn : (κ.induce F).Connected) {a b : F} (h : κ.AdjOrEq a.1 b.1) :
    @Dist.dist F (shortestPathMetricSpace hconn).toDist a b ≤ 1 := by
  rcases SimpleGraph.adjOrEq_iff.mp h with hadj | heq
  · rw [dist_shortestPathMetricSpace_eq_one_of_adj hconn hadj]
  · rw [Subtype.ext heq, shortestPathMetricSpace_dist_eq, SimpleGraph.dist_self]
    norm_num

/-- On `(F, lpMetricSpace p F, SimpleGraph.digitalGridGraph n 1)` (`1 ≤ p`), if `0 < ξ < 1` and
`dist (J u) (K q) ≤ ξ * dist (L u) (L q)` for all `u, q : F`, then `J = K`, and if `F` is
$c_1$-connected and `L` is $c_1$-continuous, then `J` is constant. -/
theorem eq_and_const_of_digitalGridGraph_one_lpMetricSpace {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {F : Set (Fin n → ℤ)} {J K L : F → F} {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ < 1)
    (hineq : ∀ u q : F,
      @Dist.dist F (lpMetricSpace p F).toDist (J u) (K q) ≤
        ξ * @Dist.dist F (lpMetricSpace p F).toDist (L u) (L q)) :
    J = K ∧
      (((SimpleGraph.digitalGridGraph n 1).induce F).IsDigitalConnected →
        ((SimpleGraph.digitalGridGraph n 1).induce F).DigitalContinuous
          ((SimpleGraph.digitalGridGraph n 1).induce F) L →
        ∀ x y : F, J x = J y) := by
  have hJK : J = K :=
    @eq_of_forall_dist_le_mul_dist_same F (lpMetricSpace p F) J K L ξ hineq
  refine ⟨hJK, fun hconn hL x y ↦ eq_of_isDigitalConnected_of_adj_eq hconn ?_ x y⟩
  intro a b hadj
  have hLadjeq := digitalContinuous_induce_iff_adjOrEq.mp hL a b hadj
  have hlt : @Dist.dist F (lpMetricSpace p F).toDist (J a) (J b) < 1 := by
    calc @Dist.dist F (lpMetricSpace p F).toDist (J a) (J b)
        = @Dist.dist F (lpMetricSpace p F).toDist (J a) (K b) := by rw [hJK]
      _ ≤ ξ * @Dist.dist F (lpMetricSpace p F).toDist (L a) (L b) := hineq a b
      _ ≤ ξ * 1 := mul_le_mul_of_nonneg_left
          (dist_lpMetricSpace_le_one_of_digitalGridGraph_one_adjOrEq p hLadjeq) hξ₀.le
      _ < 1 := by linarith [hξ₁]
  by_contra hne
  exact hlt.not_ge (one_le_dist_lpMetricSpace_of_ne p hne)

/-- Raw real-exponent `lpDist p` (`0 < p`) version of
`eq_and_const_of_digitalGridGraph_one_lpMetricSpace`: even without `1 ≤ p`,
`lpDist p (J u) (K q) ≤ ξ * lpDist p (L u) (L q)` with `0 < ξ < 1` forces `J = K`, and forces `J`
to be constant when `(F, c_1)` is connected and `L` is $c_1$-continuous. -/
theorem eq_and_const_of_digitalGridGraph_one_lpDist {n : ℕ} {p : ℝ} (hp : 0 < p)
    {F : Set (Fin n → ℤ)} {J K L : F → F} {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ < 1)
    (hineq : ∀ u q : F, lpDist p (J u).1 (K q).1 ≤ ξ * lpDist p (L u).1 (L q).1) :
    J = K ∧
      (((SimpleGraph.digitalGridGraph n 1).induce F).IsDigitalConnected →
        ((SimpleGraph.digitalGridGraph n 1).induce F).DigitalContinuous
          ((SimpleGraph.digitalGridGraph n 1).induce F) L →
        ∀ x y : F, J x = J y) := by
  have hself : ∀ z : Fin n → ℤ, lpDist p z z = 0 := fun z ↦ by
    rw [lpDist_def]
    simp only [sub_self, abs_zero, Real.zero_rpow hp.ne', Finset.sum_const_zero]
    exact Real.zero_rpow (one_div_ne_zero hp.ne')
  have hJK : J = K := by
    funext u
    by_contra hne
    have hge : 1 ≤ lpDist p (J u).1 (K u).1 :=
      one_le_lpDist_of_ne hp (Subtype.val_injective.ne hne)
    have hle : lpDist p (J u).1 (K u).1 ≤ 0 := by
      calc lpDist p (J u).1 (K u).1
          ≤ ξ * lpDist p (L u).1 (L u).1 := hineq u u
        _ = 0 := by rw [hself, mul_zero]
    linarith
  refine ⟨hJK, fun hconn hL x y ↦ eq_of_isDigitalConnected_of_adj_eq hconn ?_ x y⟩
  intro a b hadj
  have hLadjeq := digitalContinuous_induce_iff_adjOrEq.mp hL a b hadj
  have hlt : lpDist p (J a).1 (J b).1 < 1 := by
    calc lpDist p (J a).1 (J b).1
        = lpDist p (J a).1 (K b).1 := by rw [hJK]
      _ ≤ ξ * lpDist p (L a).1 (L b).1 := hineq a b
      _ ≤ ξ * 1 := mul_le_mul_of_nonneg_left
          (lpDist_le_one_of_digitalGridGraph_one_adjOrEq hp hLadjeq) hξ₀.le
      _ < 1 := by linarith [hξ₁]
  by_contra hne
  exact hlt.not_ge (one_le_lpDist_of_ne hp (Subtype.val_injective.ne hne))

/-- Shortest-path metric version of the `L = M` collapse on `(F, shortestPathMetricSpace hconn)`:
if `0 < ξ < 1` and `dist (J u) (K q) ≤ ξ * dist (L u) (L q)` for all `u, q : F`, then `J = K`, and
if `L` is $c_1$-continuous, then `J` is constant. -/
theorem eq_and_const_of_digitalGridGraph_one_shortestPathMetricSpace {n : ℕ}
    {F : Set (Fin n → ℤ)} (hconn : ((SimpleGraph.digitalGridGraph n 1).induce F).Connected)
    {J K L : F → F} {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ < 1)
    (hineq : ∀ u q : F,
      @Dist.dist F (shortestPathMetricSpace hconn).toDist (J u) (K q) ≤
        ξ * @Dist.dist F (shortestPathMetricSpace hconn).toDist (L u) (L q)) :
    J = K ∧
      (((SimpleGraph.digitalGridGraph n 1).induce F).IsDigitalConnected →
        ((SimpleGraph.digitalGridGraph n 1).induce F).DigitalContinuous
          ((SimpleGraph.digitalGridGraph n 1).induce F) L →
        ∀ x y : F, J x = J y) := by
  have hJK : J = K :=
    @eq_of_forall_dist_le_mul_dist_same F (shortestPathMetricSpace hconn) J K L ξ hineq
  refine ⟨hJK, fun hdig hL x y ↦ eq_of_isDigitalConnected_of_adj_eq hdig ?_ x y⟩
  intro a b hadj
  have hLadjeq := digitalContinuous_induce_iff_adjOrEq.mp hL a b hadj
  have hlt : @Dist.dist F (shortestPathMetricSpace hconn).toDist (J a) (J b) < 1 := by
    calc @Dist.dist F (shortestPathMetricSpace hconn).toDist (J a) (J b)
        = @Dist.dist F (shortestPathMetricSpace hconn).toDist (J a) (K b) := by rw [hJK]
      _ ≤ ξ * @Dist.dist F (shortestPathMetricSpace hconn).toDist (L a) (L b) := hineq a b
      _ ≤ ξ * 1 := mul_le_mul_of_nonneg_left
          (dist_shortestPathMetricSpace_le_one_of_adjOrEq hconn hLadjeq) hξ₀.le
      _ < 1 := by linarith [hξ₁]
  by_contra hne
  have hpos : 0 < ((SimpleGraph.digitalGridGraph n 1).induce F).dist (J a) (J b) :=
    hconn.pos_dist_of_ne hne
  have hge : (1 : ℝ) ≤ @Dist.dist F (shortestPathMetricSpace hconn).toDist (J a) (J b) := by
    rw [shortestPathMetricSpace_dist_eq]
    exact_mod_cast Nat.succ_le_of_lt hpos
  exact hlt.not_ge hge

/-- `1 / 2` is not in the range of `Int.cast : ℤ → ℝ`, so the constant formula `u ↦ 1 / 2` does
not define an integer-valued digital function. -/
theorem half_notMem_range_intCast : (1 / 2 : ℝ) ∉ Set.range (Int.cast : ℤ → ℝ) := by
  rintro ⟨z, hz⟩
  have hmul : (2 * z : ℤ) = 1 := Int.cast_injective (α := ℝ) (by push_cast; linarith)
  omega

/-- At `u = 0`, `((u + 1) / 3 : ℝ)` is not in `Set.range Int.cast`, so `u ↦ (u + 1) / 3` does not
define an integer-valued digital function on `ℤ`. -/
theorem add_one_div_three_zero_notMem_range_intCast :
    (((0 : ℤ) + 1 : ℝ) / 3 : ℝ) ∉ Set.range (Int.cast : ℤ → ℝ) := by
  rintro ⟨z, hz⟩
  have hmul : (3 * z : ℤ) = 1 := Int.cast_injective (α := ℝ) (by push_cast; linarith)
  omega

/-- For every integer `u : ℤ`, `((2 * u + 1) / 4 : ℝ)` is not in `Set.range Int.cast`, so
`u ↦ (2 * u + 1) / 4` never takes integer values on `ℤ`. -/
theorem two_mul_add_one_div_four_notMem_range_intCast (u : ℤ) :
    ((2 * (u : ℝ) + 1) / 4 : ℝ) ∉ Set.range (Int.cast : ℤ → ℝ) := by
  rintro ⟨z, hz⟩
  have hmul : (4 * z : ℤ) = 2 * u + 1 := Int.cast_injective (α := ℝ) (by push_cast; linarith)
  omega

end FourMapContractions

/-! ### 4. Linear Digital Structure and Non-Integer Iteration Formula -/

section LinearDigitalStructure

/-- If `op : D → ℝ → D` into an additive commutative monoid `D` is additive in its second argument,
then `n • op ℓ t = op ℓ (n * t)` for every `ℓ : D`, `t : ℝ`, and positive `n : ℕ`. -/
theorem nsmul_diamond_eq {D : Type*} [AddCommMonoid D] {op : D → ℝ → D}
    (hadd : ∀ (ℓ : D) (η μ : ℝ), op ℓ (η + μ) = op ℓ η + op ℓ μ) (ℓ : D) (t : ℝ) :
    ∀ {n : ℕ}, 0 < n → n • op ℓ t = op ℓ ((n : ℝ) * t)
  | 1, _ => by simp
  | n + 2, _ => by
    rw [succ_nsmul, nsmul_diamond_eq hadd ℓ t (Nat.succ_pos n), ← hadd]
    exact congrArg (op ℓ) (by push_cast; ring)

/-- For every `t > 0`, there exists a positive natural number `n` such that `1 < n * t` and hence
`(n : ℝ) * t ∉ Set.Icc (0 : ℝ) 1`. -/
theorem exists_pos_nat_mul_notMem_Icc {t : ℝ} (ht : 0 < t) :
    ∃ n : ℕ, 0 < n ∧ 1 < (n : ℝ) * t ∧ (n : ℝ) * t ∉ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / t)
  have hmul : 1 < (n : ℝ) * t := (div_lt_iff₀ ht).mp hn
  have hn_pos : 0 < n := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero, zero_mul] at hmul; linarith
  exact ⟨n, hn_pos, hmul, fun hmem ↦ hmul.not_ge hmem.2⟩

/-- First flaw in `(\ref{diamondLinearity})` / `(\ref{DiamondIneq})` (`10-30-24.tex:2247-2261`):
`Set.Icc (0 : ℝ) 1` is not closed under addition, so `η + μ` need not lie in `[0, 1]` even when
`η, μ ∈ [0, 1]`. -/
theorem exists_mem_Icc_add_notMem_Icc :
    ∃ η ∈ Set.Icc (0 : ℝ) 1, ∃ μ ∈ Set.Icc (0 : ℝ) 1, η + μ ∉ Set.Icc (0 : ℝ) 1 :=
  ⟨1, Set.right_mem_Icc.mpr zero_le_one, 1, Set.right_mem_Icc.mpr zero_le_one,
    fun h ↦ by norm_num at h⟩

private lemma subset_singleton_zero_of_diamond_icc {ι : Type*} {D : Set (ι → ℝ)}
    (hlat : D ⊆ Set.range fun z : ι → ℤ ↦ fun i : ι ↦ (z i : ℝ))
    (op : D → Set.Icc (0 : ℝ) 1 → D)
    (hone : ∀ ℓ : D, op ℓ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = ℓ)
    (hadd : ∀ (ℓ : D) (η μ : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) (hμ : μ ∈ Set.Icc (0 : ℝ) 1)
      (hημ : η + μ ∈ Set.Icc (0 : ℝ) 1),
      (op ℓ ⟨η, hη⟩).1 + (op ℓ ⟨μ, hμ⟩).1 = (op ℓ ⟨η + μ, hημ⟩).1) :
    D ⊆ {0} := by
  intro x hx
  let ℓ : D := ⟨x, hx⟩
  obtain ⟨zx, hzx⟩ := hlat hx
  have hstep : ∀ {m : ℕ}, 0 < m → ∀ {k : ℕ}, 0 < k → k ≤ m →
      ∀ hk : (k : ℝ) / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1,
      ∀ h1 : (1 : ℝ) / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1,
        k • (op ℓ ⟨1 / (m : ℝ), h1⟩).1 = (op ℓ ⟨(k : ℝ) / (m : ℝ), hk⟩).1 := by
    intro m hm k
    induction k with
    | zero => intro hk0; exact (Nat.lt_irrefl 0 hk0).elim
    | succ k ih =>
      intro _ hkm hk h1
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp
      · have hkm' : k ≤ m := Nat.le_of_succ_le hkm
        have hk' : (k : ℝ) / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg m),
            (div_le_one (Nat.cast_pos.mpr hm)).mpr (by exact_mod_cast hkm')⟩
        have hsum_mem : (k : ℝ) / (m : ℝ) + 1 / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
          convert hk using 1; push_cast; ring
        rw [succ_nsmul, ih hk_pos hkm' hk' h1, hadd ℓ _ _ hk' h1 hsum_mem]
        exact congrArg Subtype.val (congrArg (op ℓ) (Subtype.ext (by push_cast; ring)))
  rw [Set.mem_singleton_iff]
  funext i
  let m : ℕ := (zx i).natAbs + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have h1_mem : (1 : ℝ) / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg zero_le_one hm_real_pos.le,
      (div_le_one hm_real_pos).mpr (by exact_mod_cast hm_pos)⟩
  have hm_mem : (m : ℝ) / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [div_self hm_real_pos.ne']; exact Set.right_mem_Icc.mpr zero_le_one
  have hmul_eq := hstep hm_pos hm_pos le_rfl hm_mem h1_mem
  have hone_eq : op ℓ ⟨(m : ℝ) / (m : ℝ), hm_mem⟩ = ℓ := by
    convert hone ℓ using 2; exact Subtype.ext (div_self hm_real_pos.ne')
  rw [hone_eq] at hmul_eq
  obtain ⟨zm, hzm⟩ := hlat (op ℓ ⟨1 / (m : ℝ), h1_mem⟩).2
  have hzi_eq : (m : ℤ) * zm i = zx i := by
    apply Int.cast_injective (α := ℝ)
    have hi : (m : ℝ) * (op ℓ ⟨1 / (m : ℝ), h1_mem⟩).1 i = x i := by
      simpa only [Pi.smul_apply, nsmul_eq_mul] using congrArg (fun v : ι → ℝ ↦ v i) hmul_eq
    have hxi : (zx i : ℝ) = x i := congrArg (fun v : ι → ℝ ↦ v i) hzx
    have hzmi : (zm i : ℝ) = (op ℓ ⟨1 / (m : ℝ), h1_mem⟩).1 i :=
      congrArg (fun v : ι → ℝ ↦ v i) hzm
    push_cast
    rw [hzmi, hi, hxi]
  have habs : ((m : ℤ) * zm i).natAbs = (zx i).natAbs := congrArg Int.natAbs hzi_eq
  rw [Int.natAbs_mul, Int.natAbs_natCast] at habs
  have hzm0 : zm i = 0 := by
    by_contra hne
    have hge_m : m ≤ m * (zm i).natAbs := Nat.le_mul_of_pos_right m (Int.natAbs_pos.mpr hne)
    omega
  have hzx0 : zx i = 0 := by rw [← hzi_eq, hzm0, mul_zero]
  have hxi : (zx i : ℝ) = x i := congrArg (fun v : ι → ℝ ↦ v i) hzx
  simpa [hzx0] using hxi.symm

/-- Any subset `D : Set (ι → ℝ)` of the integer lattice `(ι → ℤ)` containing `0` that admits an
operation `op : D → Set.Icc (0 : ℝ) 1 → D` satisfying `op ℓ 1 = ℓ` and partial additivity on
`Set.Icc (0 : ℝ) 1` collapses to `{0}`. -/
theorem eq_singleton_zero_of_diamond_icc {ι : Type*} {D : Set (ι → ℝ)}
    (hlat : D ⊆ Set.range fun z : ι → ℤ ↦ fun i : ι ↦ (z i : ℝ)) (h0 : (0 : ι → ℝ) ∈ D)
    (op : D → Set.Icc (0 : ℝ) 1 → D)
    (hone : ∀ ℓ : D, op ℓ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = ℓ)
    (hadd : ∀ (ℓ : D) (η μ : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) (hμ : μ ∈ Set.Icc (0 : ℝ) 1)
      (hημ : η + μ ∈ Set.Icc (0 : ℝ) 1),
      (op ℓ ⟨η, hη⟩).1 + (op ℓ ⟨μ, hμ⟩).1 = (op ℓ ⟨η + μ, hημ⟩).1) :
    D = {0} :=
  Set.Subset.antisymm (subset_singleton_zero_of_diamond_icc hlat op hone hadd)
    (Set.singleton_subset_iff.mpr h0)

/-- Any nonempty subset `D : Set (ι → ℝ)` of the integer lattice `(ι → ℤ)` admitting an operation
`op : D → Set.Icc (0 : ℝ) 1 → D` with `op ℓ 1 = ℓ` and partial additivity on `Set.Icc (0 : ℝ) 1`
collapses to `{0}` (in particular, `0 ∈ D` is forced automatically). -/
theorem eq_singleton_zero_of_nonempty_of_diamond_icc {ι : Type*} {D : Set (ι → ℝ)}
    (hlat : D ⊆ Set.range fun z : ι → ℤ ↦ fun i : ι ↦ (z i : ℝ)) (hD : D.Nonempty)
    (op : D → Set.Icc (0 : ℝ) 1 → D)
    (hone : ∀ ℓ : D, op ℓ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = ℓ)
    (hadd : ∀ (ℓ : D) (η μ : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) (hμ : μ ∈ Set.Icc (0 : ℝ) 1)
      (hημ : η + μ ∈ Set.Icc (0 : ℝ) 1),
      (op ℓ ⟨η, hη⟩).1 + (op ℓ ⟨μ, hμ⟩).1 = (op ℓ ⟨η + μ, hημ⟩).1) :
    D = {0} := by
  have hsub := subset_singleton_zero_of_diamond_icc hlat op hone hadd
  obtain ⟨x, hx⟩ := hD
  have h0mem : (0 : ι → ℝ) ∈ D := (Set.mem_singleton_iff.mp (hsub hx)) ▸ hx
  exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr h0mem)

/-- For every `n : ℕ`, the odd-input value `(2 * n + 1) / 2 + 3` of `t ↦ t / 2 + 3` is not in the
range of `Int.cast : ℤ → ℝ`. -/
theorem odd_div_two_add_three_notMem_range_intCast (n : ℕ) :
    (((2 * n + 1 : ℝ) / 2 + 3) : ℝ) ∉ Set.range (Int.cast : ℤ → ℝ) := by
  rintro ⟨z, hz⟩
  have hmul : (2 * z : ℤ) = 2 * (n : ℤ) + 7 := Int.cast_injective (α := ℝ) (by push_cast; linarith)
  omega

end LinearDigitalStructure

end Papers.arxiv_2410_23459
