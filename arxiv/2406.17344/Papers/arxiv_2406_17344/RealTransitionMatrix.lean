module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Keller, Anna Muranova, "Recurrence
   and transience for non-Archimedean and directed graphs", arXiv:2406.17344,
   https://arxiv.org/abs/2406.17344, DOI: https://doi.org/10.1002/mana.70040. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.RealClosure.OrderConvexValuation.StandardPart
public import Papers.arxiv_2406_17344.DirectedRandomWalk
public import Papers.arxiv_2406_17344.GraphOperators

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-Part Homomorphism and Real Transition Matrices of Ordered-Field Graphs

This module formalizes the real-part homomorphism on the Archimedean valuation subring of an ordered
field, the real transition matrix associated with a weighted graph and boundary complement, the
induced recurrence and transience predicates on vertices, the `n`-step standard-part power identity,
and the asymptotic characterizations of one-step transitions and multi-step reachability:

1. **Real-part homomorphism and asymptotic bridges**:
   `realPart` (`ValuationSubring.archimedean K →+*o ℝ`), rational Dedekind-cut uniqueness
   `existsUnique_real_rat_cut`, common-extension infinitesimal uniqueness
   `existsUnique_infinitesimal_sub_of_orderRingHom`, kernel/inversion/strict-order properties,
   order-topology continuity `tendsto_realPart`, non-Archimedean eventual constancy
   `eventually_realPart_eq_of_not_archimedean` paired with the real counterexample
   `exists_real_tendsto_not_eventually_realPart_eq`, and asymptotic positivity criteria
   `div_mem_archimedean_of_asympLe`, `realPart_pos_iff_asympEq_one`, and
   `realPart_div_pos_iff_asympEq`.
2. **Real transition matrix and vertex recurrence/transience**:
   `realTransMat`, coincidence with classical normalized weights over `ℝ`
   (`realTransMat_real_of_mem`, `realTransMat_real_univ`), transition-matrix and local-finiteness
   properties (`isTransitionMatrix_realTransMat`, `isLocallyFiniteTransMatrix_realTransMat`,
   `finite_inNeighborhood_realTransMat`), absorbing-state and loop characterizations
   (`isAbsorbingState_realTransMat_iff`, `hasNoNonAbsorbingLoops_realTransMat`), and
   `IsRecurrentVertex` / `IsTransientVertex`.
3. **`n`-step standard-part identity and asymptotic transition/reachability criteria**:
   `transMatPow_realTransMat_of_notMem`, `transMatPow_realTransMat_eq_realPart`, one-step criteria
   `realTransMat_pos_iff`, `adjStep_realTransMat_iff`, `realTransMat_pos_iff_restrictNormWeightPow`,
   and `realTransMat_eq_zero_of_asympLt`, and `n`-step reachability characterization
   `reaches_realTransMat_iff_exists_asympEq`.

## Main declarations

- `realPart`, `realPart_def`, `existsUnique_real_rat_cut`,
  `infinitesimal_sub_realPart_of_orderRingHom`, `existsUnique_infinitesimal_sub_of_orderRingHom`
- `realPart_eq_zero_iff_isInfinitesimal`, `realPart_of_isInfinitesimal`, `lt_of_realPart_lt`,
  `coe_lt_of_realPart_lt`, `inv_mem_archimedean_of_realPart_ne_zero`, `realPart_inv`,
  `tendsto_realPart`, `eventually_realPart_eq_of_not_archimedean`,
  `exists_real_tendsto_not_eventually_realPart_eq`
- `div_mem_archimedean_of_asympLe`, `realPart_pos_iff_asympEq_one`, `realPart_div_pos_iff_asympEq`
- `realTransMat`, `isTransitionMatrix_realTransMat`, `isLocallyFiniteTransMatrix_realTransMat`,
  `finite_inNeighborhood_realTransMat`, `realTransMat_diag_of_mem`,
  `isAbsorbingState_realTransMat_iff`, `hasNoNonAbsorbingLoops_realTransMat`,
  `IsRecurrentVertex`, `IsTransientVertex`
- `transMatPow_realTransMat_of_notMem`, `transMatPow_realTransMat_eq_realPart`,
  `realTransMat_pos_iff`, `adjStep_realTransMat_iff`, `realTransMat_pos_iff_restrictNormWeightPow`,
  `realTransMat_eq_zero_of_asympLt`, `reaches_realTransMat_iff_exists_asympEq`

## Source correspondence

- `main.tex` (`arXiv:2406.17344`, Section 3.1, lines 447–520, and
  Section 3.2, lines 527–586):
  - `\label{lem:existencerho}` (Lemma 3.1, lines 452–463): `existsUnique_real_rat_cut`,
    `infinitesimal_sub_realPart_of_orderRingHom`, `existsUnique_infinitesimal_sub_of_orderRingHom`.
  - `\label{def::map}` (Definition 3.2, lines 465–467): `realPart`, `realPart_def`.
  - `\label{lem::mapProp}` (Lemma 3.3, lines 470–484): `realPart_add`, `realPart_mul`,
    `realPart_mono`, `realPart_eq_zero_iff_isInfinitesimal`, `realPart_of_isInfinitesimal`,
    `lt_of_realPart_lt`, `coe_lt_of_realPart_lt`, `inv_mem_archimedean_of_realPart_ne_zero`,
    `realPart_inv`, `tendsto_realPart`, `eventually_realPart_eq_of_not_archimedean`.
  - `\label{def::rhoU}` and classical `K = ℝ` remark (Definition 3.4, lines 488–500):
    `realTransMat`, `realTransMat_real_of_mem`, `realTransMat_real_univ`.
  - `\label{lem::absStates}` (Lemma 3.5, lines 502–512): `isTransitionMatrix_realTransMat`,
    `isLocallyFiniteTransMatrix_realTransMat`, `realTransMat_diag_of_mem`,
    `isAbsorbingState_realTransMat_iff`, `hasNoNonAbsorbingLoops_realTransMat`.
  - Definition 3.6 (lines 517–519): `IsRecurrentVertex`, `IsTransientVertex`.
  - `\label{lemma::pxygec}` (Lemma 3.7, lines 527–545): `realTransMat_pos_iff`,
    `adjStep_realTransMat_iff`, `realTransMat_pos_iff_restrictNormWeightPow`,
    `realTransMat_eq_zero_of_asympLt`.
  - `\label{lemma:xtoypn}` (Lemma 3.8, lines 549–586): `transMatPow_realTransMat_eq_realPart`,
    `reaches_realTransMat_iff_exists_asympEq`.

## Formalization Notes

- **Erratum 3 — Lemma 3.3(4) (`\label{lem::mapProp}`, line 479) requires `¬ Archimedean K`**:
  Under the standing assumption of Section 2.1 (`main.tex` line 175), `K` is an arbitrary ordered
  field (including `K = ℝ`, explicitly treated on line 500). Over `K = ℝ`, the sequence
  `u n = ((n : ℝ) + 1)⁻¹` in `ValuationSubring.archimedean ℝ` converges to `0`, while
  `realPart ℝ (u n) = ((n : ℝ) + 1)⁻¹ ≠ 0 = realPart ℝ 0` for all `n : ℕ`, so `realPart ℝ (u n)`
  is not eventually constant (`exists_real_tendsto_not_eventually_realPart_eq`). Over every ordered
  field, `tendsto_realPart` establishes convergence `realPart K (u n) → realPart K x`, and adding
  `¬ Archimedean K` yields eventual constancy (`eventually_realPart_eq_of_not_archimedean`).
-/

public section

namespace Papers.arxiv_2406_17344

/-! ### Real-part homomorphism and basic properties -/

section RealPart

variable (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The order-preserving *real-part* ring homomorphism `K_f →+*o ℝ` on the Archimedean valuation
subring `ValuationSubring.archimedean K` of a strictly ordered field `K`. -/
noncomputable def realPart : ValuationSubring.archimedean K →+*o ℝ :=
  ValuationSubring.standardPartHom K

theorem realPart_def : realPart K = ValuationSubring.standardPartHom K := by rfl

/-- `realPart K` maps `0` to `0`. -/
theorem realPart_zero : realPart K 0 = 0 := map_zero (realPart K)

/-- `realPart K` maps `1` to `1`. -/
theorem realPart_one : realPart K 1 = 1 := map_one (realPart K)

variable {K}

/-- `realPart K` preserves addition. -/
theorem realPart_add (k₁ k₂ : ValuationSubring.archimedean K) :
    realPart K (k₁ + k₂) = realPart K k₁ + realPart K k₂ :=
  map_add (realPart K) k₁ k₂

/-- `realPart K` preserves subtraction. -/
theorem realPart_sub (k₁ k₂ : ValuationSubring.archimedean K) :
    realPart K (k₁ - k₂) = realPart K k₁ - realPart K k₂ :=
  map_sub (realPart K) k₁ k₂

/-- `realPart K` preserves multiplication. -/
theorem realPart_mul (k₁ k₂ : ValuationSubring.archimedean K) :
    realPart K (k₁ * k₂) = realPart K k₁ * realPart K k₂ :=
  map_mul (realPart K) k₁ k₂

/-- `realPart K` preserves natural-number casts. -/
theorem realPart_natCast (n : ℕ) : realPart K n = n := map_natCast (realPart K) n

@[simp] theorem realPart_mk_natCast (n : ℕ) (hn : (n : K) ∈ ValuationSubring.archimedean K) :
    realPart K ⟨(n : K), hn⟩ = n :=
  ValuationSubring.standardPartHom_mk_natCast n hn

/-- `realPart K` preserves integer casts. -/
theorem realPart_intCast (z : ℤ) : realPart K z = z := map_intCast (realPart K) z

@[simp] theorem realPart_mk_intCast (z : ℤ) (hz : (z : K) ∈ ValuationSubring.archimedean K) :
    realPart K ⟨(z : K), hz⟩ = z :=
  ValuationSubring.standardPartHom_mk_intCast z hz

/-- `realPart K` sends every rational `q` to `(q : ℝ)`. -/
@[simp] theorem realPart_ratCast (q : ℚ) :
    realPart K (q : ValuationSubring.archimedean K) = q :=
  ValuationSubring.standardPartHom_ratCast q

@[simp] theorem realPart_mk_ratCast (q : ℚ) (hq : (q : K) ∈ ValuationSubring.archimedean K) :
    realPart K ⟨(q : K), hq⟩ = q :=
  ValuationSubring.standardPartHom_mk_ratCast q hq

/-- `realPart K` commutes with absolute value. -/
theorem realPart_abs (k : ValuationSubring.archimedean K) :
    realPart K |k| = |realPart K k| :=
  ValuationSubring.standardPartHom_abs k

/-- Monotonicity of `realPart K` with respect to the order on `K`. -/
theorem realPart_mono {k₁ k₂ : ValuationSubring.archimedean K} (h : (k₁ : K) ≤ (k₂ : K)) :
    realPart K k₁ ≤ realPart K k₂ :=
  OrderHomClass.mono (realPart K) h

/-- Nonnegative elements of `ValuationSubring.archimedean K` have nonnegative real part. -/
theorem realPart_nonneg {k : ValuationSubring.archimedean K} (hk : 0 ≤ (k : K)) :
    0 ≤ realPart K k := by
  simpa using realPart_mono (k₁ := 0) hk

/-- Elements of `ValuationSubring.archimedean K` bounded above by `1` have real part at most `1`. -/
theorem realPart_le_one {k : ValuationSubring.archimedean K} (hk : (k : K) ≤ 1) :
    realPart K k ≤ 1 := by
  simpa using realPart_mono (k₂ := 1) hk

/-- Over `ℝ`, `realPart ℝ` coincides with subtype coercion to `ℝ`. -/
@[simp] theorem realPart_real (x : ValuationSubring.archimedean ℝ) :
    realPart ℝ x = (x : ℝ) :=
  ValuationSubring.standardPartHom_real x

/-- `realPart K` commutes with finite sums. -/
theorem realPart_sum {ι : Type*} (s : Finset ι) (f : ι → ValuationSubring.archimedean K) :
    realPart K (∑ i ∈ s, f i) = ∑ i ∈ s, realPart K (f i) :=
  map_sum (realPart K) f s

/-- Lower rational Dedekind-cut formula for `realPart K k`. -/
theorem realPart_eq_sSup_rat (k : ValuationSubring.archimedean K) :
    realPart K k = sSup {q : ℝ | ∃ q₀ : ℚ, (q₀ : K) ≤ (k : K) ∧ q = q₀} :=
  ValuationSubring.standardPartHom_eq_sSup_rat k

/-- Upper rational Dedekind-cut formula for `realPart K k`. -/
theorem realPart_eq_sInf_rat (k : ValuationSubring.archimedean K) :
    realPart K k = sInf {q : ℝ | ∃ q₀ : ℚ, (k : K) ≤ (q₀ : K) ∧ q = q₀} :=
  ValuationSubring.standardPartHom_eq_sInf_rat k

/-- Intrinsic Dedekind-cut existence and uniqueness: `realPart K k` is the unique real number `r`
separating the lower and upper rational cuts of `k`. -/
theorem existsUnique_real_rat_cut (k : ValuationSubring.archimedean K) :
    ∃! r : ℝ, ∀ q : ℚ, ((q : K) ≤ (k : K) → (q : ℝ) ≤ r) ∧ ((k : K) ≤ (q : K) → r ≤ (q : ℝ)) := by
  refine ⟨realPart K k, fun q ↦ ⟨fun hqk ↦ ?_, fun hkq ↦ ?_⟩, fun r hr ↦ ?_⟩
  · simpa [realPart_ratCast] using realPart_mono (k₁ := (q : ValuationSubring.archimedean K)) hqk
  · simpa [realPart_ratCast] using realPart_mono (k₂ := (q : ValuationSubring.archimedean K)) hkq
  · rcases lt_trichotomy r (realPart K k) with hlt | rfl | hgt
    · obtain ⟨q, hrq, hqk⟩ := exists_rat_btwn hlt
      have hqk' : realPart K (q : ValuationSubring.archimedean K) < realPart K k := by
        rwa [realPart_ratCast]
      have hleK : (q : K) ≤ (k : K) := (ValuationSubring.coe_lt_of_standardPartHom_lt hqk').le
      exact (hrq.not_ge ((hr q).1 hleK)).elim
    · rfl
    · obtain ⟨q, hkq, hqr⟩ := exists_rat_btwn hgt
      have hkq' : realPart K k < realPart K (q : ValuationSubring.archimedean K) := by
        rwa [realPart_ratCast]
      have hleK : (k : K) ≤ (q : K) := (ValuationSubring.coe_lt_of_standardPartHom_lt hkq').le
      exact (hqr.not_ge ((hr q).2 hleK)).elim

/-- In any common strictly ordered field extension `E` equipped with ordered field embeddings
`ι_K : K →+*o E` and `ι_R : ℝ →+*o E`, `ι_K k` and `ι_R (realPart K k)` differ by an infinitesimal
of `E`. -/
theorem infinitesimal_sub_realPart_of_orderRingHom
    {E : Type*} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
    (ι_K : K →+*o E) (ι_R : ℝ →+*o E) (k : ValuationSubring.archimedean K) :
    IsInfinitesimal (ι_K (k : K) - ι_R (realPart K k)) := by
  rw [isInfinitesimal_iff, realPart_def]
  exact ValuationSubring.infinitesimal_sub_standardPartHom_of_orderRingHom ι_K ι_R k

/-- In any common strictly ordered field extension `E` equipped with ordered field embeddings
`ι_K : K →+*o E` and `ι_R : ℝ →+*o E`, `realPart K k` is the unique real number `r` whose image
differs from `ι_K k` by an infinitesimal of `E`. -/
theorem existsUnique_infinitesimal_sub_of_orderRingHom
    {E : Type*} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
    (ι_K : K →+*o E) (ι_R : ℝ →+*o E) (k : ValuationSubring.archimedean K) :
    ∃! r : ℝ, IsInfinitesimal (ι_K (k : K) - ι_R r) := by
  simp_rw [isInfinitesimal_iff]
  exact ValuationSubring.existsUnique_infinitesimal_sub_of_orderRingHom ι_K ι_R k

/-- `realPart K k = 0` holds if and only if `(k : K)` is infinitesimal in `K`. -/
theorem realPart_eq_zero_iff_isInfinitesimal {k : ValuationSubring.archimedean K} :
    realPart K k = 0 ↔ IsInfinitesimal (k : K) := by
  rw [realPart_def, isInfinitesimal_iff]
  exact ValuationSubring.standardPartHom_eq_zero_iff

/-- Every infinitesimal element of `ValuationSubring.archimedean K` has zero real part. -/
theorem realPart_of_isInfinitesimal {k : ValuationSubring.archimedean K}
    (hk : IsInfinitesimal (k : K)) : realPart K k = 0 :=
  realPart_eq_zero_iff_isInfinitesimal.mpr hk

/-- Strict inequality `realPart K k₁ < realPart K k₂` reflects to `k₁ < k₂` in
`ValuationSubring.archimedean K`. -/
theorem lt_of_realPart_lt {k₁ k₂ : ValuationSubring.archimedean K}
    (h : realPart K k₁ < realPart K k₂) : k₁ < k₂ :=
  ValuationSubring.lt_of_standardPartHom_lt h

/-- Strict inequality `realPart K k₁ < realPart K k₂` reflects to `(k₁ : K) < (k₂ : K)` in `K`. -/
theorem coe_lt_of_realPart_lt {k₁ k₂ : ValuationSubring.archimedean K}
    (h : realPart K k₁ < realPart K k₂) : (k₁ : K) < (k₂ : K) :=
  ValuationSubring.coe_lt_of_standardPartHom_lt h

/-- If `realPart K k ≠ 0`, then `(k : K)⁻¹` belongs to `ValuationSubring.archimedean K`. -/
theorem inv_mem_archimedean_of_realPart_ne_zero {k : ValuationSubring.archimedean K}
    (hk : realPart K k ≠ 0) : (k : K)⁻¹ ∈ ValuationSubring.archimedean K :=
  ValuationSubring.inv_mem_archimedean_of_standardPartHom_ne_zero hk

/-- `realPart K` commutes with field inversion on elements of nonzero real part. -/
@[simp] theorem realPart_inv {k : ValuationSubring.archimedean K} (hk : realPart K k ≠ 0) :
    realPart K ⟨(k : K)⁻¹, inv_mem_archimedean_of_realPart_ne_zero hk⟩ = (realPart K k)⁻¹ :=
  ValuationSubring.standardPartHom_inv hk

/-- Continuity of `realPart K` with respect to the order topology on any ordered field `K`. -/
theorem tendsto_realPart [TopologicalSpace K] [OrderTopology K]
    {ι : Type*} {l : Filter ι} {u : ι → ValuationSubring.archimedean K}
    {x : ValuationSubring.archimedean K}
    (hu : Filter.Tendsto (fun i ↦ (u i : K)) l (nhds (x : K))) :
    Filter.Tendsto (fun i ↦ realPart K (u i)) l (nhds (realPart K x)) :=
  ValuationSubring.tendsto_standardPartHom hu

/-- Over any non-Archimedean strictly ordered field `K`, any convergent family in
`ValuationSubring.archimedean K` has eventually constant real part equal to `realPart K x`. -/
theorem eventually_realPart_eq_of_not_archimedean [TopologicalSpace K] [OrderTopology K]
    (hK : ¬ Archimedean K) {ι : Type*} {l : Filter ι}
    {u : ι → ValuationSubring.archimedean K} {x : ValuationSubring.archimedean K}
    (hu : Filter.Tendsto (fun i ↦ (u i : K)) l (nhds (x : K))) :
    ∀ᶠ i in l, realPart K (u i) = realPart K x :=
  ValuationSubring.eventually_standardPartHom_eq_of_not_archimedean hK hu

/-- Counterexample over the Archimedean ordered field `K = ℝ`: the sequence `u n = ((n : ℝ) + 1)⁻¹`
in `ValuationSubring.archimedean ℝ` converges to `0` in `ℝ`, yet `realPart ℝ (u n)` is never equal
to `realPart ℝ 0` and is therefore not eventually constant. -/
theorem exists_real_tendsto_not_eventually_realPart_eq :
    ∃ u : ℕ → ValuationSubring.archimedean ℝ,
      (∀ n : ℕ, (u n : ℝ) = ((n : ℝ) + 1)⁻¹) ∧
        Filter.Tendsto (fun n ↦ (u n : ℝ)) Filter.atTop
          (nhds ((0 : ValuationSubring.archimedean ℝ) : ℝ)) ∧
        (∀ n : ℕ, realPart ℝ (u n) ≠ realPart ℝ 0) ∧
        ¬ ∀ᶠ n in Filter.atTop, realPart ℝ (u n) = realPart ℝ 0 := by
  have hu_mem (n : ℕ) : ((n : ℝ) + 1)⁻¹ ∈ ValuationSubring.archimedean ℝ := by
    rw [(ValuationSubring.archimedean_eq_top_iff ℝ).mpr inferInstance]; trivial
  let u : ℕ → ValuationSubring.archimedean ℝ := fun n ↦ ⟨((n : ℝ) + 1)⁻¹, hu_mem n⟩
  have htend : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hne : ∀ n : ℕ, realPart ℝ (u n) ≠ realPart ℝ 0 := fun n ↦ by
    rw [realPart_real, realPart_zero]
    exact inv_ne_zero (by positivity)
  refine ⟨u, fun _ ↦ rfl, htend, hne, fun hev ↦ ?_⟩
  obtain ⟨n, hn⟩ := hev.exists
  exact hne n hn

/-! ### Asymptotic bridges for `realPart` -/

/-- If `AsympLe a b`, then the ratio `a / b` belongs to `ValuationSubring.archimedean K` (including
the totalized case `b = 0`, where `a / 0 = 0`). -/
theorem div_mem_archimedean_of_asympLe {a b : K} (hab : AsympLe a b) :
    a / b ∈ ValuationSubring.archimedean K := by
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [div_zero]; exact (ValuationSubring.archimedean K).zero_mem
  · obtain ⟨q, _, hle⟩ := asympLe_iff.mp hab
    have hdiv : |a / b| ≤ (q : K) := by
      rw [abs_div]; exact (div_le_iff₀ (abs_pos.mpr hb0)).mpr hle
    exact ⟨⌈q⌉₊, hdiv.trans (by exact_mod_cast Nat.le_ceil q)⟩

/-- An element `k : ValuationSubring.archimedean K` has nonzero real part if and only if
`AsympEq (k : K) 1`. -/
theorem realPart_ne_zero_iff_asympEq_one {k : ValuationSubring.archimedean K} :
    realPart K k ≠ 0 ↔ AsympEq (k : K) 1 := by
  have hle1 : AsympLe (k : K) 1 :=
    asympLe_one_iff.mpr (isAtMostFinite_iff_mem_archimedean.mpr k.2)
  rw [Ne, realPart_eq_zero_iff_isInfinitesimal, ← asympLt_one_iff, asympLt_iff_not_asympLe,
    not_not, asympEq_iff]
  exact ⟨fun h ↦ ⟨hle1, h⟩, And.right⟩

/-- A nonnegative element `k : ValuationSubring.archimedean K` has positive real part if and only if
`AsympEq (k : K) 1`. -/
theorem realPart_pos_iff_asympEq_one {k : ValuationSubring.archimedean K} (hk : 0 ≤ (k : K)) :
    0 < realPart K k ↔ AsympEq (k : K) 1 := by
  rw [(realPart_nonneg hk).lt_iff_ne', realPart_ne_zero_iff_asympEq_one]

/-- For `0 ≤ a`, `0 < b`, and `hab : AsympLe a b`, the real part of `a / b` is positive if and only
if `AsympEq a b`. -/
theorem realPart_div_pos_iff_asympEq {a b : K} (ha : 0 ≤ a) (hb : 0 < b) (hab : AsympLe a b) :
    0 < realPart K ⟨a / b, div_mem_archimedean_of_asympLe hab⟩ ↔ AsympEq a b := by
  rw [realPart_pos_iff_asympEq_one (div_nonneg ha hb.le), asympEq_div_one_iff hb.ne']

end RealPart

/-! ### Real transition matrix, absorbing states, and vertex recurrence/transience -/

section RealTransitionMatrix

variable {V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The *real transition matrix* `π_U^b : V → V → ℝ` associated with an edge-weight map
`b : V → V → K` and subset `U : Set V`: inside `U` it takes `realPart K` of `normWeight b x y`, and
outside `U` it acts as the identity (absorbing boundary). -/
noncomputable def realTransMat (b : V → V → K) (U : Set V) (x y : V) : ℝ := by
  classical
  exact if x ∈ U then
    if hp : normWeight b x y ∈ ValuationSubring.archimedean K then
      realPart K ⟨normWeight b x y, hp⟩
    else 0
  else if x = y then 1 else 0

theorem realTransMat_def (b : V → V → K) (U : Set V) (x y : V) :
    realTransMat b U x y = (by
      classical
      exact if x ∈ U then
        if hp : normWeight b x y ∈ ValuationSubring.archimedean K then
          realPart K ⟨normWeight b x y, hp⟩
        else 0
      else if x = y then 1 else 0) := by rfl

/-- On `x ∈ U`, `realTransMat b U x y` is the real part of `normWeight b x y`. -/
theorem realTransMat_of_mem {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {U : Set V} {x : V} (hx : x ∈ U) (y : V) :
    realTransMat b U x y =
      realPart K ⟨normWeight b x y, normWeight_mem_archimedean hb hlf x y⟩ := by
  classical simp [realTransMat_def, hx, normWeight_mem_archimedean hb hlf x y]

/-- Outside `U`, every diagonal entry of `realTransMat b U` equals `1`. -/
@[simp] theorem realTransMat_of_notMem_self (b : V → V → K) {U : Set V} {x : V} (hx : x ∉ U) :
    realTransMat b U x x = 1 := by
  classical simp [realTransMat_def, hx]

/-- Outside `U`, every off-diagonal entry of `realTransMat b U` vanishes. -/
theorem realTransMat_of_notMem_of_ne (b : V → V → K) {U : Set V} {x y : V}
    (hx : x ∉ U) (hxy : x ≠ y) :
    realTransMat b U x y = 0 := by
  classical simp [realTransMat_def, hx, hxy]

/-- Every entry of `realTransMat b U` is nonnegative for a weighted graph `b`. -/
theorem realTransMat_nonneg {b : V → V → K} (hb : IsWeightedGraph b) (U : Set V) (x y : V) :
    0 ≤ realTransMat b U x y := by
  classical
  rw [realTransMat_def]
  split_ifs with hx hp hxy
  · exact realPart_nonneg (normWeight_nonneg hb x y)
  · exact le_rfl
  · exact zero_le_one
  · exact le_rfl

/-- Every entry of `realTransMat b U` is bounded above by `1` for a locally finite weighted graph
`b`. -/
theorem realTransMat_le_one {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (U : Set V) (x y : V) :
    realTransMat b U x y ≤ 1 := by
  classical
  by_cases hx : x ∈ U
  · rw [realTransMat_of_mem hb hlf hx y]
    exact realPart_le_one (normWeight_le_one hb hlf x y)
  · by_cases hxy : x = y
    · subst hxy; simp [hx]
    · rw [realTransMat_of_notMem_of_ne b hx hxy]; exact zero_le_one

/-- When `K = ℝ` and `x ∈ U`, `realTransMat b U x y` coincides with the classical normalized weight
`normWeight b x y`. -/
theorem realTransMat_real_of_mem (b : V → V → ℝ) {U : Set V} {x : V} (hx : x ∈ U) (y : V) :
    realTransMat b U x y = normWeight b x y := by
  classical
  have hp : normWeight b x y ∈ ValuationSubring.archimedean ℝ := by
    rw [(ValuationSubring.archimedean_eq_top_iff ℝ).mpr inferInstance]; trivial
  simp [realTransMat_def, hx, hp]

/-- When `K = ℝ` and `U = Set.univ`, `realTransMat b Set.univ` coincides everywhere with
`normWeight b`. -/
@[simp] theorem realTransMat_real_univ (b : V → V → ℝ) (x y : V) :
    realTransMat b Set.univ x y = normWeight b x y :=
  realTransMat_real_of_mem b (Set.mem_univ x) y

/-- Outgoing local finiteness of `realTransMat b U` for any locally finite weighted graph `b`. -/
theorem isLocallyFiniteTransMatrix_realTransMat {b : V → V → K}
    (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b) (U : Set V) :
    IsLocallyFiniteTransMatrix (realTransMat b U) := by
  refine isLocallyFiniteTransMatrix_iff.mpr fun x ↦ ?_
  by_cases hx : x ∈ U
  · refine (hlf.finite_adj x).subset fun y hy ↦ ?_
    dsimp at hy
    rw [realTransMat_of_mem hb hlf hx y] at hy
    have hp_ne : normWeight b x y ≠ 0 := fun h0 ↦
      hy (by rw [show (⟨normWeight b x y, _⟩ : ValuationSubring.archimedean K) = 0 from
        Subtype.ext h0, realPart_zero])
    exact (normWeight_pos_iff hb hlf).mp ((normWeight_nonneg hb x y).lt_of_ne' hp_ne)
  · refine (Set.finite_singleton x).subset fun y hy ↦ ?_
    by_contra hyx
    exact hy (realTransMat_of_notMem_of_ne b hx (Ne.symm hyx))

/-- Incoming local finiteness of `realTransMat b U`: for every `y : V`, the set of states `x` with
`realTransMat b U x y ≠ 0` is finite. -/
theorem finite_inNeighborhood_realTransMat {b : V → V → K}
    (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b) (U : Set V) (y : V) :
    {x : V | realTransMat b U x y ≠ 0}.Finite := by
  refine ((hlf.finite_adj y).insert y).subset fun x hx ↦ ?_
  dsimp at hx
  rcases eq_or_ne x y with rfl | hxy
  · exact Set.mem_insert _ _
  · refine Set.mem_insert_of_mem _ ?_
    have hxU : x ∈ U := by
      by_contra hxU; exact hx (realTransMat_of_notMem_of_ne b hxU hxy)
    rw [realTransMat_of_mem hb hlf hxU y] at hx
    have hp_ne : normWeight b x y ≠ 0 := fun h0 ↦
      hx (by rw [show (⟨normWeight b x y, _⟩ : ValuationSubring.archimedean K) = 0 from
        Subtype.ext h0, realPart_zero])
    exact ((normWeight_pos_iff hb hlf).mp ((normWeight_nonneg hb x y).lt_of_ne' hp_ne)).symm hb

/-- On `x ∈ U`, the diagonal entry `realTransMat b U x x` vanishes. -/
theorem realTransMat_diag_of_mem {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {U : Set V} {x : V} (hx : x ∈ U) :
    realTransMat b U x x = 0 := by
  rw [realTransMat_of_mem hb hlf hx x]
  have h0 : (⟨normWeight b x x, normWeight_mem_archimedean hb hlf x x⟩ :
      ValuationSubring.archimedean K) = 0 := Subtype.ext (normWeight_diag_eq_zero hb x)
  rw [h0, realPart_zero]

/-- On a nontrivial connected locally finite weighted graph `b`, `realTransMat b U` is a
row-stochastic transition matrix for every `U : Set V`. -/
theorem isTransitionMatrix_realTransMat [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) (U : Set V) :
    IsTransitionMatrix (realTransMat b U) := by
  refine isTransitionMatrix_iff.mpr ⟨realTransMat_nonneg hg.isWeighted U, fun x ↦ ?_⟩
  by_cases hx : x ∈ U
  · let S := (hg.isLocallyFinite.finite_adj x).toFinset
    have hzero : ∀ y ∉ S, realTransMat b U x y = 0 := fun y hyS ↦ by
      have hadj : ¬ GraphAdj b x y := fun h ↦
        hyS ((hg.isLocallyFinite.finite_adj x).mem_toFinset.mpr h)
      rw [graphAdj_iff] at hadj
      have hb0 : b x y = 0 := le_antisymm (not_lt.mp hadj) (hg.isWeighted.nonneg x y)
      have hp0 : normWeight b x y = 0 := by rw [normWeight_def, hb0, zero_div]
      rw [realTransMat_of_mem hg.isWeighted hg.isLocallyFinite hx y]
      have hsub0 : (⟨normWeight b x y,
          normWeight_mem_archimedean hg.isWeighted hg.isLocallyFinite x y⟩ :
          ValuationSubring.archimedean K) = 0 := Subtype.ext hp0
      rw [hsub0, realPart_zero]
    refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
    rw [tsum_eq_sum hzero]
    let f : V → ValuationSubring.archimedean K := fun y ↦
      ⟨normWeight b x y, normWeight_mem_archimedean hg.isWeighted hg.isLocallyFinite x y⟩
    have hterm : ∀ y ∈ S, realTransMat b U x y = realPart K (f y) := fun y _ ↦
      realTransMat_of_mem hg.isWeighted hg.isLocallyFinite hx y
    rw [Finset.sum_congr rfl hterm, ← realPart_sum]
    have hsum1 : ∑ y ∈ S, f y = 1 := by
      apply Subtype.ext
      push_cast
      have hsupp : Function.support (normWeight b x) ⊆ (S : Set V) := fun y hy ↦ by
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        exact (normWeight_pos_iff hg.isWeighted hg.isLocallyFinite).mp
          ((normWeight_nonneg hg.isWeighted x y).lt_of_ne' hy)
      rw [← finsum_eq_sum_of_support_subset _ hsupp, finsum_normWeight_eq_one hg x]
    rw [hsum1, realPart_one]
  · classical
    have hhas : HasSum (realTransMat b U x) 1 := by
      convert hasSum_ite_eq x (1 : ℝ) using 1
      funext y
      by_cases hxy : x = y
      · subst hxy; simp [hx]
      · simp [realTransMat_of_notMem_of_ne b hx hxy, hxy, eq_comm]
    exact ⟨hhas.summable, hhas.tsum_eq⟩

/-- The absorbing states of `realTransMat b U` are precisely the vertices in `V \ U`. -/
theorem isAbsorbingState_realTransMat_iff [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) (U : Set V) (x : V) :
    IsAbsorbingState (realTransMat b U) x ↔ x ∉ U := by
  rw [(isTransitionMatrix_realTransMat hg U).isAbsorbingState_iff_eq_one]
  by_cases hx : x ∈ U
  · simp [realTransMat_diag_of_mem hg.isWeighted hg.isLocallyFinite hx, hx]
  · simp [hx]

/-- Every self-loop of `realTransMat b U` occurs at an absorbing state. -/
theorem hasNoNonAbsorbingLoops_realTransMat [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) (U : Set V) :
    HasNoNonAbsorbingLoops (realTransMat b U) := by
  refine (isTransitionMatrix_realTransMat hg U).hasNoNonAbsorbingLoops_iff_isAbsorbingState.mpr
    fun x ↦ ?_
  rw [isAbsorbingState_realTransMat_iff hg U x, adjStep_iff]
  by_cases hx : x ∈ U
  · simp [realTransMat_diag_of_mem hg.isWeighted hg.isLocallyFinite hx, hx]
  · simp [hx]

/-- A vertex `x` is *recurrent* with respect to `U` in `b` if `x` is a recurrent state of the real
transition matrix `realTransMat b U`. -/
def IsRecurrentVertex (b : V → V → K) (U : Set V) (x : V) : Prop :=
  IsRecurrentState (realTransMat b U) x
theorem isRecurrentVertex_def (b : V → V → K) (U : Set V) (x : V) :
    IsRecurrentVertex b U x = IsRecurrentState (realTransMat b U) x := by rfl
@[simp, grind =] theorem isRecurrentVertex_iff {b : V → V → K} {U : Set V} {x : V} :
    IsRecurrentVertex b U x ↔ IsRecurrentState (realTransMat b U) x := .rfl

/-- A vertex `x` is *transient* with respect to `U` in `b` if `x` is a transient state of the real
transition matrix `realTransMat b U`. -/
def IsTransientVertex (b : V → V → K) (U : Set V) (x : V) : Prop :=
  IsTransientState (realTransMat b U) x
theorem isTransientVertex_def (b : V → V → K) (U : Set V) (x : V) :
    IsTransientVertex b U x = IsTransientState (realTransMat b U) x := by rfl
@[simp, grind =] theorem isTransientVertex_iff {b : V → V → K} {U : Set V} {x : V} :
    IsTransientVertex b U x ↔ IsTransientState (realTransMat b U) x := .rfl
theorem isTransientVertex_iff_not_isRecurrentVertex {b : V → V → K} {U : Set V} {x : V} :
    IsTransientVertex b U x ↔ ¬ IsRecurrentVertex b U x := isTransientState_iff

/-! ### `n`-step standard-part power identity and asymptotic transition/reachability criteria -/

/-- Outside `U`, `transMatPow (realTransMat b U) n x x = 1` for every `n : ℕ`. -/
theorem transMatPow_realTransMat_of_notMem_self (b : V → V → K) {U : Set V} {x : V}
    (hx : x ∉ U) (n : ℕ) : transMatPow (realTransMat b U) n x x = 1 := by
  induction n with
  | zero => exact transMatPow_zero_self _ x
  | succ n ih =>
    rw [transMatPow_succ, tsum_eq_single x (fun z hzx ↦ by
      rw [realTransMat_of_notMem_of_ne b hx (Ne.symm hzx), zero_mul])]
    rw [realTransMat_of_notMem_self b hx, ih, mul_one]

/-- Outside `U`, `transMatPow (realTransMat b U) n x y = 0` for every `y ≠ x` and `n : ℕ`. -/
theorem transMatPow_realTransMat_of_notMem_of_ne (b : V → V → K) {U : Set V} {x y : V}
    (hx : x ∉ U) (hxy : x ≠ y) (n : ℕ) : transMatPow (realTransMat b U) n x y = 0 := by
  induction n with
  | zero => exact transMatPow_zero_of_ne _ hxy
  | succ n ih =>
    rw [transMatPow_succ, tsum_eq_single x (fun z hzx ↦ by
      rw [realTransMat_of_notMem_of_ne b hx (Ne.symm hzx), zero_mul])]
    rw [realTransMat_of_notMem_self b hx, ih, mul_zero]

/-- Complete `n`-step power formula outside `U` without any nontriviality assumption on `V`. -/
theorem transMatPow_realTransMat_of_notMem (b : V → V → K) {U : Set V} {x : V}
    (hx : x ∉ U) (n : ℕ) (y : V) :
    transMatPow (realTransMat b U) n x x = 1 ∧
      (x ≠ y → transMatPow (realTransMat b U) n x y = 0) :=
  ⟨transMatPow_realTransMat_of_notMem_self b hx n,
   fun hxy ↦ transMatPow_realTransMat_of_notMem_of_ne b hx hxy n⟩

/-- For all `x, y : U` and `n : ℕ`, the `n`-step real transition matrix power
`transMatPow (realTransMat b U) n x y` equals the real part of the `n`-step restricted operator
entry `restrictNormWeightPow b U n x y`. -/
theorem transMatPow_realTransMat_eq_realPart {b : V → V → K}
    (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b) (U : Set V) (n : ℕ) (x y : U) :
    transMatPow (realTransMat b U) n x y =
      realPart K ⟨restrictNormWeightPow b U n x y,
        restrictNormWeightPow_mem_archimedean hb hlf U n x y⟩ := by
  classical
  induction n generalizing x with
  | zero =>
    rcases eq_or_ne x y with rfl | hne
    · rw [transMatPow_zero_self]
      have h1 : (⟨restrictNormWeightPow b U 0 x x,
          restrictNormWeightPow_mem_archimedean hb hlf U 0 x x⟩ :
          ValuationSubring.archimedean K) = 1 :=
        Subtype.ext (restrictNormWeightPow_zero_self b U x)
      rw [h1, realPart_one]
    · have hneV : (x : V) ≠ (y : V) := fun h ↦ hne (Subtype.ext h)
      rw [transMatPow_zero_of_ne _ hneV]
      have h0 : (⟨restrictNormWeightPow b U 0 x y,
          restrictNormWeightPow_mem_archimedean hb hlf U 0 x y⟩ :
          ValuationSubring.archimedean K) = 0 :=
        Subtype.ext (restrictNormWeightPow_zero_of_ne b U hne)
      rw [h0, realPart_zero]
  | succ n ih =>
    have hfinU : {z : U | normWeight b x z ≠ 0}.Finite :=
      (hasFiniteSupport_normWeight hb hlf x).preimage Subtype.coe_injective.injOn
    let S : Finset U := hfinU.toFinset
    let SV : Finset V := S.map ⟨Subtype.val, Subtype.coe_injective⟩
    have hzeroV : ∀ z ∉ SV,
        realTransMat b U x z * transMatPow (realTransMat b U) n z y = 0 := fun z hzSV ↦ by
      by_cases hzU : z ∈ U
      · have hzS : (⟨z, hzU⟩ : U) ∉ S := fun hm ↦
          hzSV (Finset.mem_map.mpr ⟨⟨z, hzU⟩, hm, rfl⟩)
        have hp0 : normWeight b x z = 0 := by
          by_contra hp; exact hzS (hfinU.mem_toFinset.mpr hp)
        rw [realTransMat_of_mem hb hlf x.2 z]
        have hsub0 : (⟨normWeight b x z, normWeight_mem_archimedean hb hlf x z⟩ :
            ValuationSubring.archimedean K) = 0 := Subtype.ext hp0
        rw [hsub0, realPart_zero, zero_mul]
      · have hzy : z ≠ (y : V) := fun h ↦ hzU (h ▸ y.2)
        rw [transMatPow_realTransMat_of_notMem_of_ne b hzU hzy n, mul_zero]
    rw [transMatPow_succ, tsum_eq_sum hzeroV, Finset.sum_map]
    dsimp only [Function.Embedding.coeFn_mk]
    let g : U → ValuationSubring.archimedean K := fun z ↦
      ⟨normWeight b x z, normWeight_mem_archimedean hb hlf x z⟩ *
        ⟨restrictNormWeightPow b U n z y,
          restrictNormWeightPow_mem_archimedean hb hlf U n z y⟩
    have hterm : ∀ z ∈ S,
        realTransMat b U x z * transMatPow (realTransMat b U) n z y = realPart K (g z) :=
      fun z _ ↦ by rw [realTransMat_of_mem hb hlf x.2 z, ih z, realPart_mul]
    rw [Finset.sum_congr rfl hterm, ← realPart_sum]
    congr 1
    apply Subtype.ext
    push_cast
    rw [restrictNormWeightPow_succ]
    exact (finsum_eq_sum_of_support_subset _ fun z hz ↦
      hfinU.mem_toFinset.mpr (left_ne_zero_of_mul hz)).symm

/-- One-step positivity characterization for `realTransMat b U`: `0 < realTransMat b U x y` holds if
and only if either `x ∉ U ∧ x = y` or `x ∈ U ∧ AsympEq (normWeight b x y) 1`. -/
theorem realTransMat_pos_iff {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {U : Set V} {x y : V} :
    0 < realTransMat b U x y ↔
      (x ∉ U ∧ x = y) ∨ (x ∈ U ∧ AsympEq (normWeight b x y) 1) := by
  by_cases hx : x ∈ U
  · rw [realTransMat_of_mem hb hlf hx y, realPart_pos_iff_asympEq_one (normWeight_nonneg hb x y)]
    simp [hx]
  · by_cases hxy : x = y
    · subst hxy; simp [hx]
    · simp [realTransMat_of_notMem_of_ne b hx hxy, hx, hxy]

/-- One-step directed-edge characterization for `AdjStep (realTransMat b U) x y`. -/
theorem adjStep_realTransMat_iff {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {U : Set V} {x y : V} :
    AdjStep (realTransMat b U) x y ↔
      (x ∉ U ∧ x = y) ∨ (x ∈ U ∧ AsympEq (normWeight b x y) 1) := by
  rw [adjStep_iff, ← (realTransMat_nonneg hb U x y).lt_iff_ne', realTransMat_pos_iff hb hlf]

/-- For `x, y ∈ U`, `0 < realTransMat b U x y` holds if and only if
`AsympEq (restrictNormWeightPow b U 1 ⟨x, hx⟩ ⟨y, hy⟩) 1`. -/
theorem realTransMat_pos_iff_restrictNormWeightPow {b : V → V → K}
    (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b)
    {U : Set V} {x y : V} (hx : x ∈ U) (hy : y ∈ U) :
    0 < realTransMat b U x y ↔
      AsympEq (restrictNormWeightPow b U 1 ⟨x, hx⟩ ⟨y, hy⟩) 1 := by
  rw [realTransMat_pos_iff hb hlf, restrictNormWeightPow_one]
  simp [hx]

/-- Whenever `x ≠ y` and `AsympLt (b x y) (vertexWeight b x)`, the real transition probability
`realTransMat b U x y` vanishes. -/
theorem realTransMat_eq_zero_of_asympLt {b : V → V → K} {U : Set V} {x y : V}
    (hxy : x ≠ y) (h : AsympLt (b x y) (vertexWeight b x)) :
    realTransMat b U x y = 0 := by
  classical
  by_cases hx : x ∈ U
  · have hp : normWeight b x y ∈ ValuationSubring.archimedean K := by
      rw [normWeight_def]
      exact div_mem_archimedean_of_asympLe h.asympLe
    have hbw_pos : 0 < |vertexWeight b x| := abs_pos.mpr h.ne_zero_right
    have hinf : IsInfinitesimal (normWeight b x y) := by
      refine isInfinitesimal_iff_forall_rat_pos.mpr fun q hq ↦ ?_
      rw [normWeight_def, abs_div]
      exact (div_lt_iff₀ hbw_pos).mpr (asympLt_iff.mp h q hq)
    simp only [realTransMat_def, hx, hp, ↓reduceIte, ↓reduceDIte]
    exact realPart_of_isInfinitesimal (k := ⟨normWeight b x y, hp⟩) hinf
  · exact realTransMat_of_notMem_of_ne b hx hxy

private theorem transMatPow_realTransMat_nonneg {b : V → V → K} (hb : IsWeightedGraph b)
    (U : Set V) : ∀ (n : ℕ) (x y : V), 0 ≤ transMatPow (realTransMat b U) n x y
  | 0, x, y => by rw [transMatPow_zero]; split_ifs <;> norm_num
  | n + 1, x, y => by
    rw [transMatPow_succ]
    exact tsum_nonneg fun z ↦
      mul_nonneg (realTransMat_nonneg hb U x z) (transMatPow_realTransMat_nonneg hb U n z y)

/-- Reachability for `realTransMat b U` is equivalent to positivity of some `n`-step power
`0 < transMatPow (realTransMat b U) n x y`, without requiring `[Nontrivial V]` or connectivity. -/
theorem reaches_realTransMat_iff_exists_transMatPow_pos {b : V → V → K}
    (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b) {U : Set V} {x y : V} :
    Reaches (realTransMat b U) x y ↔
      ∃ n : ℕ, 0 < transMatPow (realTransMat b U) n x y := by
  have hlfπ := isLocallyFiniteTransMatrix_realTransMat hb hlf U
  constructor
  · intro h
    rw [reaches_iff] at h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, by simp⟩
    | @head a c hab _ ih =>
      obtain ⟨n, hn⟩ := ih
      have hac : 0 < realTransMat b U a c :=
        (realTransMat_nonneg hb U a c).lt_of_ne' (adjStep_iff.mp hab)
      have hfin : {z : V |
          realTransMat b U a z * transMatPow (realTransMat b U) n z y ≠ 0}.Finite :=
        (isLocallyFiniteTransMatrix_iff.mp hlfπ a).subset fun z hz ↦ left_ne_zero_of_mul hz
      have hsum : Summable (fun z ↦
          realTransMat b U a z * transMatPow (realTransMat b U) n z y) :=
        summable_of_ne_finset_zero fun z hz ↦
          not_imp_comm.mp (fun h ↦ hfin.mem_toFinset.mpr h) hz
      refine ⟨n + 1, ?_⟩
      rw [transMatPow_succ]
      exact (mul_pos hac hn).trans_le (hsum.le_tsum c fun z _ ↦
        mul_nonneg (realTransMat_nonneg hb U a z) (transMatPow_realTransMat_nonneg hb U n z y))
  · rintro ⟨n, hn⟩
    induction n generalizing x with
    | zero =>
      by_cases hxy : x = y
      · exact hxy ▸ Reaches.refl x
      · rw [transMatPow_zero_of_ne _ hxy] at hn; exact (lt_irrefl 0 hn).elim
    | succ n ih =>
      rw [transMatPow_succ] at hn
      have hex : ∃ z, realTransMat b U x z * transMatPow (realTransMat b U) n z y ≠ 0 := by
        by_contra h0; push Not at h0; simp [h0] at hn
      obtain ⟨z, hz⟩ := hex
      exact (AdjStep.reaches (adjStep_iff.mpr (left_ne_zero_of_mul hz))).trans
        (ih ((transMatPow_realTransMat_nonneg hb U n z y).lt_of_ne' (right_ne_zero_of_mul hz)))

/-- Multi-step reachability characterization in `U`: for `x, y ∈ U`,
`Reaches (realTransMat b U) x y` holds if and only if
`AsympEq (restrictNormWeightPow b U n ⟨x, hx⟩ ⟨y, hy⟩) 1` for some `n : ℕ`. -/
theorem reaches_realTransMat_iff_exists_asympEq {b : V → V → K}
    (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b)
    {U : Set V} {x y : V} (hx : x ∈ U) (hy : y ∈ U) :
    Reaches (realTransMat b U) x y ↔
      ∃ n : ℕ, AsympEq (restrictNormWeightPow b U n ⟨x, hx⟩ ⟨y, hy⟩) 1 := by
  rw [reaches_realTransMat_iff_exists_transMatPow_pos hb hlf]
  refine exists_congr fun n ↦ ?_
  rw [transMatPow_realTransMat_eq_realPart hb hlf U n ⟨x, hx⟩ ⟨y, hy⟩,
    realPart_pos_iff_asympEq_one (restrictNormWeightPow_nonneg hb U n ⟨x, hx⟩ ⟨y, hy⟩)]

end RealTransitionMatrix

end Papers.arxiv_2406_17344

end
