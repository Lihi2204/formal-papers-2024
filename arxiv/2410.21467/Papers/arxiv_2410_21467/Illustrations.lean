module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo Ivan Angulo Olivares, Burak Kocuk,
   Diego Moran Ramirez, "Generator Subadditive Functions for Mixed-Integer Programs",
   arXiv:2410.21467, https://arxiv.org/abs/2410.21467, DOI:
   https://doi.org/10.1007/s11590-025-02211-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21467.BlockAndOrbitDuality
public import PaperLib.Optimization.Conic.Duality
public import PaperLib.Optimization.Conic.SecondOrderCone

/-!
# Structural Illustrations and Clustering Block-Conic-MIP Formulation (Sections 4.2–4.3)

Formalization of Sections 4.2 and 4.3 of *Generator Subadditive Functions for Mixed-Integer
Programs* (`main.tex`, `arXiv:2410.21467`), proved unconditionally
under standard Lean axioms:
- **Section 4.2.1**:
  integer fibers `intFiber`, fiber union `sliceLe_eq_biUnion_intFiber`, disjunctive conic hull
  `disjunctiveConicHull_eq_convexHull_sliceLe`, and literal-statement counterexample
  `erratum_disjunctive_integrality_counterexample`.
- **Section 4.2.2**: `IsPackingConicSet`, `packingConicSet`,
  `packing_omegaLe_eq_nonneg`, and Proposition 9 (`isBounded_packingConicSet_iff`).
- **Section 4.3**:
  1. Original Euclidean clustering problem (`clusteringOrigProblemFeasible`,
     `clusteringOrigProblemObj`, `clusteringOrigProblemOptVal`) (`main.tex:1440`).
  2. Big-M formulation without `δ ≥ 0` (`clusteringBigMUnconstrainedFeasible`,
     `clusteringBigMObj`) and strict-improvement negative-objective counterexample
     `erratum_clustering_unconstrained_delta_counterexample` (objective `-1 < 0`).
  3. Repaired big-M (`0 ≤ δ_ι^q`, `clusteringBigMFeasible`, `clusteringBigMOptVal`) and
     lifted block-SOCP formulations (`clusteringBlockFeasible`, `clusteringBlockObj`,
     `clusteringBlockOptVal`), optimal-value equivalence (`clusteringBigMOptVal_eq_origOptVal`,
     `clusteringBlockOptVal_eq_bigMOptVal`, `clusteringBlockOptVal_eq_origOptVal`), and complete
     instantiation in `BlockAndOrbitDuality` (`clusteringBlockCone`, `packClusteringBlock`,
     `clusteringBlockA`, `clusteringBlockG`, `clusteringBlockB`, `clusteringBlockC`,
     `clusteringBlockD`, `unpackClusteringBlock`, `clusteringBlock_mem_blockMonoid_and_obj`,
     `clusteringBlock_blockPrimalFeasible_iff`, `clusteringBlock_blockPrimalOptVal_eq`).

## Formalization Notes

1. In Section 4.2.1 (`main.tex:1371`), the printed disjunctive hull writes `(x, y) ∈ K ∩ (ℤ^{n₁} ×
   ℝ^{n₂})` on the outer set, excluding fractional convex combinations such as `x = 1/2`
   (`erratum_disjunctive_integrality_counterexample`).
2. In Section 4.3 (`\label{eq:reformulation}`, `main.tex:1444-1474`),
   the printed reformulations omit nonnegativity `0 ≤ δ_ι^q`; without it, unassigned pairs with
   `ζ_ι^q = 0` and `χ^q = ξ_ι` can take negative `δ_ι^q = -M`
   (`erratum_clustering_unconstrained_delta_counterexample`). Adding `0 ≤ δ_ι^q` restores exact
   optimal-value equivalence with the original clustering problem `main.tex:1440`.
-/

@[expose] public section

namespace Papers.arxiv_2410_21467

open Filter Matrix
open scoped Topology

/-! ### 1. Conic sets with finitely many integer fibers (Section 4.2.1) -/
section FinitelyManyFibers
/-- Integer fiber `M^≤(b, u) = { (x, y) ∈ M^≤(b) | x = u }` at `u : Fin n₁ → ℤ`. -/
def intFiber {m n₁ n₂ : ℕ} (K : ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ + n₂))))
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (u : Fin n₁ → ℤ) : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ)) :=
  { p ∈ sliceLe A G (conicMixedIntMonoid K) b | p.1 = u }

@[simp, grind =] lemma mem_intFiber_iff {m n₁ n₂ : ℕ}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ + n₂)))}
    {A : Matrix (Fin m) (Fin n₁) ℝ} {G : Matrix (Fin m) (Fin n₂) ℝ}
    {b : Fin m → ℝ} {u : Fin n₁ → ℤ} {p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)} :
    p ∈ intFiber K A G b u ↔ p ∈ sliceLe A G (conicMixedIntMonoid K) b ∧ p.1 = u := .rfl

/-- Decomposition of `M^≤(b)` into the union of its integer fibers over a finite cover `U`. -/
theorem sliceLe_eq_biUnion_intFiber {m n₁ n₂ : ℕ}
    (K : ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ + n₂))))
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (U : Finset (Fin n₁ → ℤ))
    (hU : ∀ p ∈ sliceLe A G (conicMixedIntMonoid K) b, p.1 ∈ U) :
    sliceLe A G (conicMixedIntMonoid K) b = ⋃ u ∈ U, intFiber K A G b u := by
  ext p; simp only [Set.mem_iUnion, mem_intFiber_iff]
  exact ⟨fun hp ↦ ⟨p.1, hU p hp, hp, rfl⟩, fun ⟨_, _, hp, _⟩ ↦ hp⟩

/-- Disjunctive conic hull representation for a conic
mixed-integer set with finitely many integer fibers over independent fiber cone dimensions `k u`
and auxiliary variable dimensions `n₃ u`. -/
theorem disjunctiveConicHull_eq_convexHull_sliceLe {m n₁ n₂ : ℕ}
    (K : ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ + n₂))))
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (U : Finset (Fin n₁ → ℤ))
    (hU : ∀ u : Fin n₁ → ℤ, u ∈ U ↔ ∃ p ∈ sliceLe A G (conicMixedIntMonoid K) b, p.1 = u)
    (k n₃ : (Fin n₁ → ℤ) → ℕ)
    (C : ∀ u : Fin n₁ → ℤ, ProperCone ℝ (EuclideanSpace ℝ (Fin (k u))))
    (Pi : ∀ u : Fin n₁ → ℤ, Matrix (Fin (k u)) (Fin n₁) ℝ)
    (Phi : ∀ u : Fin n₁ → ℤ, Matrix (Fin (k u)) (Fin n₂) ℝ)
    (Psi : ∀ u : Fin n₁ → ℤ, Matrix (Fin (k u)) (Fin (n₃ u)) ℝ)
    (pi : ∀ u : Fin n₁ → ℤ, Fin (k u) → ℝ)
    (hfiber : ∀ u ∈ U, embedPoint '' intFiber K A G b u =
      { z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) | ∃ w : Fin (n₃ u) → ℝ,
        conicGe (C u) (toEucl (Pi u *ᵥ z.1 + Phi u *ᵥ z.2 + Psi u *ᵥ w)) (toEucl (pi u)) }) :
    convexHull ℝ (embedPoint '' sliceLe A G (conicMixedIntMonoid K) b) =
      { z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) |
        joinEucl z.1 z.2 ∈ K ∧
        ∃ (x : (Fin n₁ → ℤ) → (Fin n₁ → ℝ)) (y : (Fin n₁ → ℤ) → (Fin n₂ → ℝ))
          (w : ∀ u : Fin n₁ → ℤ, Fin (n₃ u) → ℝ) (lam : (Fin n₁ → ℤ) → ℝ),
          (∀ u ∈ U, 0 ≤ lam u ∧
            conicGe (C u) (toEucl (Pi u *ᵥ x u + Phi u *ᵥ y u + Psi u *ᵥ w u))
              (toEucl (lam u • pi u)) ∧ x u = lam u • intVec u) ∧
          z.1 = ∑ u ∈ U, x u ∧ z.2 = ∑ u ∈ U, y u ∧ (1 : ℝ) = ∑ u ∈ U, lam u } := by
  classical
  let S : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
    embedPoint '' sliceLe A G (conicMixedIntMonoid K) b
  let D : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
    { z | joinEucl z.1 z.2 ∈ K ∧
      ∃ (x : (Fin n₁ → ℤ) → (Fin n₁ → ℝ)) (y : (Fin n₁ → ℤ) → (Fin n₂ → ℝ))
        (w : ∀ u : Fin n₁ → ℤ, Fin (n₃ u) → ℝ) (lam : (Fin n₁ → ℤ) → ℝ),
        (∀ u ∈ U, 0 ≤ lam u ∧
          conicGe (C u) (toEucl (Pi u *ᵥ x u + Phi u *ᵥ y u + Psi u *ᵥ w u))
            (toEucl (lam u • pi u)) ∧ x u = lam u • intVec u) ∧
        z.1 = ∑ u ∈ U, x u ∧ z.2 = ∑ u ∈ U, y u ∧ (1 : ℝ) = ∑ u ∈ U, lam u }
  change convexHull ℝ S = D
  refine le_antisymm (convexHull_min ?_ ?_) ?_
  · rintro z ⟨p, hp, rfl⟩
    have hu₀ : p.1 ∈ U := (hU p.1).mpr ⟨p, hp, rfl⟩
    have hpK : joinEucl (intVec p.1) p.2 ∈ K := mem_conicMixedIntMonoid_iff.mp hp.1
    have hmem_fib : embedPoint p ∈ embedPoint '' intFiber K A G b p.1 := ⟨p, ⟨hp, rfl⟩, rfl⟩
    rw [hfiber p.1 hu₀] at hmem_fib; obtain ⟨w₀, hw₀⟩ := hmem_fib; rw [embedPoint_def] at hw₀ ⊢
    refine ⟨hpK, fun u ↦ if u = p.1 then intVec p.1 else 0, fun u ↦ if u = p.1 then p.2 else 0,
      fun u ↦ if h : u = p.1 then h ▸ w₀ else 0, fun u ↦ if u = p.1 then 1 else 0, fun u _ ↦ ?_,
      by simp only [Finset.sum_ite_eq', hu₀, ↓reduceIte],
      by simp only [Finset.sum_ite_eq', hu₀, ↓reduceIte],
      by simp only [Finset.sum_ite_eq', hu₀, ↓reduceIte]⟩
    by_cases hup : u = p.1
    · subst hup; simp only [↓reduceIte, ↓reduceDIte, zero_le_one, true_and]
      exact ⟨by simpa using hw₀, (one_smul ℝ _).symm⟩
    · simp only [hup, ↓reduceIte, ↓reduceDIte, le_rfl, mulVec_zero, add_zero, zero_smul,
        true_and, and_true]; exact conicGe_refl _ _
  · rintro z₁ ⟨hz₁K, x₁, y₁, w₁, lam₁, h₁, hx₁, hy₁, hlam₁⟩
      z₂ ⟨hz₂K, x₂, y₂, w₂, lam₂, h₂, hx₂, hy₂, hlam₂⟩ a b' ha hb' hab
    refine ⟨?_, fun u ↦ a • x₁ u + b' • x₂ u, fun u ↦ a • y₁ u + b' • y₂ u,
      fun u ↦ a • w₁ u + b' • w₂ u, fun u ↦ a * lam₁ u + b' * lam₂ u, fun u hu ↦ ?_,
      by simp only [Prod.fst_add, Prod.smul_fst, Finset.sum_add_distrib, ← Finset.smul_sum,
        ← hx₁, ← hx₂],
      by simp only [Prod.snd_add, Prod.smul_snd, Finset.sum_add_distrib, ← Finset.smul_sum,
        ← hy₁, ← hy₂],
      by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← hlam₁, ← hlam₂, mul_one, hab]⟩
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
      rw [joinEucl_add, joinEucl_smul, joinEucl_smul]; exact K.convex hz₁K hz₂K ha hb' hab
    · obtain ⟨hlam1_nn, hc1, hx1_eq⟩ := h₁ u hu; obtain ⟨hlam2_nn, hc2, hx2_eq⟩ := h₂ u hu
      dsimp only
      refine ⟨add_nonneg (mul_nonneg ha hlam1_nn) (mul_nonneg hb' hlam2_nn), ?_,
        by rw [hx1_eq, hx2_eq]; module⟩
      rw [conicGe_iff] at hc1 hc2 ⊢
      have hlin : toEucl (Pi u *ᵥ (a • x₁ u + b' • x₂ u) + Phi u *ᵥ (a • y₁ u + b' • y₂ u) +
            Psi u *ᵥ (a • w₁ u + b' • w₂ u)) -
          toEucl ((a * lam₁ u + b' * lam₂ u) • pi u) =
          a • (toEucl (Pi u *ᵥ x₁ u + Phi u *ᵥ y₁ u + Psi u *ᵥ w₁ u) - toEucl (lam₁ u • pi u)) +
          b' • (toEucl (Pi u *ᵥ x₂ u + Phi u *ᵥ y₂ u + Psi u *ᵥ w₂ u) -
            toEucl (lam₂ u • pi u)) := by
        simp only [mulVec_add, mulVec_smul, add_smul, mul_smul, toEucl_add, toEucl_smul]; module
      rw [hlin]; exact (C u).add_mem ((C u).smul_mem hc1 ha) ((C u).smul_mem hc2 hb')
  · rintro z ⟨_, x, y, w, lam, hU_all, hx_sum, hy_sum, hlam_sum⟩
    let Upos : Finset (Fin n₁ → ℤ) := U.filter (fun u ↦ 0 < lam u)
    let Uzero : Finset (Fin n₁ → ℤ) := U.filter (fun u ↦ lam u = 0)
    have hU_part : U = Upos ∪ Uzero := by
      ext u; simp only [Upos, Uzero, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hu ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      rcases eq_or_lt_of_le (hU_all u hu).1 with h0 | hpos
      · exact Or.inr ⟨hu, h0.symm⟩
      · exact Or.inl ⟨hu, hpos⟩
    have hU_disj : Disjoint Upos Uzero := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      linarith [(Finset.mem_filter.mp hu1).2, (Finset.mem_filter.mp hu2).2]
    have hlam_pos_sum : ∑ u ∈ Upos, lam u = 1 := by
      have hsum := hlam_sum.symm; rw [hU_part, Finset.sum_union hU_disj] at hsum
      have hzero_sum : ∑ u ∈ Uzero, lam u = 0 :=
        Finset.sum_eq_zero fun u hu ↦ (Finset.mem_filter.mp hu).2
      linarith
    have hUpos_ne : Upos.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hlam_pos_sum
    obtain ⟨ustar, hustar_pos⟩ := hUpos_ne
    have hrec_zero : ∀ u ∈ Uzero, G *ᵥ y u ≤ 0 ∧ joinEucl (0 : Fin n₁ → ℝ) (y u) ∈ K := by
      intro u hu; have huU := (Finset.mem_filter.mp hu).1; have hlam0 := (Finset.mem_filter.mp hu).2
      obtain ⟨_, hc, hx0⟩ := hU_all u huU; rw [hlam0, zero_smul] at hc hx0
      rw [conicGe_iff, toEucl_zero, sub_zero, hx0, mulVec_zero, zero_add] at hc
      obtain ⟨p₀, hp₀_slice, hp₀_fst⟩ := (hU u).mp huU
      have hp₀_fib : p₀ ∈ intFiber K A G b u := ⟨hp₀_slice, hp₀_fst⟩
      have hp₀_mem_fib : embedPoint p₀ ∈ embedPoint '' intFiber K A G b u := ⟨p₀, hp₀_fib, rfl⟩
      rw [hfiber u huU] at hp₀_mem_fib; obtain ⟨w₀, hw₀⟩ := hp₀_mem_fib
      rw [conicGe_iff] at hw₀
      have hray_fib : ∀ t : ℝ, 0 < t → ∃ q ∈ intFiber K A G b u,
          embedPoint q = (intVec u, p₀.2 + t • y u) := by
        intro t ht
        have hmem_fib : (intVec u, p₀.2 + t • y u) ∈
            { z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) | ∃ w' : Fin (n₃ u) → ℝ,
              conicGe (C u) (toEucl (Pi u *ᵥ z.1 + Phi u *ᵥ z.2 + Psi u *ᵥ w'))
                (toEucl (pi u)) } := by
          refine ⟨w₀ + t • w u, ?_⟩
          have hp₀_int : (embedPoint p₀).1 = intVec u := by
            rw [embedPoint_apply, hp₀_fst]
          have hlin : toEucl (Pi u *ᵥ intVec u + Phi u *ᵥ (p₀.2 + t • y u) +
                Psi u *ᵥ (w₀ + t • w u)) - toEucl (pi u) =
              (toEucl (Pi u *ᵥ (embedPoint p₀).1 + Phi u *ᵥ (embedPoint p₀).2 + Psi u *ᵥ w₀) -
                toEucl (pi u)) + t • toEucl (Phi u *ᵥ y u + Psi u *ᵥ w u) := by
            rw [hp₀_int, embedPoint_def]
            simp only [mulVec_add, mulVec_smul, toEucl_add, toEucl_smul]; module
          rw [conicGe_iff, hlin]
          exact (C u).add_mem hw₀ ((C u).smul_mem hc ht.le)
        rw [← hfiber u huU] at hmem_fib
        exact hmem_fib
      have hG_le : G *ᵥ y u ≤ 0 := by
        intro i; refine le_of_not_gt fun hpos ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_gt ((b i - (A *ᵥ intVec u + G *ᵥ p₀.2) i) / (G *ᵥ y u) i)
        set t : ℝ := max (n : ℝ) 1
        have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        obtain ⟨q, ⟨hq_slice, hq_fst⟩, hq_eq⟩ := hray_fib t ht
        have hq_snd : q.2 = p₀.2 + t • y u := by
          simpa [embedPoint_def] using congrArg Prod.snd hq_eq
        have hq_le := hq_slice.2 i
        rw [constraintMap_def, hq_fst, hq_snd, mulVec_add, mulVec_smul] at hq_le
        have htn : (b i - (A *ᵥ intVec u + G *ᵥ p₀.2) i) / (G *ᵥ y u) i < t :=
          hn.trans_le (le_max_left _ _)
        have hmul := (div_lt_iff₀ hpos).mp htn
        have hcmp : (A *ᵥ intVec u + (G *ᵥ p₀.2 + t • (G *ᵥ y u))) i =
            (A *ᵥ intVec u + G *ᵥ p₀.2) i + t * (G *ᵥ y u) i := by
          change (A *ᵥ intVec u) i + ((G *ᵥ p₀.2) i + t * (G *ᵥ y u) i) =
            (A *ᵥ intVec u) i + (G *ᵥ p₀.2) i + t * (G *ᵥ y u) i
          ring
        linarith
      have hK_mem : joinEucl (0 : Fin n₁ → ℝ) (y u) ∈ K := by
        have htend_inv : Tendsto (fun t : ℝ ↦ (t⁻¹ : ℝ)) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero
        have htend_x : Tendsto (fun t : ℝ ↦ t⁻¹ • intVec u) atTop (𝓝 (0 : Fin n₁ → ℝ)) := by
          simpa [zero_smul] using htend_inv.smul (tendsto_const_nhds (x := intVec u))
        have htend_y : Tendsto (fun t : ℝ ↦ t⁻¹ • p₀.2 + y u) atTop (𝓝 (y u)) := by
          simpa [zero_smul, zero_add] using
            (htend_inv.smul (tendsto_const_nhds (x := p₀.2))).add (tendsto_const_nhds (x := y u))
        have hcont_join : Continuous (fun p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦
            joinEucl p.1 p.2) := by
          refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
          refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
          · simp only [Fin.append_left]
            exact (continuous_apply j).comp continuous_fst
          · simp only [Fin.append_right]
            exact (continuous_apply j).comp continuous_snd
        have htend_join : Tendsto (fun t : ℝ ↦ joinEucl (t⁻¹ • intVec u) (t⁻¹ • p₀.2 + y u))
            atTop (𝓝 (joinEucl 0 (y u))) :=
          hcont_join.continuousAt.tendsto.comp (htend_x.prodMk_nhds htend_y)
        have hev_mem : ∀ᶠ t : ℝ in atTop,
            joinEucl (t⁻¹ • intVec u) (t⁻¹ • p₀.2 + y u) ∈ K := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          obtain ⟨q, ⟨hq_slice, hq_fst⟩, hq_eq⟩ := hray_fib t ht
          have hq_snd : q.2 = p₀.2 + t • y u := by
            simpa [embedPoint_def] using congrArg Prod.snd hq_eq
          have hqK : joinEucl (intVec u) (p₀.2 + t • y u) ∈ K := by
            have hqK0 : joinEucl (intVec q.1) q.2 ∈ K :=
              mem_conicMixedIntMonoid_iff.mp hq_slice.1
            rwa [hq_fst, hq_snd] at hqK0
          have hsmul_eq : joinEucl (t⁻¹ • intVec u) (t⁻¹ • p₀.2 + y u) =
              t⁻¹ • joinEucl (intVec u) (p₀.2 + t • y u) := by
            rw [← joinEucl_smul, smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
          rw [hsmul_eq]
          exact K.smul_mem hqK (inv_nonneg.mpr ht.le)
        exact K.isClosed.mem_of_tendsto htend_join hev_mem
      exact ⟨hG_le, hK_mem⟩
    let r : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) := (0, ∑ u ∈ Uzero, y u)
    have hr_G : G *ᵥ r.2 ≤ 0 := by
      dsimp [r]; rw [mulVec_sum]; exact Finset.sum_nonpos fun u hu ↦ (hrec_zero u hu).1
    have hr_K : joinEucl (0 : Fin n₁ → ℝ) r.2 ∈ K := by
      dsimp [r]
      suffices h : ∀ s : Finset (Fin n₁ → ℤ), (∀ u ∈ s, joinEucl (0 : Fin n₁ → ℝ) (y u) ∈ K) →
          joinEucl (0 : Fin n₁ → ℝ) (∑ u ∈ s, y u) ∈ K from h Uzero fun u hu ↦ (hrec_zero u hu).2
      intro s; induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hs; rw [Finset.sum_insert ha, ← zero_add (0 : Fin n₁ → ℝ), joinEucl_add]
        exact K.add_mem (hs a (Finset.mem_insert_self a s))
          (ih fun u hu ↦ hs u (Finset.mem_insert_of_mem hu))
    let zPt : (Fin n₁ → ℤ) → (Fin n₁ → ℝ) × (Fin n₂ → ℝ) := fun u ↦
      if u = ustar then ((lam u)⁻¹ • x u + r.1, (lam u)⁻¹ • y u + (lam u)⁻¹ • r.2)
      else ((lam u)⁻¹ • x u, (lam u)⁻¹ • y u)
    have hzPt_mem : ∀ u ∈ Upos, zPt u ∈ S := by
      intro u hu; have huU := (Finset.mem_filter.mp hu).1
      have hlam_pos : 0 < lam u := (Finset.mem_filter.mp hu).2
      obtain ⟨_, hc, _⟩ := hU_all u huU
      let z₀ : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) := ((lam u)⁻¹ • x u, (lam u)⁻¹ • y u)
      have hz₀_fib : z₀ ∈ embedPoint '' intFiber K A G b u := by
        rw [hfiber u huU]; refine ⟨(lam u)⁻¹ • w u, ?_⟩; rw [conicGe_iff] at hc ⊢
        have hscale : toEucl (Pi u *ᵥ z₀.1 + Phi u *ᵥ z₀.2 + Psi u *ᵥ ((lam u)⁻¹ • w u)) -
            toEucl (pi u) = (lam u)⁻¹ • (toEucl (Pi u *ᵥ x u + Phi u *ᵥ y u + Psi u *ᵥ w u) -
              toEucl (lam u • pi u)) := by
          dsimp [z₀]; simp only [mulVec_smul, toEucl_smul]
          rw [smul_sub, smul_add, smul_add, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]
        rw [hscale]; exact (C u).smul_mem hc (inv_nonneg.mpr hlam_pos.le)
      obtain ⟨p₀, hp₀_fib, hp₀_eq⟩ := hz₀_fib
      by_cases huestar : u = ustar
      · subst huestar; have hp₀_1 : p₀.1 = u := hp₀_fib.2
        let p' : (Fin n₁ → ℤ) × (Fin n₂ → ℝ) := (u, p₀.2 + (lam u)⁻¹ • r.2)
        refine ⟨p', ⟨?_, ?_⟩, ?_⟩
        · rw [mem_conicMixedIntMonoid_iff]
          have hp₀K : joinEucl (intVec u) p₀.2 ∈ K := by
            rw [← hp₀_1]; exact mem_conicMixedIntMonoid_iff.mp hp₀_fib.1.1
          have hjoin : joinEucl (intVec u) (p₀.2 + (lam u)⁻¹ • r.2) =
              joinEucl (intVec u) p₀.2 + (lam u)⁻¹ • joinEucl 0 r.2 := by
            simpa [← joinEucl_smul] using
              joinEucl_add (intVec u) ((lam u)⁻¹ • (0 : Fin n₁ → ℝ)) p₀.2 ((lam u)⁻¹ • r.2)
          dsimp [p']; rw [hjoin]
          exact K.add_mem hp₀K (K.smul_mem hr_K (inv_nonneg.mpr hlam_pos.le))
        · dsimp [p']; rw [mulVec_add, mulVec_smul, ← add_assoc]
          have hp₀_le : A *ᵥ intVec u + G *ᵥ p₀.2 ≤ b := by rw [← hp₀_1]; exact hp₀_fib.1.2
          exact add_le_of_le_of_nonpos hp₀_le
            (smul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hlam_pos.le) hr_G)
        · rw [embedPoint_def] at hp₀_eq
          have hp₀_fst : intVec u = (lam u)⁻¹ • x u := by
            simpa [z₀, hp₀_1] using congrArg Prod.fst hp₀_eq
          have hp₀_snd : p₀.2 = (lam u)⁻¹ • y u := by simpa [z₀] using congrArg Prod.snd hp₀_eq
          dsimp [zPt, p', r]; simp only [↓reduceIte, add_zero]
          ext i
          · exact congrFun hp₀_fst i
          · simp [hp₀_snd]
      · dsimp [zPt]; simp only [huestar, ↓reduceIte]; exact ⟨p₀, hp₀_fib.1, hp₀_eq⟩
    have hcenter : Upos.centerMass lam zPt = z := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hlam_pos_sum]
      have hsum_split : ∑ u ∈ Upos, lam u • zPt u = (∑ u ∈ Upos, (x u, y u)) + r := by
        have hterm : ∀ u ∈ Upos, lam u • zPt u = (x u, y u) + if u = ustar then r else 0 := by
          intro u hu; have hlam_ne : lam u ≠ 0 := (Finset.mem_filter.mp hu).2.ne'; dsimp [zPt, r]
          by_cases huestar : u = ustar
          · subst huestar; simp only [↓reduceIte]
            ext i <;> simp [smul_add, mul_inv_cancel_left₀ hlam_ne]
          · simp only [huestar, ↓reduceIte]; ext i <;> simp [mul_inv_cancel_left₀ hlam_ne]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' Upos ustar]
        simp [hustar_pos]
      rw [hsum_split]
      have hxy_U : (∑ u ∈ Upos, (x u, y u)) + r = (∑ u ∈ U, x u, ∑ u ∈ U, y u) := by
        rw [hU_part, Finset.sum_union hU_disj, Finset.sum_union hU_disj]
        have hx_zero : ∑ u ∈ Uzero, x u = 0 := Finset.sum_eq_zero fun u hu ↦ by
          rw [(hU_all u (Finset.mem_filter.mp hu).1).2.2, (Finset.mem_filter.mp hu).2, zero_smul]
        ext i <;> simp [r, hx_zero, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum]
      rw [hxy_U, ← hx_sum, ← hy_sum]
    rw [← hcenter]; exact Upos.centerMass_mem_convexHull
      (fun u hu ↦ (Finset.mem_filter.mp hu).2.le) (by rw [hlam_pos_sum]; exact zero_lt_one) hzPt_mem

/-- Counterexample showing that a convex combination in `conv(M^≤(b))` with `U = {0, 1}` and
`λ 0 = 1/2, λ 1 = 1/2` yields `x = 1/2 ∉ Set.range intVec`, refuting the literal
`(x, y) ∈ K ∩ (ℤ^{n₁} × ℝ^{n₂})` condition printed in `\label{eq:conv_equals_union}`. -/
theorem erratum_disjunctive_integrality_counterexample :
    let K : ProperCone ℝ (EuclideanSpace ℝ (Fin (1 + 0))) := ProperCone.nonnegOrthant (Fin 1)
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![(1 : ℝ)]
    let G : Matrix (Fin 1) (Fin 0) ℝ := 0
    let b : Fin 1 → ℝ := ![1]
    let z : (Fin 1 → ℝ) × (Fin 0 → ℝ) := (![(1 / 2 : ℝ)], 0)
    z ∈ convexHull ℝ (embedPoint '' sliceLe A G (conicMixedIntMonoid K) b) ∧
      z.1 ∉ Set.range (intVec : (Fin 1 → ℤ) → (Fin 1 → ℝ)) := by
  intro K A G b z
  let S := embedPoint '' sliceLe A G (conicMixedIntMonoid K) b
  refine ⟨?_, ?_⟩
  · have hp0 : ((![0] : Fin 1 → ℤ), (0 : Fin 0 → ℝ)) ∈ sliceLe A G (conicMixedIntMonoid K) b :=
      ⟨by rw [mem_conicMixedIntMonoid_iff, ProperCone.mem_nonnegOrthant_iff]
          intro i; fin_cases i; dsimp [joinEucl_def, Fin.append, Fin.addCases]; simp,
       fun i ↦ by fin_cases i; simp [constraintMap_apply, A, G, b, dotProduct]⟩
    have hp1 : ((![1] : Fin 1 → ℤ), (0 : Fin 0 → ℝ)) ∈ sliceLe A G (conicMixedIntMonoid K) b :=
      ⟨by rw [mem_conicMixedIntMonoid_iff, ProperCone.mem_nonnegOrthant_iff]
          intro i; fin_cases i; dsimp [joinEucl_def, Fin.append, Fin.addCases]; simp,
       fun i ↦ by fin_cases i; simp [constraintMap_apply, A, G, b, dotProduct]⟩
    have hcomb : z = (1 / 2 : ℝ) • embedPoint ((![0] : Fin 1 → ℤ), (0 : Fin 0 → ℝ)) +
        (1 / 2 : ℝ) • embedPoint ((![1] : Fin 1 → ℤ), (0 : Fin 0 → ℝ)) := by
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ Fin.elim0 i)
      fin_cases i; norm_num [z, embedPoint_apply]
    rw [hcomb]; exact convex_convexHull ℝ S (subset_convexHull ℝ S ⟨_, hp0, rfl⟩)
      (subset_convexHull ℝ S ⟨_, hp1, rfl⟩) (by norm_num) (by norm_num) (by norm_num)
  · dsimp only [z]; rintro ⟨x, hx⟩; have hx0 : (x 0 : ℝ) = 1 / 2 := congrFun hx 0
    have hlt0 : (0 : ℤ) < x 0 := by exact_mod_cast (by linarith : (0 : ℝ) < (x 0 : ℝ))
    have hlt1 : x 0 < (1 : ℤ) := by exact_mod_cast (by linarith : (x 0 : ℝ) < (1 : ℝ))
    omega
end FinitelyManyFibers

/-! ### 2. Packing conic mixed-integer programs (Section 4.2.2) -/
section PackingConicPrograms
/-- A conic constraint system `(K, A, G)` is a *packing conic system* if every row `[A_i  G_i]`
of `[A  G]` lies in `ProperCone.innerDual K`. -/
def IsPackingConicSet {m n₁ n₂ : ℕ} (K : ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ + n₂))))
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ) : Prop :=
  ∀ i : Fin m,
    joinEucl (A i) (G i) ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin (n₁ + n₂))))

@[simp, grind =] lemma isPackingConicSet_iff {m n₁ n₂ : ℕ}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ + n₂)))}
    {A : Matrix (Fin m) (Fin n₁) ℝ} {G : Matrix (Fin m) (Fin n₂) ℝ} :
    IsPackingConicSet K A G ↔ ∀ i : Fin m,
      joinEucl (A i) (G i) ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin (n₁ + n₂)))) :=
  .rfl

/-- The continuous packing conic set `{ z ∈ K | ∀ i, ⟨[A_i  G_i], z⟩ ≤ b_i }`. -/
def packingConicSet {m n₁ n₂ : ℕ} (K : ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ + n₂))))
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ) (b : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin (n₁ + n₂))) :=
  { z ∈ K | ∀ i : Fin m, inner ℝ (joinEucl (A i) (G i)) z ≤ b i }

@[simp, grind =] lemma mem_packingConicSet_iff {m n₁ n₂ : ℕ}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ + n₂)))}
    {A : Matrix (Fin m) (Fin n₁) ℝ} {G : Matrix (Fin m) (Fin n₂) ℝ}
    {b : Fin m → ℝ} {z : EuclideanSpace ℝ (Fin (n₁ + n₂))} :
    z ∈ packingConicSet K A G b ↔
      z ∈ K ∧ ∀ i : Fin m, inner ℝ (joinEucl (A i) (G i)) z ≤ b i := .rfl

private lemma inner_joinEucl_eq_dotProduct_add {n₁ n₂ : ℕ}
    (a : Fin n₁ → ℝ) (g : Fin n₂ → ℝ) (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) :
    inner ℝ (joinEucl a g) (joinEucl x y) = dotProduct a x + dotProduct g y := by
  rw [joinEucl_def, joinEucl_def, inner_toEucl_eq_dotProduct, dotProduct,
    Fin.sum_univ_add, dotProduct, dotProduct]; simp

/-- For a packing conic system, `Ω^≤` equals the nonnegative orthant `{ ω | 0 ≤ ω }`. -/
theorem packing_omegaLe_eq_nonneg {m n₁ n₂ : ℕ}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ + n₂)))}
    {A : Matrix (Fin m) (Fin n₁) ℝ} {G : Matrix (Fin m) (Fin n₂) ℝ}
    (hpack : IsPackingConicSet K A G) :
    OmegaLe A G (conicMixedIntMonoid K) = { ω : Fin m → ℝ | 0 ≤ ω } := by
  ext ω; simp only [mem_OmegaLe_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨p, hpK, hle⟩ i ↦ ?_, fun hω ↦ ⟨0, (conicMixedIntMonoid K).zero_mem, ?_⟩⟩
  · have hnonneg : 0 ≤ inner ℝ (joinEucl (A i) (G i)) (joinEucl (intVec p.1) p.2) := by
      rw [real_inner_comm]; exact hpack i (mem_conicMixedIntMonoid_iff.mp hpK)
    rw [inner_joinEucl_eq_dotProduct_add] at hnonneg; exact hnonneg.trans (hle i)
  · rw [constraintMap_zero]; exact hω

/-- **Proposition 9**: for a regular cone `K` and nonempty
`packingConicSet K A G b`, `packingConicSet K A G b` is bounded if and only if there exists
`mu ≥ 0` such that `∑ i, mu i • [A_i  G_i] ∈ interior K_*`. -/
theorem isBounded_packingConicSet_iff {m n₁ n₂ : ℕ}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ + n₂)))}
    {A : Matrix (Fin m) (Fin n₁) ℝ} {G : Matrix (Fin m) (Fin n₂) ℝ}
    {b : Fin m → ℝ} (hreg : K.IsRegular)
    (hne : (packingConicSet K A G b).Nonempty) :
    (∃ mu : Fin m → ℝ, (∀ i, 0 ≤ mu i) ∧
      (∑ i, mu i • joinEucl (A i) (G i)) ∈
        interior (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin (n₁ + n₂)))) :
          Set (EuclideanSpace ℝ (Fin (n₁ + n₂))))) ↔
      Bornology.IsBounded (packingConicSet K A G b) := by
  let H := EuclideanSpace ℝ (Fin (n₁ + n₂))
  let Kstar := ProperCone.innerDual (K : Set H)
  refine ⟨?_, ?_⟩
  · rintro ⟨mu, hmu_nn, hmu_int⟩
    let v : H := ∑ i, mu i • joinEucl (A i) (G i)
    have hv_adj : (ContinuousLinearMap.id ℝ H).adjoint v ∈ interior (Kstar : Set H) := by
      rw [ContinuousLinearMap.adjoint_id]; exact hmu_int
    obtain ⟨δ, hδ, hbound⟩ := ProperCone.exists_pos_mul_norm_le_inner_of_adjoint_mem_interior hv_adj
    rw [isBounded_iff_forall_norm_le]; refine ⟨δ⁻¹ * (∑ i, mu i * b i), fun z hz ↦ ?_⟩
    rw [mem_packingConicSet_iff] at hz; refine (le_inv_mul_iff₀' hδ).mpr ?_; rw [mul_comm]
    calc δ * ‖z‖ ≤ inner ℝ z v := by simpa using hbound z hz.1
      _ = inner ℝ v z := real_inner_comm v z
      _ = ∑ i, mu i * inner ℝ (joinEucl (A i) (G i)) z := by
          dsimp [v]; rw [sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _
      _ ≤ ∑ i, mu i * b i :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hz.2 i) (hmu_nn i)
  · intro hbdd; obtain ⟨z₀, hz₀⟩ := hne; rw [mem_packingConicSet_iff] at hz₀
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
    have hrec : ∀ z ∈ K, (∀ i : Fin m, inner ℝ (joinEucl (A i) (G i)) z ≤ 0) → z = 0 := by
      intro z hzK hz_le; by_contra hz0; have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let t : ℝ := (|R + ‖z₀‖| + 1) / ‖z‖; have ht : 0 < t := div_pos (by positivity) hznorm
      have hz_mem : z₀ + t • z ∈ packingConicSet K A G b := by
        refine ⟨K.add_mem hz₀.1 (K.smul_mem hzK ht.le), fun i ↦ ?_⟩
        rw [inner_add_right, real_inner_smul_right]; nlinarith [hz₀.2 i, hz_le i]
      have htri : t * ‖z‖ ≤ R + ‖z₀‖ := by
        have h1 : ‖(z₀ + t • z) - z₀‖ ≤ ‖z₀ + t • z‖ + ‖z₀‖ := norm_sub_le (z₀ + t • z) z₀
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at h1; linarith [hR _ hz_mem]
      have hcancel : t * ‖z‖ = |R + ‖z₀‖| + 1 := div_mul_cancel₀ _ hznorm.ne'
      linarith [le_abs_self (R + ‖z₀‖)]
    have hsolid : Kstar.IsSolid := (ProperCone.isSolid_innerDual_iff_isSalient).mpr hreg.isSalient
    obtain ⟨u₀, hu₀⟩ := hsolid.interior_nonempty
    let Crow : Set H := { v | ∃ mu : Fin m → ℝ, (∀ i, 0 ≤ mu i) ∧
      v = ∑ i, mu i • joinEucl (A i) (G i) }
    by_contra hno; push Not at hno
    let W : Set H := { w | ∃ v ∈ Crow, ∃ u ∈ interior (Kstar : Set H), w = v - u }
    have hW_conv : Convex ℝ W := by
      rintro _ ⟨v₁, ⟨mu₁, hmu₁, rfl⟩, u₁, hu₁, rfl⟩
        _ ⟨v₂, ⟨mu₂, hmu₂, rfl⟩, u₂, hu₂, rfl⟩ a b' ha hb' hab
      refine ⟨∑ i, (a * mu₁ i + b' * mu₂ i) • joinEucl (A i) (G i),
        ⟨fun i ↦ a * mu₁ i + b' * mu₂ i, fun i ↦ add_nonneg (mul_nonneg ha (hmu₁ i))
          (mul_nonneg hb' (hmu₂ i)), rfl⟩,
        a • u₁ + b' • u₂, Kstar.convex.interior hu₁ hu₂ ha hb' hab, ?_⟩
      simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]; module
    have hW_ne : W.Nonempty := ⟨0 - u₀, ⟨0, ⟨fun _ ↦ 0, fun _ ↦ le_rfl, by simp⟩, u₀, hu₀, rfl⟩⟩
    have h0_not_mem : (0 : H) ∉ W := by
      rintro ⟨v, ⟨mu, hmu, rfl⟩, u, hu, heq⟩; exact hno mu hmu ((sub_eq_zero.mp heq.symm) ▸ hu)
    obtain ⟨z, hz0, hsep⟩ := hW_conv.exists_ne_zero_forall_inner_nonneg hW_ne h0_not_mem
    have hzu_le : ∀ u ∈ interior (Kstar : Set H), inner ℝ z u ≤ 0 := fun u hu ↦ by
      have hle := hsep (0 - u) ⟨0, ⟨fun _ ↦ 0, fun _ ↦ le_rfl, by simp⟩, u, hu, rfl⟩
      rw [zero_sub, inner_neg_right] at hle; linarith
    have hnegz_K : -z ∈ K := by
      rw [← K.innerDual_innerDual, ProperCone.mem_innerDual]; intro y hy
      rw [inner_neg_right, neg_nonneg]
      have hcl : y ∈ closure (interior (Kstar : Set H)) := by
        rw [Kstar.convex.closure_interior_eq_closure_of_nonempty_interior ⟨u₀, hu₀⟩,
          Kstar.isClosed.closure_eq]; exact hy
      have hsub : interior (Kstar : Set H) ⊆ { b | inner ℝ b z ≤ 0 } := fun u hu ↦ by
        rw [Set.mem_ofPred_eq, real_inner_comm]; exact hzu_le u hu
      exact (isClosed_le (continuous_id.inner continuous_const)
        continuous_const).closure_subset_iff.mpr hsub hcl
    have hz_row : ∀ i : Fin m, inner ℝ (joinEucl (A i) (G i)) (-z) ≤ 0 := by
      intro i; rw [inner_neg_right, real_inner_comm, neg_nonpos]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let t : ℝ := ε / (|inner ℝ z u₀| + 1); have ht : 0 < t := div_pos hε (by positivity)
      have htu₀ : t • u₀ ∈ interior (Kstar : Set H) := by
        let e : H ≃ₜ H := Homeomorph.smulOfNeZero t ht.ne'
        have himg : e '' (Kstar : Set H) ⊆ Kstar := by
          rintro _ ⟨w, hw, rfl⟩; exact Kstar.smul_mem hw ht.le
        exact interior_mono himg (by rw [← e.image_interior]; exact ⟨u₀, hu₀, rfl⟩)
      have hle := hsep (joinEucl (A i) (G i) - t • u₀) ⟨joinEucl (A i) (G i),
        ⟨Pi.single i 1, fun j ↦ by by_cases hji : j = i <;> simp [hji], by simp⟩, t • u₀, htu₀, rfl⟩
      rw [inner_sub_right, real_inner_smul_right] at hle
      have hlt1 : t * |inner ℝ z u₀| ≤ t * (|inner ℝ z u₀| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) ht.le
      have heq1 : t * (|inner ℝ z u₀| + 1) = ε := div_mul_cancel₀ ε (by positivity)
      have h2 : -(t * |inner ℝ z u₀|) ≤ t * inner ℝ z u₀ := by nlinarith [neg_abs_le (inner ℝ z u₀)]
      linarith
    exact hz0 (neg_eq_zero.mp (hrec (-z) hnegz_K hz_row))
end PackingConicPrograms

/-! ### 3. Clustering problem block-conic-MIP reformulation (Section 4.3) -/
section ClusteringReformulation

/-- Pairwise Euclidean diameter `M = max_{ι, ι'} ‖ξ_ι - ξ_{ι'}‖` (`main.tex:1456`). -/
noncomputable def clusteringDiameter {I p : ℕ} (ξ : Fin I → EuclideanSpace ℝ (Fin p)) : ℝ :=
  sSup { d : ℝ | ∃ ι ι' : Fin I, d = ‖ξ ι - ξ ι'‖ }

lemma norm_sub_le_clusteringDiameter {I p : ℕ} (ξ : Fin I → EuclideanSpace ℝ (Fin p))
    (ι ι' : Fin I) : ‖ξ ι - ξ ι'‖ ≤ clusteringDiameter ξ := by
  have hfin : ({ d : ℝ | ∃ i j : Fin I, d = ‖ξ i - ξ j‖ }).Finite := by
    refine (Set.Finite.image (fun ij : Fin I × Fin I ↦ ‖ξ ij.1 - ξ ij.2‖) Set.finite_univ).subset ?_
    rintro _ ⟨i, j, rfl⟩; exact ⟨(i, j), Set.mem_univ _, rfl⟩
  exact le_csSup hfin.bddAbove ⟨ι, ι', rfl⟩

lemma clusteringDiameter_nonneg {I p : ℕ} [Nonempty (Fin I)]
    (ξ : Fin I → EuclideanSpace ℝ (Fin p)) : 0 ≤ clusteringDiameter ξ := by
  obtain ⟨ι₀⟩ := ‹Nonempty (Fin I)›
  exact (norm_nonneg _).trans (norm_sub_le_clusteringDiameter ξ ι₀ ι₀)

/-- Original mixed-integer Euclidean clustering feasible set (`main.tex:1440`): binary assignment
`ζ_ι^q ∈ {0, 1}` with `∑_q ζ_ι^q = 1` and cluster representatives `χ^q ∈ ℝ^p`. -/
def clusteringOrigProblemFeasible {I Q p : ℕ}
    (sol : (Fin I → Fin Q → ℤ) × (Fin Q → EuclideanSpace ℝ (Fin p))) : Prop :=
  (∀ ι : Fin I, (∑ q : Fin Q, sol.1 ι q) = 1) ∧
  (∀ ι : Fin I, ∀ q : Fin Q, sol.1 ι q = 0 ∨ sol.1 ι q = 1)

@[simp, grind =] lemma mem_clusteringOrigProblemFeasible_iff {I Q p : ℕ}
    {sol : (Fin I → Fin Q → ℤ) × (Fin Q → EuclideanSpace ℝ (Fin p))} :
    clusteringOrigProblemFeasible sol ↔
      (∀ ι : Fin I, (∑ q : Fin Q, sol.1 ι q) = 1) ∧
      (∀ ι : Fin I, ∀ q : Fin Q, sol.1 ι q = 0 ∨ sol.1 ι q = 1) := .rfl

/-- Objective `∑_q ∑_ι ζ_ι^q ‖χ^q - ξ_ι‖₂` of the original clustering problem (`main.tex:1440`). -/
noncomputable def clusteringOrigProblemObj {I Q p : ℕ} (ξ : Fin I → EuclideanSpace ℝ (Fin p))
    (sol : (Fin I → Fin Q → ℤ) × (Fin Q → EuclideanSpace ℝ (Fin p))) : ℝ :=
  ∑ q : Fin Q, ∑ ι : Fin I, (sol.1 ι q : ℝ) * ‖sol.2 q - ξ ι‖

lemma clusteringOrigProblemObj_def {I Q p : ℕ} (ξ : Fin I → EuclideanSpace ℝ (Fin p))
    (sol : (Fin I → Fin Q → ℤ) × (Fin Q → EuclideanSpace ℝ (Fin p))) :
    clusteringOrigProblemObj ξ sol =
      ∑ q : Fin Q, ∑ ι : Fin I, (sol.1 ι q : ℝ) * ‖sol.2 q - ξ ι‖ := rfl

/-- Optimal value `inf { ∑_{q, ι} ζ_ι^q ‖χ^q - ξ_ι‖₂ }` of `main.tex:1440`. -/
noncomputable def clusteringOrigProblemOptVal {I p : ℕ} (Q : ℕ)
    (ξ : Fin I → EuclideanSpace ℝ (Fin p)) : EReal :=
  sInf ((fun sol : (Fin I → Fin Q → ℤ) × (Fin Q → EuclideanSpace ℝ (Fin p)) ↦
    (clusteringOrigProblemObj ξ sol : EReal)) '' { sol | clusteringOrigProblemFeasible sol })

/-- Literal printed big-M formulation (`\label{eq:reformulation}`, `main.tex:1444-1455`) without
`0 ≤ δ_ι^q`. -/
def clusteringBigMUnconstrainedFeasible {I Q p : ℕ} (ξ : Fin I → EuclideanSpace ℝ (Fin p))
    (M : ℝ)
    (sol : (Fin I → Fin Q → ℤ) × (Fin Q → EuclideanSpace ℝ (Fin p)) × (Fin I → Fin Q → ℝ)) :
    Prop :=
  (∀ ι : Fin I, (∑ q : Fin Q, sol.1 ι q) = 1) ∧
  (∀ ι : Fin I, ∀ q : Fin Q, ‖sol.2.1 q - ξ ι‖ ≤ sol.2.2 ι q + M * (1 - (sol.1 ι q : ℝ))) ∧
  (∀ ι : Fin I, ∀ q : Fin Q, sol.1 ι q = 0 ∨ sol.1 ι q = 1)

/-- Repaired big-M SOCP clustering formulation including
`0 ≤ δ_ι^q`. -/
def clusteringBigMFeasible {I Q p : ℕ} (ξ : Fin I → EuclideanSpace ℝ (Fin p)) (M : ℝ)
    (sol : (Fin I → Fin Q → ℤ) × (Fin Q → EuclideanSpace ℝ (Fin p)) × (Fin I → Fin Q → ℝ)) :
    Prop :=
  clusteringBigMUnconstrainedFeasible ξ M sol ∧
  (∀ ι : Fin I, ∀ q : Fin Q, 0 ≤ sol.2.2 ι q)

@[simp, grind =] lemma mem_clusteringBigMFeasible_iff {I Q p : ℕ}
    {ξ : Fin I → EuclideanSpace ℝ (Fin p)} {M : ℝ}
    {sol : (Fin I → Fin Q → ℤ) × (Fin Q → EuclideanSpace ℝ (Fin p)) × (Fin I → Fin Q → ℝ)} :
    clusteringBigMFeasible ξ M sol ↔
      (∀ ι : Fin I, (∑ q : Fin Q, sol.1 ι q) = 1) ∧
      (∀ ι : Fin I, ∀ q : Fin Q, ‖sol.2.1 q - ξ ι‖ ≤ sol.2.2 ι q + M * (1 - (sol.1 ι q : ℝ))) ∧
      (∀ ι : Fin I, ∀ q : Fin Q, sol.1 ι q = 0 ∨ sol.1 ι q = 1) ∧
      (∀ ι : Fin I, ∀ q : Fin Q, 0 ≤ sol.2.2 ι q) := by
  simp only [clusteringBigMFeasible, clusteringBigMUnconstrainedFeasible, and_assoc]

/-- Objective function `∑_{q, ι} δ_ι^q` of the big-M clustering formulation. -/
def clusteringBigMObj {I Q p : ℕ}
    (sol : (Fin I → Fin Q → ℤ) × (Fin Q → EuclideanSpace ℝ (Fin p)) × (Fin I → Fin Q → ℝ)) : ℝ :=
  ∑ q : Fin Q, ∑ ι : Fin I, sol.2.2 ι q

/-- Optimal value of the repaired big-M clustering formulation in `EReal`. -/
noncomputable def clusteringBigMOptVal {I p : ℕ} (Q : ℕ) (ξ : Fin I → EuclideanSpace ℝ (Fin p))
    (M : ℝ) : EReal :=
  sInf ((fun sol : (Fin I → Fin Q → ℤ) × (Fin Q → EuclideanSpace ℝ (Fin p)) ×
      (Fin I → Fin Q → ℝ) ↦ (clusteringBigMObj sol : EReal)) ''
    { sol | clusteringBigMFeasible ξ M sol })

/-- Repaired lifted block-structured conic MIP feasibility with
`0 ≤ δ_ι^q`. -/
def clusteringBlockFeasible {I Q p : ℕ} (ξ : Fin I → EuclideanSpace ℝ (Fin p)) (M : ℝ)
    (sol : (Fin I → Fin Q → ℤ) × (Fin Q → EuclideanSpace ℝ (Fin p)) × (Fin I → Fin Q → ℝ) ×
      (Fin I → Fin Q → ℤ) × (Fin I → Fin Q → ℝ) ×
      (Fin I → Fin Q → EuclideanSpace ℝ (Fin p))) : Prop :=
  (∀ ι : Fin I, (∑ q : Fin Q, sol.1 ι q) = 1) ∧
  (∀ ι : Fin I, ∀ q : Fin Q, sol.2.2.2.2.2 ι q = sol.2.1 q - ξ ι) ∧
  (∀ ι : Fin I, ∀ q : Fin Q, sol.2.2.2.2.1 ι q = sol.2.2.1 ι q + M * (1 - (sol.1 ι q : ℝ))) ∧
  (∀ ι : Fin I, ∀ q : Fin Q, sol.1 ι q + sol.2.2.2.1 ι q = 1) ∧
  (∀ ι : Fin I, ∀ q : Fin Q, WithLp.toLp 2 (sol.2.2.2.2.1 ι q, sol.2.2.2.2.2 ι q) ∈
    ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin p))) ∧
  (∀ ι : Fin I, ∀ q : Fin Q, 0 ≤ sol.1 ι q ∧ 0 ≤ sol.2.2.2.1 ι q) ∧
  (∀ ι : Fin I, ∀ q : Fin Q, 0 ≤ sol.2.2.1 ι q)

/-- Objective function `∑_{q, ι} δ_ι^q` of the lifted block-structured clustering formulation. -/
def clusteringBlockObj {I Q p : ℕ}
    (sol : (Fin I → Fin Q → ℤ) × (Fin Q → EuclideanSpace ℝ (Fin p)) × (Fin I → Fin Q → ℝ) ×
      (Fin I → Fin Q → ℤ) × (Fin I → Fin Q → ℝ) ×
      (Fin I → Fin Q → EuclideanSpace ℝ (Fin p))) : ℝ :=
  ∑ q : Fin Q, ∑ ι : Fin I, sol.2.2.1 ι q

/-- Optimal value of the repaired lifted block-conic clustering formulation in `EReal`. -/
noncomputable def clusteringBlockOptVal {I p : ℕ} (Q : ℕ) (ξ : Fin I → EuclideanSpace ℝ (Fin p))
    (M : ℝ) : EReal :=
  sInf ((fun sol : (Fin I → Fin Q → ℤ) × (Fin Q → EuclideanSpace ℝ (Fin p)) ×
      (Fin I → Fin Q → ℝ) × (Fin I → Fin Q → ℤ) × (Fin I → Fin Q → ℝ) ×
      (Fin I → Fin Q → EuclideanSpace ℝ (Fin p)) ↦ (clusteringBlockObj sol : EReal)) ''
    { sol | clusteringBlockFeasible ξ M sol })

/-- Counterexample showing that without `0 ≤ δ_ι^q`, the literal big-M formulation
`\label{eq:reformulation}` (`main.tex:1444-1455`) admits negative objective `-1` on a 3-point,
2-cluster instance (`ξ = ![0, 0, 1]`), strictly below the original problem's optimal value `0`. -/
theorem erratum_clustering_unconstrained_delta_counterexample :
    let ξ : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun ι ↦ toEucl ![((![0, 0, 1] : Fin 3 → ℝ) ι)]
    let M : ℝ := clusteringDiameter ξ
    let zeta : Fin 3 → Fin 2 → ℤ := fun ι q ↦ if q = 0 then (if ι = 2 then 0 else 1) else
      (if ι = 2 then 1 else 0)
    let chi : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ ξ 0
    let delta : Fin 3 → Fin 2 → ℝ := fun ι q ↦
      if zeta ι q = 1 then ‖chi q - ξ ι‖ else ‖chi q - ξ ι‖ - M
    M = 1 ∧ clusteringBigMUnconstrainedFeasible ξ M (zeta, chi, delta) ∧
      clusteringBigMObj (zeta, chi, delta) = -1 ∧
      (∀ sol : (Fin 3 → Fin 2 → ℤ) × (Fin 2 → EuclideanSpace ℝ (Fin 1)),
        clusteringOrigProblemFeasible sol → 0 ≤ clusteringOrigProblemObj ξ sol) := by
  intro ξ M zeta chi delta
  have hnorm02 : ‖ξ 0 - ξ 2‖ = 1 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]; simp [ξ, toEucl_def]
  have hnorm_le1 : ∀ i j : Fin 3, ‖ξ i - ξ j‖ ≤ 1 := by
    intro i j; rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    fin_cases i <;> fin_cases j <;> simp [ξ, toEucl_def]
  have hM1 : M = 1 := by
    refine le_antisymm (csSup_le ⟨1, 0, 2, hnorm02.symm⟩ ?_)
      (hnorm02 ▸ norm_sub_le_clusteringDiameter ξ 0 2)
    rintro _ ⟨i, j, rfl⟩; exact hnorm_le1 i j
  have hnorm_vals : ‖ξ 0 - ξ 0‖ = 0 ∧ ‖ξ 0 - ξ 1‖ = 0 ∧ ‖ξ 0 - ξ 2‖ = 1 ∧
      ‖ξ 2 - ξ 0‖ = 1 ∧ ‖ξ 2 - ξ 1‖ = 1 ∧ ‖ξ 2 - ξ 2‖ = 0 := by
    simp only [hnorm02, norm_sub_rev, sub_self, norm_zero, true_and]
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    simp [ξ, toEucl_def]
  refine ⟨hM1, ⟨fun ι ↦ ?_, fun ι q ↦ ?_, fun ι q ↦ ?_⟩, ?_, fun sol hsol ↦ ?_⟩
  · fin_cases ι <;> simp [zeta]
  · fin_cases ι <;> fin_cases q <;>
      simp [zeta, chi, delta, hM1]
  · fin_cases ι <;> fin_cases q <;> simp [zeta]
  · have hsum : clusteringBigMObj (zeta, chi, delta) =
        (delta 0 0 + delta 1 0 + delta 2 0) + (delta 0 1 + delta 1 1 + delta 2 1) := by
      simp only [clusteringBigMObj, Fin.sum_univ_two, Fin.sum_univ_three]
    have hd00 : delta 0 0 = 0 := by simp [delta, zeta, chi]
    have hd10 : delta 1 0 = 0 := by simp [delta, zeta, chi, hnorm_vals]
    have hd20 : delta 2 0 = 0 := by simp [delta, zeta, chi, hM1, hnorm_vals]
    have hd01 : delta 0 1 = -1 := by simp [delta, zeta, chi, hM1]
    have hd11 : delta 1 1 = -1 := by simp [delta, zeta, chi, hM1, hnorm_vals]
    have hd21 : delta 2 1 = 1 := by simp [delta, zeta, chi, hnorm_vals]
    rw [hsum, hd00, hd10, hd20, hd01, hd11, hd21]
    norm_num
  · refine Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun ι _ ↦ ?_
    have hz : (0 : ℝ) ≤ (sol.1 ι q : ℝ) := by
      rcases hsol.2 ι q with h | h <;> simp [h]
    exact mul_nonneg hz (norm_nonneg _)

private lemma norm_sub_le_of_proj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} (hcomp : IsCompact S) (hne : S.Nonempty) (hconv : Convex ℝ S) (u : E) :
    ∃ v ∈ S, ∀ w ∈ S, ‖v - w‖ ≤ ‖u - w‖ := by
  obtain ⟨v, hvS, hvmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hcomp.isComplete hconv u
  have hle0 : ∀ w ∈ S, inner ℝ (u - v) (w - v) ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hconv hvS).mp hvmin
  refine ⟨v, hvS, fun w hwS ↦ ?_⟩
  have hsq_eq : ‖u - w‖ ^ 2 = ‖u - v‖ ^ 2 - 2 * inner ℝ (u - v) (w - v) + ‖v - w‖ ^ 2 := by
    rw [show u - w = (u - v) - (w - v) by abel, norm_sub_sq_real, norm_sub_rev w v]
  have hsq_le : ‖v - w‖ ^ 2 ≤ ‖u - w‖ ^ 2 := by nlinarith [sq_nonneg ‖u - v‖, hle0 w hwS]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le

/-- Replacing every cluster representative `χ^q` by its metric projection onto
`convexHull ℝ (Set.range ξ)` preserves feasibility, does not increase the objective, and ensures
`‖χ'^q - ξ_ι‖ ≤ M` for all `ι, q`. -/
private lemma exists_conv_rep_orig_le {I Q p : ℕ} [Nonempty (Fin I)]
    (ξ : Fin I → EuclideanSpace ℝ (Fin p))
    {zeta : Fin I → Fin Q → ℤ} {chi : Fin Q → EuclideanSpace ℝ (Fin p)}
    (hfeas : clusteringOrigProblemFeasible (zeta, chi)) :
    ∃ chi' : Fin Q → EuclideanSpace ℝ (Fin p),
      clusteringOrigProblemFeasible (zeta, chi') ∧
      (∀ q ι, ‖chi' q - ξ ι‖ ≤ clusteringDiameter ξ) ∧
      clusteringOrigProblemObj ξ (zeta, chi') ≤ clusteringOrigProblemObj ξ (zeta, chi) := by
  classical
  let S : Set (EuclideanSpace ℝ (Fin p)) := convexHull ℝ (Set.range ξ)
  have hS_comp : IsCompact S := (Set.finite_range ξ).isCompact_convexHull ℝ
  have hS_conv : Convex ℝ S := convex_convexHull ℝ (Set.range ξ)
  obtain ⟨ι₀⟩ := ‹Nonempty (Fin I)›
  have hS_ne : S.Nonempty := ⟨ξ ι₀, subset_convexHull ℝ (Set.range ξ) ⟨ι₀, rfl⟩⟩
  have hproj : ∀ q : Fin Q, ∃ v ∈ S, ∀ w ∈ S, ‖v - w‖ ≤ ‖chi q - w‖ :=
    fun q ↦ norm_sub_le_of_proj hS_comp hS_ne hS_conv (chi q)
  let chi' : Fin Q → EuclideanSpace ℝ (Fin p) := fun q ↦ Classical.choose (hproj q)
  have hchi'_mem : ∀ q, chi' q ∈ S := fun q ↦ (Classical.choose_spec (hproj q)).1
  have hchi'_le : ∀ q w, w ∈ S → ‖chi' q - w‖ ≤ ‖chi q - w‖ :=
    fun q w hw ↦ (Classical.choose_spec (hproj q)).2 w hw
  have hconv_dist : ∀ q ι, ‖chi' q - ξ ι‖ ≤ clusteringDiameter ξ := by
    intro q ι
    have hball : S ⊆ Metric.closedBall (ξ ι) (clusteringDiameter ξ) :=
      convexHull_min (by rintro _ ⟨i, rfl⟩; exact norm_sub_le_clusteringDiameter ξ i ι)
        (convex_closedBall _ _)
    exact Metric.mem_closedBall.mp (hball (hchi'_mem q))
  refine ⟨chi', hfeas, hconv_dist, Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun ι _ ↦ ?_⟩
  have hbin : zeta ι q = 0 ∨ zeta ι q = 1 := hfeas.2 ι q
  have hz : (0 : ℝ) ≤ (zeta ι q : ℝ) := by
    rcases hbin with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
  exact mul_le_mul_of_nonneg_left
    (hchi'_le q (ξ ι) (subset_convexHull ℝ (Set.range ξ) ⟨ι, rfl⟩)) hz

/-- Every feasible original clustering solution yields a feasible repaired big-M solution with
objective at most the original objective (for `M ≥ clusteringDiameter ξ`). -/
theorem clustering_orig_to_bigM {I Q p : ℕ} [Nonempty (Fin I)]
    (ξ : Fin I → EuclideanSpace ℝ (Fin p)) {M : ℝ} (hM : clusteringDiameter ξ ≤ M)
    {zeta : Fin I → Fin Q → ℤ} {chi : Fin Q → EuclideanSpace ℝ (Fin p)}
    (hfeas : clusteringOrigProblemFeasible (zeta, chi)) :
    ∃ (chi' : Fin Q → EuclideanSpace ℝ (Fin p)) (delta : Fin I → Fin Q → ℝ),
      clusteringBigMFeasible ξ M (zeta, chi', delta) ∧
      clusteringBigMObj (zeta, chi', delta) ≤ clusteringOrigProblemObj ξ (zeta, chi) := by
  obtain ⟨chi', hfeas', hdiam, hobj_le⟩ := exists_conv_rep_orig_le ξ hfeas
  let delta : Fin I → Fin Q → ℝ := fun ι q ↦ (zeta ι q : ℝ) * ‖chi' q - ξ ι‖
  refine ⟨chi', delta, mem_clusteringBigMFeasible_iff.mpr ⟨hfeas'.1, fun ι q ↦ ?_, hfeas'.2,
    fun ι q ↦ ?_⟩, ?_⟩
  · have hbin : zeta ι q = 0 ∨ zeta ι q = 1 := hfeas'.2 ι q
    rcases hbin with h0 | h1
    · change ‖chi' q - ξ ι‖ ≤ delta ι q + M * (1 - (zeta ι q : ℝ))
      dsimp only [delta]; rw [h0]; norm_num; exact (hdiam q ι).trans hM
    · change ‖chi' q - ξ ι‖ ≤ delta ι q + M * (1 - (zeta ι q : ℝ))
      dsimp only [delta]; rw [h1]; norm_num
  · have hbin : zeta ι q = 0 ∨ zeta ι q = 1 := hfeas'.2 ι q
    rcases hbin with h0 | h1
    · change 0 ≤ delta ι q; dsimp only [delta]; rw [h0]; norm_num
    · change 0 ≤ delta ι q; dsimp only [delta]; rw [h1]; norm_num
  · change (∑ q : Fin Q, ∑ ι : Fin I, (zeta ι q : ℝ) * ‖chi' q - ξ ι‖) ≤
      clusteringOrigProblemObj ξ (zeta, chi)
    exact hobj_le

/-- Every feasible repaired big-M solution projects to a feasible original clustering solution with
objective at most the big-M objective (using `0 ≤ δ_ι^q` when `ζ_ι^q = 0`). -/
theorem clustering_bigM_to_orig {I Q p : ℕ} (ξ : Fin I → EuclideanSpace ℝ (Fin p)) (M : ℝ)
    {zeta : Fin I → Fin Q → ℤ} {chi : Fin Q → EuclideanSpace ℝ (Fin p)}
    {delta : Fin I → Fin Q → ℝ} (hfeas : clusteringBigMFeasible ξ M (zeta, chi, delta)) :
    clusteringOrigProblemFeasible (zeta, chi) ∧
      clusteringOrigProblemObj ξ (zeta, chi) ≤ clusteringBigMObj (zeta, chi, delta) := by
  rw [mem_clusteringBigMFeasible_iff] at hfeas
  rcases hfeas with ⟨hsum, hdist, hbin, hdelta_nn⟩
  refine ⟨⟨hsum, hbin⟩, Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun ι _ ↦ ?_⟩
  have hbin_iq : zeta ι q = 0 ∨ zeta ι q = 1 := hbin ι q
  rcases hbin_iq with h0 | h1
  · change (zeta ι q : ℝ) * ‖chi q - ξ ι‖ ≤ delta ι q
    rw [h0]; norm_num; exact hdelta_nn ι q
  · change (zeta ι q : ℝ) * ‖chi q - ξ ι‖ ≤ delta ι q
    have hd : ‖chi q - ξ ι‖ ≤ delta ι q + M * (1 - (zeta ι q : ℝ)) := hdist ι q
    rw [h1] at hd ⊢; norm_num at hd ⊢; exact hd

/-- Every feasible repaired big-M clustering solution lifts to a feasible repaired block-conic
solution with equal objective value. -/
theorem clustering_bigM_lift_block {I Q p : ℕ} (ξ : Fin I → EuclideanSpace ℝ (Fin p)) (M : ℝ)
    {zeta : Fin I → Fin Q → ℤ} {chi : Fin Q → EuclideanSpace ℝ (Fin p)}
    {delta : Fin I → Fin Q → ℝ} (hfeas : clusteringBigMFeasible ξ M (zeta, chi, delta)) :
    ∃ (barZeta : Fin I → Fin Q → ℤ) (barEta : Fin I → Fin Q → ℝ)
      (eta : Fin I → Fin Q → EuclideanSpace ℝ (Fin p)),
      clusteringBlockFeasible ξ M (zeta, chi, delta, barZeta, barEta, eta) ∧
      clusteringBlockObj (zeta, chi, delta, barZeta, barEta, eta) =
        clusteringBigMObj (zeta, chi, delta) := by
  rw [mem_clusteringBigMFeasible_iff] at hfeas
  rcases hfeas with ⟨hsum, hdist, hbin, hdelta_nn⟩
  refine ⟨fun ι q ↦ 1 - zeta ι q, fun ι q ↦ delta ι q + M * (1 - (zeta ι q : ℝ)),
    fun ι q ↦ chi q - ξ ι, ⟨hsum, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun ι q ↦ by ring,
      fun ι q ↦ ProperCone.mem_secondOrderCone_iff.mpr (hdist ι q), fun ι q ↦ ?_, hdelta_nn⟩, rfl⟩
  have hbin_iq : zeta ι q = 0 ∨ zeta ι q = 1 := hbin ι q
  rcases hbin_iq with h | h
  · change 0 ≤ zeta ι q ∧ 0 ≤ 1 - zeta ι q; rw [h]; norm_num
  · change 0 ≤ zeta ι q ∧ 0 ≤ 1 - zeta ι q; rw [h]; norm_num

/-- Every feasible repaired block-conic clustering solution projects to a feasible repaired big-M
solution with objective at most the lifted value. -/
theorem clustering_block_proj_bigM {I Q p : ℕ} (ξ : Fin I → EuclideanSpace ℝ (Fin p)) (M : ℝ)
    {zeta : Fin I → Fin Q → ℤ} {chi : Fin Q → EuclideanSpace ℝ (Fin p)}
    {delta : Fin I → Fin Q → ℝ} {barZeta : Fin I → Fin Q → ℤ}
    {barEta : Fin I → Fin Q → ℝ} {eta : Fin I → Fin Q → EuclideanSpace ℝ (Fin p)}
    (hfeas : clusteringBlockFeasible ξ M (zeta, chi, delta, barZeta, barEta, eta)) :
    clusteringBigMFeasible ξ M (zeta, chi, delta) ∧
      clusteringBigMObj (zeta, chi, delta) ≤
        clusteringBlockObj (zeta, chi, delta, barZeta, barEta, eta) := by
  obtain ⟨hsum, heta, hbarEta, hcomp, hsoc, hnonneg, hdelta_nn⟩ := hfeas
  refine ⟨mem_clusteringBigMFeasible_iff.mpr ⟨hsum, fun ι q ↦ ?_, fun ι q ↦ ?_, hdelta_nn⟩, le_rfl⟩
  · have hcone := ProperCone.mem_secondOrderCone_iff.mp (hsoc ι q)
    rw [heta ι q, hbarEta ι q] at hcone; exact hcone
  · have hz_nn := (hnonneg ι q).1; have hbz_nn := (hnonneg ι q).2; have hsum1 := hcomp ι q
    dsimp only at hz_nn hbz_nn hsum1 ⊢; omega

/-- Optimal-value equivalence `clusteringBigMOptVal = clusteringOrigProblemOptVal` for
`M ≥ clusteringDiameter ξ` (`[Nonempty (Fin I)]`). -/
theorem clusteringBigMOptVal_eq_origOptVal {I p : ℕ} [Nonempty (Fin I)] (Q : ℕ)
    (ξ : Fin I → EuclideanSpace ℝ (Fin p)) {M : ℝ} (hM : clusteringDiameter ξ ≤ M) :
    clusteringBigMOptVal Q ξ M = clusteringOrigProblemOptVal Q ξ := by
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro _ ⟨sol, hfeas, rfl⟩
    obtain ⟨chi', delta, hbm, hle⟩ := clustering_orig_to_bigM ξ hM hfeas
    exact (sInf_le (Set.mem_image_of_mem _ hbm)).trans (EReal.coe_le_coe_iff.mpr hle)
  · rintro _ ⟨sol, hfeas, rfl⟩
    obtain ⟨horig, hle⟩ := clustering_bigM_to_orig ξ M hfeas
    exact (sInf_le (Set.mem_image_of_mem _ horig)).trans (EReal.coe_le_coe_iff.mpr hle)

/-- Optimal-value equivalence `clusteringBlockOptVal = clusteringBigMOptVal` for all `M : ℝ`. -/
theorem clusteringBlockOptVal_eq_bigMOptVal {I p : ℕ} (Q : ℕ)
    (ξ : Fin I → EuclideanSpace ℝ (Fin p)) (M : ℝ) :
    clusteringBlockOptVal Q ξ M = clusteringBigMOptVal Q ξ M := by
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro _ ⟨sol, hfeas, rfl⟩
    obtain ⟨bz, be, e, hbl, heq⟩ := clustering_bigM_lift_block ξ M hfeas
    exact (sInf_le (Set.mem_image_of_mem _ hbl)).trans_eq (congrArg ((↑) : ℝ → EReal) heq)
  · rintro _ ⟨sol, hfeas, rfl⟩
    obtain ⟨hbm, hle⟩ := clustering_block_proj_bigM ξ M hfeas
    exact (sInf_le (Set.mem_image_of_mem _ hbm)).trans (EReal.coe_le_coe_iff.mpr hle)

/-- End-to-end optimal-value equivalence `clusteringBlockOptVal = clusteringOrigProblemOptVal` for
`M ≥ clusteringDiameter ξ` (`[Nonempty (Fin I)]`). -/
theorem clusteringBlockOptVal_eq_origOptVal {I p : ℕ} [Nonempty (Fin I)] (Q : ℕ)
    (ξ : Fin I → EuclideanSpace ℝ (Fin p)) {M : ℝ} (hM : clusteringDiameter ξ ≤ M) :
    clusteringBlockOptVal Q ξ M = clusteringOrigProblemOptVal Q ξ :=
  (clusteringBlockOptVal_eq_bigMOptVal Q ξ M).trans (clusteringBigMOptVal_eq_origOptVal Q ξ hM)

/-! ### 4. Instantiation of Section 4.3 inside `BlockAndOrbitDuality` (main.tex:1475-1477) -/

/-- Block integer variable dimension `2 * I` (`(ζ_ι^q, \bar{ζ}_ι^q)`) per cluster block `q`. -/
abbrev clusteringBlockN1 (I : ℕ) : ℕ := I + I

/-- Block continuous variable dimension `p + I + I * (1 + p)`
(`χ^q, δ^q, (\bar{η}_ι^q, η_ι^q)_ι`) per cluster block `q`. -/
abbrev clusteringBlockN2 (I p : ℕ) : ℕ := p + I + I * (1 + p)

/-- Proper cone `ℝ_+^{I + I} × ℝ^p × ℝ_+^I × (L^{p+1})^I` for cluster block `q`
(`main.tex:1476-1477`). -/
noncomputable def clusteringBlockCone (I p : ℕ) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin (clusteringBlockN1 I + clusteringBlockN2 I p))) where
  carrier := { z |
    (∀ k : Fin (I + I), 0 ≤ z.ofLp (Fin.castAdd (clusteringBlockN2 I p) k)) ∧
    (∀ ι : Fin I, 0 ≤ z.ofLp (Fin.natAdd (I + I)
      (Fin.castAdd (I * (1 + p)) (Fin.natAdd p ι)))) ∧
    (∀ ι : Fin I, WithLp.toLp 2
      (z.ofLp (Fin.natAdd (I + I) (Fin.natAdd (p + I) (finProdFinEquiv (ι, Fin.castAdd p 0)))),
       toEucl fun s : Fin p ↦ z.ofLp
         (Fin.natAdd (I + I) (Fin.natAdd (p + I) (finProdFinEquiv (ι, Fin.natAdd 1 s))))) ∈
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin p))) }
  add_mem' {u v} hu hv := ⟨fun k ↦ add_nonneg (hu.1 k) (hv.1 k),
    fun ι ↦ add_nonneg (hu.2.1 ι) (hv.2.1 ι), fun ι ↦ by
      have huι := ProperCone.mem_secondOrderCone_iff.mp (hu.2.2 ι)
      have hvι := ProperCone.mem_secondOrderCone_iff.mp (hv.2.2 ι)
      rw [ProperCone.mem_secondOrderCone_iff]
      refine (norm_add_le _ _).trans (add_le_add huι hvι)⟩
  zero_mem' := ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun ι ↦ by
    rw [ProperCone.mem_secondOrderCone_iff]
    change ‖toEucl (fun _ : Fin p ↦ (0 : ℝ))‖ ≤ 0
    have h0 : toEucl (fun _ : Fin p ↦ (0 : ℝ)) = 0 := toEucl_zero
    rw [h0, norm_zero]⟩
  smul_mem' c {u} hu := ⟨fun k ↦ mul_nonneg c.2 (hu.1 k),
    fun ι ↦ mul_nonneg c.2 (hu.2.1 ι), fun ι ↦ by
      have huι := ProperCone.mem_secondOrderCone_iff.mp (hu.2.2 ι)
      rw [ProperCone.mem_secondOrderCone_iff]
      change ‖toEucl fun s : Fin p ↦ (c • u).ofLp (Fin.natAdd (I + I) (Fin.natAdd (p + I)
        (finProdFinEquiv (ι, Fin.natAdd 1 s))))‖ ≤ (c • u).ofLp (Fin.natAdd (I + I)
        (Fin.natAdd (p + I) (finProdFinEquiv (ι, Fin.castAdd p 0))))
      have hvec : (toEucl fun s : Fin p ↦ (c • u).ofLp (Fin.natAdd (I + I) (Fin.natAdd (p + I)
          (finProdFinEquiv (ι, Fin.natAdd 1 s))))) = (c : ℝ) • (toEucl fun s : Fin p ↦
          u.ofLp (Fin.natAdd (I + I) (Fin.natAdd (p + I)
            (finProdFinEquiv (ι, Fin.natAdd 1 s))))) := by
        ext s; rfl
      rw [hvec, norm_smul, Real.norm_of_nonneg c.2]
      exact mul_le_mul_of_nonneg_left huι c.2⟩
  isClosed' := by
    have hZ : IsClosed { z : EuclideanSpace ℝ (Fin (clusteringBlockN1 I + clusteringBlockN2 I p)) |
        ∀ k : Fin (I + I), 0 ≤ z.ofLp (Fin.castAdd (clusteringBlockN2 I p) k) } := by
      simpa only [Set.ofPred_forall] using isClosed_iInter fun k ↦
        isClosed_le continuous_const (PiLp.continuous_apply 2 _ _)
    have hD : IsClosed { z : EuclideanSpace ℝ (Fin (clusteringBlockN1 I + clusteringBlockN2 I p)) |
        ∀ ι : Fin I, 0 ≤ z.ofLp (Fin.natAdd (I + I)
          (Fin.castAdd (I * (1 + p)) (Fin.natAdd p ι))) } := by
      simpa only [Set.ofPred_forall] using isClosed_iInter fun ι ↦
        isClosed_le continuous_const (PiLp.continuous_apply 2 _ _)
    have hS : IsClosed { z : EuclideanSpace ℝ (Fin (clusteringBlockN1 I + clusteringBlockN2 I p)) |
        ∀ ι : Fin I, WithLp.toLp 2
          (z.ofLp (Fin.natAdd (I + I) (Fin.natAdd (p + I)
            (finProdFinEquiv (ι, Fin.castAdd p 0)))),
           toEucl fun s : Fin p ↦ z.ofLp (Fin.natAdd (I + I) (Fin.natAdd (p + I)
             (finProdFinEquiv (ι, Fin.natAdd 1 s))))) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin p)) } := by
      have hsub : ∀ ι : Fin I, IsClosed { z : EuclideanSpace ℝ
          (Fin (clusteringBlockN1 I + clusteringBlockN2 I p)) |
          ‖toEucl fun s : Fin p ↦ z.ofLp (Fin.natAdd (I + I) (Fin.natAdd (p + I)
            (finProdFinEquiv (ι, Fin.natAdd 1 s))))‖ ≤
          z.ofLp (Fin.natAdd (I + I) (Fin.natAdd (p + I)
            (finProdFinEquiv (ι, Fin.castAdd p 0)))) } := fun ι ↦
        isClosed_le (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun s ↦
            PiLp.continuous_apply 2 _ _)).norm) (PiLp.continuous_apply 2 _ _)
      simp only [ProperCone.mem_secondOrderCone_iff, Set.ofPred_forall]
      exact isClosed_iInter hsub
    exact hZ.inter (hD.inter hS)

lemma mem_clusteringBlockCone_iff {I p : ℕ}
    {z : EuclideanSpace ℝ (Fin (clusteringBlockN1 I + clusteringBlockN2 I p))} :
    z ∈ clusteringBlockCone I p ↔
      (∀ k : Fin (I + I), 0 ≤ z.ofLp (Fin.castAdd (clusteringBlockN2 I p) k)) ∧
      (∀ ι : Fin I, 0 ≤ z.ofLp (Fin.natAdd (I + I)
        (Fin.castAdd (I * (1 + p)) (Fin.natAdd p ι)))) ∧
      (∀ ι : Fin I, WithLp.toLp 2
        (z.ofLp (Fin.natAdd (I + I) (Fin.natAdd (p + I) (finProdFinEquiv (ι, Fin.castAdd p 0)))),
         toEucl fun s : Fin p ↦ z.ofLp
           (Fin.natAdd (I + I) (Fin.natAdd (p + I) (finProdFinEquiv (ι, Fin.natAdd 1 s))))) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin p))) := .rfl

/-- Encode cluster block `q`'s mixed-integer vector `(ζ_·^q, \bar{ζ}_·^q, χ^q, δ_·^q,
(\bar{η}_·^q, η_·^q))` into `(Fin (clusteringBlockN1 I) → ℤ) × (Fin (clusteringBlockN2 I p) → ℝ)`.
-/
def packClusteringBlock {I p : ℕ} (zeta_q barZeta_q : Fin I → ℤ)
    (chi_q : EuclideanSpace ℝ (Fin p)) (delta_q barEta_q : Fin I → ℝ)
    (eta_q : Fin I → EuclideanSpace ℝ (Fin p)) :
    (Fin (clusteringBlockN1 I) → ℤ) × (Fin (clusteringBlockN2 I p) → ℝ) :=
  (Fin.append zeta_q barZeta_q,
   Fin.append (Fin.append chi_q.ofLp delta_q) fun kp : Fin (I * (1 + p)) ↦
     let pair := finProdFinEquiv.symm kp
     Fin.addCases (fun _ ↦ barEta_q pair.1) (fun s ↦ (eta_q pair.1).ofLp s) pair.2)

/-- Continuous block-variable projection for cluster `q`: recovers `(χ^q, δ_·^q, \bar{η}_·^q,
η_·^q)` from `packClusteringBlock`. -/
lemma packClusteringBlock_mem_cone_iff {I p : ℕ} (zeta_q barZeta_q : Fin I → ℤ)
    (chi_q : EuclideanSpace ℝ (Fin p)) (delta_q barEta_q : Fin I → ℝ)
    (eta_q : Fin I → EuclideanSpace ℝ (Fin p)) :
    packClusteringBlock zeta_q barZeta_q chi_q delta_q barEta_q eta_q ∈
        conicMixedIntMonoid (clusteringBlockCone I p) ↔
      (∀ ι : Fin I, 0 ≤ zeta_q ι ∧ 0 ≤ barZeta_q ι) ∧
      (∀ ι : Fin I, 0 ≤ delta_q ι) ∧
      (∀ ι : Fin I, WithLp.toLp 2 (barEta_q ι, eta_q ι) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin p))) := by
  rw [mem_conicMixedIntMonoid_iff, mem_clusteringBlockCone_iff, packClusteringBlock]
  simp only [joinEucl_def, toEucl_ofLp, Fin.append_left, Fin.append_right, intVec_apply]
  refine ⟨fun ⟨hZ, hD, hS⟩ ↦ ⟨fun ι ↦ ?_, fun ι ↦ ?_, fun ι ↦ ?_⟩,
    fun ⟨hZ, hD, hS⟩ ↦ ⟨fun k ↦ Fin.addCases
      (fun ι ↦ by
        change 0 ≤ ((Fin.append zeta_q barZeta_q (Fin.castAdd I ι) : ℤ) : ℝ)
        rw [Fin.append_left]; exact_mod_cast (hZ ι).1)
      (fun ι ↦ by
        change 0 ≤ ((Fin.append zeta_q barZeta_q (Fin.natAdd I ι) : ℤ) : ℝ)
        rw [Fin.append_right]; exact_mod_cast (hZ ι).2) k,
      fun ι ↦ by simpa only [Fin.append_right] using hD ι, fun ι ↦ ?_⟩⟩
  · have hz1 := hZ (Fin.castAdd I ι); have hz2 := hZ (Fin.natAdd I ι)
    simp only [Fin.append_left, Fin.append_right] at hz1 hz2
    exact ⟨by exact_mod_cast hz1, by exact_mod_cast hz2⟩
  · simpa only [Fin.append_right] using hD ι
  · have h := hS ι
    simp only [Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right] at h
    simpa [toEucl_def] using h
  · have h := hS ι
    simp only [Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right]
    simpa [toEucl_def] using h

/-- Direct instantiation inside `BlockAndOrbitDuality`: every feasible solution of
`clusteringBlockFeasible` lifts to an element of `blockMonoid (fun _ : Fin Q ↦
clusteringBlockCone I p)` whose `blockPrimalObj` equals `clusteringBlockObj` (`main.tex:1475-1477`).
-/
theorem clusteringBlock_mem_blockMonoid_and_obj {I Q p : ℕ}
    {ξ : Fin I → EuclideanSpace ℝ (Fin p)} {M : ℝ}
    {zeta : Fin I → Fin Q → ℤ} {chi : Fin Q → EuclideanSpace ℝ (Fin p)}
    {delta : Fin I → Fin Q → ℝ} {barZeta : Fin I → Fin Q → ℤ}
    {barEta : Fin I → Fin Q → ℝ} {eta : Fin I → Fin Q → EuclideanSpace ℝ (Fin p)}
    (hfeas : clusteringBlockFeasible ξ M (zeta, chi, delta, barZeta, barEta, eta)) :
    let K : Fin Q → ProperCone ℝ
        (EuclideanSpace ℝ (Fin (clusteringBlockN1 I + clusteringBlockN2 I p))) :=
      fun _ ↦ clusteringBlockCone I p
    let c : Fin Q → Fin (clusteringBlockN1 I) → ℝ := fun _ _ ↦ 0
    let d : Fin Q → Fin (clusteringBlockN2 I p) → ℝ := fun _ ↦
      Fin.append (Fin.append (0 : Fin p → ℝ) (1 : Fin I → ℝ)) (0 : Fin (I * (1 + p)) → ℝ)
    let x : ∀ _q : Fin Q, (Fin (clusteringBlockN1 I) → ℤ) × (Fin (clusteringBlockN2 I p) → ℝ) :=
      fun q ↦ packClusteringBlock (fun ι ↦ zeta ι q) (fun ι ↦ barZeta ι q) (chi q)
        (fun ι ↦ delta ι q) (fun ι ↦ barEta ι q) (fun ι ↦ eta ι q)
    x ∈ blockMonoid K ∧ blockPrimalObj c d x =
      clusteringBlockObj (zeta, chi, delta, barZeta, barEta, eta) := by
  intro K c d x
  obtain ⟨_, _, _, _, hsoc, hnonneg, hdelta_nn⟩ := hfeas
  refine ⟨mem_blockMonoid_iff.mpr fun q ↦
    (packClusteringBlock_mem_cone_iff (fun ι ↦ zeta ι q) (fun ι ↦ barZeta ι q)
      (chi q) (fun ι ↦ delta ι q) (fun ι ↦ barEta ι q) (fun ι ↦ eta ι q)).mpr
      ⟨fun ι ↦ hnonneg ι q, fun ι ↦ hdelta_nn ι q, fun ι ↦ hsoc ι q⟩, ?_⟩
  simp only [blockPrimalObj_def, primalObj_def, c, d, x, packClusteringBlock, dotProduct,
    Fin.sum_univ_add, Fin.append_left, Fin.append_right, zero_mul, Finset.sum_const_zero,
    add_zero, zero_add, Pi.zero_apply, Pi.one_apply, one_mul, clusteringBlockObj]

/-- Total row count `I + I * Q * p + I * Q + I * Q` of the linear equality system
`\label{eq:rereformulation}` (`main.tex:1462-1466`). -/
abbrev clusteringBlockM (I Q p : ℕ) : ℕ := I + (I * Q * p + (I * Q + I * Q))

/-- Integer block constraint matrix `A_q` (`\label{eq:rereformulation}`, `main.tex:1462-1466`). -/
def clusteringBlockA (I Q p : ℕ) (M : ℝ) (q : Fin Q) :
    Matrix (Fin (clusteringBlockM I Q p)) (Fin (clusteringBlockN1 I)) ℝ :=
  Matrix.of fun r k ↦
    Fin.addCases
      (fun ι ↦ Fin.addCases (fun ι' ↦ if ι' = ι then 1 else 0) (fun _ ↦ 0) k)
      (fun r' ↦ Fin.addCases
        (fun _ ↦ 0)
        (fun r'' ↦ Fin.addCases
          (fun iq ↦
            let pair := finProdFinEquiv.symm iq
            if pair.2 = q then
              Fin.addCases (fun ι' ↦ if ι' = pair.1 then M else 0) (fun _ ↦ 0) k
            else 0)
          (fun iq ↦
            let pair := finProdFinEquiv.symm iq
            if pair.2 = q then
              Fin.addCases (fun ι' ↦ if ι' = pair.1 then 1 else 0)
                (fun ι' ↦ if ι' = pair.1 then 1 else 0) k
            else 0)
          r'')
        r')
      r

/-- Continuous block constraint matrix `G_q` (`\label{eq:rereformulation}`, `main.tex:1462-1466`).
-/
def clusteringBlockG (I Q p : ℕ) (q : Fin Q) :
    Matrix (Fin (clusteringBlockM I Q p)) (Fin (clusteringBlockN2 I p)) ℝ :=
  Matrix.of fun r k ↦
    Fin.addCases
      (fun _ ↦ 0)
      (fun r' ↦ Fin.addCases
        (fun iqs ↦
          let p₁ := finProdFinEquiv.symm iqs
          let p₂ := finProdFinEquiv.symm p₁.1
          if p₂.2 = q then
            Fin.addCases
              (fun kd ↦ Fin.addCases
                (fun s ↦ if s = p₁.2 then 1 else 0)
                (fun _ ↦ 0)
                kd)
              (fun kp ↦
                let pair := finProdFinEquiv.symm kp
                if pair.1 = p₂.1 then
                  Fin.addCases (fun _ ↦ 0) (fun s ↦ if s = p₁.2 then -1 else 0) pair.2
                else 0)
              k
          else 0)
        (fun r'' ↦ Fin.addCases
          (fun iq ↦
            let pair := finProdFinEquiv.symm iq
            if pair.2 = q then
              Fin.addCases
                (fun kd ↦ Fin.addCases
                  (fun _ ↦ 0)
                  (fun ι' ↦ if ι' = pair.1 then -1 else 0)
                  kd)
                (fun kp ↦
                  let pair' := finProdFinEquiv.symm kp
                  if pair'.1 = pair.1 then
                    Fin.addCases (fun _ ↦ 1) (fun _ ↦ 0) pair'.2
                  else 0)
                k
            else 0)
          (fun _ ↦ 0)
          r'')
        r')
      r

/-- Right-hand side vector `b` of `\label{eq:rereformulation}` (`main.tex:1462-1466`). -/
def clusteringBlockB {I p : ℕ} (Q : ℕ) (ξ : Fin I → EuclideanSpace ℝ (Fin p)) (M : ℝ) :
    Fin (clusteringBlockM I Q p) → ℝ :=
  Fin.addCases
    (fun _ ↦ 1)
    (Fin.addCases
      (fun iqs ↦
        let p₁ := finProdFinEquiv.symm iqs
        let p₂ := finProdFinEquiv.symm p₁.1
        (ξ p₂.1).ofLp p₁.2)
      (Fin.addCases (fun _ ↦ M) (fun _ ↦ 1)))

/-- Integer block objective vectors `c_q = 0`. -/
def clusteringBlockC (I Q : ℕ) : Fin Q → Fin (clusteringBlockN1 I) → ℝ := fun _ _ ↦ 0

/-- Continuous block objective vectors `d_q` picking out `∑_ι δ_ι^q`. -/
def clusteringBlockD (I Q p : ℕ) : Fin Q → Fin (clusteringBlockN2 I p) → ℝ := fun _ ↦
  Fin.append (Fin.append (0 : Fin p → ℝ) (1 : Fin I → ℝ)) (0 : Fin (I * (1 + p)) → ℝ)

/-- Inverse unpacking map from a block-MIP vector in `∏ q, (ℤ^{2I} × ℝ^{p + I + I(1 + p)})`
back to the clustering variables `(ζ, χ, δ, \bar{ζ}, \bar{η}, η)`. -/
def unpackClusteringBlock {I Q p : ℕ}
    (x : ∀ _q : Fin Q, (Fin (clusteringBlockN1 I) → ℤ) × (Fin (clusteringBlockN2 I p) → ℝ)) :
    (Fin I → Fin Q → ℤ) × (Fin Q → EuclideanSpace ℝ (Fin p)) × (Fin I → Fin Q → ℝ) ×
      (Fin I → Fin Q → ℤ) × (Fin I → Fin Q → ℝ) ×
      (Fin I → Fin Q → EuclideanSpace ℝ (Fin p)) :=
  (fun ι q ↦ (x q).1 (Fin.castAdd I ι),
   fun q ↦ toEucl fun s ↦ (x q).2 (Fin.castAdd (I * (1 + p)) (Fin.castAdd I s)),
   fun ι q ↦ (x q).2 (Fin.castAdd (I * (1 + p)) (Fin.natAdd p ι)),
   fun ι q ↦ (x q).1 (Fin.natAdd I ι),
   fun ι q ↦ (x q).2 (Fin.natAdd (p + I) (finProdFinEquiv (ι, Fin.castAdd p 0))),
   fun ι q ↦ toEucl fun s ↦
     (x q).2 (Fin.natAdd (p + I) (finProdFinEquiv (ι, Fin.natAdd 1 s))))

private lemma pack_unpackClusteringBlock {I Q p : ℕ}
    (x : ∀ _q : Fin Q, (Fin (clusteringBlockN1 I) → ℤ) × (Fin (clusteringBlockN2 I p) → ℝ)) :
    (fun q ↦ packClusteringBlock (fun ι ↦ (unpackClusteringBlock x).1 ι q)
      (fun ι ↦ (unpackClusteringBlock x).2.2.2.1 ι q)
      ((unpackClusteringBlock x).2.1 q)
      (fun ι ↦ (unpackClusteringBlock x).2.2.1 ι q)
      (fun ι ↦ (unpackClusteringBlock x).2.2.2.2.1 ι q)
      (fun ι ↦ (unpackClusteringBlock x).2.2.2.2.2 ι q)) = x := by
  ext q k
  · refine Fin.addCases (fun ι ↦ ?_) (fun ι ↦ ?_) k
    · change Fin.append (fun ι ↦ (x q).1 (Fin.castAdd I ι))
        (fun ι ↦ (x q).1 (Fin.natAdd I ι)) (Fin.castAdd I ι) = (x q).1 (Fin.castAdd I ι)
      rw [Fin.append_left]
    · change Fin.append (fun ι ↦ (x q).1 (Fin.castAdd I ι))
        (fun ι ↦ (x q).1 (Fin.natAdd I ι)) (Fin.natAdd I ι) = (x q).1 (Fin.natAdd I ι)
      rw [Fin.append_right]
  · refine Fin.addCases (fun kd ↦ ?_) (fun kp ↦ ?_) k
    · refine Fin.addCases (fun s ↦ ?_) (fun ι ↦ ?_) kd
      · simp only [packClusteringBlock, unpackClusteringBlock, toEucl_ofLp]
        rw [Fin.append_left, Fin.append_left]
      · simp only [packClusteringBlock, unpackClusteringBlock]
        rw [Fin.append_left, Fin.append_right]
    · dsimp only [packClusteringBlock]; rw [Fin.append_right]
      have hkp : finProdFinEquiv (finProdFinEquiv.symm kp) = kp :=
        Equiv.apply_symm_apply finProdFinEquiv kp
      cases hpair : (finProdFinEquiv.symm kp).2 using Fin.addCases with
      | left j =>
        fin_cases j
        have hpair0 : (finProdFinEquiv.symm kp).2 = Fin.castAdd p (0 : Fin 1) := hpair
        have hkp' : kp = finProdFinEquiv ((finProdFinEquiv.symm kp).1, Fin.castAdd p 0) := by
          conv_lhs => rw [← hkp]
          congr 1; exact Prod.ext rfl hpair0
        rw [Fin.addCases_left]
        dsimp only [unpackClusteringBlock]
        exact congrArg (x q).2 (congrArg (Fin.natAdd (p + I)) hkp'.symm)
      | right s =>
        have hkp' : kp = finProdFinEquiv ((finProdFinEquiv.symm kp).1, Fin.natAdd 1 s) := by
          conv_lhs => rw [← hkp]
          congr 1; exact Prod.ext rfl hpair
        rw [Fin.addCases_right]
        dsimp only [unpackClusteringBlock]
        exact congrArg (x q).2 (congrArg (Fin.natAdd (p + I)) hkp'.symm)

private lemma clusteringBlock_constraintMap_row1 {I Q p : ℕ} (M : ℝ) (q : Fin Q)
    (zeta_q barZeta_q : Fin I → ℤ) (chi_q : EuclideanSpace ℝ (Fin p))
    (delta_q barEta_q : Fin I → ℝ) (eta_q : Fin I → EuclideanSpace ℝ (Fin p))
    (ι : Fin I) :
    constraintMap (clusteringBlockA I Q p M q) (clusteringBlockG I Q p q)
        (packClusteringBlock zeta_q barZeta_q chi_q delta_q barEta_q eta_q)
        (Fin.castAdd (I * Q * p + (I * Q + I * Q)) ι) =
      (zeta_q ι : ℝ) := by
  simp only [constraintMap_def, Pi.add_apply, mulVec, dotProduct, clusteringBlockA,
    clusteringBlockG, Matrix.of_apply, Fin.addCases_left, zero_mul, Finset.sum_const_zero,
    add_zero, Fin.sum_univ_add, Fin.addCases_right, packClusteringBlock, intVec_apply,
    Fin.append_left, Fin.append_right, ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

private lemma clusteringBlock_constraintMap_row2 {I Q p : ℕ} (M : ℝ) (q : Fin Q)
    (zeta_q barZeta_q : Fin I → ℤ) (chi_q : EuclideanSpace ℝ (Fin p))
    (delta_q barEta_q : Fin I → ℝ) (eta_q : Fin I → EuclideanSpace ℝ (Fin p))
    (ι₀ : Fin I) (q₀ : Fin Q) (s₀ : Fin p) :
    constraintMap (clusteringBlockA I Q p M q) (clusteringBlockG I Q p q)
        (packClusteringBlock zeta_q barZeta_q chi_q delta_q barEta_q eta_q)
        (Fin.natAdd I (Fin.castAdd (I * Q + I * Q)
          (finProdFinEquiv (finProdFinEquiv (ι₀, q₀), s₀)))) =
      if q₀ = q then chi_q.ofLp s₀ - (eta_q ι₀).ofLp s₀ else 0 := by
  rw [constraintMap_def, Pi.add_apply, mulVec, dotProduct, mulVec, dotProduct]
  have hA0 : ∑ k : Fin (clusteringBlockN1 I),
      clusteringBlockA I Q p M q
        (Fin.natAdd I (Fin.castAdd (I * Q + I * Q)
          (finProdFinEquiv (finProdFinEquiv (ι₀, q₀), s₀)))) k *
        intVec (packClusteringBlock zeta_q barZeta_q chi_q delta_q barEta_q eta_q).1 k = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [clusteringBlockA]
  rw [hA0, zero_add]
  have hterm : ∀ k : Fin (clusteringBlockN2 I p),
      clusteringBlockG I Q p q
        (Fin.natAdd I (Fin.castAdd (I * Q + I * Q)
          (finProdFinEquiv (finProdFinEquiv (ι₀, q₀), s₀)))) k *
        (packClusteringBlock zeta_q barZeta_q chi_q delta_q barEta_q eta_q).2 k =
      if q₀ = q then
        Fin.addCases
          (fun kd ↦ Fin.addCases (fun s ↦ if s = s₀ then chi_q.ofLp s₀ else 0) (fun _ ↦ 0) kd)
          (fun kp ↦
            let pair := finProdFinEquiv.symm kp
            if pair.1 = ι₀ then
              Fin.addCases (fun _ ↦ 0)
                (fun s ↦ if s = s₀ then -(eta_q ι₀).ofLp s₀ else 0) pair.2
            else 0)
          k
      else 0 := by
    intro k
    dsimp only [clusteringBlockG, Matrix.of_apply, packClusteringBlock]
    simp only [Fin.addCases_right, Fin.addCases_left, Equiv.symm_apply_apply]
    split_ifs with hqq
    · refine Fin.addCases (fun kd ↦ ?_) (fun kp ↦ ?_) k
      · refine Fin.addCases (fun s ↦ ?_) (fun ι ↦ ?_) kd
        · simp only [Fin.addCases_left, Fin.append_left]
          by_cases hs : s = s₀
          · subst hs; simp
          · simp [hs]
        · simp only [Fin.addCases_left, Fin.addCases_right]
          rw [Fin.append_left, Fin.append_right, zero_mul]
      · simp only [Fin.addCases_right, Fin.append_right]
        split_ifs with hι
        · refine Fin.addCases (fun _ ↦ by simp) (fun s ↦ ?_) (finProdFinEquiv.symm kp).2
          simp only [Fin.addCases_right]
          by_cases hs : s = s₀
          · subst hι hs; simp
          · simp [hs]
        · simp
    · simp
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  split_ifs with hqq
  · simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
      Finset.sum_const_zero, add_zero]
    have hsum_chi : (∑ s : Fin p, if s = s₀ then chi_q.ofLp s₀ else 0) = chi_q.ofLp s₀ := by
      simp
    have hsum_eta : (∑ kp : Fin (I * (1 + p)),
        let pair := finProdFinEquiv.symm kp
        if pair.1 = ι₀ then Fin.addCases (fun _ ↦ (0 : ℝ))
          (fun s ↦ if s = s₀ then -(eta_q ι₀).ofLp s₀ else 0) pair.2 else 0) =
        -(eta_q ι₀).ofLp s₀ := by
      rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single ι₀
        (fun ι _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne)
        (fun h ↦ absurd (Finset.mem_univ ι₀) h)]
      simp [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
    rw [hsum_chi, hsum_eta]; ring
  · simp

private lemma clusteringBlock_constraintMap_row3 {I Q p : ℕ} (M : ℝ) (q : Fin Q)
    (zeta_q barZeta_q : Fin I → ℤ) (chi_q : EuclideanSpace ℝ (Fin p))
    (delta_q barEta_q : Fin I → ℝ) (eta_q : Fin I → EuclideanSpace ℝ (Fin p))
    (ι₀ : Fin I) (q₀ : Fin Q) :
    constraintMap (clusteringBlockA I Q p M q) (clusteringBlockG I Q p q)
        (packClusteringBlock zeta_q barZeta_q chi_q delta_q barEta_q eta_q)
        (Fin.natAdd I (Fin.natAdd (I * Q * p) (Fin.castAdd (I * Q)
          (finProdFinEquiv (ι₀, q₀))))) =
      if q₀ = q then M * (zeta_q ι₀ : ℝ) - delta_q ι₀ + barEta_q ι₀ else 0 := by
  rw [constraintMap_def, Pi.add_apply, mulVec, dotProduct, mulVec, dotProduct]
  have hA : ∑ k : Fin (clusteringBlockN1 I),
      clusteringBlockA I Q p M q
        (Fin.natAdd I (Fin.natAdd (I * Q * p) (Fin.castAdd (I * Q)
          (finProdFinEquiv (ι₀, q₀))))) k *
        intVec (packClusteringBlock zeta_q barZeta_q chi_q delta_q barEta_q eta_q).1 k =
      if q₀ = q then M * (zeta_q ι₀ : ℝ) else 0 := by
    dsimp only [clusteringBlockA, Matrix.of_apply, packClusteringBlock]
    simp only [Fin.addCases_right, Fin.addCases_left, Equiv.symm_apply_apply]
    split_ifs with hqq
    · simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, intVec_apply,
        Fin.append_left, zero_mul, Finset.sum_const_zero, add_zero, ite_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp
  have hG : ∑ k : Fin (clusteringBlockN2 I p),
      clusteringBlockG I Q p q
        (Fin.natAdd I (Fin.natAdd (I * Q * p) (Fin.castAdd (I * Q)
          (finProdFinEquiv (ι₀, q₀))))) k *
        (packClusteringBlock zeta_q barZeta_q chi_q delta_q barEta_q eta_q).2 k =
      if q₀ = q then -delta_q ι₀ + barEta_q ι₀ else 0 := by
    dsimp only [clusteringBlockG, Matrix.of_apply, packClusteringBlock]
    simp only [Fin.addCases_right, Fin.addCases_left, Equiv.symm_apply_apply]
    split_ifs with hqq
    · simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, Fin.append_left,
        Fin.append_right, zero_mul, Finset.sum_const_zero, zero_add]
      have hdelta : (∑ ι : Fin I, (if ι = ι₀ then (-1 : ℝ) else 0) * delta_q ι) =
          -delta_q ι₀ := by simp
      have hbar : (∑ kp : Fin (I * (1 + p)),
          (if (finProdFinEquiv.symm kp).1 = ι₀ then
            Fin.addCases (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) (finProdFinEquiv.symm kp).2 else 0) *
          Fin.addCases (fun _ ↦ barEta_q (finProdFinEquiv.symm kp).1)
            (fun s ↦ (eta_q (finProdFinEquiv.symm kp).1).ofLp s)
            (finProdFinEquiv.symm kp).2) = barEta_q ι₀ := by
        rw [← Equiv.sum_comp finProdFinEquiv]
        simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single ι₀ (fun ι _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hne])
          (fun h ↦ absurd (Finset.mem_univ ι₀) h)]
        simp [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
      rw [hdelta, hbar]
    · simp
  rw [hA, hG]; split_ifs <;> ring

private lemma clusteringBlock_constraintMap_row4 {I Q p : ℕ} (M : ℝ) (q : Fin Q)
    (zeta_q barZeta_q : Fin I → ℤ) (chi_q : EuclideanSpace ℝ (Fin p))
    (delta_q barEta_q : Fin I → ℝ) (eta_q : Fin I → EuclideanSpace ℝ (Fin p))
    (ι₀ : Fin I) (q₀ : Fin Q) :
    constraintMap (clusteringBlockA I Q p M q) (clusteringBlockG I Q p q)
        (packClusteringBlock zeta_q barZeta_q chi_q delta_q barEta_q eta_q)
        (Fin.natAdd I (Fin.natAdd (I * Q * p) (Fin.natAdd (I * Q)
          (finProdFinEquiv (ι₀, q₀))))) =
      if q₀ = q then (zeta_q ι₀ : ℝ) + (barZeta_q ι₀ : ℝ) else 0 := by
  rw [constraintMap_def, Pi.add_apply, mulVec, dotProduct, mulVec, dotProduct]
  have hG0 : ∑ k : Fin (clusteringBlockN2 I p),
      clusteringBlockG I Q p q
        (Fin.natAdd I (Fin.natAdd (I * Q * p) (Fin.natAdd (I * Q)
          (finProdFinEquiv (ι₀, q₀))))) k *
        (packClusteringBlock zeta_q barZeta_q chi_q delta_q barEta_q eta_q).2 k = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      simp only [clusteringBlockG, Matrix.of_apply, Fin.addCases_right, zero_mul]
  rw [hG0, add_zero]
  dsimp only [clusteringBlockA, Matrix.of_apply, packClusteringBlock]
  simp only [Fin.addCases_right, Equiv.symm_apply_apply]
  split_ifs with hqq
  · simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, intVec_apply,
      Fin.append_left, Fin.append_right, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  · simp

private lemma clusteringBlock_eq_iff {I Q p : ℕ}
    (ξ : Fin I → EuclideanSpace ℝ (Fin p)) (M : ℝ)
    (zeta : Fin I → Fin Q → ℤ) (chi : Fin Q → EuclideanSpace ℝ (Fin p))
    (delta : Fin I → Fin Q → ℝ) (barZeta : Fin I → Fin Q → ℤ)
    (barEta : Fin I → Fin Q → ℝ) (eta : Fin I → Fin Q → EuclideanSpace ℝ (Fin p)) :
    let x : ∀ _q : Fin Q,
        (Fin (clusteringBlockN1 I) → ℤ) × (Fin (clusteringBlockN2 I p) → ℝ) :=
      fun q ↦ packClusteringBlock (fun ι ↦ zeta ι q) (fun ι ↦ barZeta ι q) (chi q)
        (fun ι ↦ delta ι q) (fun ι ↦ barEta ι q) (fun ι ↦ eta ι q)
    blockConstraintMap (clusteringBlockA I Q p M) (clusteringBlockG I Q p) x =
        clusteringBlockB Q ξ M ↔
      (∀ ι : Fin I, (∑ q : Fin Q, zeta ι q) = 1) ∧
      (∀ ι : Fin I, ∀ q : Fin Q, eta ι q = chi q - ξ ι) ∧
      (∀ ι : Fin I, ∀ q : Fin Q, barEta ι q = delta ι q + M * (1 - (zeta ι q : ℝ))) ∧
      (∀ ι : Fin I, ∀ q : Fin Q, zeta ι q + barZeta ι q = 1) := by
  intro x
  constructor
  · intro hcon
    refine ⟨fun ι ↦ ?_, fun ι q ↦ ?_, fun ι q ↦ ?_, fun ι q ↦ ?_⟩
    · have hrow := congrFun hcon (Fin.castAdd (I * Q * p + (I * Q + I * Q)) ι)
      simp only [blockConstraintMap_def, Finset.sum_apply, x,
        clusteringBlock_constraintMap_row1, clusteringBlockB, Fin.addCases_left] at hrow
      exact_mod_cast hrow
    · ext s
      have hrow := congrFun hcon (Fin.natAdd I (Fin.castAdd (I * Q + I * Q)
        (finProdFinEquiv (finProdFinEquiv (ι, q), s))))
      simp only [blockConstraintMap_def, Finset.sum_apply, x,
        clusteringBlock_constraintMap_row2, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        clusteringBlockB, Fin.addCases_right, Fin.addCases_left, Equiv.symm_apply_apply] at hrow
      simp only [PiLp.sub_apply]
      linarith
    · have hrow := congrFun hcon (Fin.natAdd I (Fin.natAdd (I * Q * p) (Fin.castAdd (I * Q)
        (finProdFinEquiv (ι, q)))))
      simp only [blockConstraintMap_def, Finset.sum_apply, x,
        clusteringBlock_constraintMap_row3, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        clusteringBlockB, Fin.addCases_right, Fin.addCases_left] at hrow
      linarith
    · have hrow := congrFun hcon (Fin.natAdd I (Fin.natAdd (I * Q * p) (Fin.natAdd (I * Q)
        (finProdFinEquiv (ι, q)))))
      simp only [blockConstraintMap_def, Finset.sum_apply, x,
        clusteringBlock_constraintMap_row4, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        clusteringBlockB, Fin.addCases_right] at hrow
      exact_mod_cast hrow
  · rintro ⟨h1, h2, h3, h4⟩
    ext r
    refine Fin.addCases (fun ι ↦ ?_) (fun r' ↦ Fin.addCases (fun iqs ↦ ?_)
      (fun r'' ↦ Fin.addCases (fun iq ↦ ?_) (fun iq ↦ ?_) r'') r') r
    · simp only [blockConstraintMap_def, Finset.sum_apply, x,
        clusteringBlock_constraintMap_row1, clusteringBlockB, Fin.addCases_left]
      exact_mod_cast h1 ι
    · rcases h_iqs : finProdFinEquiv.symm iqs with ⟨iq, s⟩
      rcases h_iq : finProdFinEquiv.symm iq with ⟨ι, q⟩
      have hrow_idx : iqs = finProdFinEquiv (finProdFinEquiv (ι, q), s) := by
        rw [← Equiv.apply_symm_apply finProdFinEquiv iqs, h_iqs,
          ← Equiv.apply_symm_apply finProdFinEquiv iq, h_iq]
      rw [hrow_idx]
      simp only [blockConstraintMap_def, Finset.sum_apply, x,
        clusteringBlock_constraintMap_row2, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        clusteringBlockB, Fin.addCases_right, Fin.addCases_left, Equiv.symm_apply_apply]
      have hs := congrFun (congrArg WithLp.ofLp (h2 ι q)) s
      simp only [PiLp.sub_apply] at hs
      linarith
    · rcases h_iq : finProdFinEquiv.symm iq with ⟨ι, q⟩
      have hrow_idx : iq = finProdFinEquiv (ι, q) := by
        rw [← Equiv.apply_symm_apply finProdFinEquiv iq, h_iq]
      rw [hrow_idx]
      simp only [blockConstraintMap_def, Finset.sum_apply, x,
        clusteringBlock_constraintMap_row3, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        clusteringBlockB, Fin.addCases_right, Fin.addCases_left]
      linarith [h3 ι q]
    · rcases h_iq : finProdFinEquiv.symm iq with ⟨ι, q⟩
      have hrow_idx : iq = finProdFinEquiv (ι, q) := by
        rw [← Equiv.apply_symm_apply finProdFinEquiv iq, h_iq]
      rw [hrow_idx]
      simp only [blockConstraintMap_def, Finset.sum_apply, x,
        clusteringBlock_constraintMap_row4, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        clusteringBlockB, Fin.addCases_right]
      exact_mod_cast h4 ι q

/-- Exact feasibility equivalence between the lifted block-conic clustering formulation
`\label{eq:rereformulation}` and `blockPrimalFeasible`. -/
theorem clusteringBlock_blockPrimalFeasible_iff {I Q p : ℕ}
    {ξ : Fin I → EuclideanSpace ℝ (Fin p)} {M : ℝ}
    {zeta : Fin I → Fin Q → ℤ} {chi : Fin Q → EuclideanSpace ℝ (Fin p)}
    {delta : Fin I → Fin Q → ℝ} {barZeta : Fin I → Fin Q → ℤ}
    {barEta : Fin I → Fin Q → ℝ} {eta : Fin I → Fin Q → EuclideanSpace ℝ (Fin p)} :
    clusteringBlockFeasible ξ M (zeta, chi, delta, barZeta, barEta, eta) ↔
      (fun q : Fin Q ↦ packClusteringBlock (fun ι ↦ zeta ι q) (fun ι ↦ barZeta ι q)
        (chi q) (fun ι ↦ delta ι q) (fun ι ↦ barEta ι q) (fun ι ↦ eta ι q)) ∈
      blockPrimalFeasible (clusteringBlockA I Q p M) (clusteringBlockG I Q p)
        (clusteringBlockB Q ξ M) (fun _ : Fin Q ↦ clusteringBlockCone I p) := by
  rw [mem_blockPrimalFeasible_iff, mem_blockMonoid_iff]
  simp only [packClusteringBlock_mem_cone_iff,
    clusteringBlock_eq_iff ξ M zeta chi delta barZeta barEta eta]
  constructor
  · rintro ⟨h1, h2, h3, h4, hsoc, hnn, hdn⟩
    exact ⟨fun q ↦ ⟨fun ι ↦ hnn ι q, fun ι ↦ hdn ι q, fun ι ↦ hsoc ι q⟩, h1, h2, h3, h4⟩
  · rintro ⟨hm, h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, h4, fun ι q ↦ (hm q).2.2 ι, fun ι q ↦ (hm q).1 ι,
      fun ι q ↦ (hm q).2.1 ι⟩

/-- Exact optimal-value equivalence equating the lifted clustering formulation
`\label{eq:rereformulation}` with `blockPrimalOptVal` of `BlockAndOrbitDuality`
(`\label{eq:genX_MIP-block}`, `main.tex:1475-1477`). -/
theorem clusteringBlock_blockPrimalOptVal_eq {I Q p : ℕ}
    (ξ : Fin I → EuclideanSpace ℝ (Fin p)) (M : ℝ) :
    blockPrimalOptVal (clusteringBlockA I Q p M) (clusteringBlockG I Q p)
        (clusteringBlockB Q ξ M) (clusteringBlockC I Q) (clusteringBlockD I Q p)
        (fun _ : Fin Q ↦ clusteringBlockCone I p) =
      clusteringBlockOptVal Q ξ M := by
  rw [blockPrimalOptVal_def, clusteringBlockOptVal]
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro _ ⟨⟨zeta, chi, delta, barZeta, barEta, eta⟩, hfeas, rfl⟩
    have hfeas' := (clusteringBlock_blockPrimalFeasible_iff (ξ := ξ) (M := M)).mp hfeas
    have hobj : blockPrimalObj (clusteringBlockC I Q) (clusteringBlockD I Q p)
        (fun q ↦ packClusteringBlock (fun ι ↦ zeta ι q) (fun ι ↦ barZeta ι q)
          (chi q) (fun ι ↦ delta ι q) (fun ι ↦ barEta ι q) (fun ι ↦ eta ι q)) =
        clusteringBlockObj (zeta, chi, delta, barZeta, barEta, eta) :=
      (clusteringBlock_mem_blockMonoid_and_obj hfeas).2
    exact (sInf_le (Set.mem_image_of_mem _ hfeas')).trans_eq (congrArg Real.toEReal hobj)
  · rintro _ ⟨x, hx, rfl⟩
    let u := unpackClusteringBlock x
    have hx_eq : (fun q ↦ packClusteringBlock (fun ι ↦ u.1 ι q) (fun ι ↦ u.2.2.2.1 ι q)
        (u.2.1 q) (fun ι ↦ u.2.2.1 ι q) (fun ι ↦ u.2.2.2.2.1 ι q)
        (fun ι ↦ u.2.2.2.2.2 ι q)) = x := pack_unpackClusteringBlock x
    have hfeas : clusteringBlockFeasible ξ M u := by
      rw [clusteringBlock_blockPrimalFeasible_iff]
      change (fun q ↦ packClusteringBlock (fun ι ↦ u.1 ι q)
        (fun ι ↦ u.2.2.2.1 ι q) (u.2.1 q) (fun ι ↦ u.2.2.1 ι q)
        (fun ι ↦ u.2.2.2.2.1 ι q) (fun ι ↦ u.2.2.2.2.2 ι q)) ∈ _
      rwa [hx_eq]
    have hobj : clusteringBlockObj u =
        blockPrimalObj (clusteringBlockC I Q) (clusteringBlockD I Q p) x := by
      have h2 : blockPrimalObj (clusteringBlockC I Q) (clusteringBlockD I Q p) x =
          blockPrimalObj (clusteringBlockC I Q) (clusteringBlockD I Q p)
            (fun q ↦ packClusteringBlock (fun ι ↦ u.1 ι q) (fun ι ↦ u.2.2.2.1 ι q)
              (u.2.1 q) (fun ι ↦ u.2.2.1 ι q) (fun ι ↦ u.2.2.2.2.1 ι q)
              (fun ι ↦ u.2.2.2.2.2 ι q)) := by
        rw [hx_eq]
      rw [h2]
      exact (clusteringBlock_mem_blockMonoid_and_obj hfeas).2.symm
    exact (sInf_le (Set.mem_image_of_mem _ hfeas)).trans_eq (congrArg Real.toEReal hobj)

end ClusteringReformulation
end Papers.arxiv_2410_21467

