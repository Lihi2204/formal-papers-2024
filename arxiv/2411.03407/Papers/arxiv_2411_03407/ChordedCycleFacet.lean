module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannik Irmai, Lucas Fabian Naumann, Bjoern
   Andres, "Chorded cycle facets of the clique partitioning polytope", arXiv:2411.03407 (v1),
   https://arxiv.org/abs/2411.03407. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import Papers.arxiv_2411_03407.ChordedCycleLongCoeffs
public import Papers.arxiv_2411_03407.ChordedCycleNecessity
public import Papers.arxiv_2411_03407.ZeroLifting

/-!
# Main Facet Characterization and Paired Chorded Cycle Inequalities

Assembly of the main theorem of the paper (`thm:main-theorem`), its zero-lifted version for
arbitrary $\mathrm{CP}_n$ ($k \le n$), Remark 1 on paired $q$- and $p$-chorded $k$-cycle
inequalities when $k = p q + 1$, and concrete non-vacuity and asymmetry witnesses:

- **Main theorem (`thm:main-theorem`)**: `qChordedCycle_unique_normal_of_cond`,
  `qChordedCycle_inducesFacet_of_cond`, `qChordedCycle_inducesFacet_iff`, and
  `qChordedCycle_lifted_inducesFacet_iff`.
- **Remark 1 (paired chorded cycle inequalities)**: `qChordedCycle_paired_valid`,
  `qChordedCycle_paired_lower_inducesFacet_iff`, and `qChordedCycle_paired_facet_asymmetry`
  ($k = 16, q = 5, p = 3$: the lower inequality induces a facet of $\mathrm{CP}_{16}$ while the
  upper inequality does not).
- **Concrete non-vacuity witnesses**: `qChordedCycle_facet_witnesses` verifying joint satisfiability
  and facetness across all regimes ($k = 13, q = 3$ from `fig:cycle-partition`; $k = 10, q = 3$;
  $k = 13, q = 4$; and the non-facet $k = 16, q = 5$).

## Source correspondence

- `sections/chorded-cycles.tex` (`arXiv:2411.03407v1`, Section 4,
  `thm:main-theorem` and Remark 1, lines 82–88, 152–159, 349–359).
-/

public section

open Finset Set

namespace Papers.arxiv_2411_03407

/-! ### 1. Sufficiency and Main Theorem (`thm:main-theorem`) -/

section MainTheorem

/-- Under Conditions `(i)` and `(ii)` of Theorem `thm:main-theorem`, every functional `b`
satisfying `b ⬝ᵥ x^P = β` on all partitions attaining equality in the $q$-chorded $k$-cycle
inequality is a scalar multiple of `qChordedCycleVec k q hq2 hqk`. -/
theorem qChordedCycle_unique_normal_of_cond {k q : ℕ} (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    (hk_mod : k % q = 1) (hcond2 : k = 3 * q + 1 → q = 3 ∨ Even q)
    {b : CompleteEdge k → ℝ} {β : ℝ}
    (hb_eq : ∀ P : Finpartition (Finset.univ : Finset (Fin k)),
      qChordedCycleVec k q hq2 hqk ⬝ᵥ partitionVec P = qChordedCycleRHS k q →
      b ⬝ᵥ partitionVec P = β) :
    ∃ lam : ℝ, b = lam • qChordedCycleVec k q hq2 hqk := by
  let hk : 2 ≤ k := by omega
  have h2q_ne : 2 * q ≠ k := by
    intro h2q
    have hmod : (2 * q) % q = 0 := Nat.mul_mod_left 2 q
    rw [h2q, hk_mod] at hmod
    omega
  obtain ⟨lam, hlam⟩ := b_cycleEdge_eq_and_qChord_eq_neg hq2 hqk hk_mod hb_eq
  refine ⟨lam, ?_⟩
  ext e
  obtain ⟨i, p, hp1, hpk, rfl⟩ := exists_chordEdge_le_half hk e
  let hp0 : (p : ZMod k) ≠ 0 := natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega)
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hp1_eq : p = 1
  · subst hp1_eq
    have h1 : chordEdge hk i ((1 : ℕ) : ZMod k) hp0 = cycleEdge hk i := by
      simp only [Nat.cast_one, chordEdge_one]
    rw [h1, qChordedCycleVec_cycleEdge hq2 hqk hk i, mul_one]
    exact (hlam i).1
  · by_cases hpq : p = q
    · subst hpq
      have hq_val := qChordedCycleVec_qChord hq2 hqk hk hp0 i
      simp only [h2q_ne, ↓reduceIte] at hq_val
      rw [hq_val, mul_neg_one]
      exact (hlam i).2
    · have ha0 := qChordedCycleVec_chordEdge_of_ne hq2 hqk hk i hp1 hpk hpq hp0
      simp only [hp1_eq, ↓reduceIte] at ha0
      rw [ha0, mul_zero]
      rcases lt_or_gt_of_ne hpq with hp_lt | hp_gt
      · exact b_short_chord_eq_zero hq2 hqk hk_mod hb_eq i (by omega) (by omega) hp0
      · exact b_long_chord_eq_zero hq2 hqk hk_mod hcond2 hb_eq i (by omega) hpk hp0

/-- Sufficiency direction of Theorem `thm:main-theorem`: Conditions `(i)` and `(ii)` imply that
the $q$-chorded $k$-cycle inequality induces a facet of $\mathrm{CP}_k$. -/
theorem qChordedCycle_inducesFacet_of_cond {k q : ℕ} (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    (hk_mod : k % q = 1) (hcond2 : k = 3 * q + 1 → q = 3 ∨ Even q) :
    InducesFacet (qChordedCycleVec k q hq2 hqk) (qChordedCycleRHS k q) := by
  obtain ⟨m, hk_eq, hm2, _⟩ := mod_one_div_decomp hq2 hqk hk_mod
  have hne : ∃ P : Finpartition (Finset.univ : Finset (Fin k)),
      qChordedCycleVec k q hq2 hqk ⬝ᵥ partitionVec P = qChordedCycleRHS k q :=
    ⟨cyclicPartition (by omega : 2 ≤ k) 0 ((q + 1) :: List.replicate (m - 1) q),
      qChordedCycle_dotProduct_oneLong hq2 hm2 hk_eq 0⟩
  exact inducesFacet_of_unique_partition_normal (qChordedCycle_valid k q hq2 hqk) hne
    (qChordedCycleVec_ne_zero k q hq2 hqk) fun b β _ hb_eq ↦
      qChordedCycle_unique_normal_of_cond hq2 hqk hk_mod hcond2 hb_eq

/-- Main Theorem (`thm:main-theorem`): for any $q, k \in \mathbb{N}$ with $2 \le q \le k / 2$,
the $q$-chorded $k$-cycle inequality induces a facet of $\mathrm{CP}_k$ if and only if:
`(i)` $k \equiv 1 \pmod q$, and `(ii)` if $k = 3q + 1$ then $q = 3$ or $q$ is even. -/
theorem qChordedCycle_inducesFacet_iff {k q : ℕ} (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k) :
    InducesFacet (qChordedCycleVec k q hq2 hqk) (qChordedCycleRHS k q) ↔
      k % q = 1 ∧ (k = 3 * q + 1 → q = 3 ∨ Even q) :=
  ⟨fun hf ↦ ⟨mod_eq_one_of_inducesFacet hq2 hqk hf,
      three_mul_add_one_cond_of_inducesFacet hq2 hqk hf⟩,
    fun ⟨h1, h2⟩ ↦ qChordedCycle_inducesFacet_of_cond hq2 hqk h1 h2⟩

/-- Zero-lifted Main Theorem (`thm:main-theorem` + `thm:zero-lifting`): for any $2 \le q \le k / 2$
and $k \le n$, the zero-lifted $q$-chorded $k$-cycle inequality induces a facet of $\mathrm{CP}_n$
if and only if $k \equiv 1 \pmod q$ and ($k = 3q + 1 \to q = 3 \lor \mathrm{Even}\ q$). -/
theorem qChordedCycle_lifted_inducesFacet_iff {k q n : ℕ} (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    (hkn : k ≤ n) :
    InducesFacet (liftEdgeVec hkn (qChordedCycleVec k q hq2 hqk)) (qChordedCycleRHS k q) ↔
      k % q = 1 ∧ (k = 3 * q + 1 → q = 3 ∨ Even q) := by
  rw [← qChordedCycle_inducesFacet_iff hq2 hqk]
  exact ⟨inducesFacet_of_liftEdgeVec hkn, zeroLifting (by omega : 3 ≤ k) hkn⟩

end MainTheorem

/-! ### 2. Remark 1: Paired $q$- and $p$-Chorded $k$-Cycle Inequalities -/

section PairedRemark

/-- Vertex permutation of `Fin k` induced by multiplication by `q` on $\mathbb{Z}_k$ when
$k = p q + 1$ ($p, q \ge 2$). -/
def mulQPerm {k p q : ℕ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hk_eq : k = p * q + 1) :
    Equiv.Perm (Fin k) :=
  let hk : 2 ≤ k := by nlinarith
  let hqp : (q : ZMod k) * (-(p : ZMod k)) = 1 := by
    have hmul : (p : ZMod k) * (q : ZMod k) = -1 := by
      have h0 : ((p * q + 1 : ℕ) : ZMod k) = 0 := by rw [← hk_eq, ZMod.natCast_self]
      push_cast at h0
      linear_combination h0
    calc (q : ZMod k) * -(p : ZMod k) = -((p : ZMod k) * (q : ZMod k)) := by ring
      _ = 1 := by rw [hmul, neg_neg]
  let mulQ : ZMod k ≃ ZMod k :=
    { toFun := fun i ↦ (q : ZMod k) * i
      invFun := fun i ↦ -(p : ZMod k) * i
      left_inv := fun i ↦ by
        calc -(p : ZMod k) * ((q : ZMod k) * i) = ((q : ZMod k) * -(p : ZMod k)) * i := by ring
          _ = i := by rw [hqp, one_mul]
      right_inv := fun i ↦ by
        calc (q : ZMod k) * (-(p : ZMod k) * i) = ((q : ZMod k) * -(p : ZMod k)) * i := by ring
          _ = i := by rw [hqp, one_mul] }
  (zmodFin hk).symm.trans (mulQ.trans (zmodFin hk))

private lemma mulQPerm_zmodFin {k p q : ℕ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hk_eq : k = p * q + 1)
    (i : ZMod k) :
    mulQPerm hp2 hq2 hk_eq (zmodFin (by nlinarith : 2 ≤ k) i) =
      zmodFin (by nlinarith : 2 ≤ k) ((q : ZMod k) * i) := by
  simp [mulQPerm]

/-- Edge permutation of `CompleteEdge k` induced by `mulQPerm`. -/
def mulQEdgePerm {k p q : ℕ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hk_eq : k = p * q + 1) :
    Equiv.Perm (CompleteEdge k) :=
  let σ := mulQPerm hp2 hq2 hk_eq
  let mapEdge (τ : Equiv.Perm (Fin k)) (e : CompleteEdge k) : CompleteEdge k :=
    ⟨Sym2.map τ e.1, by
      rcases e with ⟨u, hu⟩
      induction u using Sym2.ind with
      | _ a b =>
        rw [(CompleteGraph k).mem_edgeSet] at hu
        change s(τ a, τ b) ∈ (CompleteGraph k).edgeSet
        rw [(CompleteGraph k).mem_edgeSet]
        exact fun h ↦ hu (τ.injective h)⟩
  { toFun := mapEdge σ
    invFun := mapEdge σ.symm
    left_inv := fun e ↦ by
      apply Subtype.ext
      change Sym2.map σ.symm (Sym2.map σ e.1) = e.1
      rw [Sym2.map_map]
      simp
    right_inv := fun e ↦ by
      apply Subtype.ext
      change Sym2.map σ (Sym2.map σ.symm e.1) = e.1
      rw [Sym2.map_map]
      simp }

private lemma mulQEdgePerm_edgePair {k p q : ℕ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hk_eq : k = p * q + 1)
    (u v : Fin k) (huv : u ≠ v) :
    mulQEdgePerm hp2 hq2 hk_eq (edgePair u v huv) =
      edgePair (mulQPerm hp2 hq2 hk_eq u) (mulQPerm hp2 hq2 hk_eq v)
        (fun h ↦ huv ((mulQPerm hp2 hq2 hk_eq).injective h)) := rfl

private lemma mulQEdgePerm_cycleEdge {k p q : ℕ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q)
    (hk_eq : k = p * q + 1) (i : ZMod k) :
    mulQEdgePerm hp2 hq2 hk_eq (cycleEdge (by nlinarith : 2 ≤ k) i) =
      chordEdge (by nlinarith : 2 ≤ k) ((q : ZMod k) * i) (q : ZMod k)
        (q_ne_zero_zmod hq2 (by nlinarith)) := by
  rw [cycleEdge_def, chordEdge_def, chordEdge_def, mulQEdgePerm_edgePair, edgePair_eq_iff]
  left
  refine ⟨mulQPerm_zmodFin hp2 hq2 hk_eq i, ?_⟩
  rw [mulQPerm_zmodFin hp2 hq2 hk_eq (i + 1)]
  congr 1; ring

private lemma mulQEdgePerm_pChord {k p q : ℕ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q)
    (hk_eq : k = p * q + 1) (i : ZMod k) :
    mulQEdgePerm hp2 hq2 hk_eq
      (chordEdge (by nlinarith : 2 ≤ k) i (p : ZMod k) (q_ne_zero_zmod hp2 (by nlinarith))) =
      cycleEdge (by nlinarith : 2 ≤ k) ((q : ZMod k) * i - 1) := by
  have hpq_neg : (q : ZMod k) * (p : ZMod k) = -1 := by
    have h0 : ((p * q + 1 : ℕ) : ZMod k) = 0 := by rw [← hk_eq, ZMod.natCast_self]
    push_cast at h0
    linear_combination h0
  rw [chordEdge_def, cycleEdge_def, chordEdge_def, mulQEdgePerm_edgePair, edgePair_eq_iff]
  right
  refine ⟨?_, ?_⟩
  · rw [mulQPerm_zmodFin hp2 hq2 hk_eq i]
    congr 1; ring
  · rw [mulQPerm_zmodFin hp2 hq2 hk_eq (i + (p : ZMod k))]
    congr 1
    calc (q : ZMod k) * (i + (p : ZMod k)) = (q : ZMod k) * i + (q : ZMod k) * (p : ZMod k) :=
          by ring
      _ = (q : ZMod k) * i - 1 := by rw [hpq_neg]; ring

private lemma permute_vec_mem_cliquePartitionPolytope {k : ℕ} (σ : Equiv.Perm (Fin k))
    (τ : Equiv.Perm (CompleteEdge k))
    (hτ : ∀ u v : Fin k, ∀ huv : u ≠ v,
      τ (edgePair u v huv) = edgePair (σ u) (σ v) (fun h ↦ huv (σ.injective h)))
    {x : CompleteEdge k → ℝ} (hx : x ∈ cliquePartitionPolytope k) :
    x ∘ τ ∈ cliquePartitionPolytope k := by
  classical
  let L : (CompleteEdge k → ℝ) →ₗ[ℝ] (CompleteEdge k → ℝ) :=
    { toFun := fun y ↦ y ∘ τ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  change L x ∈ cliquePartitionPolytope k
  rw [cliquePartitionPolytope_eq_convexHull_range] at hx ⊢
  have hmem : L x ∈ L '' convexHull ℝ (Set.range (partitionVec (n := k))) := ⟨x, hx, rfl⟩
  rw [LinearMap.image_convexHull] at hmem
  refine convexHull_mono ?_ hmem
  rintro _ ⟨_, ⟨P, rfl⟩, rfl⟩
  let P' : Finpartition (Finset.univ : Finset (Fin k)) :=
    Finpartition.ofSetoid (Setoid.ker fun v : Fin k ↦ P.part (σ v))
  refine ⟨P', ?_⟩
  ext e
  induction e using CompleteEdge.ind with
  | h u v huv =>
    change partitionVec P' (edgePair u v huv) = partitionVec P (τ (edgePair u v huv))
    rw [hτ u v huv, partitionVec_edgePair, partitionVec_edgePair]
    refine if_congr ?_ rfl rfl
    rw [inSamePart_iff_part_eq, inSamePart_iff_part_eq,
      ← P'.mem_part_iff_part_eq_part (Finset.mem_univ u) (Finset.mem_univ v)]
    dsimp only [P']
    rw [Finpartition.mem_part_ofSetoid_iff_rel]
    exact eq_comm

private lemma qChordedCycleVec_neg_comp_mulQ {k p q : ℕ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q)
    (hk_eq : k = p * q + 1) (x : CompleteEdge k → ℝ) :
    -(qChordedCycleVec k q hq2 (by nlinarith) ⬝ᵥ x) =
      qChordedCycleVec k p hp2 (by nlinarith) ⬝ᵥ (x ∘ mulQEdgePerm hp2 hq2 hk_eq) := by
  let _ : NeZero k := ⟨by nlinarith⟩
  let hk : 2 ≤ k := by nlinarith
  have hqk : 2 * q ≤ k := by nlinarith
  have hpk : 2 * p ≤ k := by nlinarith
  rw [qChordedCycleVec_dotProduct hq2 hqk hk (q_ne_zero_zmod hq2 hqk),
    qChordedCycleVec_dotProduct hp2 hpk hk (q_ne_zero_zmod hp2 hpk),
    ← Finset.sum_neg_distrib]
  simp only [Function.comp_apply, mulQEdgePerm_cycleEdge hp2 hq2 hk_eq,
    mulQEdgePerm_pChord hp2 hq2 hk_eq, neg_sub]
  let hmul_equiv : ZMod k ≃ ZMod k :=
    (zmodFin hk).trans ((mulQPerm hp2 hq2 hk_eq).trans (zmodFin hk).symm)
  have hmul_apply : ∀ i : ZMod k, hmul_equiv i = (q : ZMod k) * i := fun i ↦ by
    dsimp only [hmul_equiv, Equiv.trans_apply]
    rw [mulQPerm_zmodFin hp2 hq2 hk_eq, zmodFin_symm_apply_self]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1
  · exact (Fintype.sum_equiv hmul_equiv
      (fun i ↦ x (chordEdge hk ((q : ZMod k) * i) (q : ZMod k) (q_ne_zero_zmod hq2 hqk)))
      (fun j ↦ x (chordEdge hk j (q : ZMod k) (q_ne_zero_zmod hq2 hqk)))
      (fun i ↦ by rw [hmul_apply])).symm
  · have hshift : (∑ i : ZMod k, x (cycleEdge hk ((q : ZMod k) * i - 1))) =
        ∑ j : ZMod k, x (cycleEdge hk (j - 1)) :=
      Fintype.sum_equiv hmul_equiv _ _ fun i ↦ by rw [hmul_apply]
    rw [hshift]
    exact (Fintype.sum_equiv (Equiv.subRight (1 : ZMod k)) _ _ fun _ ↦ rfl).symm

/-- Remark 1 (`chorded-cycles.tex` lines 349–359): for $k = p q + 1$ with $2 \le p, q$, every
$x \in \mathrm{CP}_k$ satisfies both paired inequalities
$-(k - q - 1) \le \sum_{i \in \mathbb{Z}_k} (x_{\{i, i+1\}} - x_{\{i, i+q\}}) \le k - p - 1$. -/
theorem qChordedCycle_paired_valid {k p q : ℕ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hk_eq : k = p * q + 1)
    {x : CompleteEdge k → ℝ} (hx : x ∈ cliquePartitionPolytope k) :
    -((k : ℝ) - (q : ℝ) - 1) ≤ qChordedCycleVec k q hq2 (by nlinarith) ⬝ᵥ x ∧
      qChordedCycleVec k q hq2 (by nlinarith) ⬝ᵥ x ≤ (k : ℝ) - (p : ℝ) - 1 := by
  have hceil_q : Nat.ceil ((k : ℝ) / (q : ℝ)) = p + 1 :=
    ceil_div_mul_add_one hq2 (by omega) hk_eq
  have hceil_p : Nat.ceil ((k : ℝ) / (p : ℝ)) = q + 1 :=
    ceil_div_mul_add_one hp2 (by omega) (by rw [hk_eq, mul_comm])
  have hupper := qChordedCycle_valid k q hq2 (by nlinarith) x hx
  rw [qChordedCycleRHS_def, hceil_q] at hupper
  have hx' : x ∘ mulQEdgePerm hp2 hq2 hk_eq ∈ cliquePartitionPolytope k :=
    permute_vec_mem_cliquePartitionPolytope (mulQPerm hp2 hq2 hk_eq)
      (mulQEdgePerm hp2 hq2 hk_eq) (mulQEdgePerm_edgePair hp2 hq2 hk_eq) hx
  have hlower := qChordedCycle_valid k p hp2 (by nlinarith) _ hx'
  rw [← qChordedCycleVec_neg_comp_mulQ hp2 hq2 hk_eq x, qChordedCycleRHS_def, hceil_p] at hlower
  push_cast at hupper hlower
  exact ⟨by linarith, by linarith⟩

/-- In the paired inequality of Remark 1 ($k = p q + 1$ with $2 \le p, q$), the lower inequality
$-a^\top x \le k - q - 1$ induces a facet of $\mathrm{CP}_k$ if and only if the $p$-chorded
$k$-cycle inequality induces a facet of $\mathrm{CP}_k$ (i.e. $k = 3p + 1 \to p = 3 \lor
\mathrm{Even}\ p$). -/
theorem qChordedCycle_paired_lower_inducesFacet_iff {k p q : ℕ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q)
    (hk_eq : k = p * q + 1) :
    InducesFacet (-qChordedCycleVec k q hq2 (by nlinarith)) ((k : ℝ) - (q : ℝ) - 1) ↔
      (k = 3 * p + 1 → p = 3 ∨ Even p) := by
  have hpk : 2 * p ≤ k := by nlinarith
  have hceil_p : Nat.ceil ((k : ℝ) / (p : ℝ)) = q + 1 :=
    ceil_div_mul_add_one hp2 (by omega) (by rw [hk_eq, mul_comm])
  have hrhs_p : qChordedCycleRHS k p = (k : ℝ) - (q : ℝ) - 1 := by
    rw [qChordedCycleRHS_def, hceil_p]; push_cast; ring
  have hk_mod_p : k % p = 1 := by
    rw [hk_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]
  rw [← hrhs_p]
  have hequiv_facet :
      InducesFacet (-qChordedCycleVec k q hq2 (by nlinarith)) (qChordedCycleRHS k p) ↔
        InducesFacet (qChordedCycleVec k p hp2 hpk) (qChordedCycleRHS k p) := by
    let τ := mulQEdgePerm hp2 hq2 hk_eq
    let σ := mulQPerm hp2 hq2 hk_eq
    let Φ : (CompleteEdge k → ℝ) ≃ᵃ[ℝ] (CompleteEdge k → ℝ) :=
      (LinearEquiv.funCongrLeft ℝ ℝ τ).toAffineEquiv
    have hΦ_apply : ∀ x : CompleteEdge k → ℝ, Φ x = x ∘ τ := fun _ ↦ rfl
    have hΦ_symm_apply : ∀ x : CompleteEdge k → ℝ, Φ.symm x = x ∘ τ.symm := fun _ ↦ rfl
    have hτ_symm_pair : ∀ u v : Fin k, ∀ huv : u ≠ v,
        τ.symm (edgePair u v huv) =
          edgePair (σ.symm u) (σ.symm v) (fun h ↦ huv (σ.symm.injective h)) := fun _ _ _ ↦ rfl
    have hΦ_poly : Φ '' cliquePartitionPolytope k = cliquePartitionPolytope k := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact permute_vec_mem_cliquePartitionPolytope σ τ (mulQEdgePerm_edgePair hp2 hq2 hk_eq) hx
      · intro hy
        refine ⟨Φ.symm y,
          permute_vec_mem_cliquePartitionPolytope σ.symm τ.symm hτ_symm_pair hy,
          Φ.apply_symm_apply y⟩
    have hdot_eq : ∀ x : CompleteEdge k → ℝ,
        (-qChordedCycleVec k q hq2 (by nlinarith)) ⬝ᵥ x =
          qChordedCycleVec k p hp2 hpk ⬝ᵥ Φ x := fun x ↦ by
      rw [neg_dotProduct, hΦ_apply]
      exact qChordedCycleVec_neg_comp_mulQ hp2 hq2 hk_eq x
    have hΦ_face :
        Φ '' InducedFace (-qChordedCycleVec k q hq2 (by nlinarith)) (qChordedCycleRHS k p) =
          InducedFace (qChordedCycleVec k p hp2 hpk) (qChordedCycleRHS k p) := by
      ext y
      constructor
      · rintro ⟨x, ⟨hxP, hx_eq⟩, rfl⟩
        exact ⟨hΦ_poly ▸ ⟨x, hxP, rfl⟩, (hdot_eq x).symm.trans hx_eq⟩
      · rintro ⟨hyP, hy_eq⟩
        have hxP : Φ.symm y ∈ cliquePartitionPolytope k :=
          permute_vec_mem_cliquePartitionPolytope σ.symm τ.symm hτ_symm_pair hyP
        refine ⟨Φ.symm y, ⟨hxP, ?_⟩, Φ.apply_symm_apply y⟩
        rw [hdot_eq, Φ.apply_symm_apply]
        exact hy_eq
    have hvalid_iff :
        ValidInequality (-qChordedCycleVec k q hq2 (by nlinarith)) (qChordedCycleRHS k p) ↔
          ValidInequality (qChordedCycleVec k p hp2 hpk) (qChordedCycleRHS k p) := by
      constructor
      · intro hv y hy
        have hxP : Φ.symm y ∈ cliquePartitionPolytope k :=
          permute_vec_mem_cliquePartitionPolytope σ.symm τ.symm hτ_symm_pair hy
        have h := hv (Φ.symm y) hxP
        rwa [hdot_eq, Φ.apply_symm_apply] at h
      · intro hv x hx
        rw [hdot_eq]
        exact hv (Φ x) (hΦ_poly ▸ ⟨x, hx, rfl⟩)
    constructor
    · intro hf
      refine ⟨hvalid_iff.mp hf.1, ?_⟩
      rw [← hΦ_poly, ← hΦ_face]
      exact (Convex.isFacet_image_affineEquiv Φ _ _).mpr hf.2
    · intro hf
      refine ⟨hvalid_iff.mpr hf.1, ?_⟩
      refine (Convex.isFacet_image_affineEquiv Φ _ _).mp ?_
      rw [hΦ_poly, hΦ_face]
      exact hf.2
  rw [hequiv_facet, qChordedCycle_inducesFacet_iff hp2 hpk]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hk_mod_p, h⟩⟩

/-- Paired-inequality facet asymmetry witness (`k = 16, q = 5, p = 3`): for $16 = 3 \cdot 5 + 1$,
the lower inequality $-a^\top x \le 10$ (equivalent to the $3$-chorded $16$-cycle inequality)
induces a facet of $\mathrm{CP}_{16}$, whereas the upper inequality $a^\top x \le 12$ (the
$5$-chorded $16$-cycle inequality, with $16 = 3 \cdot 5 + 1$ and $5$ odd) does not. -/
theorem qChordedCycle_paired_facet_asymmetry :
    InducesFacet (-qChordedCycleVec 16 5 (by omega) (by omega)) 10 ∧
      ¬ InducesFacet (qChordedCycleVec 16 5 (by omega) (by omega)) (qChordedCycleRHS 16 5) := by
  constructor
  · have h := (qChordedCycle_paired_lower_inducesFacet_iff (k := 16) (p := 3) (q := 5)
      (by omega) (by omega) rfl).mpr (fun _ ↦ Or.inl rfl)
    have h10 : ((16 : ℕ) : ℝ) - ((5 : ℕ) : ℝ) - 1 = 10 := by norm_num
    rwa [h10] at h
  · rw [qChordedCycle_inducesFacet_iff]
    rintro ⟨_, h2⟩
    rcases h2 rfl with h53 | ⟨r, hr⟩ <;> omega

end PairedRemark

/-! ### 3. Concrete Non-Vacuity Witnesses Across All Regimes -/

section ConcreteWitnesses

/-- Non-vacuity and regime witnesses for Theorem `thm:main-theorem` across all cases:
- $k = 13, q = 3$ ($m = 4 \ge 4$, `fig:cycle-partition`): induces a facet of $\mathrm{CP}_{13}$
  and its zero-lifting induces a facet of $\mathrm{CP}_{15}$;
- $k = 10, q = 3$ ($m = 3, q = 3$): induces a facet of $\mathrm{CP}_{10}$;
- $k = 13, q = 4$ ($m = 3, q = 4$ even): induces a facet of $\mathrm{CP}_{13}$;
- $k = 7, q = 2$ ($m = 3, q = 2$ even): induces a facet of $\mathrm{CP}_7$;
- $k = 16, q = 5$ ($m = 3, q = 5$ odd): valid non-facet;
- $k = 8, q = 3$ ($k \not\equiv 1 \pmod q$): valid non-facet. -/
theorem qChordedCycle_facet_witnesses :
    InducesFacet (qChordedCycleVec 13 3 (by omega) (by omega)) (qChordedCycleRHS 13 3) ∧
    InducesFacet (liftEdgeVec (by omega : 13 ≤ 15)
      (qChordedCycleVec 13 3 (by omega) (by omega))) (qChordedCycleRHS 13 3) ∧
    InducesFacet (qChordedCycleVec 10 3 (by omega) (by omega)) (qChordedCycleRHS 10 3) ∧
    InducesFacet (qChordedCycleVec 13 4 (by omega) (by omega)) (qChordedCycleRHS 13 4) ∧
    InducesFacet (qChordedCycleVec 7 2 (by omega) (by omega)) (qChordedCycleRHS 7 2) ∧
    ¬ InducesFacet (qChordedCycleVec 16 5 (by omega) (by omega)) (qChordedCycleRHS 16 5) ∧
    ¬ InducesFacet (qChordedCycleVec 8 3 (by omega) (by omega)) (qChordedCycleRHS 8 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (qChordedCycle_inducesFacet_iff (by omega) (by omega)).mpr ⟨by omega, fun h ↦ by omega⟩
  · exact (qChordedCycle_lifted_inducesFacet_iff (by omega) (by omega) (by omega)).mpr
      ⟨by omega, fun h ↦ by omega⟩
  · exact (qChordedCycle_inducesFacet_iff (by omega) (by omega)).mpr ⟨by omega, fun _ ↦ Or.inl rfl⟩
  · exact (qChordedCycle_inducesFacet_iff (by omega) (by omega)).mpr
      ⟨by omega, fun _ ↦ Or.inr ⟨2, by omega⟩⟩
  · exact (qChordedCycle_inducesFacet_iff (by omega) (by omega)).mpr
      ⟨by omega, fun _ ↦ Or.inr ⟨1, by omega⟩⟩
  · exact qChordedCycle_paired_facet_asymmetry.2
  · rw [qChordedCycle_inducesFacet_iff]
    rintro ⟨h1, _⟩
    omega

end ConcreteWitnesses

end Papers.arxiv_2411_03407
