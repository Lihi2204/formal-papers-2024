module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. D. Sinclair, "Electrostatics on
   branching processes", arXiv:2407.06433, https://arxiv.org/abs/2407.06433, DOI:
   https://doi.org/10.1063/5.0315074. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06433.Electrostatics
public import PaperLib.Probability.BranchingProcess.TreeMeasure
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Integration

/-!
# The Canonical Ensemble on a Random Profinite Completion

Formalizes Section 4 of C. D. Sinclair, "Electrostatics on branching processes" (`arXiv:2407.06433`,
`randomtree.tex:190–262`):
1. Almost-sure non-termination and atomlessness of `inheritanceMeasure` under `gwTreeMeasure μ`.
2. Measurability, integrability, and bounds for `randomCanonicalPartition` $Z_N(\beta)$ and
   deterministic mean `meanCanonicalPartition` $\overline Z_N(\beta)$.
3. Rooted isomorphism invariance, subtree scaling, Lemma L204, Lemma `lemma:1`, and Erratum 3.
4. Main recursions (`meanCanonicalPartition_rec`, `meanCanonicalPartition_rec_integral`) and
   rational-function representations (`meanCanonicalPartition_rat_of_bounded`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph Topology
open scoped ENNReal Nat

namespace Papers.arxiv_2407_06433

/-! ### 1. Almost-sure non-termination and atomlessness under `p₀ = 0`, `p₁ ≠ 1` -/

section NonTerminationAndNoAtoms

/-- Under `p₀ = 0`, every vertex in the Galton–Watson tree has strictly positive offspring
almost surely. -/
theorem ae_pos_gwTreeMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ {0} = 0) :
    ∀ᵐ ω ∂(gwTreeMeasure μ), ∀ u : List ℕ, 0 < ω u := by
  rw [ae_all_iff]; intro u
  rw [ae_iff, show {ω : List ℕ → ℕ | ¬ 0 < ω u} = (fun ω ↦ ω u) ⁻¹' {0} by
      ext ω; simp [Nat.pos_iff_ne_zero],
    ← Measure.map_apply (measurable_pi_apply u) (measurableSet_singleton 0),
    gwTreeMeasure_map_eval, h0]

private lemma gwTreeMeasure_unary_ray_eq_zero (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hp1 : μ {1} ≠ 1) (u : List ℕ) :
    gwTreeMeasure μ {ω : List ℕ → ℕ | ∀ m : ℕ, ω (u ++ List.replicate m 0) = 1} = 0 := by
  let f : ℕ → List ℕ := fun m ↦ u ++ List.replicate m 0
  have hf_inj : Function.Injective f := fun m₁ m₂ h ↦ by
    have hl := congrArg List.length h
    simp only [f, List.length_append, List.length_replicate] at hl; omega
  have hind := (iIndepFun_eval_gwTreeMeasure μ).precomp hf_inj
  let E := {ω : List ℕ → ℕ | ∀ m : ℕ, ω (f m) = 1}
  have hle : ∀ M : ℕ, (gwTreeMeasure μ E).toReal ≤ (μ.real {1}) ^ M := fun M ↦ by
    let s : ℕ → Set (List ℕ → ℕ) := fun m ↦ (fun ω ↦ ω (f m)) ⁻¹' {1}
    have hprod : gwTreeMeasure μ (⋂ m ∈ Finset.range M, s m) = (μ {1}) ^ M := by
      rw [hind.meas_biInter (S := Finset.range M) (s := s)
          (fun _ _ ↦ ⟨{1}, MeasurableSet.singleton 1, rfl⟩),
        Finset.prod_congr rfl fun m _ ↦ by
          rw [← Measure.map_apply (measurable_pi_apply (f m)) (measurableSet_singleton 1),
            gwTreeMeasure_map_eval], Finset.prod_const, Finset.card_range]
    simpa [ENNReal.toReal_pow, Measure.real] using ENNReal.toReal_mono
      (ENNReal.pow_ne_top (measure_ne_top μ {1}))
      ((measure_mono fun _ hω ↦ Set.mem_iInter₂.mpr fun m _ ↦
        (Set.mem_ofPred_eq.mp hω) m).trans_eq hprod)
  have hp1_lt : μ.real {1} < 1 := by
    simpa [Measure.real] using ENNReal.toReal_strict_mono ENNReal.one_ne_top
      (lt_of_le_of_ne prob_le_one hp1)
  exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one measureReal_nonneg hp1_lt) hle)
    ENNReal.toReal_nonneg) |>.resolve_right (measure_ne_top _ _)

/-- Under `p₀ = 0` and `p₁ ≠ 1`, the inheritance measure on `DescendantChain` is almost surely
atomless (`NullSingletonClass`). -/
theorem ae_noAtoms_inheritanceMeasure_gwTreeMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) :
    ∀ᵐ ω ∂(gwTreeMeasure μ), ∀ hpos : ∀ u : List ℕ, 0 < ω u,
      NullSingletonClass (inheritanceMeasure (isTree_aliveTreeGraph ω) (aliveRoot ω)
        (ulamHarris_children_nonempty ω hpos)) := by
  have h_nu : ∀ᵐ ω ∂(gwTreeMeasure μ), ∀ u : List ℕ, ∃ m, ω (u ++ List.replicate m 0) ≠ 1 := by
    rw [ae_all_iff]; intro u; rw [ae_iff]
    simpa [not_exists] using gwTreeMeasure_unary_ray_eq_zero μ hp1 u
  filter_upwards [ae_pos_gwTreeMeasure μ h0, h_nu] with ω hpos h_nu hpos'
  classical
  refine ⟨fun c ↦ ?_⟩
  let ν := inheritanceMeasure (isTree_aliveTreeGraph ω) (aliveRoot ω)
    (ulamHarris_children_nonempty ω hpos')
  have hinf : ∀ N : ℕ, ∃ n ≥ N, 2 ≤ ω (c.vert n).1 := fun N ↦ by
    by_contra hcon; push Not at hcon
    have hones : ∀ m : ℕ, (c.vert (N + m)).1 = (c.vert N).1 ++ List.replicate m 0 ∧
        ω ((c.vert N).1 ++ List.replicate m 0) = 1 := fun m ↦ by
      induction m with
      | zero =>
        have := hcon N le_rfl; have := hpos (c.vert N).1
        exact ⟨by simp, by simp only [List.replicate_zero, List.append_nil]; omega⟩
      | succ m ih =>
        obtain ⟨i, hi, heq⟩ := (ulamHarris_isChild_iff ω _ _).mp (c.isChild_succ (N + m))
        have h1 : ω (c.vert (N + m)).1 = 1 := ih.1 ▸ ih.2
        have hi0 : i = 0 := by omega
        have hv : (c.vert (N + (m + 1))).1 = (c.vert N).1 ++ List.replicate (m + 1) 0 := by
          rw [← Nat.add_assoc, heq, hi0, ih.1, List.append_assoc, List.replicate_succ']
        have hlt2 := hcon (N + (m + 1)) (Nat.le_add_right N (m + 1))
        have hposS := hpos (c.vert (N + (m + 1))).1
        rw [hv] at hlt2 hposS; exact ⟨hv, by omega⟩
    obtain ⟨m, hm⟩ := h_nu (c.vert N).1; exact hm (hones m).2
  have hpow : ∀ k : ℕ, ∃ N : ℕ,
      ν.real (sectorCylinder (isTree_aliveTreeGraph ω) (aliveRoot ω) (c.vert N)) ≤
        (1 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => exact ⟨0, by simp [measureReal_le_one]⟩
    | succ k ih =>
      obtain ⟨N, hN⟩ := ih; obtain ⟨n, hNn, htwo⟩ := hinf N; refine ⟨n + 1, ?_⟩
      have hc : (((isTree_aliveTreeGraph ω).childrenFinset (aliveRoot ω)
          (c.vert n)).card : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [ulamHarris_childrenFinset_card, one_div]
        exact inv_anti₀ (by norm_num) (by exact_mod_cast htwo)
      have hrel :
          ν.real (sectorCylinder (isTree_aliveTreeGraph ω) (aliveRoot ω) (c.vert (n + 1))) =
          (((isTree_aliveTreeGraph ω).childrenFinset (aliveRoot ω) (c.vert n)).card : ℝ)⁻¹ *
            ν.real (sectorCylinder (isTree_aliveTreeGraph ω) (aliveRoot ω) (c.vert n)) := by
        rw [inheritanceMeasure_real_sectorCylinder, inheritanceMeasure_real_sectorCylinder,
          strictAncestorFinset_of_isChild _ _ (c.isChild_succ n), Finset.prod_insert (by simp)]
      have hm := measureReal_mono (μ := ν)
        (sectorCylinder_subset_of_isAncestor _ _ (c.isAncestor_vert_of_le hNn)) (measure_ne_top _ _)
      rw [hrel, pow_succ']; exact mul_le_mul hc (hm.trans hN) measureReal_nonneg (by norm_num)
  have hle : ∀ k : ℕ, ν.real {c} ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    obtain ⟨N, hN⟩ := hpow k
    exact (measureReal_mono (μ := ν)
      (by rw [Set.singleton_subset_iff, mem_sectorCylinder_iff]; exact ⟨N, rfl⟩)
      (measure_ne_top _ _)).trans hN
  exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) hle)
    measureReal_nonneg) |>.resolve_right (measure_ne_top ν {c})

end NonTerminationAndNoAtoms

/-! ### 2. Prefix ancestry, random canonical partition, measurability, and mean partition -/

section RandomPartition

private lemma walk_alive_length_and_prefix {ω : List ℕ → ℕ} {x y : ulamHarrisAliveSet ω}
    (p : (aliveTreeGraph ω).Walk x y) :
    y.1.length ≤ x.1.length + p.length ∧ (x.1.length + p.length = y.1.length → x.1 <+: y.1) := by
  induction p with
  | nil => exact ⟨le_rfl, fun _ ↦ List.prefix_refl _⟩
  | @cons a b c hadj _ ih =>
    rw [aliveTreeGraph_adj, ulamHarrisGraph_adj] at hadj
    have hstep : b.1.length ≤ a.1.length + 1 := by
      rcases hadj with ⟨i, hi⟩ | ⟨i, hi⟩ <;> simp [hi]; omega
    rw [SimpleGraph.Walk.length_cons]
    refine ⟨by omega, fun hlen ↦ ?_⟩
    have hb : b.1.length = a.1.length + 1 := by omega
    have hab : a.1 <+: b.1 := by
      rcases hadj with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact ⟨[i], hi.symm⟩
      · have hl := congrArg List.length hi; simp at hl; omega
    exact hab.trans (ih.2 (by omega))

/-- Ancestry in `aliveTreeGraph ω` coincides with list prefix order. -/
theorem isAncestor_aliveTreeGraph_iff_prefix (ω : List ℕ → ℕ) {x y : ulamHarrisAliveSet ω} :
    (isTree_aliveTreeGraph ω).IsAncestor (aliveRoot ω) x y ↔ x.1 <+: y.1 := by
  rw [(isTree_aliveTreeGraph ω).isAncestor_iff_dist_add_dist_eq, dist_aliveRoot, dist_aliveRoot]
  refine ⟨fun h ↦ by
    obtain ⟨p, _, hp⟩ := (isTree_aliveTreeGraph ω).connected.exists_path_of_dist x y
    exact (walk_alive_length_and_prefix p).2 (by omega), fun ⟨w, hw⟩ ↦ ?_⟩
  have hwalk : ∀ z : List ℕ, ∀ hz : x.1 ++ z ∈ ulamHarrisAliveSet ω,
      ∃ p : (aliveTreeGraph ω).Walk x ⟨x.1 ++ z, hz⟩, p.length = z.length := fun z ↦ by
    induction z using List.reverseRecOn with
    | nil =>
      intro hz
      have hnil : (⟨x.1 ++ [], hz⟩ : ulamHarrisAliveSet ω) = x := Subtype.ext (by simp)
      exact ⟨SimpleGraph.Walk.nil.copy rfl hnil.symm, by simp⟩
    | append_singleton r i ih =>
      intro hz
      have hp := mem_ulamHarrisAliveSet_of_prefix ⟨[i], List.append_assoc _ _ _⟩ hz
      obtain ⟨p, hlen⟩ := ih hp
      have hadj : (aliveTreeGraph ω).Adj ⟨x.1 ++ r, hp⟩ ⟨x.1 ++ (r ++ [i]), hz⟩ := by
        rw [aliveTreeGraph_adj]; simp [List.append_assoc, ulamHarrisGraph_adj]
      exact ⟨p.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), by simp [hlen]⟩
  obtain ⟨p, hp⟩ := hwalk w (hw ▸ y.2)
  have hd : (aliveTreeGraph ω).dist x y ≤ w.length := by
    rw [← show (⟨x.1 ++ w, hw ▸ y.2⟩ : ulamHarrisAliveSet ω) = y from Subtype.ext hw, ← hp]
    exact SimpleGraph.dist_le p
  have htri :=
    (isTree_aliveTreeGraph ω).connected.dist_triangle (u := aliveRoot ω) (v := x) (w := y)
  rw [dist_aliveRoot, dist_aliveRoot] at htri
  rw [← hw, List.length_append] at htri ⊢; omega

/-- Random canonical partition function $Z_N(\beta)(\omega)$, totalized to `0` if invalid. -/
def randomCanonicalPartition (ω : List ℕ → ℕ) (N : ℕ) (β : ℝ) : ℝ := by
  classical
  exact if hpos : ∀ u : List ℕ, 0 < ω u then
    canonicalPartition (isTree_aliveTreeGraph ω) (aliveRoot ω)
      (ulamHarris_children_nonempty ω hpos) N β
  else 0

theorem randomCanonicalPartition_of_pos {ω : List ℕ → ℕ} (hpos : ∀ u : List ℕ, 0 < ω u)
    (N : ℕ) (β : ℝ) :
    randomCanonicalPartition ω N β =
      canonicalPartition (isTree_aliveTreeGraph ω) (aliveRoot ω)
        (ulamHarris_children_nonempty ω hpos) N β := by
  rw [randomCanonicalPartition, dite_eq_left_of_eq_true (eq_true hpos)]

/-- Child-sector $n$-particle Boltzmann integral for child `[k]` of the root under `ω`,
totalized to `0` if invalid. -/
def randomChildSectorPartition (ω : List ℕ → ℕ) (k n : ℕ) (β : ℝ) : ℝ := by
  classical
  exact if h : (∀ u : List ℕ, 0 < ω u) ∧ k < ω [] then
    (n ! : ℝ)⁻¹ *
      ∫ y : Fin n → DescendantChain (isTree_aliveTreeGraph ω) (aliveRoot ω),
        boltzmannKernel (treeDist (isTree_aliveTreeGraph ω) (aliveRoot ω)
          (ulamHarris_children_nonempty ω h.1)) β y
        ∂(Measure.pi fun _ ↦ (inheritanceMeasure (isTree_aliveTreeGraph ω) (aliveRoot ω)
          (ulamHarris_children_nonempty ω h.1)).restrict
            (sectorCylinder (isTree_aliveTreeGraph ω) (aliveRoot ω)
              ⟨[k], mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨nil_mem_ulamHarrisAliveSet ω, h.2⟩⟩))
  else 0

theorem randomChildSectorPartition_of_pos {ω : List ℕ → ℕ} (hpos : ∀ u : List ℕ, 0 < ω u)
    {k : ℕ} (hk : k < ω []) (n : ℕ) (β : ℝ) :
    randomChildSectorPartition ω k n β =
      (n ! : ℝ)⁻¹ *
        ∫ y : Fin n → DescendantChain (isTree_aliveTreeGraph ω) (aliveRoot ω),
          boltzmannKernel (treeDist (isTree_aliveTreeGraph ω) (aliveRoot ω)
            (ulamHarris_children_nonempty ω hpos)) β y
          ∂(Measure.pi fun _ ↦ (inheritanceMeasure (isTree_aliveTreeGraph ω) (aliveRoot ω)
            (ulamHarris_children_nonempty ω hpos)).restrict
              (sectorCylinder (isTree_aliveTreeGraph ω) (aliveRoot ω)
                ⟨[k], mem_ulamHarrisAliveSet_snoc_iff.mpr
                  ⟨nil_mem_ulamHarrisAliveSet ω, hk⟩⟩)) := by
  rw [randomChildSectorPartition, dite_eq_left_of_eq_true (eq_true ⟨hpos, hk⟩)]

private def lcpList : List ℕ → List ℕ → List ℕ
  | a :: as, b :: bs => if a = b then a :: lcpList as bs else []
  | _, _ => []

private lemma lcpList_prefix (u v : List ℕ) : lcpList u v <+: u ∧ lcpList u v <+: v := by
  induction u generalizing v with
  | nil => simp [lcpList]
  | cons a as ih => cases v with
    | nil => simp [lcpList]
    | cons b bs =>
      simp only [lcpList]; split_ifs with hab
      · subst hab; exact ⟨List.cons_prefix_cons.mpr ⟨rfl, (ih bs).1⟩,
          List.cons_prefix_cons.mpr ⟨rfl, (ih bs).2⟩⟩
      · exact ⟨List.nil_prefix, List.nil_prefix⟩

private lemma lcpList_take_succ_ne {L : ℕ} {u v : List ℕ} (hu : u.length = L)
    (hv : v.length = L) (hne : u ≠ v) :
    (lcpList u v).length < L ∧
      u.take ((lcpList u v).length + 1) ≠ v.take ((lcpList u v).length + 1) := by
  induction u generalizing v L with
  | nil => cases v with | nil => exact (hne rfl).elim | cons _ _ => simp at hu hv; omega
  | cons a as ih => cases v with
    | nil => simp at hu hv; omega
    | cons b bs => cases L with
      | zero => simp at hu
      | succ L =>
        simp only [List.length_cons, Nat.succ_inj] at hu hv
        by_cases hab : a = b
        · subst hab; obtain ⟨hlt, ht⟩ := ih hu hv fun h ↦ hne (by rw [h])
          simp only [lcpList, ↓reduceIte, List.length_cons, List.take_succ_cons]
          exact ⟨by omega, fun h ↦ ht (List.cons.inj h).2⟩
        · simp [lcpList, hab]

private def wordMeasure (ω : List ℕ → ℕ) (u : List ℕ) : ℝ :=
  ∏ d ∈ Finset.range u.length, ((ω (u.take d) : ℝ)⁻¹)

private lemma inheritanceMeasure_real_sectorCylinder_eq_wordMeasure {ω : List ℕ → ℕ}
    (hpos : ∀ w : List ℕ, 0 < ω w) {u : List ℕ} (hu : u ∈ ulamHarrisAliveSet ω) :
    (inheritanceMeasure (isTree_aliveTreeGraph ω) (aliveRoot ω)
        (ulamHarris_children_nonempty ω hpos)).real
      (sectorCylinder (isTree_aliveTreeGraph ω) (aliveRoot ω) ⟨u, hu⟩) = wordMeasure ω u := by
  classical
  induction u using List.reverseRecOn with
  | nil =>
    rw [show (⟨[], hu⟩ : ulamHarrisAliveSet ω) = aliveRoot ω from rfl, sectorCylinder_root,
      probReal_univ, wordMeasure, List.length_nil, Finset.range_zero, Finset.prod_empty]
  | append_singleton v i ih =>
    have hv := mem_ulamHarrisAliveSet_of_prefix ⟨[i], rfl⟩ hu
    have hc : (isTree_aliveTreeGraph ω).IsChild (aliveRoot ω) ⟨v, hv⟩ ⟨v ++ [i], hu⟩ := by
      rw [ulamHarris_isChild_iff]; exact ⟨i, (mem_ulamHarrisAliveSet_snoc_iff.mp hu).2, rfl⟩
    have hsnoc : wordMeasure ω (v ++ [i]) = wordMeasure ω v * ((ω v : ℝ)⁻¹) := by
      simp only [wordMeasure, List.length_append, List.length_singleton, Finset.prod_range_succ]
      congr 1
      · exact Finset.prod_congr rfl fun d hd ↦
          congrArg (fun x ↦ (ω x : ℝ)⁻¹) (List.take_append_of_le_length (Finset.mem_range.mp hd).le)
      · simp
    rw [inheritanceMeasure_real_sectorCylinder _ _ (ulamHarris_children_nonempty ω hpos),
      strictAncestorFinset_of_isChild _ _ hc, Finset.prod_insert (by simp),
      ulamHarris_childrenFinset_card, mul_comm,
      ← inheritanceMeasure_real_sectorCylinder _ _ (ulamHarris_children_nonempty ω hpos),
      ih hv, hsnoc]

private def levelDist (ω : List ℕ → ℕ) (u v : List ℕ) : ℝ :=
  if u = v then 0 else wordMeasure ω (lcpList u v)

private lemma levelDist_bounds (ω : List ℕ → ℕ) (hpos : ∀ w : List ℕ, 0 < ω w)
    (u v : List ℕ) : 0 ≤ levelDist ω u v ∧ levelDist ω u v ≤ 1 := by
  dsimp only [levelDist]; split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _),
      Finset.prod_le_one₀ (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) fun _ _ ↦
        inv_le_one_of_one_le₀ (by exact_mod_cast hpos _)⟩

private def aliveWords (ω : List ℕ → ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | L + 1 => (aliveWords ω L).biUnion fun u ↦ (Finset.range (ω u)).image fun i ↦ u ++ [i]

private lemma mem_aliveWords_iff {ω : List ℕ → ℕ} {L : ℕ} {u : List ℕ} :
    u ∈ aliveWords ω L ↔ u.length = L ∧ u ∈ ulamHarrisAliveSet ω := by
  induction L generalizing u with
  | zero =>
    simp only [aliveWords, Finset.mem_singleton]
    exact ⟨by rintro rfl; exact ⟨rfl, nil_mem_ulamHarrisAliveSet ω⟩,
      fun ⟨h, _⟩ ↦ List.length_eq_zero_iff.mp h⟩
  | succ L ih =>
    simp only [aliveWords, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, ih]
    refine ⟨by rintro ⟨v, ⟨hl, ha⟩, i, hi, rfl⟩; exact ⟨by simp [hl],
      mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨ha, hi⟩⟩, fun ⟨hu_len, hu_alive⟩ ↦ ?_⟩
    induction u using List.reverseRecOn with
    | nil => simp at hu_len
    | append_singleton v i _ =>
      rw [mem_ulamHarrisAliveSet_snoc_iff] at hu_alive
      simp only [List.length_append, List.length_singleton, Nat.succ_inj] at hu_len
      exact ⟨v, ⟨hu_len, hu_alive.1⟩, i, hu_alive.2, rfl⟩

private lemma measurable_ulamHarrisAlive (u : List ℕ) :
    Measurable (fun ω : List ℕ → ℕ ↦ ulamHarrisAlive ω u) := by
  induction u using List.reverseRecOn with
  | nil => simp [ulamHarrisAlive_nil]
  | append_singleton v i ih =>
    simp_rw [ulamHarrisAlive_snoc]
    rw [show (fun ω : List ℕ → ℕ ↦ ulamHarrisAlive ω v && decide (i < ω v)) =
        (fun p : Bool × Bool ↦ p.1 && p.2) ∘
          fun ω ↦ (ulamHarrisAlive ω v, decide (i < ω v)) from rfl]
    exact (measurable_of_countable _).comp
      (ih.prodMk ((measurable_of_countable fun k : ℕ ↦ decide (i < k)).comp
        (measurable_pi_apply v)))

private def levelTerm (N L : ℕ) (β : ℝ) (u : Fin N → List ℕ) (ω : List ℕ → ℕ) : ℝ :=
  if (∀ i : Fin N, (u i).length = L ∧ ulamHarrisAlive ω (u i) = true) then
    (∏ i : Fin N, wordMeasure ω (u i)) * boltzmannKernel (levelDist ω) β u
  else 0

private def levelPartition (N L : ℕ) (β : ℝ) (ω : List ℕ → ℕ) : ℝ :=
  (N ! : ℝ)⁻¹ * ∑' u : Fin N → List ℕ, levelTerm N L β u ω

private lemma measurable_levelPartition (N L : ℕ) (β : ℝ) : Measurable (levelPartition N L β) := by
  refine (Measurable.tsum fun u ↦ ?_).const_mul _
  have hm_wm : ∀ w : List ℕ, Measurable (fun ω : List ℕ → ℕ ↦ wordMeasure ω w) := fun w ↦
    Finset.measurable_prod _ fun d _ ↦
      (measurable_of_countable fun k : ℕ ↦ ((k : ℝ)⁻¹)).comp (measurable_pi_apply (w.take d))
  have hm_ld : ∀ a b : List ℕ, Measurable (fun ω : List ℕ → ℕ ↦ levelDist ω a b) := fun a b ↦ by
    by_cases hab : a = b <;> simp [levelDist, hab, hm_wm, measurable_const]
  by_cases hlen : ∀ i : Fin N, (u i).length = L
  · have hmset : MeasurableSet {ω : List ℕ → ℕ | ∀ i : Fin N, ulamHarrisAlive ω (u i) = true} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i ↦
        (measurableSet_singleton true).preimage (measurable_ulamHarrisAlive (u i))
    rw [show levelTerm N L β u = fun ω ↦
        if (∀ i : Fin N, ulamHarrisAlive ω (u i) = true) then
          (∏ i : Fin N, wordMeasure ω (u i)) * boltzmannKernel (levelDist ω) β u else 0 from
      funext fun ω ↦ by simp [levelTerm, hlen]]
    exact Measurable.ite hmset ((Finset.measurable_prod Finset.univ fun i _ ↦
      hm_wm (u i)).mul (Finset.measurable_prod (finPairs N) fun p _ ↦
        (hm_ld (u p.2) (u p.1)).pow_const β)) measurable_const
  · rw [show levelTerm N L β u = fun _ ↦ 0 from funext fun ω ↦
      ite_eq_right_iff.mpr fun h ↦ (hlen fun i ↦ (h i).1).elim]
    exact measurable_const

private def tupleCyl (ω : List ℕ → ℕ) {N : ℕ} (u : Fin N → List ℕ) :
    Set (Fin N → DescendantChain (isTree_aliveTreeGraph ω) (aliveRoot ω)) :=
  Set.univ.pi fun i ↦ {c | (c.vert (u i).length).1 = u i}

private lemma wordCyl_eq_sectorCylinder (ω : List ℕ → ℕ) {w : List ℕ}
    (hw : w ∈ ulamHarrisAliveSet ω) :
    {c : DescendantChain (isTree_aliveTreeGraph ω) (aliveRoot ω) | (c.vert w.length).1 = w} =
      sectorCylinder (isTree_aliveTreeGraph ω) (aliveRoot ω) ⟨w, hw⟩ := by
  ext c
  have hlen : (aliveTreeGraph ω).vertexLength (aliveRoot ω) ⟨w, hw⟩ = w.length := by
    rw [vertexLength_def, dist_aliveRoot]
  rw [Set.mem_ofPred_eq, mem_sectorCylinder_iff_vert, hlen]
  exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩

private lemma measurableSet_tupleCyl (ω : List ℕ → ℕ) {N : ℕ} (u : Fin N → List ℕ) :
    MeasurableSet (tupleCyl ω u) := by
  classical
  refine MeasurableSet.univ_pi fun i ↦ ?_
  by_cases ha : u i ∈ ulamHarrisAliveSet ω
  · rw [wordCyl_eq_sectorCylinder ω ha]; exact measurableSet_sectorCylinder _ _ _
  · rw [show {c : DescendantChain (isTree_aliveTreeGraph ω) (aliveRoot ω) |
        (c.vert (u i).length).1 = u i} = ∅ from by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ ha (h ▸ (c.vert (u i).length).2)]; exact MeasurableSet.empty

private lemma mem_tupleCyl_iff {ω : List ℕ → ℕ} {L N : ℕ}
    {y : Fin N → DescendantChain (isTree_aliveTreeGraph ω) (aliveRoot ω)}
    {u : Fin N → List ℕ} (hu : u ∈ Fintype.piFinset (fun _ : Fin N ↦ aliveWords ω L)) :
    y ∈ tupleCyl ω u ↔ (fun i ↦ ((y i).vert L).1) = u := by
  rw [Fintype.mem_piFinset] at hu
  simp only [tupleCyl, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq, funext_iff]
  exact forall_congr' fun i ↦ by rw [(mem_aliveWords_iff.mp (hu i)).1]

private lemma levelKernel_eq_sum_indicator (ω : List ℕ → ℕ) (L N : ℕ) (β : ℝ)
    (y : Fin N → DescendantChain (isTree_aliveTreeGraph ω) (aliveRoot ω)) :
    boltzmannKernel (fun c₁ c₂ ↦ levelDist ω (c₁.vert L).1 (c₂.vert L).1) β y =
      ∑ u ∈ Fintype.piFinset (fun _ : Fin N ↦ aliveWords ω L),
        (tupleCyl ω u).indicator (fun _ ↦ boltzmannKernel (levelDist ω) β u) y := by
  have hyS : (fun i ↦ ((y i).vert L).1) ∈ Fintype.piFinset (fun _ : Fin N ↦ aliveWords ω L) :=
    Fintype.mem_piFinset.mpr fun i ↦ mem_aliveWords_iff.mpr ⟨by
      rw [← dist_aliveRoot ω ((y i).vert L), ← vertexLength_def, (y i).vertexLength_vert],
      ((y i).vert L).2⟩
  rw [Finset.sum_eq_single (fun i ↦ ((y i).vert L).1)]
  · rw [Set.indicator_of_mem ((mem_tupleCyl_iff hyS).mpr rfl)]; rfl
  · intro u hu hne; exact Set.indicator_of_notMem (fun h ↦ hne ((mem_tupleCyl_iff hu).mp h).symm) _
  · intro h; exact (h hyS).elim

private lemma levelPartition_eq_integral (N L : ℕ) {β : ℝ} {ω : List ℕ → ℕ}
    (hpos : ∀ u : List ℕ, 0 < ω u) :
    levelPartition N L β ω = (N ! : ℝ)⁻¹ *
      ∫ y : Fin N → DescendantChain (isTree_aliveTreeGraph ω) (aliveRoot ω),
        boltzmannKernel (fun c₁ c₂ ↦ levelDist ω (c₁.vert L).1 (c₂.vert L).1) β y
        ∂(Measure.pi fun _ ↦ inheritanceMeasure (isTree_aliveTreeGraph ω) (aliveRoot ω)
          (ulamHarris_children_nonempty ω hpos)) := by
  classical
  let S := Fintype.piFinset (fun _ : Fin N ↦ aliveWords ω L)
  have htsum : (∑' u : Fin N → List ℕ, levelTerm N L β u ω) =
      ∑ u ∈ S, (∏ i : Fin N, wordMeasure ω (u i)) * boltzmannKernel (levelDist ω) β u := by
    rw [tsum_eq_sum (s := S) fun u hu ↦ by
      dsimp only [levelTerm]
      exact ite_eq_right_iff.mpr fun h ↦ (hu (Fintype.mem_piFinset.mpr
        fun i ↦ mem_aliveWords_iff.mpr ⟨(h i).1, mem_ulamHarrisAliveSet_iff.mpr (h i).2⟩)).elim]
    refine Finset.sum_congr rfl fun u hu ↦ by
      dsimp only [levelTerm]
      exact ite_eq_left_iff.mpr fun hnot ↦ (hnot fun i ↦
        let hi := mem_aliveWords_iff.mp (Fintype.mem_piFinset.mp hu i)
        ⟨hi.1, mem_ulamHarrisAliveSet_iff.mp hi.2⟩).elim
  simp_rw [levelPartition, htsum, levelKernel_eq_sum_indicator ω L N β]
  rw [integral_finsetSum S fun u _ ↦ (integrable_const _).indicator (measurableSet_tupleCyl ω u)]
  congr 1; refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [integral_indicator (measurableSet_tupleCyl ω u), setIntegral_const, smul_eq_mul,
    Measure.real, tupleCyl, Measure.pi_pi, ENNReal.toReal_prod]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  have halive := (mem_aliveWords_iff.mp (Fintype.mem_piFinset.mp hu i)).2
  rw [wordCyl_eq_sectorCylinder ω halive]
  exact (inheritanceMeasure_real_sectorCylinder_eq_wordMeasure hpos halive).symm

private lemma levelDist_eq_treeDist_of_ne {ω : List ℕ → ℕ} (hpos : ∀ u : List ℕ, 0 < ω u)
    {L : ℕ} {c₁ c₂ : DescendantChain (isTree_aliveTreeGraph ω) (aliveRoot ω)}
    (hne : (c₁.vert L).1 ≠ (c₂.vert L).1) :
    levelDist ω (c₁.vert L).1 (c₂.vert L).1 =
      treeDist (isTree_aliveTreeGraph ω) (aliveRoot ω)
        (ulamHarris_children_nonempty ω hpos) c₁ c₂ := by
  let u := (c₁.vert L).1; let v := (c₂.vert L).1; let w := lcpList u v
  have hu_len : u.length = L := by
    rw [← dist_aliveRoot ω (c₁.vert L), ← vertexLength_def, c₁.vertexLength_vert]
  have hv_len : v.length = L := by
    rw [← dist_aliveRoot ω (c₂.vert L), ← vertexLength_def, c₂.vertexLength_vert]
  obtain ⟨hlt, htake_ne⟩ := lcpList_take_succ_ne hu_len hv_len hne
  have hwu : w.length < u.length := hu_len.symm ▸ hlt
  have hwv : w.length < v.length := hv_len.symm ▸ hlt
  obtain ⟨t₁, ht₁⟩ := (lcpList_prefix u v).1; obtain ⟨t₂, ht₂⟩ := (lcpList_prefix u v).2
  have hwa := mem_ulamHarrisAliveSet_of_prefix (lcpList_prefix u v).1 (c₁.vert L).2
  have hw₁a := mem_ulamHarrisAliveSet_of_prefix (List.take_prefix (w.length + 1) u) (c₁.vert L).2
  have hw₂a := mem_ulamHarrisAliveSet_of_prefix (List.take_prefix (w.length + 1) v) (c₂.vert L).2
  have hw₁e : u.take (w.length + 1) = w ++ [u[w.length]'hwu] := by
    rw [List.take_succ_eq_append_getElem hwu,
      (by rw [← ht₁, List.take_append_of_le_length le_rfl, List.take_length] : u.take w.length = w)]
  have hw₂e : v.take (w.length + 1) = w ++ [v[w.length]'hwv] := by
    rw [List.take_succ_eq_append_getElem hwv,
      (by rw [← ht₂, List.take_append_of_le_length le_rfl, List.take_length] : v.take w.length = w)]
  rw [levelDist, ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
    treeDist_eq_measureReal_of_child_ne _ _ _
      (v := ⟨w, hwa⟩) (w₁ := ⟨u.take (w.length + 1), hw₁a⟩) (w₂ := ⟨v.take (w.length + 1), hw₂a⟩)
      (by rw [ulamHarris_isChild_iff]; exact ⟨u[w.length]'hwu,
        (mem_ulamHarrisAliveSet_snoc_iff.mp (hw₁e ▸ hw₁a)).2, hw₁e⟩)
      (by rw [ulamHarris_isChild_iff]; exact ⟨v[w.length]'hwv,
        (mem_ulamHarrisAliveSet_snoc_iff.mp (hw₂e ▸ hw₂a)).2, hw₂e⟩)
      (fun h ↦ htake_ne (congrArg Subtype.val h))
      (sectorCylinder_subset_of_isAncestor _ _
        ((isAncestor_aliveTreeGraph_iff_prefix ω).mpr (List.take_prefix _ (c₁.vert L).1)) ⟨L, rfl⟩)
      (sectorCylinder_subset_of_isAncestor _ _
        ((isAncestor_aliveTreeGraph_iff_prefix ω).mpr (List.take_prefix _ (c₂.vert L).1)) ⟨L, rfl⟩),
    inheritanceMeasure_real_sectorCylinder_eq_wordMeasure hpos hwa]

private lemma tendsto_levelPartition_of_noAtoms {ω : List ℕ → ℕ}
    (hpos : ∀ u : List ℕ, 0 < ω u)
    (hno : NullSingletonClass (inheritanceMeasure (isTree_aliveTreeGraph ω) (aliveRoot ω)
      (ulamHarris_children_nonempty ω hpos)))
    (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun L : ℕ ↦ levelPartition N L β ω) atTop
      (𝓝 (randomCanonicalPartition ω N β)) := by
  rw [randomCanonicalPartition_of_pos hpos, canonicalPartition_def]
  simp_rw [levelPartition_eq_integral N _ hpos]
  refine tendsto_const_nhds.mul
    (tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun L ↦ by
      have hm : Measurable (fun y : Fin N → DescendantChain (isTree_aliveTreeGraph ω)
          (aliveRoot ω) ↦
          boltzmannKernel (fun c₁ c₂ ↦ levelDist ω (c₁.vert L).1 (c₂.vert L).1) β y) := by
        simp_rw [levelKernel_eq_sum_indicator ω L N β]
        exact Finset.measurable_sum _ fun _ _ ↦
          measurable_const.indicator (measurableSet_tupleCyl ω _)
      exact hm.aestronglyMeasurable) (integrable_const 1) (fun L ↦ ae_of_all _ fun y ↦ ?_)
      (ae_of_all _ fun y ↦ ?_))
  · rw [Real.norm_of_nonneg
      (boltzmannKernel_nonneg (fun _ _ ↦ (levelDist_bounds ω hpos _ _).1) β y)]
    exact boltzmannKernel_le_one (fun _ _ ↦ (levelDist_bounds ω hpos _ _).1)
      (fun _ _ ↦ (levelDist_bounds ω hpos _ _).2) hβ y
  · have hpair_ev : ∀ p ∈ finPairs N, ∀ᶠ L in atTop,
        levelDist ω ((y p.2).vert L).1 ((y p.1).vert L).1 =
          treeDist (isTree_aliveTreeGraph ω) (aliveRoot ω)
            (ulamHarris_children_nonempty ω hpos) (y p.2) (y p.1) := fun p _ ↦ by
      by_cases heq : y p.2 = y p.1
      · exact Eventually.of_forall fun L ↦ by simp [heq, levelDist, treeDist_self_of_noAtoms]
      · refine Filter.eventually_atTop.mpr ⟨lcaDepth _ _ heq + 1, fun L hle ↦
          levelDist_eq_treeDist_of_ne hpos fun hveq ↦ ?_⟩
        have ha1 := (y p.2).isAncestor_vert_of_le hle; rw [Subtype.ext hveq] at ha1
        have hk1 := ((y p.1).vert_eq_of_isAncestor ha1).2; rw [(y p.2).vertexLength_vert] at hk1
        exact lcaVert_succ_ne _ _ heq hk1.symm
    have hkern_ev : ∀ᶠ L in atTop,
        boltzmannKernel (fun c₁ c₂ : DescendantChain (isTree_aliveTreeGraph ω) (aliveRoot ω) ↦
          levelDist ω (c₁.vert L).1 (c₂.vert L).1) β y =
          boltzmannKernel (treeDist (isTree_aliveTreeGraph ω) (aliveRoot ω)
            (ulamHarris_children_nonempty ω hpos)) β y := by
      filter_upwards [(Filter.eventually_all_finset (finPairs N)).mpr hpair_ev] with L hL
      exact Finset.prod_congr rfl fun p hp ↦ by dsimp only; rw [hL p hp]
    exact tendsto_const_nhds.congr' (hkern_ev.mono fun _ h ↦ h.symm)

/-- `randomCanonicalPartition · N β` is `AEStronglyMeasurable` with respect to
`gwTreeMeasure μ` whenever `μ {0} = 0`, `μ {1} ≠ 1`, and `0 ≤ β`. -/
theorem aestronglyMeasurable_randomCanonicalPartition (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    AEStronglyMeasurable (fun ω ↦ randomCanonicalPartition ω N β) (gwTreeMeasure μ) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun L ↦ (measurable_levelPartition N L β).aestronglyMeasurable) ?_
  filter_upwards [ae_pos_gwTreeMeasure μ h0,
    ae_noAtoms_inheritanceMeasure_gwTreeMeasure μ h0 hp1] with ω hpos hno
  exact tendsto_levelPartition_of_noAtoms hpos (hno hpos) N hβ

theorem randomCanonicalPartition_nonneg (ω : List ℕ → ℕ) (N : ℕ) (β : ℝ) :
    0 ≤ randomCanonicalPartition ω N β := by
  classical
  by_cases hpos : ∀ u : List ℕ, 0 < ω u
  · rw [randomCanonicalPartition_of_pos hpos]; exact canonicalPartition_nonneg _ _ _ _ _
  · rw [randomCanonicalPartition, dite_eq_right_of_eq_false (eq_false hpos)]

theorem randomCanonicalPartition_le_inv_factorial (ω : List ℕ → ℕ) (N : ℕ) {β : ℝ}
    (hβ : 0 ≤ β) : randomCanonicalPartition ω N β ≤ (N ! : ℝ)⁻¹ := by
  classical
  by_cases hpos : ∀ u : List ℕ, 0 < ω u
  · rw [randomCanonicalPartition_of_pos hpos]; exact canonicalPartition_le_inv_factorial _ _ _ _ hβ
  · rw [randomCanonicalPartition, dite_eq_right_of_eq_false (eq_false hpos)]; positivity

/-- `randomCanonicalPartition · N β` is integrable against `gwTreeMeasure μ`. -/
theorem integrable_randomCanonicalPartition (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (fun ω ↦ randomCanonicalPartition ω N β) (gwTreeMeasure μ) :=
  Integrable.of_bound (aestronglyMeasurable_randomCanonicalPartition μ h0 hp1 N hβ) ((N ! : ℝ)⁻¹)
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (randomCanonicalPartition_nonneg ω N β)]
      exact randomCanonicalPartition_le_inv_factorial ω N hβ)

/-- Mean canonical partition function $\overline Z(N, \beta) = \mathbb E[Z(N, \beta)]$. -/
def meanCanonicalPartition (μ : Measure ℕ) (N : ℕ) (β : ℝ) : ℝ :=
  ∫ ω, randomCanonicalPartition ω N β ∂(gwTreeMeasure μ)

theorem meanCanonicalPartition_def (μ : Measure ℕ) (N : ℕ) (β : ℝ) :
    meanCanonicalPartition μ N β = ∫ ω, randomCanonicalPartition ω N β ∂(gwTreeMeasure μ) := by
  rw [meanCanonicalPartition]

@[simp]
theorem meanCanonicalPartition_zero (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ {0} = 0)
    (β : ℝ) : meanCanonicalPartition μ 0 β = 1 := by
  have h_ae : (fun ω ↦ randomCanonicalPartition ω 0 β) =ᵐ[gwTreeMeasure μ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_pos_gwTreeMeasure μ h0] with ω hpos
    rw [randomCanonicalPartition_of_pos hpos, canonicalPartition_zero]
  rw [meanCanonicalPartition_def, integral_congr_ae h_ae, integral_const, probReal_univ, one_smul]

@[simp]
theorem meanCanonicalPartition_one (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ {0} = 0)
    (β : ℝ) : meanCanonicalPartition μ 1 β = 1 := by
  have h_ae : (fun ω ↦ randomCanonicalPartition ω 1 β) =ᵐ[gwTreeMeasure μ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_pos_gwTreeMeasure μ h0] with ω hpos
    rw [randomCanonicalPartition_of_pos hpos, canonicalPartition_one]
  rw [meanCanonicalPartition_def, integral_congr_ae h_ae, integral_const, probReal_univ, one_smul]

theorem meanCanonicalPartition_nonneg (μ : Measure ℕ) (N : ℕ) (β : ℝ) :
    0 ≤ meanCanonicalPartition μ N β :=
  integral_nonneg fun ω ↦ randomCanonicalPartition_nonneg ω N β

theorem meanCanonicalPartition_le_inv_factorial (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) : meanCanonicalPartition μ N β ≤ (N ! : ℝ)⁻¹ := by
  rw [meanCanonicalPartition_def]
  by_cases hint : Integrable (fun ω ↦ randomCanonicalPartition ω N β) (gwTreeMeasure μ)
  · simpa [probReal_univ] using integral_mono hint (integrable_const ((N ! : ℝ)⁻¹))
      fun ω ↦ randomCanonicalPartition_le_inv_factorial ω N hβ
  · rw [integral_undef hint]; positivity

@[simp]
theorem meanCanonicalPartition_beta_zero (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ {0} = 0)
    (N : ℕ) : meanCanonicalPartition μ N 0 = (N ! : ℝ)⁻¹ := by
  have h_ae : (fun ω ↦ randomCanonicalPartition ω N 0) =ᵐ[gwTreeMeasure μ]
      fun _ ↦ (N ! : ℝ)⁻¹ := by
    filter_upwards [ae_pos_gwTreeMeasure μ h0] with ω hpos
    rw [randomCanonicalPartition_of_pos hpos, canonicalPartition_beta_zero]
  rw [meanCanonicalPartition_def, integral_congr_ae h_ae, integral_const, probReal_univ,
    smul_eq_mul, one_mul]

end RandomPartition

/-! ### 3. Subtree isomorphism, root-shift independence, Lemma L204, Lemma `lemma:1`, Erratum 3 -/

section SubtreeAndConditional

private lemma iso_isChild_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree) {o₁ : V₁} {o₂ : V₂} (e : G₁ ≃g G₂) (he : e o₁ = o₂)
    (u v : V₁) : hG₂.IsChild o₂ (e u) (e v) ↔ hG₁.IsChild o₁ u v := by
  rw [hG₂.isChild_iff_adj_and_dist_eq, hG₁.isChild_iff_adj_and_dist_eq, ← he,
    e.map_rel_iff, e.dist_eq, e.dist_eq]

private lemma iso_isAncestor_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree) {o₁ : V₁} {o₂ : V₂} (e : G₁ ≃g G₂) (he : e o₁ = o₂)
    (u v : V₁) : hG₂.IsAncestor o₂ (e u) (e v) ↔ hG₁.IsAncestor o₁ u v := by
  rw [hG₂.isAncestor_iff_dist_add_dist_eq, hG₁.isAncestor_iff_dist_add_dist_eq, ← he,
    e.dist_eq, e.dist_eq, e.dist_eq]

private def isoChainEquiv {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree) {o₁ : V₁} {o₂ : V₂} (e : G₁ ≃g G₂) (he : e o₁ = o₂) :
    DescendantChain hG₁ o₁ ≃ DescendantChain hG₂ o₂ where
  toFun c := ⟨fun n ↦ e (c.vert n), by rw [c.vert_zero, he],
    fun n ↦ (iso_isChild_iff hG₁ hG₂ e he _ _).mpr (c.isChild_succ n)⟩
  invFun c := ⟨fun n ↦ e.symm (c.vert n), by rw [c.vert_zero, ← he, e.symm_apply_apply],
    fun n ↦ (iso_isChild_iff hG₁ hG₂ e he _ _).mp (by simpa using c.isChild_succ n)⟩
  left_inv c := DescendantChain.ext (funext fun _ ↦ e.symm_apply_apply _)
  right_inv c := DescendantChain.ext (funext fun _ ↦ e.apply_symm_apply _)

/-- Rooted graph isomorphism invariance of `canonicalPartition`. -/
theorem canonicalPartition_congr_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree) {o₁ : V₁} {o₂ : V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite]
    (hne₁ : ∀ v : V₁, (hG₁.children o₁ v).Nonempty)
    (hne₂ : ∀ v : V₂, (hG₂.children o₂ v).Nonempty)
    (e : G₁ ≃g G₂) (he : e o₁ = o₂) (N : ℕ) (β : ℝ) :
    canonicalPartition hG₁ o₁ hne₁ N β = canonicalPartition hG₂ o₂ hne₂ N β := by
  classical
  let eChain := isoChainEquiv hG₁ hG₂ e he
  have hcoe : ∀ c n, (eChain c).vert n = e (c.vert n) := fun _ _ ↦ rfl
  have hpre : ∀ w : V₂,
      eChain ⁻¹' sectorCylinder hG₂ o₂ w = sectorCylinder hG₁ o₁ (e.symm w) := fun w ↦ by
    ext c; simp only [Set.mem_preimage, mem_sectorCylinder_iff, DescendantChain.appearsIn_def, hcoe]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, by rw [← hn, e.symm_apply_apply]⟩,
      fun ⟨n, hn⟩ ↦ ⟨n, by rw [hn, e.apply_symm_apply]⟩⟩
  have hφ_meas : Measurable eChain := by
    refine measurable_generateFrom ?_; rintro _ ⟨w, rfl⟩
    rw [hpre w]; exact measurableSet_sectorCylinder hG₁ o₁ (e.symm w)
  have hmap : (inheritanceMeasure hG₁ o₁ hne₁).map eChain = inheritanceMeasure hG₂ o₂ hne₂ := by
    refine inheritanceMeasure_eq_of_cylinder hG₂ o₂ hne₂ _ fun w ↦ ?_
    rw [Measure.map_apply hφ_meas (measurableSet_sectorCylinder hG₂ o₂ w), hpre w,
      inheritanceMeasure_sectorCylinder, inheritanceMeasure_sectorCylinder]
    refine Finset.prod_bij (fun a _ ↦ e a) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun b hb ↦ ?_) (fun a _ ↦ ?_)
    · rw [mem_strictAncestorFinset_iff] at ha ⊢
      exact ⟨e.apply_symm_apply w ▸ (iso_isAncestor_iff hG₁ hG₂ e he a (e.symm w)).mpr ha.1,
        fun h ↦ ha.2 (by rw [← h, e.symm_apply_apply])⟩
    · rw [mem_strictAncestorFinset_iff] at hb
      exact ⟨e.symm b, (mem_strictAncestorFinset_iff hG₁ o₁).mpr
        ⟨(iso_isAncestor_iff hG₁ hG₂ e he _ _).mp (by simpa using hb.1),
          fun h ↦ hb.2 (by simpa using congrArg e h)⟩, e.apply_symm_apply b⟩
    · congr 2; refine Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ ?_)
        (fun _ _ _ _ h ↦ e.injective h) (fun y hy ↦ ?_)
      · rw [IsTree.mem_childrenFinset_iff] at hx ⊢; exact (iso_isChild_iff hG₁ hG₂ e he a x).mpr hx
      · rw [IsTree.mem_childrenFinset_iff] at hy
        exact ⟨e.symm y, (hG₁.mem_childrenFinset_iff).mpr
          ((iso_isChild_iff hG₁ hG₂ e he a (e.symm y)).mp (by simpa using hy)),
          e.apply_symm_apply y⟩
  have hdist : ∀ c₁ c₂ : DescendantChain hG₁ o₁,
      treeDist hG₂ o₂ hne₂ (eChain c₁) (eChain c₂) = treeDist hG₁ o₁ hne₁ c₁ c₂ := fun c₁ c₂ ↦ by
    rw [treeDist_def, treeDist_def]; congr 1; ext r; simp only [Set.mem_ofPred_eq]; constructor
    · rintro ⟨w, h1, h2, rfl⟩; refine ⟨e.symm w, hpre w ▸ h1, hpre w ▸ h2, ?_⟩
      rw [Measure.real, Measure.real, ← hmap,
        Measure.map_apply hφ_meas (measurableSet_sectorCylinder hG₂ o₂ w), hpre w]
    · rintro ⟨v, h1, h2, rfl⟩
      refine ⟨e v, by change c₁ ∈ eChain ⁻¹' sectorCylinder hG₂ o₂ (e v); rwa [hpre,
        e.symm_apply_apply], by change c₂ ∈ eChain ⁻¹' sectorCylinder hG₂ o₂ (e v); rwa [hpre,
        e.symm_apply_apply], ?_⟩
      rw [Measure.real, Measure.real, ← hmap,
        Measure.map_apply hφ_meas (measurableSet_sectorCylinder hG₂ o₂ (e v)), hpre (e v),
        e.symm_apply_apply]
  have hpi : (Measure.pi fun _ : Fin N ↦ inheritanceMeasure hG₂ o₂ hne₂) =
      (Measure.pi fun _ : Fin N ↦ inheritanceMeasure hG₁ o₁ hne₁).map (fun y i ↦ eChain (y i)) := by
    rw [Measure.pi_map_pi fun _ ↦ hφ_meas.aemeasurable, hmap]
  have him : ∫ v, boltzmannKernel (treeDist hG₂ o₂ hne₂) β v
        ∂((Measure.pi fun _ : Fin N ↦ inheritanceMeasure hG₁ o₁ hne₁).map
          (fun y i ↦ eChain (y i))) =
      ∫ y, boltzmannKernel (treeDist hG₂ o₂ hne₂) β (fun i ↦ eChain (y i))
        ∂(Measure.pi fun _ : Fin N ↦ inheritanceMeasure hG₁ o₁ hne₁) :=
    integral_map
      (measurable_pi_iff.mpr fun i ↦ hφ_meas.comp (measurable_pi_apply i)).aemeasurable
      (measurable_boltzmannKernel (measurable_treeDist hG₂ o₂ hne₂) β).aestronglyMeasurable
  rw [canonicalPartition_def, canonicalPartition_def, hpi, him]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun y ↦ Finset.prod_congr rfl fun p _ ↦ by rw [hdist])

private def subtreeAliveIso {ω : List ℕ → ℕ} {k : ℕ} (hk : k < ω []) :
    aliveTreeGraph (ulamHarrisShift [k] ω) ≃g
      subtreeGraph (isTree_aliveTreeGraph ω) (aliveRoot ω)
        ⟨[k], mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨nil_mem_ulamHarrisAliveSet ω, hk⟩⟩ :=
  let v : ulamHarrisAliveSet ω :=
    ⟨[k], mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨nil_mem_ulamHarrisAliveSet ω, hk⟩⟩
  { toFun := fun u ↦
      ⟨subtreeAliveEmb v.2 u, (isAncestor_aliveTreeGraph_iff_prefix ω).mpr ⟨u.1, rfl⟩⟩
    invFun := fun w ↦ ⟨w.1.1.tail, by
      obtain ⟨r, hr⟩ := (isAncestor_aliveTreeGraph_iff_prefix ω).mp w.2
      have hw : w.1.1 = [k] ++ r := by simpa [v] using hr.symm
      rw [hw, List.singleton_append, List.tail_cons]
      exact (mem_ulamHarrisAliveSet_append_iff.mp (hw ▸ w.1.2)).2⟩
    left_inv := fun u ↦ Subtype.ext (by simp [v])
    right_inv := fun w ↦ by
      obtain ⟨r, hr⟩ := (isAncestor_aliveTreeGraph_iff_prefix ω).mp w.2
      have hw : w.1.1 = k :: r := by simpa [v] using hr.symm
      exact Subtype.ext (Subtype.ext (by simp [v, hw]))
    map_rel_iff' := fun {a b} ↦ (subtreeAliveEmb v.2).map_rel_iff' }

/-- Exact subtree scaling for `randomChildSectorPartition` when `0 < ω u` everywhere and
`k < ω []` (`randomtree.tex:214–235`). -/
theorem randomChildSectorPartition_eq_rpow_mul_shift {ω : List ℕ → ℕ}
    (hpos : ∀ u : List ℕ, 0 < ω u) {k : ℕ} (hk : k < ω []) (n : ℕ) (β : ℝ) :
    randomChildSectorPartition ω k n β =
      (ω [] : ℝ) ^ (-(n : ℝ) - β * (n.choose 2 : ℝ)) *
        randomCanonicalPartition (ulamHarrisShift [k] ω) n β := by
  let v : ulamHarrisAliveSet ω :=
    ⟨[k], mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨nil_mem_ulamHarrisAliveSet ω, hk⟩⟩
  have hpos_s : ∀ u : List ℕ, 0 < ulamHarrisShift [k] ω u := fun u ↦ hpos ([k] ++ u)
  rw [randomChildSectorPartition_of_pos hpos hk, canonicalPartition_sectorCylinder_eq,
    randomCanonicalPartition_of_pos hpos_s,
    ← canonicalPartition_congr_iso (isTree_aliveTreeGraph (ulamHarrisShift [k] ω))
      (isTree_subtreeGraph (isTree_aliveTreeGraph ω) (aliveRoot ω) v)
      (ulamHarris_children_nonempty (ulamHarrisShift [k] ω) hpos_s)
      (subtreeChildren_nonempty (isTree_aliveTreeGraph ω) (aliveRoot ω) v
        (ulamHarris_children_nonempty ω hpos))
      (subtreeAliveIso hk) (Subtype.ext (Subtype.ext rfl)) n β,
    inheritanceMeasure_real_sectorCylinder_eq_wordMeasure hpos v.2]
  have hwm : wordMeasure ω [k] = (ω [] : ℝ)⁻¹ := by simp [wordMeasure]
  rw [hwm, Real.inv_rpow (Nat.cast_nonneg _), ← Real.rpow_neg (Nat.cast_nonneg _)]
  congr 2; ring

private lemma gwTreeMeasure_rootCountFiber (μ : Measure ℕ) [IsProbabilityMeasure μ] (q : ℕ) :
    gwTreeMeasure μ {ω : List ℕ → ℕ | ω [] = q} = μ {q} := by
  rw [show {ω : List ℕ → ℕ | ω [] = q} = (fun ω ↦ ω []) ⁻¹' {q} from rfl,
    ← Measure.map_apply (measurable_pi_apply []) (measurableSet_singleton q),
    gwTreeMeasure_map_eval]

private lemma cond_gwTreeMeasure_map_shifts (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {q : ℕ} (hq : μ {q} ≠ 0) :
    ((gwTreeMeasure μ)[|{ω : List ℕ → ℕ | ω [] = q}]).map
        (fun ω (i : ℕ) ↦ ulamHarrisShift [i] ω) =
      Measure.infinitePi (fun _ : ℕ ↦ gwTreeMeasure μ) := by
  let S : Set (List ℕ → ℕ) := {ω | ω [] = q}
  let Ψ : (List ℕ → ℕ) → ℕ → List ℕ → ℕ := fun ω i ↦ ulamHarrisShift [i] ω
  let Φ : (List ℕ → ℕ) → ℕ × (ℕ → List ℕ → ℕ) := fun ω ↦ (ω [], Ψ ω)
  have hΨ : Measurable Ψ := measurable_pi_iff.mpr fun i ↦ measurable_ulamHarrisShift [i]
  have hΦ : Measurable Φ := (measurable_pi_apply []).prodMk hΨ
  have hmap_restr : ((gwTreeMeasure μ).restrict S).map Φ =
      (μ.restrict {q}).prod (Measure.infinitePi fun _ : ℕ ↦ gwTreeMeasure μ) := by
    rw [show S = Φ ⁻¹' ({q} ×ˢ Set.univ) from by ext ω; simp [S, Φ],
      ← Measure.restrict_map hΦ ((MeasurableSet.singleton q).prod MeasurableSet.univ),
      gwTreeMeasure_map_root_shift μ, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [ProbabilityTheory.cond, gwTreeMeasure_rootCountFiber, Measure.map_smul _ hΨ.aemeasurable,
    show Ψ = Prod.snd ∘ Φ from rfl, ← Measure.map_map measurable_snd hΦ, hmap_restr,
    Measure.map_snd_prod, Measure.restrict_apply_univ, smul_smul,
    ENNReal.inv_mul_cancel hq (measure_ne_top μ {q}), one_smul]

private lemma cond_gwTreeMeasure_map_shift (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {q : ℕ} (hq : μ {q} ≠ 0) (k : ℕ) :
    ((gwTreeMeasure μ)[|{ω : List ℕ → ℕ | ω [] = q}]).map (ulamHarrisShift [k]) =
      gwTreeMeasure μ := by
  rw [show ulamHarrisShift [k] = (fun g : ℕ → List ℕ → ℕ ↦ g k) ∘
        (fun ω (i : ℕ) ↦ ulamHarrisShift [i] ω) from rfl,
    ← Measure.map_map (measurable_pi_apply k)
      (measurable_pi_iff.mpr fun i ↦ measurable_ulamHarrisShift [i]),
    cond_gwTreeMeasure_map_shifts μ hq,
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gwTreeMeasure μ) k).map_eq]

/-- **Lemma L204 (`randomtree.tex:204–209`)**: conditional on `{ω | ω [] = q}`, the expected
canonical partition function factors over compositions across the `q` root child sectors. -/
theorem cond_mean_canonicalPartition_eq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) {q : ℕ} (hq : μ {q} ≠ 0) (N : ℕ) {β : ℝ}
    (hβ : 0 ≤ β) :
    ∫ ω, randomCanonicalPartition ω N β
        ∂((gwTreeMeasure μ)[|{ω : List ℕ → ℕ | ω [] = q}]) =
      ∑ ν ∈ compositions (Fin q) N, ∏ k : Fin q,
        ∫ ω, randomChildSectorPartition ω k.1 (ν k) β
          ∂((gwTreeMeasure μ)[|{ω : List ℕ → ℕ | ω [] = q}]) := by
  classical
  let P_q := (gwTreeMeasure μ)[|{ω : List ℕ → ℕ | ω [] = q}]
  have : IsProbabilityMeasure P_q :=
    cond_isProbabilityMeasure (by rw [gwTreeMeasure_rootCountFiber]; exact hq)
  have hae_mem : ∀ᵐ ω ∂P_q, ω [] = q :=
    ae_cond_mem ((measurableSet_singleton q).preimage (measurable_pi_apply []))
  have hae_pos : ∀ᵐ ω ∂P_q, ∀ u : List ℕ, 0 < ω u :=
    cond_absolutelyContinuous (ae_pos_gwTreeMeasure μ h0)
  have h_eq : (fun ω ↦ randomCanonicalPartition ω N β) =ᵐ[P_q]
      fun ω ↦ ∑ ν ∈ compositions (Fin q) N,
        ∏ k : Fin q, (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) *
          randomCanonicalPartition (ulamHarrisShift [k.1] ω) (ν k) β := by
    filter_upwards [hae_mem, hae_pos] with ω hroot hpos
    rw [randomCanonicalPartition_of_pos hpos, canonicalPartition_children_eq _ _ _ N hβ]
    have hw_head : ∀ w : ↥((isTree_aliveTreeGraph ω).childrenFinset (aliveRoot ω) (aliveRoot ω)),
        w.1.1.headD 0 < q ∧ w.1.1 = [w.1.1.headD 0] := fun w ↦ by
      obtain ⟨i, hi, heq⟩ := (ulamHarris_isChild_iff ω _ _).mp
        (((isTree_aliveTreeGraph ω).mem_childrenFinset_iff).mp w.2)
      have heq' : w.1.1 = [i] := by simpa using heq
      rw [heq']; exact ⟨hroot ▸ hi, rfl⟩
    let e_child : Fin q ≃
        ↥((isTree_aliveTreeGraph ω).childrenFinset (aliveRoot ω) (aliveRoot ω)) :=
      { toFun := fun k ↦ ⟨⟨[k.1], mem_ulamHarrisAliveSet_snoc_iff.mpr
          ⟨nil_mem_ulamHarrisAliveSet ω, hroot.symm ▸ k.2⟩⟩,
          ((isTree_aliveTreeGraph ω).mem_childrenFinset_iff).mpr
            ((ulamHarris_isChild_iff ω _ _).mpr ⟨k.1, hroot.symm ▸ k.2, rfl⟩)⟩
        invFun := fun w ↦ ⟨w.1.1.headD 0, (hw_head w).1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun w ↦ Subtype.ext (Subtype.ext (hw_head w).2.symm) }
    let e_comp := Equiv.piCongrLeft' (fun _ ↦ ℕ) e_child
    refine (Finset.sum_equiv e_comp (fun ν ↦ ?_) (fun ν _ ↦ ?_)).symm
    · simp only [mem_compositions, e_comp]; rw [← Equiv.sum_comp e_child.symm]; simp
    · refine Finset.prod_equiv e_child (fun _ ↦ by simp) fun k _ ↦ ?_
      have hpos_k : ∀ u : List ℕ, 0 < ulamHarrisShift [k.1] ω u := fun u ↦ by
        rw [ulamHarrisShift_apply]; exact hpos ([k.1] ++ u)
      have hsub := canonicalPartition_congr_iso
        (isTree_aliveTreeGraph (ulamHarrisShift [k.1] ω))
        (isTree_subtreeGraph (isTree_aliveTreeGraph ω) (aliveRoot ω) (e_child k).1)
        (ulamHarris_children_nonempty _ hpos_k) (subtreeChildren_nonempty _ (aliveRoot ω)
          (e_child k).1 (ulamHarris_children_nonempty ω hpos))
        (subtreeAliveIso (hroot.symm ▸ k.2)) (Subtype.ext (Subtype.ext rfl)) (ν k) β
      rw [ulamHarris_childrenFinset_card, aliveRoot_coe, hroot,
        show e_comp ν (e_child k) = ν k by simp [e_comp], ← hsub,
        ← randomCanonicalPartition_of_pos hpos_k]
  have hint_prod : ∀ ν ∈ compositions (Fin q) N,
      Integrable (fun ω ↦ ∏ k : Fin q,
        (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) *
          randomCanonicalPartition (ulamHarrisShift [k.1] ω) (ν k) β) P_q := fun ν _ ↦ by
    refine Integrable.of_bound (Finset.aestronglyMeasurable_fun_prod _ fun k _ ↦ by
      have hm := aestronglyMeasurable_randomCanonicalPartition μ h0 hp1 (ν k) hβ
      rw [← cond_gwTreeMeasure_map_shift μ hq k.1] at hm
      exact (hm.comp_measurable (measurable_ulamHarrisShift [k.1])).const_mul _)
      (∏ k : Fin q, (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) * ((ν k)! : ℝ)⁻¹)
      (ae_of_all _ fun ω ↦ ?_)
    have hnn_k : ∀ k : Fin q, 0 ≤ (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) *
        randomCanonicalPartition (ulamHarrisShift [k.1] ω) (ν k) β := fun k ↦
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) _) (randomCanonicalPartition_nonneg _ _ _)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun k _ ↦ hnn_k k)]
    exact Finset.prod_le_prod₀ (fun k _ ↦ hnn_k k) fun k _ ↦ mul_le_mul_of_nonneg_left
      (randomCanonicalPartition_le_inv_factorial _ _ hβ) (Real.rpow_nonneg (Nat.cast_nonneg q) _)
  rw [integral_congr_ae h_eq, integral_finsetSum _ hint_prod]
  have hind : iIndepFun (fun (k : Fin q) (ω : List ℕ → ℕ) ↦ ulamHarrisShift [k.1] ω) P_q :=
    (by rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i ↦ measurable_ulamHarrisShift [i]),
          cond_gwTreeMeasure_map_shifts μ hq]
        congr 1; funext i; exact (cond_gwTreeMeasure_map_shift μ hq i).symm :
      iIndepFun (fun (i : ℕ) (ω : List ℕ → ℕ) ↦ ulamHarrisShift [i] ω) P_q).precomp
      Fin.val_injective
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [hind.integral_fun_prod_comp
    (f := fun k τ ↦ (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) *
      randomCanonicalPartition τ (ν k) β)
    (fun k ↦ (measurable_ulamHarrisShift [k.1]).aemeasurable)
    fun k ↦ by rw [cond_gwTreeMeasure_map_shift μ hq k.1]; exact
      (aestronglyMeasurable_randomCanonicalPartition μ h0 hp1 (ν k) hβ).const_mul _]
  refine Finset.prod_congr rfl fun k _ ↦ integral_congr_ae ?_
  filter_upwards [hae_mem, hae_pos] with ω hroot hpos
  rw [randomChildSectorPartition_eq_rpow_mul_shift hpos (hroot.symm ▸ k.2), hroot]

/-- **Lemma `lemma:1` (`randomtree.tex:214–220`)**: conditional on `{ω | ω [] = q}`, the
expected $n$-particle integral in root child sector `k < q` equals
$q^{-n - \beta \binom{n}{2}} \overline Z_n(\beta)$. -/
theorem cond_mean_childSectorPartition_eq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) {q : ℕ} (hq : μ {q} ≠ 0) {k : ℕ} (hk : k < q)
    (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    ∫ ω, randomChildSectorPartition ω k n β
        ∂((gwTreeMeasure μ)[|{ω : List ℕ → ℕ | ω [] = q}]) =
      (q : ℝ) ^ (-(n : ℝ) - β * (n.choose 2 : ℝ)) * meanCanonicalPartition μ n β := by
  let P_q := (gwTreeMeasure μ)[|{ω : List ℕ → ℕ | ω [] = q}]
  have h_ae : (fun ω ↦ randomChildSectorPartition ω k n β) =ᵐ[P_q]
      fun ω ↦ (q : ℝ) ^ (-(n : ℝ) - β * (n.choose 2 : ℝ)) *
        randomCanonicalPartition (ulamHarrisShift [k] ω) n β := by
    filter_upwards [ae_cond_mem ((measurableSet_singleton q).preimage (measurable_pi_apply [])),
      cond_absolutelyContinuous (ae_pos_gwTreeMeasure μ h0)] with ω hroot hpos
    rw [randomChildSectorPartition_eq_rpow_mul_shift hpos (hroot.symm ▸ hk), hroot]
  have him : ∫ τ, randomCanonicalPartition τ n β ∂(P_q.map (ulamHarrisShift [k])) =
      ∫ ω, randomCanonicalPartition (ulamHarrisShift [k] ω) n β ∂P_q :=
    integral_map (measurable_ulamHarrisShift [k]).aemeasurable (by
      rw [cond_gwTreeMeasure_map_shift μ hq k]
      exact aestronglyMeasurable_randomCanonicalPartition μ h0 hp1 n hβ)
  rw [integral_congr_ae h_ae, integral_const_mul, meanCanonicalPartition_def, ← him,
    cond_gwTreeMeasure_map_shift μ hq k]

private def regSubRay (idx : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | m + 1 => regSubRay idx m ++ [if m = 0 then idx else 0]

private lemma regSubRay_alive {q idx : ℕ} (hq : 1 ≤ q) (hidx : idx < q) (n : ℕ) :
    regSubRay idx n ∈ ulamHarrisAliveSet (regularTreeConfig q) := by
  induction n with
  | zero =>
    exact mem_ulamHarrisAliveSet_snoc_iff.mpr
      ⟨nil_mem_ulamHarrisAliveSet _, by change 0 < q; omega⟩
  | succ m ih =>
    refine mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨ih, ?_⟩
    change (if m = 0 then idx else 0) < q; split_ifs <;> omega

private lemma regSubRay_prefix (idx n : ℕ) : [0] <+: regSubRay idx n := by
  induction n with | zero => exact List.prefix_refl _ | succ _ ih => exact ih.trans ⟨_, rfl⟩

/-- **Erratum 3 (`randomtree.tex:225`)**: the literal reversed scaling equations
$\delta_k = q^{-1} \delta$ and $\mu_k = q^{-1} \mu$ are false for all $q \ge 2$ (witnessed on
the regular $q$-ary tree `regularTreeConfig q`). -/
theorem erratum_subtreeScaling_false (q : ℕ) (hq : 2 ≤ q) :
    let hG := isTree_aliveTreeGraph (regularTreeConfig q)
    let o := aliveRoot (regularTreeConfig q)
    let hne := regularChildren_nonempty q (by omega)
    let v : ulamHarrisAliveSet (regularTreeConfig q) :=
      ⟨[0], mem_ulamHarrisAliveSet_snoc_iff.mpr ⟨nil_mem_ulamHarrisAliveSet _, by
        change 0 < q; omega⟩⟩
    let μ := inheritanceMeasure hG o hne
    let μ₀ := inheritanceMeasure (isTree_subtreeGraph hG o v) (subtreeRoot hG o v)
      (subtreeChildren_nonempty hG o v hne)
    (μ₀.real Set.univ ≠ (q : ℝ)⁻¹ * μ.real (sectorCylinder hG o v)) ∧
      ∃ c₁ c₂ : DescendantChain (isTree_subtreeGraph hG o v) (subtreeRoot hG o v),
        treeDist (isTree_subtreeGraph hG o v) (subtreeRoot hG o v)
            (subtreeChildren_nonempty hG o v hne) c₁ c₂ ≠
          (q : ℝ)⁻¹ * treeDist hG o hne (subtreeChainEmb hG o v c₁)
            (subtreeChainEmb hG o v c₂) := by
  intro hG o hne v μ μ₀
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hmeas_eq : μ.real (sectorCylinder hG o v) = (q : ℝ)⁻¹ := by
    simpa [v] using regular_inheritanceMeasure_real_sectorCylinder q (by omega) v
  have hsq_ne : (1 : ℝ) ≠ (q : ℝ)⁻¹ * (q : ℝ)⁻¹ := fun h ↦ by
    have hsq : (q : ℝ) * q = 1 := by field_simp [hq_pos.ne'] at h; linarith
    have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  refine ⟨by rw [probReal_univ, hmeas_eq]; exact hsq_ne, ?_⟩
  let mkChain : ∀ idx : ℕ, idx < q →
      DescendantChain (isTree_subtreeGraph hG o v) (subtreeRoot hG o v) := fun idx hidx ↦
    { vert := fun n ↦ ⟨⟨regSubRay idx n, regSubRay_alive (by omega) hidx n⟩, by
        rw [SimpleGraph.IsTree.mem_sector_iff, isAncestor_aliveTreeGraph_iff_prefix]
        exact regSubRay_prefix idx n⟩
      vert_zero := Subtype.ext (Subtype.ext rfl)
      isChild_succ := fun n ↦ by
        rw [subtreeIsChild_iff, ulamHarris_isChild_iff]
        refine ⟨if n = 0 then idx else 0, ?_, rfl⟩
        change (if n = 0 then idx else 0) < q; split_ifs <;> omega }
  let c₁ := mkChain 0 (by omega); let c₂ := mkChain 1 (by omega)
  refine ⟨c₁, c₂, ?_⟩
  rw [treeDist_subtreeChainEmb hG o hne v c₁ c₂, treeDist_eq_one_of_child_ne _ _ _
    (by simpa [c₁.vert_zero] using c₁.isChild_succ 0)
    (by simpa [c₂.vert_zero] using c₂.isChild_succ 0)
    (fun h ↦ by have hv1 := congrArg (fun x ↦ x.1.1) h; simp [c₁, c₂, mkChain, regSubRay] at hv1)
    ⟨1, rfl⟩ ⟨1, rfl⟩, hmeas_eq, mul_one]
  exact hsq_ne

end SubtreeAndConditional

/-! ### 4. Main recursions (Theorems L237, L247) and bounded rational-function corollary (L257) -/

section MainRecursions

private lemma tsum_measureReal_singleton_and_summable (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Summable (fun q : ℕ ↦ μ.real {q}) ∧ ∑' q : ℕ, μ.real {q} = 1 := by
  have hU : ∑' q : ℕ, μ {q} = μ Set.univ := by
    rw [← measure_iUnion (fun a b hab ↦ by simp [Function.onFun, hab])
      (fun _ ↦ measurableSet_singleton _)]
    congr 1; ext x; simp
  refine ⟨ENNReal.summable_toReal (by rw [hU]; exact measure_ne_top μ _), ?_⟩
  simp only [Measure.real]
  rw [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top μ _), hU, measure_univ, ENNReal.toReal_one]

/-- Denominator non-vanishing (`> 0`) for the main recursion (`N ≥ 2`, `β ≥ 0`, `p₀ = 0`,
`p₁ ≠ 1`). -/
theorem one_sub_expected_pow_pos (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) :
    0 < 1 - ∑' q : ℕ, μ.real {q} * (q : ℝ) ^ (1 - (N : ℝ) - β * (N.choose 2 : ℝ)) := by
  let e : ℝ := 1 - (N : ℝ) - β * (N.choose 2 : ℝ)
  have he_le : e ≤ -1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have : 0 ≤ β * (N.choose 2 : ℝ) := mul_nonneg hβ (Nat.cast_nonneg _); dsimp [e]; linarith
  have hs_1 := (tsum_measureReal_singleton_and_summable μ).1
  have ht_1 := (tsum_measureReal_singleton_and_summable μ).2
  have hs_all : Summable fun q : ℕ ↦ μ.real {q} * (q : ℝ) ^ e :=
    Summable.of_nonneg_of_le (fun q ↦ mul_nonneg measureReal_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg q) e)) (fun q ↦ by
        rcases eq_or_ne q 0 with rfl | hq0
        · simp [h0, Measure.real]
        · exact mul_le_of_le_one_right measureReal_nonneg
            (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.pos_of_ne_zero hq0)
              (by linarith))) hs_1
  have hge2 : ∀ k : ℕ, μ.real {k + 2} * ((k + 2 : ℝ) ^ e) ≤ (1 / 2 : ℝ) * μ.real {k + 2} :=
    fun k ↦ by
      have hr : ((k + 2 : ℝ) ^ e) ≤ 1 / 2 := calc
        ((k + 2 : ℝ) ^ e) ≤ (2 : ℝ) ^ e :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith)
        _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he_le
        _ = 1 / 2 := by norm_num [Real.rpow_neg_one]
      rw [mul_comm (1 / 2 : ℝ)]; exact mul_le_mul_of_nonneg_left hr measureReal_nonneg
  have hsp_all : ∑' q : ℕ, μ.real {q} * (q : ℝ) ^ e =
      μ.real {0} * (0 : ℝ) ^ e + μ.real {1} * (1 : ℝ) ^ e +
        ∑' k : ℕ, μ.real {k + 2} * ((k + 2 : ℝ) ^ e) := by
    rw [hs_all.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs_all).tsum_eq_zero_add]
    simp [add_assoc, Nat.add_comm 1]
  have hsp_one : ∑' q : ℕ, μ.real {q} = μ.real {0} + μ.real {1} + ∑' k : ℕ, μ.real {k + 2} := by
    rw [hs_1.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs_1).tsum_eq_zero_add]
    simp [add_assoc, Nat.add_comm 1]
  have h0r : μ.real {0} = 0 := by simp [Measure.real, h0]
  have hp1_lt : μ.real {1} < 1 := by
    simpa [Measure.real] using ENNReal.toReal_strict_mono ENNReal.one_ne_top
      (lt_of_le_of_ne prob_le_one hp1)
  have hsum_tail : ∑' k : ℕ, μ.real {k + 2} = 1 - μ.real {1} := by
    rw [hsp_one, h0r, zero_add] at ht_1; linarith
  have hs_all2 : Summable fun k : ℕ ↦ μ.real {k + 2} * ((k + 2 : ℝ) ^ e) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff 2).mpr hs_all
  have hs_12 : Summable fun k : ℕ ↦ μ.real {k + 2} := by
    simpa [Nat.add_comm] using (summable_nat_add_iff 2).mpr hs_1
  have htail_le : ∑' k : ℕ, μ.real {k + 2} * ((k + 2 : ℝ) ^ e) ≤
      (1 / 2 : ℝ) * ∑' k : ℕ, μ.real {k + 2} := by
    rw [← tsum_mul_left]; exact hs_all2.tsum_le_tsum hge2 (hs_12.mul_left _)
  have hsum_lt : ∑' q : ℕ, μ.real {q} * (q : ℝ) ^ e ≤ (1 + μ.real {1}) / 2 := by
    simp [hsp_all, h0r]; linarith [htail_le, hsum_tail]
  linarith

theorem one_sub_expected_pow_ne_zero (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) :
    1 - ∑' q : ℕ, μ.real {q} * (q : ℝ) ^ (1 - (N : ℝ) - β * (N.choose 2 : ℝ)) ≠ 0 :=
  (one_sub_expected_pow_pos μ h0 hp1 hN hβ).ne'

private noncomputable def restTerm (μ : Measure ℕ) (N : ℕ) (β : ℝ) (q : ℕ) : ℝ :=
  ∑ ν ∈ (compositions (Fin q) N).filter (fun ν ↦ ∀ k : Fin q, ν k ≠ N),
    ∏ k : Fin q,
      (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) * meanCanonicalPartition μ (ν k) β

private lemma restTerm_bounds (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) {q : ℕ} (hq : μ {q} ≠ 0) :
    0 ≤ restTerm μ N β q ∧ restTerm μ N β q ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) _) (meanCanonicalPartition_nonneg _ _ _), ?_⟩
  have : IsProbabilityMeasure ((gwTreeMeasure μ)[|{ω : List ℕ → ℕ | ω [] = q}]) :=
    cond_isProbabilityMeasure (by rw [gwTreeMeasure_rootCountFiber]; exact hq)
  have hi : Integrable (fun ω ↦ randomCanonicalPartition ω N β)
      ((gwTreeMeasure μ)[|{ω : List ℕ → ℕ | ω [] = q}]) :=
    Integrable.of_bound
      ((integrable_randomCanonicalPartition μ h0 hp1 N hβ).aestronglyMeasurable.mono_ac
        cond_absolutelyContinuous)
      ((N ! : ℝ)⁻¹) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (randomCanonicalPartition_nonneg ω N β)]
        exact randomCanonicalPartition_le_inv_factorial ω N hβ)
  have hinv : ((N ! : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos N)
  have hcond_le : ∫ ω, randomCanonicalPartition ω N β
      ∂((gwTreeMeasure μ)[|{ω : List ℕ → ℕ | ω [] = q}]) ≤ 1 :=
    ((integral_mono hi (integrable_const ((N ! : ℝ)⁻¹))
      fun ω ↦ randomCanonicalPartition_le_inv_factorial ω N hβ).trans_eq
      (by simp [probReal_univ])).trans hinv
  have hsub_le : restTerm μ N β q ≤
      ∑ ν ∈ compositions (Fin q) N, ∏ k : Fin q,
        (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) *
          meanCanonicalPartition μ (ν k) β :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
      Finset.prod_nonneg fun _ _ ↦
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) _) (meanCanonicalPartition_nonneg _ _ _)
  have heq : (∑ ν ∈ compositions (Fin q) N, ∏ k : Fin q,
      (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) * meanCanonicalPartition μ (ν k) β) =
      ∫ ω, randomCanonicalPartition ω N β ∂((gwTreeMeasure μ)[|{ω : List ℕ → ℕ | ω [] = q}]) := by
    rw [cond_mean_canonicalPartition_eq μ h0 hp1 hq N hβ]
    exact Finset.sum_congr rfl fun ν _ ↦ Finset.prod_congr rfl fun k _ ↦
      (cond_mean_childSectorPartition_eq μ h0 hp1 hq k.2 (ν k) hβ).symm
  linarith

/-- **Theorem L237 (`randomtree.tex:237–244`)**: recursion formula for
$\overline Z_N(\beta)$ for $N \ge 2$, $\beta \ge 0$, $p_0 = 0$, $p_1 \ne 1$. -/
theorem meanCanonicalPartition_rec (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) :
    meanCanonicalPartition μ N β =
      (1 - ∑' q : ℕ, μ.real {q} * (q : ℝ) ^ (1 - (N : ℝ) - β * (N.choose 2 : ℝ)))⁻¹ *
        ∑' q : ℕ, μ.real {q} *
          ∑ ν ∈ (compositions (Fin q) N).filter (fun ν ↦ ∀ k : Fin q, ν k ≠ N),
            ∏ k : Fin q, (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) *
              meanCanonicalPartition μ (ν k) β := by
  classical
  let F : ℕ → Set (List ℕ → ℕ) := fun q ↦ {ω | ω [] = q}
  have hF_cover : (⋃ q : ℕ, F q) = Set.univ := by ext ω; simp [F]
  have hdisint : meanCanonicalPartition μ N β =
      ∑' q : ℕ, ∫ ω in F q, randomCanonicalPartition ω N β ∂(gwTreeMeasure μ) := by
    rw [meanCanonicalPartition_def, ← setIntegral_univ, ← hF_cover, integral_iUnion (s := F)
      (fun q ↦ (measurableSet_singleton q).preimage (measurable_pi_apply []))
      (fun q₁ q₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2))
      (by rw [hF_cover]; exact (integrable_randomCanonicalPartition μ h0 hp1 N hβ).integrableOn)]
  have hfiber : ∀ q : ℕ, ∫ ω in F q, randomCanonicalPartition ω N β ∂(gwTreeMeasure μ) =
        (μ.real {q} * (q : ℝ) ^ (1 - (N : ℝ) - β * (N.choose 2 : ℝ))) *
          meanCanonicalPartition μ N β + μ.real {q} * restTerm μ N β q := fun q ↦ by
    by_cases hq : μ {q} = 0
    · rw [setIntegral_measure_zero _ (by rw [gwTreeMeasure_rootCountFiber]; exact hq),
        show μ.real {q} = 0 by simp [Measure.real, hq]]; ring
    · have hmq_ne : μ.real {q} ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hq, measure_ne_top μ {q}⟩
      have hcond : ∫ ω in F q, randomCanonicalPartition ω N β ∂(gwTreeMeasure μ) =
          μ.real {q} * ∫ ω, randomCanonicalPartition ω N β ∂((gwTreeMeasure μ)[|F q]) := by
        rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real,
          show (gwTreeMeasure μ).real (F q) = μ.real {q} by
            rw [Measure.real, Measure.real, gwTreeMeasure_rootCountFiber],
          smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hmq_ne, one_mul]
      rw [hcond, cond_mean_canonicalPartition_eq μ h0 hp1 hq N hβ, Finset.sum_congr rfl fun ν _ ↦
        Finset.prod_congr rfl fun k _ ↦ cond_mean_childSectorPartition_eq μ h0 hp1 hq k.2 (ν k) hβ,
        ← Finset.sum_filter_add_sum_filter_not (compositions (Fin q) N) (fun ν ↦ ∃ k, ν k = N)]
      have hqp : 0 < q := Nat.pos_of_ne_zero fun hqz ↦ hq (hqz ▸ h0)
      let sC : Fin q → (Fin q → ℕ) := fun k₀ k ↦ if k = k₀ then N else 0
      have hbij : (∑ ν ∈ (compositions (Fin q) N).filter (fun ν ↦ ∃ k : Fin q, ν k = N),
            ∏ k : Fin q, (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) *
              meanCanonicalPartition μ (ν k) β) =
          ∑ _ : Fin q, (q : ℝ) ^ (-(N : ℝ) - β * (N.choose 2 : ℝ)) *
            meanCanonicalPartition μ N β := by
        symm
        refine Finset.sum_bij (fun k₀ _ ↦ sC k₀)
          (fun k₀ _ ↦ by
            rw [Finset.mem_filter, mem_compositions]
            exact ⟨by simp [sC], ⟨k₀, by simp [sC]⟩⟩)
          (fun k₁ _ k₂ _ h ↦ by
            have hev := congrFun h k₁
            simp only [sC, ↓reduceIte] at hev
            by_contra hne
            simp [hne] at hev
            omega)
          (fun ν hν ↦ ?_) (fun k₀ _ ↦ ?_)
        · obtain ⟨hsum, k₀, hk₀⟩ := by simpa [mem_compositions] using hν
          refine ⟨k₀, Finset.mem_univ k₀, funext fun k ↦ ?_⟩
          dsimp only [sC]; split_ifs with hkk₀
          · exact (hkk₀ ▸ hk₀).symm
          · have hle := Finset.add_sum_erase Finset.univ ν (Finset.mem_univ k₀)
            have hz : ∑ j ∈ Finset.univ.erase k₀, ν j = 0 := by omega
            exact (Finset.sum_eq_zero_iff.mp hz k
              (Finset.mem_erase.mpr ⟨hkk₀, Finset.mem_univ _⟩)).symm
        · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
            Finset.prod_eq_one fun k hk ↦ by
              simp [sC, (Finset.mem_erase.mp hk).1, meanCanonicalPartition_zero μ h0],
            mul_one]; simp [sC]
      have hdiag : (∑ ν ∈ (compositions (Fin q) N).filter (fun ν ↦ ∃ k : Fin q, ν k = N),
            ∏ k : Fin q, (q : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) *
              meanCanonicalPartition μ (ν k) β) =
          (q : ℝ) ^ (1 - (N : ℝ) - β * (N.choose 2 : ℝ)) * meanCanonicalPartition μ N β := by
        rw [hbij, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc]
        congr 1; conv_lhs => lhs; rw [← Real.rpow_one (q : ℝ)]
        rw [← Real.rpow_add (by exact_mod_cast hqp)]; congr 1; ring
      rw [hdiag, show (compositions (Fin q) N).filter (fun ν ↦ ¬ ∃ k : Fin q, ν k = N) =
        (compositions (Fin q) N).filter (fun ν ↦ ∀ k : Fin q, ν k ≠ N) by ext ν; simp]
      change μ.real {q} * ((q : ℝ) ^ (1 - (N : ℝ) - β * (N.choose 2 : ℝ)) *
        meanCanonicalPartition μ N β + restTerm μ N β q) = _; ring
  have hs1 := (tsum_measureReal_singleton_and_summable μ).1
  have hsum1 : Summable fun q : ℕ ↦
      (μ.real {q} * (q : ℝ) ^ (1 - (N : ℝ) - β * (N.choose 2 : ℝ))) *
        meanCanonicalPartition μ N β :=
    (Summable.of_nonneg_of_le (fun q ↦ mul_nonneg measureReal_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg q) _)) (fun q ↦ by
        rcases eq_or_ne q 0 with rfl | hq0
        · simp [h0, Measure.real]
        · have he0 : 1 - (N : ℝ) - β * (N.choose 2 : ℝ) ≤ 0 := by
            have : (2 : ℝ) ≤ N := by exact_mod_cast hN
            have : 0 ≤ β * (N.choose 2 : ℝ) := mul_nonneg hβ (Nat.cast_nonneg _); linarith
          exact mul_le_of_le_one_right measureReal_nonneg
            (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.pos_of_ne_zero hq0) he0))
      hs1).mul_right _
  have hsum2 : Summable fun q : ℕ ↦ μ.real {q} * restTerm μ N β q :=
    Summable.of_nonneg_of_le (fun q ↦ mul_nonneg measureReal_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) _) (meanCanonicalPartition_nonneg _ _ _)))
      (fun q ↦ by by_cases hq : μ {q} = 0
                  · simp [Measure.real, hq]
                  · exact mul_le_of_le_one_right measureReal_nonneg
                      (restTerm_bounds μ h0 hp1 N hβ hq).2) hs1
  simp_rw [hfiber] at hdisint; rw [hsum1.tsum_add hsum2, tsum_mul_right] at hdisint
  have hdiff : (1 - ∑' q : ℕ, μ.real {q} * (q : ℝ) ^ (1 - (N : ℝ) - β * (N.choose 2 : ℝ))) *
      meanCanonicalPartition μ N β = ∑' q : ℕ, μ.real {q} * restTerm μ N β q := by linarith
  change meanCanonicalPartition μ N β =
    (1 - ∑' q : ℕ, μ.real {q} * (q : ℝ) ^ (1 - (N : ℝ) - β * (N.choose 2 : ℝ)))⁻¹ *
      ∑' q : ℕ, μ.real {q} * restTerm μ N β q
  rw [← hdiff, ← mul_assoc, inv_mul_cancel₀ (one_sub_expected_pow_ne_zero μ h0 hp1 hN hβ), one_mul]

/-- **Theorem L247 (`randomtree.tex:247`)**: expectation form of the recursion for
$\overline Z_N(\beta)$. -/
theorem meanCanonicalPartition_rec_integral (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) :
    meanCanonicalPartition μ N β =
      (1 - ∫ ω, (ω [] : ℝ) ^ (1 - (N : ℝ) - β * (N.choose 2 : ℝ)) ∂(gwTreeMeasure μ))⁻¹ *
        ∫ ω, (∑ ν ∈ (compositions (Fin (ω [])) N).filter (fun ν ↦ ∀ k : Fin (ω []), ν k ≠ N),
          ∏ k : Fin (ω []), (ω [] : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) *
            meanCanonicalPartition μ (ν k) β) ∂(gwTreeMeasure μ) := by
  let e : ℝ := 1 - (N : ℝ) - β * (N.choose 2 : ℝ)
  have he_neg : e < 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have : 0 ≤ β * (N.choose 2 : ℝ) := mul_nonneg hβ (Nat.cast_nonneg _); dsimp [e]; linarith
  have hmap_int : ∀ (f : ℕ → ℝ), Integrable f μ →
      ∫ ω, f (ω []) ∂(gwTreeMeasure μ) = ∑' q : ℕ, μ.real {q} * f q := fun f hf ↦ by
    have hi := integral_map (μ := gwTreeMeasure μ) (measurable_pi_apply []).aemeasurable
      (measurable_of_countable f).aestronglyMeasurable
    rw [gwTreeMeasure_map_eval] at hi
    simpa [smul_eq_mul] using hi.symm.trans (integral_countable hf)
  have hint1 : Integrable (fun q : ℕ ↦ (q : ℝ) ^ e) μ :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1 (ae_of_all _ fun q ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) e)]
      rcases eq_or_ne q 0 with rfl | hq0
      · simp [Real.zero_rpow he_neg.ne]
      · exact Real.rpow_le_one_of_one_le_of_nonpos
          (by exact_mod_cast Nat.pos_of_ne_zero hq0) he_neg.le)
  have hae_ne0 : ∀ᵐ q : ℕ ∂μ, μ {q} ≠ 0 := by
    rw [ae_iff, show {a : ℕ | ¬ μ {a} ≠ 0} = ⋃ q : {q : ℕ | μ {q} = 0}, ({q.1} : Set ℕ) from by
      ext x; simp, measure_iUnion (fun a b hab ↦ by
        simp [Function.onFun, Subtype.coe_ne_coe.mpr hab]) (fun _ ↦ measurableSet_singleton _)]
    exact tsum_eq_zero_iff.mpr fun q ↦ q.2
  have hint2 : Integrable (restTerm μ N β) μ :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (hae_ne0.mono fun q hq ↦ by
        rw [Real.norm_of_nonneg (restTerm_bounds μ h0 hp1 N hβ hq).1]
        exact (restTerm_bounds μ h0 hp1 N hβ hq).2)
  change meanCanonicalPartition μ N β =
    (1 - ∫ ω, (ω [] : ℝ) ^ e ∂(gwTreeMeasure μ))⁻¹ * ∫ ω, restTerm μ N β (ω []) ∂(gwTreeMeasure μ)
  rw [hmap_int _ hint1, hmap_int _ hint2]
  exact meanCanonicalPartition_rec μ h0 hp1 hN hβ

private def powFactorPoly (supp : Finset ℕ) (q : ↥supp) (n : ℕ) :
    MvPolynomial (↥supp ⊕ ↥supp) ℚ :=
  MvPolynomial.C (((q.1 : ℚ)⁻¹) ^ n) * (MvPolynomial.X (Sum.inr q)) ^ (n.choose 2)

private def recDenPoly (supp : Finset ℕ) (N : ℕ) : MvPolynomial (↥supp ⊕ ↥supp) ℚ :=
  1 - ∑ q : ↥supp, MvPolynomial.X (Sum.inl q) * (MvPolynomial.C (q.1 : ℚ) * powFactorPoly supp q N)

private def ratPolyPair (K : ℕ) (supp : Finset ℕ) :
    ℕ → MvPolynomial (↥supp ⊕ ↥supp) ℚ × MvPolynomial (↥supp ⊕ ↥supp) ℚ
  | 0 => (1, 1)
  | 1 => (1, 1)
  | n + 2 =>
    let prev := fun m ↦ if m < n + 2 then ratPolyPair K supp m else (1, 1)
    let D_prev := ∏ m ∈ Finset.range (n + 2), (prev m).2
    let otherDen := fun m ↦ ∏ j ∈ (Finset.range (n + 2)).erase m, (prev j).2
    let num := ∑ q : ↥supp, MvPolynomial.X (Sum.inl q) * D_prev ^ (K - q.1) *
      ∑ ν ∈ (compositions (Fin q.1) (n + 2)).filter (fun ν ↦ ∀ k : Fin q.1, ν k ≠ n + 2),
        ∏ k : Fin q.1, powFactorPoly supp q (ν k) * ((prev (ν k)).1 * otherDen (ν k))
    (num, recDenPoly supp (n + 2) * D_prev ^ K)

private lemma aeval_powFactorPoly {supp : Finset ℕ} (hsupp : ∀ q ∈ supp, 1 ≤ q) {β : ℝ}
    (vals : ↥supp ⊕ ↥supp → ℝ) (hvals : ∀ q : ↥supp, vals (Sum.inr q) = (q.1 : ℝ) ^ (-β))
    (q : ↥supp) (n : ℕ) :
    MvPolynomial.aeval vals (powFactorPoly supp q n) =
      (q.1 : ℝ) ^ (-(n : ℝ) - β * (n.choose 2 : ℝ)) := by
  have hq : (0 : ℝ) < q.1 := by exact_mod_cast hsupp q.1 q.2
  simp only [powFactorPoly, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    hvals q, eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
  rw [← Real.rpow_natCast ((q.1 : ℝ)⁻¹) n, Real.inv_rpow hq.le, ← Real.rpow_neg hq.le,
    ← Real.rpow_natCast ((q.1 : ℝ) ^ (-β)) (n.choose 2), ← Real.rpow_mul hq.le, ← Real.rpow_add hq]
  congr 1; ring

private lemma bounded_tsum_eq_sum_supp (μ : Measure ℕ)
    (h0 : μ {0} = 0) {K : ℕ} (hK : μ (Set.Ioi K) = 0) (f : ℕ → ℝ) :
    ∑' q : ℕ, μ.real {q} * f q =
      ∑ q : ↥((Finset.Icc 1 K).filter (fun k ↦ μ {k} ≠ 0)), μ.real {q.1} * f q.1 := by
  let supp := (Finset.Icc 1 K).filter (fun k ↦ μ {k} ≠ 0)
  have hzero : ∀ q ∉ supp, μ.real {q} * f q = 0 := fun q hq ↦ by
    have hmq : μ {q} = 0 := by
      rcases eq_or_ne q 0 with rfl | hq0
      · exact h0
      · by_cases hle : q ≤ K
        · simp only [supp, Finset.mem_filter, Finset.mem_Icc] at hq
          by_contra hne; exact hq ⟨⟨Nat.pos_of_ne_zero hq0, hle⟩, hne⟩
        · exact measure_mono_null (fun x hx ↦ by
            rw [Set.mem_singleton_iff.mp hx, Set.mem_Ioi]; omega) hK
    simp [Measure.real, hmq]
  rw [tsum_eq_sum hzero, ← Finset.sum_coe_sort supp]

/-- **Corollary L257 (`randomtree.tex:257–262`)**: when $Q \le K$ almost surely,
$\overline Z_N(\beta)$ is a rational function in $\mathbb Q(p_k, k^{-\beta} : p_k \neq 0)$. -/
theorem meanCanonicalPartition_rat_of_bounded (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) {K : ℕ} (hK : μ (Set.Ioi K) = 0) :
    let supp := (Finset.Icc 1 K).filter (fun k ↦ μ {k} ≠ 0)
    let vals : ℝ → ↥supp ⊕ ↥supp → ℝ := fun β ↦
      Sum.elim (fun k ↦ μ.real {k.1}) (fun k ↦ (k.1 : ℝ) ^ (-β))
    ∃ (num den : ℕ → MvPolynomial (↥supp ⊕ ↥supp) ℚ)
      (qfrac : ℕ → FractionRing (MvPolynomial (↥supp ⊕ ↥supp) ℚ)),
      ∀ (N : ℕ) {β : ℝ}, 0 ≤ β →
        MvPolynomial.aeval (vals β) (den N) ≠ 0 ∧ den N ≠ 0 ∧
        qfrac N = algebraMap _ _ (num N) / algebraMap _ _ (den N) ∧
        meanCanonicalPartition μ N β =
          MvPolynomial.aeval (vals β) (num N) / MvPolynomial.aeval (vals β) (den N) := by
  intro supp vals
  have hsupp_pos : ∀ q ∈ supp, 1 ≤ q := fun q hq ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  have hsupp_le : ∀ q ∈ supp, q ≤ K := fun q hq ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
  let num : ℕ → MvPolynomial (↥supp ⊕ ↥supp) ℚ := fun N ↦ (ratPolyPair K supp N).1
  let den : ℕ → MvPolynomial (↥supp ⊕ ↥supp) ℚ := fun N ↦ (ratPolyPair K supp N).2
  have hmain : ∀ {β : ℝ}, 0 ≤ β → ∀ N : ℕ, MvPolynomial.aeval (vals β) (den N) ≠ 0 ∧
      meanCanonicalPartition μ N β =
        MvPolynomial.aeval (vals β) (num N) / MvPolynomial.aeval (vals β) (den N) :=
    fun {β} hβ N ↦ by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      rcases N with _ | _ | N
      · simp [num, den, ratPolyPair, meanCanonicalPartition_zero μ h0]
      · simp [num, den, ratPolyPair, meanCanonicalPartition_one μ h0]
      · have hN2 : 2 ≤ N + 2 := by omega
        let prev := fun m ↦ if m < N + 2 then ratPolyPair K supp m else (1, 1)
        let D_prev := ∏ m ∈ Finset.range (N + 2), (prev m).2
        let otherDen := fun m ↦ ∏ j ∈ (Finset.range (N + 2)).erase m, (prev j).2
        have hprev_eq : ∀ m < N + 2, prev m = ratPolyPair K supp m := fun m hm ↦
          ite_eq_left_iff.mpr fun h ↦ (h hm).elim
        have hD_ne : MvPolynomial.aeval (vals β) D_prev ≠ 0 := by
          rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun m hm ↦ by
            rw [hprev_eq m (Finset.mem_range.mp hm)]; exact (ih m (Finset.mem_range.mp hm)).1
        have hrecDen_eval : MvPolynomial.aeval (vals β) (recDenPoly supp (N + 2)) =
            1 - ∑' q : ℕ, μ.real {q} *
              (q : ℝ) ^ (1 - ((N + 2 : ℕ) : ℝ) - β * ((N + 2).choose 2 : ℝ)) := by
          simp only [recDenPoly, map_sub, map_one, map_sum, map_mul, MvPolynomial.aeval_X,
            MvPolynomial.aeval_C, eq_ratCast, Rat.cast_natCast]
          congr 1; rw [bounded_tsum_eq_sum_supp μ h0 hK]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [aeval_powFactorPoly hsupp_pos (vals β) (fun _ ↦ rfl)]
          change μ.real {q.1} * ((q.1 : ℝ) *
            (q.1 : ℝ) ^ (-((N + 2 : ℕ) : ℝ) - β * ((N + 2).choose 2 : ℝ))) = _
          conv_lhs => rhs; lhs; rw [← Real.rpow_one (q.1 : ℝ)]
          rw [← Real.rpow_add (by exact_mod_cast hsupp_pos q.1 q.2)]; ring_nf
        have hrecDen_ne : MvPolynomial.aeval (vals β) (recDenPoly supp (N + 2)) ≠ 0 := by
          rw [hrecDen_eval]; exact one_sub_expected_pow_ne_zero μ h0 hp1 hN2 hβ
        have hden_def : den (N + 2) = recDenPoly supp (N + 2) * D_prev ^ K := by
          dsimp only [den]; rw [ratPolyPair]
        refine ⟨by
          rw [hden_def, map_mul, map_pow]
          exact mul_ne_zero hrecDen_ne (pow_ne_zero K hD_ne), ?_⟩
        rw [meanCanonicalPartition_rec μ h0 hp1 hN2 hβ, ← hrecDen_eval,
          bounded_tsum_eq_sum_supp μ h0 hK]
        have hother : ∀ m < N + 2,
            MvPolynomial.aeval (vals β) (prev m).1 * MvPolynomial.aeval (vals β) (otherDen m) =
              MvPolynomial.aeval (vals β) D_prev * meanCanonicalPartition μ m β := fun m hm ↦ by
          have hmul : MvPolynomial.aeval (vals β) (prev m).2 *
                MvPolynomial.aeval (vals β) (otherDen m) =
              MvPolynomial.aeval (vals β) D_prev := by
            dsimp only [D_prev, otherDen]; rw [← map_mul, Finset.mul_prod_erase
              (Finset.range (N + 2)) (fun j ↦ (prev j).2) (Finset.mem_range.mpr hm)]
          have ihm := ih m hm; dsimp only [num, den] at ihm
          rw [hprev_eq m hm] at hmul ⊢; rw [ihm.2, ← hmul]; field_simp [ihm.1]
        have hval_l : ∀ q : ↥supp, vals β (Sum.inl q) = μ.real {q.1} := fun _ ↦ rfl
        have hnum_eval : MvPolynomial.aeval (vals β) (num (N + 2)) =
            (MvPolynomial.aeval (vals β) D_prev) ^ K * ∑ q : ↥supp, μ.real {q.1} *
              ∑ ν ∈ (compositions (Fin q.1) (N + 2)).filter (fun ν ↦ ∀ k : Fin q.1, ν k ≠ N + 2),
                ∏ k : Fin q.1, (q.1 : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) *
                  meanCanonicalPartition μ (ν k) β := by
          dsimp only [num]; rw [ratPolyPair]
          simp only [map_sum, map_mul, map_pow, MvPolynomial.aeval_X, hval_l]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
          have hpowK : (MvPolynomial.aeval (vals β) D_prev) ^ (K - q.1) *
              (MvPolynomial.aeval (vals β) D_prev) ^ q.1 =
                (MvPolynomial.aeval (vals β) D_prev) ^ K := by
            rw [← pow_add, Nat.sub_add_cancel (hsupp_le q.1 q.2)]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν hν ↦ ?_
          have hterm : ∀ k : Fin q.1,
                MvPolynomial.aeval (vals β) (powFactorPoly supp q (ν k)) *
                  (MvPolynomial.aeval (vals β) (prev (ν k)).1 *
                    MvPolynomial.aeval (vals β) (otherDen (ν k))) =
              MvPolynomial.aeval (vals β) D_prev *
                ((q.1 : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) *
                  meanCanonicalPartition μ (ν k) β) := fun k ↦ by
            have hm := Finset.mem_filter.mp hν
            have hlt : ν k < N + 2 := lt_of_le_of_ne ((mem_compositions.mp hm.1) ▸
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)) (hm.2 k)
            rw [aeval_powFactorPoly hsupp_pos (vals β) (fun _ ↦ rfl), hother (ν k) hlt]; ring
          have hprod : MvPolynomial.aeval (vals β) (∏ k : Fin q.1,
                powFactorPoly supp q (ν k) * ((prev (ν k)).1 * otherDen (ν k))) =
              (MvPolynomial.aeval (vals β) D_prev) ^ q.1 * ∏ k : Fin q.1,
                (q.1 : ℝ) ^ (-(ν k : ℝ) - β * ((ν k).choose 2 : ℝ)) *
                  meanCanonicalPartition μ (ν k) β := by
            simp only [map_prod, map_mul]
            rw [Finset.prod_congr rfl fun k _ ↦ hterm k, Finset.prod_mul_distrib,
              Finset.prod_const, Finset.card_fin]
          rw [hprod, ← mul_assoc, mul_assoc (μ.real {q.1}), hpowK]; ring
        rw [hnum_eval, hden_def, map_mul, map_pow]; field_simp [hrecDen_ne, hD_ne]; rfl
  exact ⟨num, den, fun N ↦ algebraMap _ _ (num N) / algebraMap _ _ (den N), fun N β hβ ↦
    ⟨(hmain hβ N).1, fun h ↦ (hmain hβ N).1 (by simp [h]), rfl, (hmain hβ N).2⟩⟩

/-- **Corollary L257, ambient generators (`randomtree.tex:257–262`)**: when $Q \le K$ almost
surely, $\overline Z_N(\beta)$ is a rational function in
$\mathbb Q(p_1, \ldots, p_K, 2^{-\beta}, \ldots, K^{-\beta})$. -/
theorem meanCanonicalPartition_rat_of_bounded_full (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (hp1 : μ {1} ≠ 1) {K : ℕ} (hK : μ (Set.Ioi K) = 0) :
    let valsFull : ℝ → ↥(Finset.Icc 1 K) ⊕ ↥(Finset.Icc 2 K) → ℝ := fun β ↦
      Sum.elim (fun k ↦ μ.real {k.1}) (fun k ↦ (k.1 : ℝ) ^ (-β))
    ∃ (num den : ℕ → MvPolynomial (↥(Finset.Icc 1 K) ⊕ ↥(Finset.Icc 2 K)) ℚ)
      (qfrac : ℕ → FractionRing (MvPolynomial (↥(Finset.Icc 1 K) ⊕ ↥(Finset.Icc 2 K)) ℚ)),
      ∀ (N : ℕ) {β : ℝ}, 0 ≤ β →
        MvPolynomial.aeval (valsFull β) (den N) ≠ 0 ∧ den N ≠ 0 ∧
        qfrac N = algebraMap _ _ (num N) / algebraMap _ _ (den N) ∧
        meanCanonicalPartition μ N β =
          MvPolynomial.aeval (valsFull β) (num N) / MvPolynomial.aeval (valsFull β) (den N) := by
  intro valsFull
  let supp := (Finset.Icc 1 K).filter (fun k ↦ μ {k} ≠ 0)
  let vals : ℝ → ↥supp ⊕ ↥supp → ℝ := fun β ↦
    Sum.elim (fun k ↦ μ.real {k.1}) (fun k ↦ (k.1 : ℝ) ^ (-β))
  obtain ⟨num, den, _, hspec⟩ := meanCanonicalPartition_rat_of_bounded μ h0 hp1 hK
  let lift : MvPolynomial (↥supp ⊕ ↥supp) ℚ →ₐ[ℚ]
      MvPolynomial (↥(Finset.Icc 1 K) ⊕ ↥(Finset.Icc 2 K)) ℚ :=
    MvPolynomial.aeval (Sum.elim
      (fun k ↦ MvPolynomial.X (Sum.inl ⟨k.1, (Finset.mem_filter.mp k.2).1⟩))
      fun k ↦ if h2 : 2 ≤ k.1 then MvPolynomial.X (Sum.inr ⟨k.1, Finset.mem_Icc.mpr
        ⟨h2, (Finset.mem_Icc.mp (Finset.mem_filter.mp k.2).1).2⟩⟩) else 1)
  have hcomm : ∀ (β : ℝ) (P : MvPolynomial (↥supp ⊕ ↥supp) ℚ),
      MvPolynomial.aeval (valsFull β) (lift P) = MvPolynomial.aeval (vals β) P := fun β P ↦ by
    change ((MvPolynomial.aeval (valsFull β)).comp lift) P = MvPolynomial.aeval (vals β) P
    refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun v ↦ ?_) P
    rcases v with k | k
    · simp [lift, vals, valsFull]
    · simp only [AlgHom.coe_comp, Function.comp_apply, lift, MvPolynomial.aeval_X, vals]
      by_cases h2 : 2 ≤ k.1
      · simp [h2, valsFull]
      · have hk1 : k.1 = 1 := by
          have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp k.2).1).1; omega
        simp [hk1]
  refine ⟨fun N ↦ lift (num N), fun N ↦ lift (den N),
    fun N ↦ algebraMap _ _ (lift (num N)) / algebraMap _ _ (lift (den N)), fun N β hβ ↦ ?_⟩
  obtain ⟨hden, _, _, hval⟩ := hspec N hβ
  have hden' : MvPolynomial.aeval (valsFull β) (lift (den N)) ≠ 0 := by rwa [hcomm]
  exact ⟨hden', fun h ↦ hden' (by simp [h]), rfl, by rw [hval, hcomm, hcomm]⟩

end MainRecursions

end Papers.arxiv_2407_06433
