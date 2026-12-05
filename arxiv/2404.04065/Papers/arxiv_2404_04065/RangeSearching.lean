module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Tsuri Farhana, Matthew J.
   Katz, Indu Ramesh, "Discrete Fréchet Distance Oracles", arXiv:2404.04065v1,
   https://arxiv.org/abs/2404.04065v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04065.Defs
public import Papers.arxiv_2404_04065.LowCrossingTree
public import Papers.arxiv_2404_04065.SegTree
public import Papers.arxiv_2404_04065.VoronoiPointLocation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Range-Searching Oracles (`T_edge`, `T_annu`, `T_ds`)

Constructs all concrete planar range-searching data structures used by Section 3 (local-graph
oracles) and Section 4.3 (`k = 4` curve oracle) of Aronov–Farhana–Katz–Ramesh (arXiv:2404.04065),
unconditionally under standard Lean axioms:

* `EdgeRangeOracle` (`T_edge`): `O((n + ∑ |nbrPts|) log n)` space, `O(√n log³ n)` query time.
* `AnnulusOracle` (`T_annu`): `O(n log n)` space, `O(√n log³ n + k)` output-sensitive reporting.
* `SubcurveEdgeOracle` (`T_ds`): `O(n log² n)` space, `O(√n log⁴ n)` subcurve edge/point query.
-/

public section

namespace Papers.arxiv_2404_04065

/-! ### Section 1: Elementary Log and List Helpers -/

private lemma nat_log_le_real_log (m : ℕ) : (Nat.log 2 m : ℝ) ≤ 2 * Real.log ((m : ℝ) + 2) := by
  by_cases hm : m = 0
  · subst hm; simp only [Nat.log_zero_right, Nat.cast_zero, zero_add]
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  · have hpow : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm
    have hpowR : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) + 2 := by
      have : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by exact_mod_cast hpow
      linarith
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 m) hpowR
    rw [Real.log_pow] at hlog
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    nlinarith

private lemma nat_log_linear_le (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (Nat.log 2 (k * n + 4) : ℝ) ≤ 2 * Real.log ((k : ℝ) + 4) + 2 * Real.log ((n : ℝ) + 2) := by
  have hle : ((k * n + 4 : ℕ) : ℝ) + 2 ≤ ((k : ℝ) + 4) * ((n : ℝ) + 2) := by
    push_cast
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h2 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have h1 := nat_log_le_real_log (k * n + 4)
  have h2 : Real.log (((k * n + 4 : ℕ) : ℝ) + 2) ≤
      Real.log (((k : ℝ) + 4) * ((n : ℝ) + 2)) :=
    Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) (by positivity)] at h2
  linarith

private lemma foldl_add_le {α : Type*} (f : α → ℕ) (B : ℕ) :
    ∀ (L : List α) (acc : ℕ), (∀ x ∈ L, f x ≤ B) →
      L.foldl (fun a x ↦ a + f x) acc ≤ acc + B * L.length
  | [], acc, _ => by simp
  | x :: xs, acc, hf => by
    simp only [List.foldl_cons, List.length_cons]
    have h1 := foldl_add_le f B xs (acc + f x) (fun y hy ↦ hf y (List.mem_cons_of_mem x hy))
    have hx := hf x (List.mem_cons_self ..)
    have : B * (xs.length + 1) = B + B * xs.length := by ring
    omega

private lemma foldl_add_le_real {α : Type*} (f : α → ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∀ (L : List α) (acc : ℕ), (∀ x ∈ L, (f x : ℝ) ≤ B) →
      ((L.foldl (fun a x ↦ a + f x) acc : ℕ) : ℝ) ≤ (acc : ℝ) + B * (L.length : ℝ)
  | [], acc, _ => by simp
  | x :: xs, acc, hf => by
    simp only [List.foldl_cons, List.length_cons]
    have h1 := foldl_add_le_real f B hB xs (acc + f x)
      (fun y hy ↦ hf y (List.mem_cons_of_mem x hy))
    have hx := hf x (List.mem_cons_self ..)
    push_cast at h1 ⊢
    nlinarith

private lemma real_log_ge_one {n : ℕ} (hn : 1 ≤ n) : (1 : ℝ) ≤ Real.log ((n : ℝ) + 2) := by
  have h3 : Real.exp 1 ≤ (n : ℝ) + 2 := by
    have := Real.exp_one_lt_d9
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have := Real.log_le_log (Real.exp_pos 1) h3
  rwa [Real.log_exp] at this

private lemma real_log_ten_le_four : Real.log ((6 : ℝ) + 4) ≤ 4 := by
  have : (6 : ℝ) + 4 ≤ Real.exp 4 := by
    have := Real.exp_one_gt_d9
    have hpow : (2.7 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 4
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow ⊢; linarith
  have := Real.log_le_log (by norm_num) this
  rwa [Real.log_exp] at this

/-! ### Section 2: Concrete Disk-Neighbor Range Oracle (`T_edge`) -/

/-- Node payload for the disk + neighbor range oracle `T_edge`: stores exact nearest-neighbor
Voronoi (`vd`), farthest-neighbor Voronoi (`fvd`), and neighbor-set Voronoi (`nbrVD`) DAGs. -/
structure EdgeNodeData where
  /-- Inclusive lower index bound in the canonical ordering. -/
  lo : ℕ
  /-- Inclusive upper index bound in the canonical ordering. -/
  hi : ℕ
  /-- Nearest-neighbor Voronoi point-location DAG for the node's sites. -/
  vd : SearchDAG Point2
  /-- Farthest-neighbor Voronoi point-location DAG for the node's sites. -/
  fvd : SearchDAG Point2
  /-- Nearest-neighbor Voronoi DAG for the union of neighbor sets in this node. -/
  nbrVD : SearchDAG Point2

/-- Concrete disk+neighbor range searching oracle (`T_edge`) for a planar point set `pts` with
finite neighbor sets `nbrPts`. -/
structure EdgeRangeOracle {n : ℕ} (pts : Fin n → Point2) (nbrPts : Fin n → Finset Point2) where
  /-- Low-crossing spanning-tree traversal ordering of the `n` input sites. -/
  ord : Fin n ≃ Fin n
  /-- Balanced segment tree storing `EdgeNodeData` payloads over `ord`. -/
  tree : SegTree EdgeNodeData

/-- Total DAG node count of an `EdgeRangeOracle`. -/
def EdgeRangeOracle.space {n : ℕ} {pts : Fin n → Point2} {nbrPts : Fin n → Finset Point2}
    (T : EdgeRangeOracle pts nbrPts) : ℕ :=
  T.tree.sumWeight fun d ↦ d.vd.numNodes + d.fvd.numNodes + d.nbrVD.numNodes

/-- Query `T_edge` with `(a, b, R)`: tests whether there exists `i` with `dist (pts i) a ≤ R`
and `q ∈ nbrPts i` with `dist q b ≤ R`, returning `(answer, comparisonSteps)`. -/
noncomputable def EdgeRangeOracle.query {n : ℕ} {pts : Fin n → Point2}
    {nbrPts : Fin n → Finset Point2} (T : EdgeRangeOracle pts nbrPts)
    (a b : Point2) (R : ℝ) : Bool × ℕ :=
  let allIn (d : EdgeNodeData) : Bool := decide (dist a (d.fvd.eval a) ≤ R)
  let allOut (d : EdgeNodeData) : Bool := decide (R < dist a (d.vd.eval a))
  let nodeCost (d : EdgeNodeData) : ℕ := d.fvd.steps a + d.vd.steps a + 2
  let (hits, _, pruneSteps) := T.tree.pruneQuery allIn allOut nodeCost
  let ans := hits.any fun S ↦ decide (dist b (S.val.nbrVD.eval b) ≤ R)
  let nbrSteps := hits.foldl (fun acc S ↦ acc + (S.val.nbrVD.steps b + 1)) 0
  (ans, pruneSteps + nbrSteps)

/-- Construction of `T_edge` (`EdgeRangeOracle`) with `O((n + ∑ |nbrPts|) log n)` space and
`O(√n log³ n)` worst-case query comparisons, strictly under standard Lean axioms. -/
theorem exists_edgeRangeOracle {n : ℕ} (hn : 1 ≤ n) (pts : Fin n → Point2)
    (nbrPts : Fin n → Finset Point2) (hnbr_ne : ∀ i : Fin n, (nbrPts i).Nonempty)
    (hnbr_union : (Finset.univ.biUnion nbrPts).card ≤ 2 * n) :
    ∃ T : EdgeRangeOracle pts nbrPts,
      T.space ≤ 1300 * (Nat.log 2 n + 2) * (n + ∑ i : Fin n, (nbrPts i).card) + 20 * n ∧
      (∀ (a b : Point2) (R : ℝ),
        ((T.query a b R).1 = true ↔
          ∃ i : Fin n, dist (pts i) a ≤ R ∧ ∃ q ∈ nbrPts i, dist q b ≤ R) ∧
        ((T.query a b R).2 : ℝ) ≤
          500000 * Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 3 + 500000) := by
  classical
  obtain ⟨ord, hord_cross⟩ := exists_lowCrossing_ordering hn pts
  let M : ℕ := ∑ i : Fin n, (nbrPts i).card
  let subIdx (a b : ℕ) : Finset (Fin n) :=
    Finset.univ.filter fun k ↦ a ≤ (ord.symm k).val ∧ (ord.symm k).val ≤ b
  have hmem_subIdx : ∀ a b (k : Fin n),
      k ∈ subIdx a b ↔ a ≤ (ord.symm k).val ∧ (ord.symm k).val ≤ b := by
    intro a b k; simp [subIdx]
  have hsubIdx_ne : ∀ a b, a ≤ b → b < n → (subIdx a b).Nonempty := fun a b hab hbn ↦
    ⟨ord ⟨a, by omega⟩, (hmem_subIdx a b _).mpr (by simp [hab])⟩
  have hsubIdx_card : ∀ a b, a ≤ b → b < n → (subIdx a b).card ≤ b - a + 1 := by
    intro a b hab _
    have hle : (subIdx a b).card ≤ (Finset.Icc a b).card :=
      Finset.card_le_card_of_injOn (fun k : Fin n ↦ (ord.symm k).val)
        (fun k hk ↦ Finset.mem_Icc.mpr ((hmem_subIdx a b k).mp hk))
        (fun k₁ _ k₂ _ heq ↦ ord.symm.injective (Fin.ext heq))
    rw [Nat.card_Icc] at hle; omega
  let Pset (a b : ℕ) : Finset Point2 := (subIdx a b).image pts
  let Nset (a b : ℕ) : Finset Point2 := (subIdx a b).biUnion nbrPts
  have hPset_ne : ∀ a b, a ≤ b → b < n → (Pset a b).Nonempty := fun a b hab hbn ↦
    (hsubIdx_ne a b hab hbn).image pts
  have hNset_ne : ∀ a b, a ≤ b → b < n → (Nset a b).Nonempty := fun a b hab hbn ↦ by
    obtain ⟨k, hk⟩ := hsubIdx_ne a b hab hbn
    obtain ⟨q, hq⟩ := hnbr_ne k
    exact ⟨q, Finset.mem_biUnion.mpr ⟨k, hk, hq⟩⟩
  let dummyDAG : SearchDAG Point2 :=
    { numNodes := 1, nodes := fun _ ↦ .leaf 0, root := ⟨0, Nat.one_pos⟩,
      acyclic := fun _ ↦ trivial, cosθ := 1, sinθ := 0, unit_rot := by norm_num }
  let mkNode (a b : ℕ) : EdgeNodeData :=
    if h : a ≤ b ∧ b < n then
      { lo := a, hi := b,
        vd := Classical.choose (exists_voronoiPointLocation (Pset a b) (hPset_ne a b h.1 h.2)),
        fvd := Classical.choose
          (exists_farthestVoronoiPointLocation (Pset a b) (hPset_ne a b h.1 h.2)),
        nbrVD := Classical.choose
          (exists_voronoiPointLocation (Nset a b) (hNset_ne a b h.1 h.2)) }
    else { lo := a, hi := b, vd := dummyDAG, fvd := dummyDAG, nbrVD := dummyDAG }
  let tree := SegTree.build 0 (n - 1) mkNode
  have htree_it : tree.IsIntervalTree 0 (n - 1) :=
    SegTree.build_isIntervalTree mkNode (n - 1) 0 (n - 1) le_rfl (Nat.zero_le _)
  have htree_depth : tree.depth ≤ Nat.log 2 n + 1 := by
    have := SegTree.build_depth_le mkNode (Nat.zero_le (n - 1))
    rwa [Nat.sub_zero, Nat.sub_add_cancel hn] at this
  let stepCap : ℕ := 21 * (Nat.log 2 (6 * n + 4) + 1) + 12
  have hmk_spec : ∀ a b, a ≤ b → b < n →
      let d := mkNode a b
      d.lo = a ∧ d.hi = b ∧
      d.vd.numNodes ≤ 456 * (b - a + 1) + 2 ∧
      d.fvd.numNodes ≤ 304 * (b - a + 1) + 2 ∧
      d.nbrVD.numNodes ≤ 456 * (∑ i ∈ Finset.Icc a b,
        if h : i < n then (nbrPts (ord ⟨i, h⟩)).card else 0) + 2 ∧
      (∀ q, d.vd.steps q ≤ stepCap) ∧
      (∀ q, d.fvd.steps q ≤ stepCap) ∧
      (∀ q, d.nbrVD.steps q ≤ stepCap) ∧
      (∀ q, d.vd.eval q ∈ Pset a b ∧ ∀ p ∈ Pset a b, dist q (d.vd.eval q) ≤ dist q p) ∧
      (∀ q, d.fvd.eval q ∈ Pset a b ∧ ∀ p ∈ Pset a b, dist q p ≤ dist q (d.fvd.eval q)) ∧
      (∀ q, d.nbrVD.eval q ∈ Nset a b ∧ ∀ p ∈ Nset a b, dist q (d.nbrVD.eval q) ≤ dist q p) := by
    intro a b hab hbn
    have hcond : a ≤ b ∧ b < n := ⟨hab, hbn⟩
    dsimp only [mkNode]
    simp only [hcond]
    have hvd := Classical.choose_spec
      (exists_voronoiPointLocation (Pset a b) (hPset_ne a b hab hbn))
    have hfvd := Classical.choose_spec
      (exists_farthestVoronoiPointLocation (Pset a b) (hPset_ne a b hab hbn))
    have hnbr := Classical.choose_spec
      (exists_voronoiPointLocation (Nset a b) (hNset_ne a b hab hbn))
    have hPcard : (Pset a b).card ≤ b - a + 1 :=
      Finset.card_image_le.trans (hsubIdx_card a b hab hbn)
    have hPcard_n : (Pset a b).card ≤ n := hPcard.trans (by omega)
    have hNcard : (Nset a b).card ≤ ∑ i ∈ Finset.Icc a b,
        if h : i < n then (nbrPts (ord ⟨i, h⟩)).card else 0 := by
      refine Finset.card_biUnion_le.trans ?_
      have hbij : ∑ k ∈ subIdx a b, (nbrPts k).card =
          ∑ i ∈ Finset.Icc a b, if h : i < n then (nbrPts (ord ⟨i, h⟩)).card else 0 := by
        refine Finset.sum_bij (fun k _ ↦ (ord.symm k).val)
          (fun k hk ↦ Finset.mem_Icc.mpr ((hmem_subIdx a b k).mp hk))
          (fun k₁ _ k₂ _ heq ↦ ord.symm.injective (Fin.ext heq))
          (fun i hi ↦ by
            have hin : i < n := by have := (Finset.mem_Icc.mp hi).2; omega
            exact ⟨ord ⟨i, hin⟩, (hmem_subIdx a b _).mpr (by simpa using Finset.mem_Icc.mp hi),
              by simp⟩)
          (fun k _ ↦ by simp [(ord.symm k).isLt])
      rw [hbij]
    have hNcard_2n : (Nset a b).card ≤ 2 * n :=
      (Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left nbrPts
        (Finset.subset_univ _))).trans hnbr_union
    refine ⟨rfl, rfl, hvd.1.trans (by omega), hfvd.1.trans (by omega), hnbr.1.trans (by omega),
      fun q ↦ (hvd.2.1 q).trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left 21 (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)) 12),
      fun q ↦ (hfvd.2.1 q).trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left 21 (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)) 12),
      fun q ↦ (hnbr.2.1 q).trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left 21 (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)) 12),
      hvd.2.2, hfvd.2.2, hnbr.2.2⟩
  let T : EdgeRangeOracle pts nbrPts := ⟨ord, tree⟩
  refine ⟨T, ?_, ?_⟩
  · let g (i : ℕ) : ℕ := 1 + if h : i < n then (nbrPts (ord ⟨i, h⟩)).card else 0
    have hw : ∀ a b, a ≤ b →
        (mkNode a b).vd.numNodes + (mkNode a b).fvd.numNodes + (mkNode a b).nbrVD.numNodes ≤
          1300 * (∑ i ∈ Finset.Icc a b, g i) + 6 := by
      intro a b hab
      by_cases hbn : b < n
      · have hs := hmk_spec a b hab hbn
        have hsum_g : ∑ i ∈ Finset.Icc a b, g i =
            (b - a + 1) + ∑ i ∈ Finset.Icc a b,
              if h : i < n then (nbrPts (ord ⟨i, h⟩)).card else 0 := by
          dsimp only [g]; rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul,
            mul_one]; omega
        omega
      · have hnot : ¬ (a ≤ b ∧ b < n) := fun h ↦ hbn h.2
        dsimp only [mkNode]; simp only [hnot, ↓reduceDIte]; dsimp only [dummyDAG]; omega
    have hsw := SegTree.build_sumWeight_le mkNode
      (fun d ↦ d.vd.numNodes + d.fvd.numNodes + d.nbrVD.numNodes) g 1300 6 hw (Nat.zero_le (n - 1))
    have hsum_all : ∑ i ∈ Finset.Icc 0 (n - 1), g i = n + M := by
      dsimp only [g, M]
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one,
        Nat.sub_zero, Nat.sub_add_cancel hn]
      congr 1
      rw [← Equiv.sum_comp ord (fun k ↦ (nbrPts k).card)]
      refine Finset.sum_bij (fun i hi ↦ (⟨i, by have := (Finset.mem_Icc.mp hi).2; omega⟩ : Fin n))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ _ i₂ _ h ↦ congrArg Fin.val h)
        (fun k _ ↦ ⟨k.val, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, Fin.ext rfl⟩)
        (fun i hi ↦ by
          have hi' : i < n := by have := (Finset.mem_Icc.mp hi).2; omega
          simp only [hi', ↓reduceDIte])
    have hlen : n - 1 - 0 + 1 = n := by omega
    rw [hsum_all, hlen] at hsw
    have hmul : 1300 * (tree.depth + 1) * (n + M) ≤ 1300 * (Nat.log 2 n + 2) * (n + M) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1300 (by omega))
    dsimp only [EdgeRangeOracle.space, T, tree, M] at hmul hsw ⊢
    omega
  · intro a b R
    let P (i : ℕ) : Bool :=
      if h : i < n then decide (dist (pts (ord ⟨i, h⟩)) a ≤ R) else false
    let allIn (d : EdgeNodeData) : Bool := decide (dist a (d.fvd.eval a) ≤ R)
    let allOut (d : EdgeNodeData) : Bool := decide (R < dist a (d.vd.eval a))
    let nodeCost (d : EdgeNodeData) : ℕ := d.fvd.steps a + d.vd.steps a + 2
    let Inv (lo' hi' : ℕ) (d : EdgeNodeData) : Prop :=
      lo' ≤ hi' ∧ hi' < n ∧ d.nbrVD.steps b ≤ stepCap ∧
      (d.nbrVD.eval b ∈ Nset lo' hi' ∧
        ∀ p ∈ Nset lo' hi', dist b (d.nbrVD.eval b) ≤ dist b p)
    have hfn : tree.ForallNodes (fun lo' hi' d ↦
        Inv lo' hi' d ∧
        (allIn d = true ↔ ∀ i, lo' ≤ i → i ≤ hi' → P i = true) ∧
        (allOut d = true ↔ ∀ i, lo' ≤ i → i ≤ hi' → P i = false) ∧
        nodeCost d ≤ 2 * stepCap + 2) := by
      refine SegTree.build_forallNodes mkNode _ (n - 1) 0 (n - 1) le_rfl (Nat.zero_le _)
        fun lo' hi' _ hle hhi ↦ ?_
      have hhi' : hi' < n := by omega
      have hs := hmk_spec lo' hi' hle hhi'
      refine ⟨⟨hle, hhi', hs.2.2.2.2.2.2.2.1 b, hs.2.2.2.2.2.2.2.2.2.2 b⟩, ?_, ?_, ?_⟩
      · simp only [allIn, decide_eq_true_eq]
        constructor
        · intro hmax i hi1 hi2
          have hin : i < n := by omega
          simp only [P, hin, ↓reduceDIte, decide_eq_true_eq]
          have hmem : pts (ord ⟨i, hin⟩) ∈ Pset lo' hi' :=
            Finset.mem_image_of_mem pts ((hmem_subIdx lo' hi' _).mpr (by simp [hi1, hi2]))
          rw [dist_comm]
          exact ((hs.2.2.2.2.2.2.2.2.2.1 a).2 _ hmem).trans hmax
        · intro hall
          obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp (hs.2.2.2.2.2.2.2.2.2.1 a).1
          have hkr := (hmem_subIdx lo' hi' k).mp hk
          have hPi := hall (ord.symm k).val hkr.1 hkr.2
          simp only [P, (ord.symm k).isLt, ↓reduceDIte, decide_eq_true_eq, Fin.eta,
            Equiv.apply_symm_apply] at hPi
          rw [← hkeq, dist_comm]; exact hPi
      · simp only [allOut, decide_eq_true_eq]
        constructor
        · intro hmin i hi1 hi2
          have hin : i < n := by omega
          simp only [P, hin, ↓reduceDIte, decide_eq_false_iff_not, not_le]
          have hmem : pts (ord ⟨i, hin⟩) ∈ Pset lo' hi' :=
            Finset.mem_image_of_mem pts ((hmem_subIdx lo' hi' _).mpr (by simp [hi1, hi2]))
          rw [dist_comm]
          exact lt_of_lt_of_le hmin ((hs.2.2.2.2.2.2.2.2.1 a).2 _ hmem)
        · intro hall
          obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp (hs.2.2.2.2.2.2.2.2.1 a).1
          have hkr := (hmem_subIdx lo' hi' k).mp hk
          have hPi := hall (ord.symm k).val hkr.1 hkr.2
          simp only [P, (ord.symm k).isLt, ↓reduceDIte, decide_eq_false_iff_not, not_le, Fin.eta,
            Equiv.apply_symm_apply] at hPi
          rw [← hkeq, dist_comm]; exact hPi
      · dsimp only [nodeCost]; have h1 := hs.2.2.2.2.2.1 a; have h2 := hs.2.2.2.2.2.2.1 a; omega
    have hpq := SegTree.pruneQuery_spec allIn allOut nodeCost P Inv (2 * stepCap + 2)
      tree 0 (n - 1) htree_it hfn
    set res := tree.pruneQuery allIn allOut nodeCost
    constructor
    · dsimp only [EdgeRangeOracle.query, T]
      simp only [List.any_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨S, hShits, hdist⟩
        obtain ⟨_, hInvS, hPin⟩ := hpq.2.1 S hShits
        obtain ⟨hlo_le, hhi_lt, _, hneval, _⟩ := hInvS
        obtain ⟨k, hksub, hq_nbr⟩ := Finset.mem_biUnion.mp hneval
        have hkr := (hmem_subIdx S.lo S.hi k).mp hksub
        have hPk := hPin (ord.symm k).val hkr.1 hkr.2
        simp only [P, (ord.symm k).isLt, ↓reduceDIte, decide_eq_true_eq, Fin.eta,
          Equiv.apply_symm_apply] at hPk
        exact ⟨k, hPk, S.val.nbrVD.eval b, hq_nbr, by rw [dist_comm]; exact hdist⟩
      · rintro ⟨k, hka, q, hqnbr, hqb⟩
        have hPk : P (ord.symm k).val = true := by
          simp only [P, (ord.symm k).isLt, ↓reduceDIte, decide_eq_true_eq, Fin.eta,
            Equiv.apply_symm_apply]; exact hka
        obtain ⟨S, hShits, hSlo, hShi⟩ := (hpq.1 (ord.symm k).val).mp
          ⟨Nat.zero_le _, by omega, hPk⟩
        obtain ⟨_, hInvS, _⟩ := hpq.2.1 S hShits
        have hksub : k ∈ subIdx S.lo S.hi := (hmem_subIdx S.lo S.hi k).mpr ⟨hSlo, hShi⟩
        have hqN : q ∈ Nset S.lo S.hi := Finset.mem_biUnion.mpr ⟨k, hksub, hqnbr⟩
        refine ⟨S, hShits, (hInvS.2.2.2.2 q hqN).trans (by rw [dist_comm]; exact hqb)⟩
    · dsimp only [EdgeRangeOracle.query, T]
      have hfold : res.1.foldl (fun acc S ↦ acc + (S.val.nbrVD.steps b + 1)) 0 ≤
          0 + (stepCap + 1) * res.1.length :=
        foldl_add_le (fun S ↦ S.val.nbrVD.steps b + 1) (stepCap + 1) res.1 0 fun S hS ↦
          Nat.add_le_add_right (hpq.2.1 S hS).2.1.2.2.1 1
      have htot_nat : res.2.2 + res.1.foldl (fun acc S ↦ acc + (S.val.nbrVD.steps b + 1)) 0 ≤
          (3 * stepCap + 3) * res.2.1 := by
        have h1 := hpq.2.2.2.2
        have h2 := hpq.2.2.1
        have h3 : (stepCap + 1) * res.1.length ≤ (stepCap + 1) * res.2.1 :=
          Nat.mul_le_mul_left _ h2
        have h4 : (2 * stepCap + 2) * res.2.1 + (stepCap + 1) * res.2.1 =
            (3 * stepCap + 3) * res.2.1 := by ring
        omega
      have htr_le : (SegTree.transCount P 0 (n - 1) : ℝ) ≤
          30 * Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 2) + 8 := by
        have heq : SegTree.transCount P 0 (n - 1) =
            ((Finset.range (n - 1)).filter fun i ↦
              if h : i + 1 < n then
                (dist (pts (ord ⟨i, by omega⟩)) a ≤ R) ≠ (dist (pts (ord ⟨i + 1, h⟩)) a ≤ R)
              else False).card := by
          rw [SegTree.transCount_eq]
          rw [Finset.range_eq_Ico]; congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_Ico]
          constructor
          · rintro ⟨⟨_, hi⟩, hne⟩
            have hi1 : i + 1 < n := by omega
            have hi0 : i < n := by omega
            refine ⟨⟨Nat.zero_le _, hi⟩, ?_⟩
            simp only [hi1, ↓reduceDIte]
            intro heq; apply hne
            simp only [P, hi0, hi1, ↓reduceDIte, heq]
          · rintro ⟨⟨_, hi⟩, hne⟩
            have hi1 : i + 1 < n := by omega
            have hi0 : i < n := by omega
            simp only [hi1, ↓reduceDIte] at hne
            refine ⟨⟨Nat.zero_le _, hi⟩, ?_⟩
            simp only [P, hi0, hi1, ↓reduceDIte]
            intro heq; apply hne
            have hiff : (dist (pts (ord ⟨i, hi0⟩)) a ≤ R) ↔
                (dist (pts (ord ⟨i + 1, hi1⟩)) a ≤ R) :=
              ⟨fun h ↦ of_decide_eq_true (heq ▸ decide_eq_true h),
               fun h ↦ of_decide_eq_true (heq.symm ▸ decide_eq_true h)⟩
            exact propext hiff
        rw [heq]; exact hord_cross a R
      set L := Real.log ((n : ℝ) + 2)
      have hL_ge : (1 : ℝ) ≤ L := real_log_ge_one hn
      have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.one_le_sqrt]; exact_mod_cast hn
      have hlog_n : (Nat.log 2 n : ℝ) ≤ 2 * L := nat_log_le_real_log n
      have hlog_6n : (Nat.log 2 (6 * n + 4) : ℝ) ≤ 10 * L := by
        have h := nat_log_linear_le 6 n (by norm_num) hn
        have h10 : Real.log ((6 : ℝ) + 4) ≤ 4 := real_log_ten_le_four
        have h6 : ((6 : ℕ) : ℝ) = (6 : ℝ) := by norm_num
        rw [h6] at h
        linarith
      have hstep_le : ((3 * stepCap + 3 : ℕ) : ℝ) ≤ 750 * L := by
        dsimp only [stepCap]; push_cast; nlinarith
      have hvis_le : (res.2.1 : ℝ) ≤ 600 * Real.sqrt (n : ℝ) * L ^ 2 := by
        have h1 : (res.2.1 : ℝ) ≤
            1 + 2 * ((tree.depth : ℝ) + 1) * (SegTree.transCount P 0 (n - 1) : ℝ) := by
          exact_mod_cast hpq.2.2.2.1
        have hd_le : (tree.depth : ℝ) + 1 ≤ 4 * L := by
          have : (tree.depth : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast htree_depth
          linarith
        have htr2 : (SegTree.transCount P 0 (n - 1) : ℝ) ≤ 38 * Real.sqrt (n : ℝ) * L := by
          nlinarith [mul_le_mul_of_nonneg_left hL_ge (by positivity : (0 : ℝ) ≤ Real.sqrt (n : ℝ))]
        have hprod : 2 * ((tree.depth : ℝ) + 1) * (SegTree.transCount P 0 (n - 1) : ℝ) ≤
            2 * (4 * L) * (38 * Real.sqrt (n : ℝ) * L) := by
          have hnn : 0 ≤ (SegTree.transCount P 0 (n - 1) : ℝ) := by positivity
          exact mul_le_mul (by linarith) htr2 hnn (by positivity)
        have hsqL : (1 : ℝ) ≤ Real.sqrt (n : ℝ) * L ^ 2 := by nlinarith
        nlinarith
      have htotR : ((res.2.2 + res.1.foldl (fun acc S ↦ acc + (S.val.nbrVD.steps b + 1)) 0 : ℕ) :
          ℝ) ≤ ((3 * stepCap + 3 : ℕ) : ℝ) * (res.2.1 : ℝ) := by exact_mod_cast htot_nat
      have hprod_tot : ((3 * stepCap + 3 : ℕ) : ℝ) * (res.2.1 : ℝ) ≤
          (750 * L) * (600 * Real.sqrt (n : ℝ) * L ^ 2) :=
        mul_le_mul hstep_le hvis_le (by positivity) (by positivity)
      nlinarith

/-! ### Section 3: Concrete Annulus Reporting Oracle (`T_annu`) -/

/-- Node payload for the annulus reporting oracle `T_annu`. -/
structure AnnulusNodeData where
  /-- Inclusive lower index bound in the canonical ordering. -/
  lo : ℕ
  /-- Inclusive upper index bound in the canonical ordering. -/
  hi : ℕ
  /-- Nearest-neighbor Voronoi point-location DAG for the node's sites. -/
  vd : SearchDAG Point2
  /-- Farthest-neighbor Voronoi point-location DAG for the node's sites. -/
  fvd : SearchDAG Point2

/-- Concrete annulus reporting oracle (`T_annu`) for a planar point set `pts`. -/
structure AnnulusOracle {n : ℕ} (pts : Fin n → Point2) where
  /-- Low-crossing spanning-tree traversal ordering of the `n` input sites. -/
  ord : Fin n ≃ Fin n
  /-- Balanced segment tree storing `AnnulusNodeData` payloads over `ord`. -/
  tree : SegTree AnnulusNodeData

/-- Total DAG node count of an `AnnulusOracle`. -/
def AnnulusOracle.space {n : ℕ} {pts : Fin n → Point2} (T : AnnulusOracle pts) : ℕ :=
  T.tree.sumWeight fun d ↦ d.vd.numNodes + d.fvd.numNodes

/-- Query `T_annu` for all indices `i : Fin n` with `(∀ r₁ ∈ R₁, r₁ < dist (pts i) c)` and
`(∀ r₂ ∈ R₂, dist (pts i) c < r₂)`, returning `(reportedIndices, comparisonSteps)`. -/
noncomputable def AnnulusOracle.queryOpen {n : ℕ} {pts : Fin n → Point2}
    (T : AnnulusOracle pts) (c : Point2) (R₁ R₂ : Option ℝ) : List (Fin n) × ℕ :=
  let allIn (d : AnnulusNodeData) : Bool :=
    (match R₁ with | some r₁ => decide (r₁ < dist c (d.vd.eval c)) | none => true) &&
    (match R₂ with | some r₂ => decide (dist c (d.fvd.eval c) < r₂) | none => true)
  let allOut (d : AnnulusNodeData) : Bool :=
    (match R₁ with | some r₁ => decide (dist c (d.fvd.eval c) ≤ r₁) | none => false) ||
    (match R₂ with | some r₂ => decide (r₂ ≤ dist c (d.vd.eval c)) | none => false)
  let nodeCost (d : AnnulusNodeData) : ℕ := d.vd.steps c + d.fvd.steps c + 4
  let (idxs, _, steps) := T.tree.reportQuery allIn allOut nodeCost
  let out := idxs.filterMap fun i ↦ if h : i < n then some (T.ord ⟨i, h⟩) else none
  (out, steps)

/-- Construction of `T_annu` (`AnnulusOracle`) with `O(n log n)` space and
`O(√n log³ n + k)` output-sensitive query comparisons, strictly under standard Lean axioms. -/
theorem exists_annulusOracle {n : ℕ} (hn : 1 ≤ n) (pts : Fin n → Point2) :
    ∃ T : AnnulusOracle pts,
      T.space ≤ 800 * (Nat.log 2 n + 2) * n + 10 * n ∧
      (∀ (c : Point2) (R₁ R₂ : Option ℝ),
        let res := T.queryOpen c R₁ R₂
        (∀ i : Fin n, i ∈ res.1 ↔
          (∀ r₁ ∈ R₁, r₁ < dist (pts i) c) ∧ (∀ r₂ ∈ R₂, dist (pts i) c < r₂)) ∧
        res.1.Nodup ∧
        (res.2 : ℝ) ≤
          500000 * Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 3 + 500000 +
            (res.1.length : ℝ)) := by
  classical
  obtain ⟨ord, hord_cross⟩ := exists_lowCrossing_ordering hn pts
  let subIdx (a b : ℕ) : Finset (Fin n) :=
    Finset.univ.filter fun k ↦ a ≤ (ord.symm k).val ∧ (ord.symm k).val ≤ b
  have hmem_subIdx : ∀ a b (k : Fin n),
      k ∈ subIdx a b ↔ a ≤ (ord.symm k).val ∧ (ord.symm k).val ≤ b := by
    intro a b k; simp [subIdx]
  have hsubIdx_ne : ∀ a b, a ≤ b → b < n → (subIdx a b).Nonempty := fun a b hab hbn ↦
    ⟨ord ⟨a, by omega⟩, (hmem_subIdx a b _).mpr (by simp [hab])⟩
  have hsubIdx_card : ∀ a b, a ≤ b → b < n → (subIdx a b).card ≤ b - a + 1 := by
    intro a b hab _
    have hle : (subIdx a b).card ≤ (Finset.Icc a b).card :=
      Finset.card_le_card_of_injOn (fun k : Fin n ↦ (ord.symm k).val)
        (fun k hk ↦ Finset.mem_Icc.mpr ((hmem_subIdx a b k).mp hk))
        (fun k₁ _ k₂ _ heq ↦ ord.symm.injective (Fin.ext heq))
    rw [Nat.card_Icc] at hle; omega
  let Pset (a b : ℕ) : Finset Point2 := (subIdx a b).image pts
  have hPset_ne : ∀ a b, a ≤ b → b < n → (Pset a b).Nonempty := fun a b hab hbn ↦
    (hsubIdx_ne a b hab hbn).image pts
  let dummyDAG : SearchDAG Point2 :=
    { numNodes := 1, nodes := fun _ ↦ .leaf 0, root := ⟨0, Nat.one_pos⟩,
      acyclic := fun _ ↦ trivial, cosθ := 1, sinθ := 0, unit_rot := by norm_num }
  let mkNode (a b : ℕ) : AnnulusNodeData :=
    if h : a ≤ b ∧ b < n then
      { lo := a, hi := b,
        vd := Classical.choose (exists_voronoiPointLocation (Pset a b) (hPset_ne a b h.1 h.2)),
        fvd := Classical.choose
          (exists_farthestVoronoiPointLocation (Pset a b) (hPset_ne a b h.1 h.2)) }
    else { lo := a, hi := b, vd := dummyDAG, fvd := dummyDAG }
  let tree := SegTree.build 0 (n - 1) mkNode
  have htree_it : tree.IsIntervalTree 0 (n - 1) :=
    SegTree.build_isIntervalTree mkNode (n - 1) 0 (n - 1) le_rfl (Nat.zero_le _)
  have htree_depth : tree.depth ≤ Nat.log 2 n + 1 := by
    have := SegTree.build_depth_le mkNode (Nat.zero_le (n - 1))
    rwa [Nat.sub_zero, Nat.sub_add_cancel hn] at this
  let stepCap : ℕ := 21 * (Nat.log 2 (3 * n + 4) + 1) + 12
  have hmk_spec : ∀ a b, a ≤ b → b < n →
      let d := mkNode a b
      d.vd.numNodes ≤ 456 * (b - a + 1) + 2 ∧
      d.fvd.numNodes ≤ 304 * (b - a + 1) + 2 ∧
      (∀ q, d.vd.steps q ≤ stepCap) ∧
      (∀ q, d.fvd.steps q ≤ stepCap) ∧
      (∀ q, d.vd.eval q ∈ Pset a b ∧ ∀ p ∈ Pset a b, dist q (d.vd.eval q) ≤ dist q p) ∧
      (∀ q, d.fvd.eval q ∈ Pset a b ∧ ∀ p ∈ Pset a b, dist q p ≤ dist q (d.fvd.eval q)) := by
    intro a b hab hbn
    have hcond : a ≤ b ∧ b < n := ⟨hab, hbn⟩
    dsimp only [mkNode]
    simp only [hcond]
    have hvd := Classical.choose_spec
      (exists_voronoiPointLocation (Pset a b) (hPset_ne a b hab hbn))
    have hfvd := Classical.choose_spec
      (exists_farthestVoronoiPointLocation (Pset a b) (hPset_ne a b hab hbn))
    have hPcard : (Pset a b).card ≤ b - a + 1 :=
      Finset.card_image_le.trans (hsubIdx_card a b hab hbn)
    have hPcard_n : (Pset a b).card ≤ n := hPcard.trans (by omega)
    refine ⟨hvd.1.trans (by omega), hfvd.1.trans (by omega),
      fun q ↦ (hvd.2.1 q).trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left 21 (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)) 12),
      fun q ↦ (hfvd.2.1 q).trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left 21 (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)) 12),
      hvd.2.2, hfvd.2.2⟩
  let T : AnnulusOracle pts := ⟨ord, tree⟩
  refine ⟨T, ?_, ?_⟩
  · have hw : ∀ a b, a ≤ b →
        (mkNode a b).vd.numNodes + (mkNode a b).fvd.numNodes ≤
          800 * (∑ _i ∈ Finset.Icc a b, (1 : ℕ)) + 4 := by
      intro a b hab
      rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
      by_cases hbn : b < n
      · have hs := hmk_spec a b hab hbn; omega
      · have hnot : ¬ (a ≤ b ∧ b < n) := fun h ↦ hbn h.2
        dsimp only [mkNode]; simp only [hnot, ↓reduceDIte]; dsimp only [dummyDAG]; omega
    have hsw := SegTree.build_sumWeight_le mkNode (fun d ↦ d.vd.numNodes + d.fvd.numNodes)
      (fun _ ↦ 1) 800 4 hw (Nat.zero_le (n - 1))
    rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one,
      Nat.sub_zero, Nat.sub_add_cancel hn] at hsw
    have hlen : n - 1 - 0 + 1 = n := by omega
    rw [hlen] at hsw
    have hmul : 800 * (tree.depth + 1) * n ≤ 800 * (Nat.log 2 n + 2) * n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 800 (by omega))
    dsimp only [AnnulusOracle.space, T]
    dsimp only [tree] at hmul ⊢
    omega
  · intro c R₁ R₂
    let allIn (d : AnnulusNodeData) : Bool :=
      (match R₁ with | some r₁ => decide (r₁ < dist c (d.vd.eval c)) | none => true) &&
      (match R₂ with | some r₂ => decide (dist c (d.fvd.eval c) < r₂) | none => true)
    let allOut (d : AnnulusNodeData) : Bool :=
      (match R₁ with | some r₁ => decide (dist c (d.fvd.eval c) ≤ r₁) | none => false) ||
      (match R₂ with | some r₂ => decide (r₂ ≤ dist c (d.vd.eval c)) | none => false)
    let nodeCost (d : AnnulusNodeData) : ℕ := d.vd.steps c + d.fvd.steps c + 4
    let r1' : ℝ := match R₁ with | some r₁ => r₁ | none => -1
    let r2' : ℝ :=
      match R₂ with
      | none => -1
      | some r₂ =>
        let inside := (Finset.univ : Finset (Fin n)).filter (fun i ↦ dist (pts i) c < r₂)
        if h : inside.Nonempty then
          (inside.sup' h (fun i ↦ dist (pts i) c) + r₂) / 2
        else -1
    have hr2_iff : ∀ (r₂ : ℝ), R₂ = some r₂ →
        ∀ k : Fin n, dist (pts k) c < r₂ ↔ dist (pts k) c ≤ r2' := by
      intro r₂ hR₂ k
      subst hR₂; dsimp only [r2']
      split_ifs with hne
      · have hsup_lt : (Finset.univ.filter (fun i ↦ dist (pts i) c < r₂)).sup' hne
            (fun i ↦ dist (pts i) c) < r₂ := by
          rw [Finset.sup'_lt_iff]; intro i hi; exact (Finset.mem_filter.mp hi).2
        constructor
        · intro hlt
          have hmem : k ∈ Finset.univ.filter (fun i ↦ dist (pts i) c < r₂) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
          linarith [Finset.le_sup' (fun i ↦ dist (pts i) c) hmem]
        · intro hle; linarith
      · constructor
        · intro hlt; exfalso
          exact hne ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
        · intro hle; linarith [dist_nonneg (x := pts k) (y := c)]
    let P₁ (i : ℕ) : Bool :=
      if h : i < n then decide (dist (pts (ord ⟨i, h⟩)) c ≤ r1') else false
    let P₂ (i : ℕ) : Bool :=
      if h : i < n then decide (dist (pts (ord ⟨i, h⟩)) c ≤ r2') else false
    let Q (i : ℕ) : Bool :=
      if h : i < n then
        decide ((∀ r₁ ∈ R₁, r₁ < dist (pts (ord ⟨i, h⟩)) c) ∧
          (∀ r₂ ∈ R₂, dist (pts (ord ⟨i, h⟩)) c < r₂))
      else false
    have hfn : tree.ForallNodes (fun a b d ↦
        (allIn d = true ↔ ∀ i, a ≤ i → i ≤ b → Q i = true) ∧
        (allOut d = true → ∀ i, a ≤ i → i ≤ b → Q i = false) ∧
        (allIn d = false → allOut d = false →
          1 ≤ SegTree.transCount P₁ a b + SegTree.transCount P₂ a b) ∧
        nodeCost d ≤ 2 * stepCap + 4) := by
      refine SegTree.build_forallNodes mkNode _ (n - 1) 0 (n - 1) le_rfl (Nat.zero_le _)
        fun a b _ hab hbn' ↦ ?_
      have hbn : b < n := by omega
      have hs := hmk_spec a b hab hbn
      have hvd_lt : ∀ r : ℝ, (r < dist c ((mkNode a b).vd.eval c)) ↔
          ∀ i, a ≤ i → i ≤ b → ∀ hi : i < n, r < dist (pts (ord ⟨i, hi⟩)) c := by
        intro r; constructor
        · intro hlt i h1 h2 hi
          have hmem : pts (ord ⟨i, hi⟩) ∈ Pset a b :=
            Finset.mem_image_of_mem pts ((hmem_subIdx a b _).mpr (by simp [h1, h2]))
          rw [dist_comm]; exact lt_of_lt_of_le hlt ((hs.2.2.2.2.1 c).2 _ hmem)
        · intro hall
          obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp (hs.2.2.2.2.1 c).1
          have hkr := (hmem_subIdx a b k).mp hk
          have h := hall (ord.symm k).val hkr.1 hkr.2 (ord.symm k).isLt
          simp only [Fin.eta, Equiv.apply_symm_apply] at h
          rw [← hkeq, dist_comm]; exact h
      have hfvd_lt : ∀ r : ℝ, (dist c ((mkNode a b).fvd.eval c) < r) ↔
          ∀ i, a ≤ i → i ≤ b → ∀ hi : i < n, dist (pts (ord ⟨i, hi⟩)) c < r := by
        intro r; constructor
        · intro hlt i h1 h2 hi
          have hmem : pts (ord ⟨i, hi⟩) ∈ Pset a b :=
            Finset.mem_image_of_mem pts ((hmem_subIdx a b _).mpr (by simp [h1, h2]))
          rw [dist_comm]; exact lt_of_le_of_lt ((hs.2.2.2.2.2 c).2 _ hmem) hlt
        · intro hall
          obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp (hs.2.2.2.2.2 c).1
          have hkr := (hmem_subIdx a b k).mp hk
          have h := hall (ord.symm k).val hkr.1 hkr.2 (ord.symm k).isLt
          simp only [Fin.eta, Equiv.apply_symm_apply] at h
          rw [← hkeq, dist_comm]; exact h
      have hfvd_le : ∀ r : ℝ, (dist c ((mkNode a b).fvd.eval c) ≤ r) ↔
          ∀ i, a ≤ i → i ≤ b → ∀ hi : i < n, dist (pts (ord ⟨i, hi⟩)) c ≤ r := by
        intro r; constructor
        · intro hle i h1 h2 hi
          have hmem : pts (ord ⟨i, hi⟩) ∈ Pset a b :=
            Finset.mem_image_of_mem pts ((hmem_subIdx a b _).mpr (by simp [h1, h2]))
          rw [dist_comm]; exact ((hs.2.2.2.2.2 c).2 _ hmem).trans hle
        · intro hall
          obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp (hs.2.2.2.2.2 c).1
          have hkr := (hmem_subIdx a b k).mp hk
          have h := hall (ord.symm k).val hkr.1 hkr.2 (ord.symm k).isLt
          simp only [Fin.eta, Equiv.apply_symm_apply] at h
          rw [← hkeq, dist_comm]; exact h
      have hvd_ge : ∀ r : ℝ, (r ≤ dist c ((mkNode a b).vd.eval c)) ↔
          ∀ i, a ≤ i → i ≤ b → ∀ hi : i < n, r ≤ dist (pts (ord ⟨i, hi⟩)) c := by
        intro r; constructor
        · intro hle i h1 h2 hi
          have hmem : pts (ord ⟨i, hi⟩) ∈ Pset a b :=
            Finset.mem_image_of_mem pts ((hmem_subIdx a b _).mpr (by simp [h1, h2]))
          rw [dist_comm]; exact hle.trans ((hs.2.2.2.2.1 c).2 _ hmem)
        · intro hall
          obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp (hs.2.2.2.2.1 c).1
          have hkr := (hmem_subIdx a b k).mp hk
          have h := hall (ord.symm k).val hkr.1 hkr.2 (ord.symm k).isLt
          simp only [Fin.eta, Equiv.apply_symm_apply] at h
          rw [← hkeq, dist_comm]; exact h
      have hIn_iff : allIn (mkNode a b) = true ↔ ∀ i, a ≤ i → i ≤ b → Q i = true := by
        rcases Option.eq_none_or_eq_some R₁ with hR₁ | ⟨r₁, hR₁⟩ <;>
          rcases Option.eq_none_or_eq_some R₂ with hR₂ | ⟨r₂, hR₂⟩
        · simp only [allIn, hR₁, hR₂, Bool.and_self, true_iff]
          intro i h1 h2
          have hi : i < n := by omega
          simp [Q, hi, hR₁, hR₂]
        · simp only [allIn, hR₁, hR₂, Bool.true_and, decide_eq_true_eq, hfvd_lt]
          constructor
          · intro h i h1 h2; have hi : i < n := by omega
            simp [Q, hi, hR₁, hR₂, h i h1 h2 hi]
          · intro h i h1 h2 hi; have := h i h1 h2; simpa [Q, hi, hR₁, hR₂] using this
        · simp only [allIn, hR₁, hR₂, Bool.and_true, decide_eq_true_eq, hvd_lt]
          constructor
          · intro h i h1 h2; have hi : i < n := by omega
            simp [Q, hi, hR₁, hR₂, h i h1 h2 hi]
          · intro h i h1 h2 hi; have := h i h1 h2; simpa [Q, hi, hR₁, hR₂] using this
        · simp only [allIn, hR₁, hR₂, Bool.and_eq_true, decide_eq_true_eq, hvd_lt, hfvd_lt]
          constructor
          · rintro ⟨h1, h2⟩ i ha1 hb1; have hi : i < n := by omega
            simp [Q, hi, hR₁, hR₂, h1 i ha1 hb1 hi, h2 i ha1 hb1 hi]
          · intro h; refine ⟨fun i ha1 hb1 hi ↦ ?_, fun i ha1 hb1 hi ↦ ?_⟩
            · have := h i ha1 hb1
              simp only [Q, hi, hR₁, hR₂, ↓reduceDIte, decide_eq_true_eq] at this
              exact this.1 _ rfl
            · have := h i ha1 hb1
              simp only [Q, hi, hR₁, hR₂, ↓reduceDIte, decide_eq_true_eq] at this
              exact this.2 _ rfl
      have hOut_imp : allOut (mkNode a b) = true → ∀ i, a ≤ i → i ≤ b → Q i = false := by
        rcases Option.eq_none_or_eq_some R₁ with hR₁ | ⟨r₁, hR₁⟩ <;>
          rcases Option.eq_none_or_eq_some R₂ with hR₂ | ⟨r₂, hR₂⟩
        · simp [allOut, hR₁, hR₂]
        · simp only [allOut, hR₁, hR₂, Bool.false_or, decide_eq_true_eq, hvd_ge]
          intro h i h1 h2; have hi : i < n := by omega
          simp only [Q, hi, hR₁, hR₂, ↓reduceDIte, decide_eq_false_iff_not]
          rintro ⟨_, h2'⟩; linarith [h2' _ rfl, h i h1 h2 hi]
        · simp only [allOut, hR₁, hR₂, Bool.or_false, decide_eq_true_eq, hfvd_le]
          intro h i h1 h2; have hi : i < n := by omega
          simp only [Q, hi, hR₁, hR₂, ↓reduceDIte, decide_eq_false_iff_not]
          rintro ⟨h1', _⟩; linarith [h1' _ rfl, h i h1 h2 hi]
        · simp only [allOut, hR₁, hR₂, Bool.or_eq_true, decide_eq_true_eq, hfvd_le, hvd_ge]
          rintro (h | h) i h1 h2
          · have hi : i < n := by omega
            simp only [Q, hi, hR₁, hR₂, ↓reduceDIte, decide_eq_false_iff_not]
            rintro ⟨h1', _⟩; linarith [h1' _ rfl, h i h1 h2 hi]
          · have hi : i < n := by omega
            simp only [Q, hi, hR₁, hR₂, ↓reduceDIte, decide_eq_false_iff_not]
            rintro ⟨_, h2'⟩; linarith [h2' _ rfl, h i h1 h2 hi]
      have hMix : allIn (mkNode a b) = false → allOut (mkNode a b) = false →
          1 ≤ SegTree.transCount P₁ a b + SegTree.transCount P₂ a b := by
        intro hin hout
        have htr1 : ∀ r₁ : ℝ, R₁ = some r₁ →
            ¬ (r₁ < dist c ((mkNode a b).vd.eval c)) →
            ¬ (dist c ((mkNode a b).fvd.eval c) ≤ r₁) →
            1 ≤ SegTree.transCount P₁ a b := by
          intro r₁ hR₁ h1 h2
          rw [hvd_lt] at h1; rw [hfvd_le] at h2
          push Not at h1 h2
          obtain ⟨i, hi1, hi2, hin', hile⟩ := h1
          obtain ⟨j, hj1, hj2, hjn', hjgt⟩ := h2
          refine SegTree.exists_transition_of_mixed P₁ i j hi1 hi2 hj1 hj2 ?_
          simp only [P₁, hin', hjn', ↓reduceDIte, r1', hR₁]
          rw [decide_eq_true hile, decide_eq_false (not_le.mpr hjgt)]
          decide
        have htr2 : ∀ r₂ : ℝ, R₂ = some r₂ →
            ¬ (dist c ((mkNode a b).fvd.eval c) < r₂) →
            ¬ (r₂ ≤ dist c ((mkNode a b).vd.eval c)) →
            1 ≤ SegTree.transCount P₂ a b := by
          intro r₂ hR₂ h1 h2
          rw [hfvd_lt] at h1; rw [hvd_ge] at h2
          push Not at h1 h2
          obtain ⟨i, hi1, hi2, hin', hige⟩ := h1
          obtain ⟨j, hj1, hj2, hjn', hjlt⟩ := h2
          refine SegTree.exists_transition_of_mixed P₂ i j hi1 hi2 hj1 hj2 ?_
          simp only [P₂, hin', hjn', ↓reduceDIte]
          have hif : ¬ dist (pts (ord ⟨i, hin'⟩)) c ≤ r2' := fun hle ↦
            not_lt.mpr hige ((hr2_iff r₂ hR₂ _).mpr hle)
          have hjt : dist (pts (ord ⟨j, hjn'⟩)) c ≤ r2' := (hr2_iff r₂ hR₂ _).mp hjlt
          rw [decide_eq_false hif, decide_eq_true hjt]
          decide
        rcases Option.eq_none_or_eq_some R₁ with hR₁ | ⟨r₁, hR₁⟩ <;>
          rcases Option.eq_none_or_eq_some R₂ with hR₂ | ⟨r₂, hR₂⟩
        · simp [allIn, hR₁, hR₂] at hin
        · simp only [allIn, allOut, hR₁, hR₂, Bool.true_and, Bool.false_or,
            decide_eq_false_iff_not] at hin hout
          exact (htr2 r₂ hR₂ hin hout).trans (Nat.le_add_left _ _)
        · simp only [allIn, allOut, hR₁, hR₂, Bool.and_true, Bool.or_false,
            decide_eq_false_iff_not] at hin hout
          exact (htr1 r₁ hR₁ hin hout).trans (Nat.le_add_right _ _)
        · simp only [allIn, allOut, hR₁, hR₂, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
            decide_eq_false_iff_not] at hin hout
          rcases hin with h1 | h2
          · exact (htr1 r₁ hR₁ h1 hout.1).trans (Nat.le_add_right _ _)
          · exact (htr2 r₂ hR₂ h2 hout.2).trans (Nat.le_add_left _ _)
      refine ⟨hIn_iff, hOut_imp, hMix, ?_⟩
      dsimp only [nodeCost]; have h1 := hs.2.2.1 c; have h2 := hs.2.2.2.1 c; omega
    have hrq := SegTree.reportQuery_spec allIn allOut nodeCost Q P₁ P₂ (2 * stepCap + 4)
      tree 0 (n - 1) htree_it hfn
    set res := tree.reportQuery allIn allOut nodeCost
    let out := res.1.filterMap fun i ↦ if h : i < n then some (ord ⟨i, h⟩) else none
    have hout_mem : ∀ k : Fin n, k ∈ out ↔ (ord.symm k).val ∈ res.1 := by
      intro k
      simp only [out, List.mem_filterMap]
      constructor
      · rintro ⟨i, hi, hval⟩
        split_ifs at hval with hin
        simp only [Option.some.injEq] at hval
        have hsym : ord.symm k = ⟨i, hin⟩ := by rw [← hval, Equiv.symm_apply_apply]
        rwa [hsym]
      · intro hmem
        exact ⟨(ord.symm k).val, hmem, by simp [(ord.symm k).isLt]⟩
    have hout_len : out.length = res.1.length := by
      have hlen : ∀ L : List ℕ, (∀ i ∈ L, i < n) →
          (L.filterMap fun i ↦ if h : i < n then some (ord ⟨i, h⟩) else none).length =
            L.length := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons x xs ih =>
          intro hall
          have hx : x < n := hall x (List.mem_cons_self ..)
          simp only [List.filterMap_cons, hx, ↓reduceDIte, List.length_cons]
          rw [ih fun y hy ↦ hall y (List.mem_cons_of_mem x hy)]
      exact hlen res.1 fun i hi ↦ by have := (hrq.1 i).mp hi; omega
    have hout_nodup : out.Nodup := by
      have hnd : ∀ L : List ℕ, L.Nodup →
          (L.filterMap fun i ↦ if h : i < n then some (ord ⟨i, h⟩) else none).Nodup := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons x xs ih =>
          intro hnod
          rw [List.nodup_cons] at hnod
          simp only [List.filterMap_cons]
          split_ifs with hx
          · rw [List.nodup_cons]
            refine ⟨?_, ih hnod.2⟩
            intro hmem
            obtain ⟨y, hy, hyeq⟩ := List.mem_filterMap.mp hmem
            split_ifs at hyeq with hy'
            simp only [Option.some.injEq] at hyeq
            have hxy : y = x := congrArg Fin.val (ord.injective hyeq)
            exact hnod.1 (hxy ▸ hy)
          · exact ih hnod.2
      exact hnd res.1 hrq.2.1
    change (∀ k : Fin n, k ∈ out ↔
      (∀ r₁ ∈ R₁, r₁ < dist (pts k) c) ∧ (∀ r₂ ∈ R₂, dist (pts k) c < r₂)) ∧
      out.Nodup ∧
      (res.2.2 : ℝ) ≤
        500000 * Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 3 + 500000 + (out.length : ℝ)
    refine ⟨fun k ↦ ?_, hout_nodup, ?_⟩
    · rw [hout_mem k, hrq.1]
      simp only [Q, (ord.symm k).isLt, ↓reduceDIte, decide_eq_true_eq, Fin.eta,
        Equiv.apply_symm_apply, Nat.zero_le, true_and]
      have hlt : (ord.symm k).val ≤ n - 1 := by omega
      simp [hlt]
    · have htr_of_rad : ∀ (r : ℝ),
          (SegTree.transCount (fun i ↦ if h : i < n then decide (dist (pts (ord ⟨i, h⟩)) c ≤ r)
            else false) 0 (n - 1) : ℝ) ≤
          30 * Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 2) + 8 := by
        intro r
        have heq : SegTree.transCount (fun i ↦ if h : i < n then
            decide (dist (pts (ord ⟨i, h⟩)) c ≤ r) else false) 0 (n - 1) =
            ((Finset.range (n - 1)).filter fun i ↦
              if h : i + 1 < n then
                (dist (pts (ord ⟨i, by omega⟩)) c ≤ r) ≠ (dist (pts (ord ⟨i + 1, h⟩)) c ≤ r)
              else False).card := by
          rw [SegTree.transCount_eq]
          rw [Finset.range_eq_Ico]; congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_Ico]
          constructor
          · rintro ⟨⟨_, hi⟩, hne⟩
            have hi1 : i + 1 < n := by omega
            have hi0 : i < n := by omega
            refine ⟨⟨Nat.zero_le _, hi⟩, ?_⟩
            simp only [hi1, ↓reduceDIte]
            intro heq; apply hne; simp only [hi0, hi1, ↓reduceDIte, heq]
          · rintro ⟨⟨_, hi⟩, hne⟩
            have hi1 : i + 1 < n := by omega
            have hi0 : i < n := by omega
            simp only [hi1, ↓reduceDIte] at hne
            refine ⟨⟨Nat.zero_le _, hi⟩, ?_⟩
            simp only [hi0, hi1, ↓reduceDIte]
            intro heq; apply hne
            have hiff : (dist (pts (ord ⟨i, hi0⟩)) c ≤ r) ↔
                (dist (pts (ord ⟨i + 1, hi1⟩)) c ≤ r) :=
              ⟨fun h ↦ of_decide_eq_true (heq ▸ decide_eq_true h),
               fun h ↦ of_decide_eq_true (heq.symm ▸ decide_eq_true h)⟩
            exact propext hiff
        rw [heq]; exact hord_cross c r
      have htr1 := htr_of_rad r1'
      have htr2 := htr_of_rad r2'
      set L := Real.log ((n : ℝ) + 2)
      have hL_ge : (1 : ℝ) ≤ L := real_log_ge_one hn
      have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.one_le_sqrt]; exact_mod_cast hn
      have hlog_n : (Nat.log 2 n : ℝ) ≤ 2 * L := nat_log_le_real_log n
      have hlog_3n : (Nat.log 2 (3 * n + 4) : ℝ) ≤ 10 * L := by
        have hmono : Nat.log 2 (3 * n + 4) ≤ Nat.log 2 (6 * n + 4) := Nat.log_mono_right (by omega)
        have hmonoR : (Nat.log 2 (3 * n + 4) : ℝ) ≤ (Nat.log 2 (6 * n + 4) : ℝ) := by
          exact_mod_cast hmono
        have h := nat_log_linear_le 6 n (by norm_num) hn
        have h10 : Real.log ((6 : ℝ) + 4) ≤ 4 := real_log_ten_le_four
        have h6 : ((6 : ℕ) : ℝ) = (6 : ℝ) := by norm_num
        rw [h6] at h
        linarith
      have hstep_le : ((2 * stepCap + 4 : ℕ) : ℝ) ≤ 500 * L := by
        dsimp only [stepCap]; push_cast; nlinarith
      have hd_le : (tree.depth : ℝ) + 1 ≤ 4 * L := by
        have : (tree.depth : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast htree_depth
        linarith
      have htr_sum : ((SegTree.transCount P₁ 0 (n - 1) + SegTree.transCount P₂ 0 (n - 1) : ℕ) : ℝ)
          ≤ 76 * Real.sqrt (n : ℝ) * L := by
        push_cast
        have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) * L := by nlinarith
        nlinarith
      have hvis_le : (res.2.1 : ℝ) ≤ 610 * Real.sqrt (n : ℝ) * L ^ 2 := by
        have h1 : (res.2.1 : ℝ) ≤ 1 + 2 * ((tree.depth : ℝ) + 1) *
            ((SegTree.transCount P₁ 0 (n - 1) + SegTree.transCount P₂ 0 (n - 1) : ℕ) : ℝ) := by
          exact_mod_cast hrq.2.2.1
        have hprod : 2 * ((tree.depth : ℝ) + 1) *
            ((SegTree.transCount P₁ 0 (n - 1) + SegTree.transCount P₂ 0 (n - 1) : ℕ) : ℝ) ≤
            2 * (4 * L) * (76 * Real.sqrt (n : ℝ) * L) :=
          mul_le_mul (by linarith) htr_sum (by positivity) (by positivity)
        have hsqL : (1 : ℝ) ≤ Real.sqrt (n : ℝ) * L ^ 2 := by nlinarith
        nlinarith
      have hcostR : (res.2.2 : ℝ) ≤
          ((2 * stepCap + 4 : ℕ) : ℝ) * (res.2.1 : ℝ) + (res.1.length : ℝ) := by
        exact_mod_cast hrq.2.2.2
      have hprod_tot : ((2 * stepCap + 4 : ℕ) : ℝ) * (res.2.1 : ℝ) ≤
          (500 * L) * (610 * Real.sqrt (n : ℝ) * L ^ 2) :=
        mul_le_mul hstep_le hvis_le (by positivity) (by positivity)
      rw [hout_len]; nlinarith

/-! ### Section 4: Subcurve Edge/Vertex Range Oracle (`T_ds`, Section 4.3) -/

/-- Node payload for the subcurve edge+vertex range oracle `T_ds`: stores an `EdgeRangeOracle`
over a canonical index block `[lo, hi]` with neighbor set `{P_k, P_{k+1}}`. -/
structure SubcurveEdgeNode where
  /-- Inclusive lower edge index of this canonical subcurve block. -/
  lo : ℕ
  /-- Inclusive upper edge index of this canonical subcurve block. -/
  hi : ℕ
  /-- Number of curve indices stored in this canonical block. -/
  len : ℕ
  /-- Curve vertex positions stored in this block. -/
  pts : Fin len → Point2
  /-- Neighbor sets `{P_k, P_{k+1}}` associated with each block site. -/
  nbrPts : Fin len → Finset Point2
  /-- Planar disk-neighbor range oracle for this canonical block. -/
  oracle : EdgeRangeOracle pts nbrPts

/-- Concrete subcurve edge/point range oracle (`T_ds`, Section 4.3) over a planar curve `P`. -/
structure SubcurveEdgeOracle {n : ℕ} (P : Curve Point2 n) where
  /-- Balanced segment tree over curve indices storing `SubcurveEdgeNode` payloads. -/
  tree : SegTree SubcurveEdgeNode

/-- Total DAG node count of a `SubcurveEdgeOracle`. -/
def SubcurveEdgeOracle.space {n : ℕ} {P : Curve Point2 n} (T : SubcurveEdgeOracle P) : ℕ :=
  T.tree.sumWeight fun d ↦ d.oracle.space

/-- Query `T_ds` on subcurve indices `ql ≤ k < qr` for an edge `(P_k, P_{k+1})` with
`P_k ∈ D_R(b)` and `P_{k+1} ∈ D_R(c)` or a vertex `P_k ∈ D_R(b) ∩ D_R(c)`. -/
noncomputable def SubcurveEdgeOracle.query {n : ℕ} {P : Curve Point2 n}
    (T : SubcurveEdgeOracle P) (ql qr : ℕ) (b c : Point2) (R : ℝ) : Bool × ℕ :=
  if ql < qr then
    let nodes := T.tree.rangeNodes ql (qr - 1)
    let results := nodes.map fun S ↦ S.val.oracle.query b c R
    (results.any Prod.fst, results.foldl (fun acc r ↦ acc + r.2 + 1) 1)
  else
    (false, 1)

/-- Construction of `T_ds` (`SubcurveEdgeOracle`) for any planar curve `P` of length `n ≥ 2`
with `O(n log² n)` space and `O(√n log⁴ n)` worst-case query comparisons. -/
theorem exists_subcurveEdgeOracle {n : ℕ} (hn : 2 ≤ n) (P : Curve Point2 n) :
    ∃ T : SubcurveEdgeOracle P,
      T.space ≤ 4000 * (Nat.log 2 n + 2) ^ 2 * n ∧
      (∀ (ql qr : ℕ), ql ≤ qr → qr < n → ∀ (b c : Point2) (R : ℝ),
        let res := T.query ql qr b c R
        (res.1 = true ↔ ∃ k : ℕ, ql ≤ k ∧ k < qr ∧
          ∃ hk1 : k + 1 < n, dist (P ⟨k, by omega⟩) b ≤ R ∧
            (dist (P ⟨k, by omega⟩) c ≤ R ∨ dist (P ⟨k + 1, hk1⟩) c ≤ R)) ∧
        (res.2 : ℝ) ≤
          9000000 * Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 4 + 10) := by
  classical
  let dummyNode : SubcurveEdgeNode :=
    { lo := 0, hi := 0, len := 1, pts := fun _ ↦ 0, nbrPts := fun _ ↦ {0},
      oracle := Classical.choose (exists_edgeRangeOracle (n := 1) le_rfl (fun _ ↦ 0)
        (fun _ ↦ {0}) (fun _ ↦ Finset.singleton_nonempty _) (by simp)) }
  let mkNode (a b : ℕ) : SubcurveEdgeNode :=
    if h : a ≤ b ∧ b < n - 1 then
      let len := b - a + 1
      let pts : Fin len → Point2 := fun t ↦ P ⟨a + t.val, by omega⟩
      let nbrPts : Fin len → Finset Point2 :=
        fun t ↦ {P ⟨a + t.val, by omega⟩, P ⟨a + t.val + 1, by omega⟩}
      have hlen : 1 ≤ len := by omega
      have hne : ∀ t : Fin len, (nbrPts t).Nonempty := fun t ↦ Finset.insert_nonempty _ _
      have hunion : (Finset.univ.biUnion nbrPts).card ≤ 2 * len := by
        calc (Finset.univ.biUnion nbrPts).card
            ≤ ∑ t : Fin len, (nbrPts t).card := Finset.card_biUnion_le
          _ ≤ ∑ _t : Fin len, 2 := Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
          _ = 2 * len := by simp [mul_comm]
      { lo := a, hi := b, len := len, pts := pts, nbrPts := nbrPts,
        oracle := Classical.choose (exists_edgeRangeOracle hlen pts nbrPts hne hunion) }
    else dummyNode
  let tree := SegTree.build 0 (n - 2) mkNode
  have htree_it : tree.IsIntervalTree 0 (n - 2) :=
    SegTree.build_isIntervalTree mkNode (n - 2) 0 (n - 2) le_rfl (Nat.zero_le _)
  have htree_depth : tree.depth ≤ Nat.log 2 n + 1 := by
    have h1 := SegTree.build_depth_le mkNode (Nat.zero_le (n - 2))
    have h2 : Nat.log 2 (n - 2 - 0 + 1) ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
    dsimp only [tree]; omega
  have hmk_spec : ∀ a b, a ≤ b → b < n - 1 →
      let d := mkNode a b
      d.oracle.space ≤ 4000 * (Nat.log 2 n + 2) * (b - a + 1) ∧
      (∀ (b' c' : Point2) (R : ℝ),
        ((d.oracle.query b' c' R).1 = true ↔
          ∃ k : ℕ, a ≤ k ∧ k ≤ b ∧ ∃ hk1 : k + 1 < n,
            dist (P ⟨k, by omega⟩) b' ≤ R ∧
              (dist (P ⟨k, by omega⟩) c' ≤ R ∨ dist (P ⟨k + 1, hk1⟩) c' ≤ R)) ∧
        ((d.oracle.query b' c' R).2 : ℝ) ≤
          500000 * Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 3 + 500000) := by
    intro a b hab hbn
    have hcond : a ≤ b ∧ b < n - 1 := ⟨hab, hbn⟩
    dsimp only [mkNode]
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    set len := b - a + 1
    let pts : Fin len → Point2 := fun t ↦ P ⟨a + t.val, by omega⟩
    let nbrPts : Fin len → Finset Point2 :=
      fun t ↦ {P ⟨a + t.val, by omega⟩, P ⟨a + t.val + 1, by omega⟩}
    have hlen : 1 ≤ len := by omega
    have hne : ∀ t : Fin len, (nbrPts t).Nonempty := fun t ↦ ⟨_, Finset.mem_insert_self _ _⟩
    have hunion : (Finset.univ.biUnion nbrPts).card ≤ 2 * len := by
      calc (Finset.univ.biUnion nbrPts).card
          ≤ ∑ t : Fin len, (nbrPts t).card := Finset.card_biUnion_le
        _ ≤ ∑ _t : Fin len, 2 := Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
        _ = 2 * len := by simp [mul_comm]
    have hspec := Classical.choose_spec (exists_edgeRangeOracle hlen pts nbrPts hne hunion)
    constructor
    · have hsum_nbr : ∑ t : Fin len, (nbrPts t).card ≤ 2 * len := by
        calc ∑ t : Fin len, (nbrPts t).card
            ≤ ∑ _t : Fin len, 2 := Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
          _ = 2 * len := by simp [mul_comm]
      have hlog : Nat.log 2 len ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
      have h1 : 1300 * (Nat.log 2 len + 2) * (len + ∑ t : Fin len, (nbrPts t).card) ≤
          1300 * (Nat.log 2 n + 2) * (3 * len) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 1300 (by omega)) (by omega)
      have h2 : 1300 * (Nat.log 2 n + 2) * (3 * len) + 20 * len ≤
          4000 * (Nat.log 2 n + 2) * len := by
        have : 4000 * (Nat.log 2 n + 2) * len =
            1300 * (Nat.log 2 n + 2) * (3 * len) + 100 * (Nat.log 2 n + 2) * len := by ring
        have : 20 * len ≤ 100 * (Nat.log 2 n + 2) * len := by nlinarith
        omega
      exact hspec.1.trans ((Nat.add_le_add_right h1 _).trans h2)
    · intro b' c' R
      have hq := hspec.2 b' c' R
      constructor
      · rw [hq.1]
        constructor
        · rintro ⟨t, htb, q, hqn, hqc⟩
          refine ⟨a + t.val, Nat.le_add_right _ _, by omega, by omega, htb, ?_⟩
          simp only [nbrPts, Finset.mem_insert, Finset.mem_singleton] at hqn
          rcases hqn with rfl | rfl
          · exact Or.inl hqc
          · exact Or.inr hqc
        · rintro ⟨k, hak, hkb, hk1, hkb', hkc⟩
          refine ⟨⟨k - a, by omega⟩, ?_, ?_⟩
          · have heq : a + (k - a) = k := by omega
            simpa [pts, heq] using hkb'
          · have heq : a + (k - a) = k := by omega
            rcases hkc with h1 | h2
            · exact ⟨P ⟨k, by omega⟩, by simp [nbrPts, heq], h1⟩
            · exact ⟨P ⟨k + 1, hk1⟩, by simp [nbrPts, heq], h2⟩
      · refine hq.2.trans ?_
        have hlen_le : (len : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show len ≤ n by omega)
        have hsq : Real.sqrt (len : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hlen_le
        have hlg : Real.log ((len : ℝ) + 2) ≤ Real.log ((n : ℝ) + 2) :=
          Real.log_le_log (by positivity) (by linarith)
        have hlg3 : (Real.log ((len : ℝ) + 2)) ^ 3 ≤ (Real.log ((n : ℝ) + 2)) ^ 3 :=
          pow_le_pow_left₀ (by linarith [real_log_ge_one hlen]) hlg 3
        have hprod : Real.sqrt (len : ℝ) * (Real.log ((len : ℝ) + 2)) ^ 3 ≤
            Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 3 :=
          mul_le_mul hsq hlg3 (pow_nonneg (by linarith [real_log_ge_one hlen]) 3) (by positivity)
        nlinarith
  let T : SubcurveEdgeOracle P := ⟨tree⟩
  refine ⟨T, ?_, ?_⟩
  · have hw : ∀ a b, a ≤ b → (mkNode a b).oracle.space ≤
        (4000 * (Nat.log 2 n + 2)) * (∑ _i ∈ Finset.Icc a b, (1 : ℕ)) + 0 := by
      intro a b hab
      rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one, add_zero]
      by_cases hbn : b < n - 1
      · have h1 := (hmk_spec a b hab hbn).1
        have heq : b + 1 - a = b - a + 1 := by omega
        rw [heq]; exact h1
      · have hnot : ¬ (a ≤ b ∧ b < n - 1) := fun h ↦ hbn h.2
        dsimp only [mkNode]
        rw [dite_eq_right_of_eq_false (eq_false hnot)]
        have hdum := (Classical.choose_spec (exists_edgeRangeOracle (n := 1) le_rfl (fun _ ↦ 0)
          (fun _ ↦ {0}) (fun _ ↦ Finset.singleton_nonempty _) (by simp))).1
        simp only [Nat.log_one_right, Finset.card_singleton, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one] at hdum
        have hba : 1 ≤ b + 1 - a := by omega
        have h8000 : 8000 ≤ 4000 * (Nat.log 2 n + 2) * (b + 1 - a) := by nlinarith
        change (Classical.choose (exists_edgeRangeOracle (n := 1) le_rfl (fun _ ↦ 0)
          (fun _ ↦ {0}) (fun _ ↦ Finset.singleton_nonempty _) (by simp))).space ≤ _
        exact hdum.trans (by omega)
    have hsw := SegTree.build_sumWeight_le mkNode (fun d ↦ d.oracle.space) (fun _ ↦ 1)
      (4000 * (Nat.log 2 n + 2)) 0 hw (Nat.zero_le (n - 2))
    rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one, Nat.zero_mul, add_zero] at hsw
    have hlen_le : n - 2 + 1 - 0 ≤ n := by omega
    have hdepth_le : tree.depth + 1 ≤ Nat.log 2 n + 2 := by omega
    dsimp only [SubcurveEdgeOracle.space, T]
    calc tree.sumWeight (fun d ↦ d.oracle.space)
        ≤ 4000 * (Nat.log 2 n + 2) * (tree.depth + 1) * (n - 2 + 1 - 0) := hsw
      _ ≤ 4000 * (Nat.log 2 n + 2) * (Nat.log 2 n + 2) * n :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hdepth_le) hlen_le
      _ = 4000 * (Nat.log 2 n + 2) ^ 2 * n := by ring
  · intro ql qr hqlr hqrn b c R
    dsimp only [SubcurveEdgeOracle.query, T]
    split_ifs with hlt
    · let Inv (a' b' : ℕ) (d : SubcurveEdgeNode) : Prop :=
        a' ≤ b' ∧ b' < n - 1 ∧
        ((d.oracle.query b c R).1 = true ↔
          ∃ k : ℕ, a' ≤ k ∧ k ≤ b' ∧ ∃ hk1 : k + 1 < n,
            dist (P ⟨k, by omega⟩) b ≤ R ∧
              (dist (P ⟨k, by omega⟩) c ≤ R ∨ dist (P ⟨k + 1, hk1⟩) c ≤ R)) ∧
        ((d.oracle.query b c R).2 : ℝ) ≤
          500000 * Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 3 + 500000
      have hfn : tree.ForallNodes Inv :=
        SegTree.build_forallNodes mkNode Inv (n - 2) 0 (n - 2) le_rfl (Nat.zero_le _)
          fun a' b' _ hab hbn ↦ ⟨hab, by omega, (hmk_spec a' b' hab (by omega)).2 b c R⟩
      have hrn := SegTree.rangeNodes_spec Inv tree 0 (n - 2) ql (qr - 1) htree_it hfn
      have hrn_len := SegTree.rangeNodes_length_le tree 0 (n - 2) ql (qr - 1) htree_it
      constructor
      · simp only [List.any_eq_true, List.mem_map, Prod.exists]
        constructor
        · rintro ⟨_, _, ⟨S, hS, hSeq⟩, rfl⟩
          have hInv := (hrn.2 S hS).2.1
          have hq1 : (S.val.oracle.query b c R).1 = true := by rw [hSeq]
          obtain ⟨k, hk1, hk2, hkn, hkb, hkc⟩ := hInv.2.2.1.mp hq1
          have hSlo := (hrn.2 S hS).2.2.1
          have hShi := (hrn.2 S hS).2.2.2
          exact ⟨k, by omega, by omega, hkn, hkb, hkc⟩
        · rintro ⟨k, hk1, hk2, hkn, hkb, hkc⟩
          obtain ⟨S, hS, hSlo, hShi⟩ := (hrn.1 k).mp ⟨Nat.zero_le _, by omega, hk1, by omega⟩
          have hInv := (hrn.2 S hS).2.1
          have htrue : (S.val.oracle.query b c R).1 = true :=
            hInv.2.2.1.mpr ⟨k, hSlo, hShi, hkn, hkb, hkc⟩
          exact ⟨true, (S.val.oracle.query b c R).2,
            ⟨S, hS, Prod.ext htrue rfl⟩, rfl⟩
      · set L := Real.log ((n : ℝ) + 2)
        have hL_ge : (1 : ℝ) ≤ L := real_log_ge_one (by omega)
        have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.one_le_sqrt]; exact_mod_cast (show 1 ≤ n by omega)
        set B : ℝ := 500000 * Real.sqrt (n : ℝ) * L ^ 3 + 500001
        have hB_nn : 0 ≤ B := by positivity
        have hfold := foldl_add_le_real (fun r : Bool × ℕ ↦ r.2 + 1) B hB_nn
          ((tree.rangeNodes ql (qr - 1)).map fun S ↦ S.val.oracle.query b c R) 1
          (fun r hr ↦ by
            obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hr
            have hstep := (hrn.2 S hS).2.1.2.2.2
            push_cast; linarith)
        have hlenR : (((tree.rangeNodes ql (qr - 1)).map
            fun S ↦ S.val.oracle.query b c R).length : ℝ) ≤ 8 * L := by
          rw [List.length_map]
          have h1 : ((tree.rangeNodes ql (qr - 1)).length : ℝ) ≤ 2 * ((tree.depth : ℝ) + 1) := by
            exact_mod_cast hrn_len
          have h2 : (tree.depth : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast htree_depth
          have h3 := nat_log_le_real_log n
          linarith
        have hB_le : B ≤ 1000001 * Real.sqrt (n : ℝ) * L ^ 3 := by
          have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
          have hL3 : (1 : ℝ) ≤ L ^ 3 := by nlinarith
          have hsqL : (1 : ℝ) ≤ Real.sqrt (n : ℝ) * L ^ 3 := by nlinarith
          dsimp only [B]; nlinarith
        have hprod : B * (((tree.rangeNodes ql (qr - 1)).map
            fun S ↦ S.val.oracle.query b c R).length : ℝ) ≤
            (1000001 * Real.sqrt (n : ℝ) * L ^ 3) * (8 * L) :=
          mul_le_mul hB_le hlenR (by positivity) (by positivity)
        have hfold_eq : (((tree.rangeNodes ql (qr - 1)).map
            fun S ↦ S.val.oracle.query b c R).foldl (fun acc r ↦ acc + r.2 + 1) 1 : ℕ) =
            ((tree.rangeNodes ql (qr - 1)).map
            fun S ↦ S.val.oracle.query b c R).foldl (fun acc r ↦ acc + (r.2 + 1)) 1 :=
          congrArg (fun f ↦ List.foldl f 1 _)
            (funext fun acc ↦ funext fun r ↦ Nat.add_assoc acc r.2 1)
        rw [hfold_eq]
        push_cast at hfold ⊢
        nlinarith
    · constructor
      · simp only [false_iff]; rintro ⟨k, h1, h2, _⟩; omega
      · dsimp only
        have : (0 : ℝ) ≤ 9000000 * Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 4 := by
          have := real_log_ge_one (show 1 ≤ n by omega)
          exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
            (pow_nonneg (by linarith) 4)
        push_cast; linarith

end Papers.arxiv_2404_04065
