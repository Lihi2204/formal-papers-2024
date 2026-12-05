module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Baruch Schieber, "Optimal
   Preprocessing for Answering On-Line Product Queries", arXiv:2406.06321,
   https://arxiv.org/abs/2406.06321. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06321.Hierarchy
public import Papers.arxiv_2406_06321.LinearLower
public import Papers.arxiv_2406_06321.LinearUpper
public import Papers.arxiv_2406_06321.TreeDecomp
public import Papers.arxiv_2406_06321.TreeSchemes
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal Tree Product Schemes, Lower Bounds, and Applications (`main.tex`, Section 3)

This module completes the formalization of Section 3 of Alon and Schieber (`arXiv:2406.06321`):

## Main definitions & results

* `Papers.arxiv_2406_06321.clusterDecompCombine`: Stage 3–4–5 combinator combining intra-cluster
  schemes and a contracted-tree scheme across any `TreeClusterDecomp` with `≤ 6|W|` overhead.
* `Papers.arxiv_2406_06321.ancTreeSchemeK` and `treeSchemeTwoK`: `k`-step ancestor and
  `2k`-step general Tree Product schemes for every `k ≥ 2` with `O(k n λ(k, n))` preprocessing
  (`main.tex`, lines 817–820, 845–974).
* `Papers.arxiv_2406_06321.ancTreeSchemeLinearAlpha` and `treeSchemeLinearAlpha`: optimal
  linear-size (`O(n)`) Tree Product schemes answering queries in `O(α(n))` steps
  (`main.tex`, lines 1050–1076).
* `Papers.arxiv_2406_06321.linearScheme_of_pathTreeScheme`, `treeQueryScheme_path_size_ge`, and
  `treeQueryScheme_path_linear_steps_ge_alpha`: matching `Ω(n λ(k, n))` and `Ω(α(n))` Tree
  Product lower bounds via `SimpleGraph.pathGraph` (`main.tex`, lines 296–303).
* `Papers.arxiv_2406_06321.MinReal`: the `(ℝ, min)` semigroup application (`main.tex`,
  lines 383–398, 707–710) and non-degenerate joint-hypothesis non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2406_06321

/-! ### Stage 3–4–5 Cluster Decomposition Combinator -/

private theorem map_ne_nil' {α β : Type*} (f : α → β) {l : List α} (hl : l ≠ []) :
    l.map f ≠ [] := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons _ _ => simp

private theorem mapInput_treeProd_subTree_anc {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {hT : T.IsTree} {r : V} {A : Finset V} {rA : V} (hA : ParentClosed hT r A rA)
    (u v : {x // x ∈ A}) :
    FreeSemigroup.lift (FreeSemigroup.of ∘ Subtype.val)
        (treeProd (isTree_subTree hA) FreeSemigroup.of u v) =
      treeProd hT FreeSemigroup.of u.1 v.1 := by
  let g : FreeSemigroup {x // x ∈ A} →ₙ* FreeSemigroup V :=
    FreeSemigroup.lift (FreeSemigroup.of ∘ Subtype.val)
  have hg : (fun x : {x // x ∈ A} ↦ FreeSemigroup.of x.1) = g ∘ FreeSemigroup.of := by
    funext x; simp [g]
  rw [← treeProd_map g (isTree_subTree hA) FreeSemigroup.of u v, ← hg]
  exact treeProd_subTree_eq hA FreeSemigroup.of u v

/-- Stage 3–4–5 combinator on a `TreeClusterDecomp hB r s` (`main.tex`, lines 900–971):
combines intra-cluster ancestor schemes `intra i` (`k_intra` steps) and a top contracted-tree
scheme `top` (`k_top` steps) into a full ancestor scheme on `B` with `max k_intra (k_top + 2)`
steps and total size `≤ (∑ i, (intra i).prog.size) + 6 * |W| + top.prog.size`. -/
noncomputable def clusterDecompCombine {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} {hB : B.IsTree} {r : W} {s k_intra k_top : ℕ}
    (D : TreeClusterDecomp hB r s)
    (intra : ∀ i : Fin D.numClusters,
      AncTreeQueryScheme (subTree (D.parentClosed_cluster i))
        (isTree_subTree (D.parentClosed_cluster i))
        ⟨D.croot i, (D.parentClosed_cluster i).root_mem⟩ k_intra)
    (top : AncTreeQueryScheme D.contractedTree D.isTree_contractedTree (D.cid r) k_top) :
    { A : AncTreeQueryScheme B hB r (max k_intra (k_top + 2)) //
      A.prog.size ≤ (∑ i : Fin D.numClusters, (intra i).prog.size) +
        6 * Fintype.card W + top.prog.size } := by
  classical
  let cl (i : Fin D.numClusters) : Finset W := Finset.univ.filter fun v ↦ D.cid v = i
  let pc (i : Fin D.numClusters) : ParentClosed hB r (cl i) (D.croot i) :=
    D.parentClosed_cluster i
  let pref (i : Fin D.numClusters) :=
    treeSingleSourceProg (isTree_subTree (pc i)) ⟨D.croot i, (pc i).root_mem⟩
  let nonRoots : Finset (Fin D.numClusters) := Finset.univ.erase (D.cid r)
  have hexit_mem : ∀ j : {x // x ∈ nonRoots},
      hB.treeParent r (D.croot j.1) ∈ cl (D.qPar j.1) := by
    intro j
    have hjne : j.1 ≠ D.cid r := (Finset.mem_erase.mp j.2).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (D.qPar_of_ne_root hjne).symm
  let exitProg (j : {x // x ∈ nonRoots}) :=
    treeSingleSourceProgRev (isTree_subTree (pc (D.qPar j.1)))
      ⟨hB.treeParent r (D.croot j.1), hexit_mem j⟩
  let famPref := buildFamilyProg (fun i : Fin D.numClusters ↦ (pref i).prog.mapInput Subtype.val)
  let famExit := buildFamilyProg (fun j : {x // x ∈ nonRoots} ↦
    (exitProg j).prog.mapInput Subtype.val)
  let famIntra := buildFamilyProg (fun i : Fin D.numClusters ↦
    (intra i).prog.mapInput Subtype.val)
  let P1 := famPref.prog.append famExit.prog
  let P_base := P1.append famIntra.prog
  let liftPrefB (i : Fin D.numClusters) (t : Fin (pref i).prog.size) : Fin P_base.size :=
    PrepProgram.appendLeft (P := P1) (Q := famIntra.prog)
      (PrepProgram.appendLeft (P := famPref.prog) (Q := famExit.prog) (famPref.idx i t))
  let liftExitB (j : {x // x ∈ nonRoots}) (t : Fin (exitProg j).prog.size) : Fin P_base.size :=
    PrepProgram.appendLeft (P := P1) (Q := famIntra.prog)
      (PrepProgram.appendRight (P := famPref.prog) (Q := famExit.prog) (famExit.idx j t))
  let liftIntraB (i : Fin D.numClusters) (t : Fin (intra i).prog.size) : Fin P_base.size :=
    PrepProgram.appendRight (P := P1) (Q := famIntra.prog) (famIntra.idx i t)
  have hevalPrefB : ∀ (i : Fin D.numClusters) (x : {v // v ∈ cl i}),
      P_base.eval FreeSemigroup.of (liftPrefB i ((pref i).reg x)) =
        treeProd hB FreeSemigroup.of (D.croot i) x.1 := fun i x ↦ by
    dsimp only [liftPrefB, P_base]; rw [PrepProgram.eval_appendLeft P1 famIntra.prog]
    dsimp only [P1]; rw [PrepProgram.eval_appendLeft famPref.prog famExit.prog]
    exact (famPref.eval_idx i ((pref i).reg x)).trans
      ((eval_mapInput_free Subtype.val (pref i).prog _).trans
        (by rw [(pref i).eval_reg x]
            exact mapInput_treeProd_subTree_anc (pc i) ⟨D.croot i, (pc i).root_mem⟩ x))
  have hevalExitB : ∀ (j : {x // x ∈ nonRoots}) (u : {v // v ∈ cl (D.qPar j.1)}),
      P_base.eval FreeSemigroup.of (liftExitB j ((exitProg j).reg u)) =
        treeProd hB FreeSemigroup.of u.1 (hB.treeParent r (D.croot j.1)) := fun j u ↦ by
    dsimp only [liftExitB, P_base]; rw [PrepProgram.eval_appendLeft P1 famIntra.prog]
    dsimp only [P1]; rw [PrepProgram.eval_appendRight famPref.prog famExit.prog]
    exact (famExit.eval_idx j ((exitProg j).reg u)).trans
      ((eval_mapInput_free Subtype.val (exitProg j).prog _).trans
        (by rw [(exitProg j).eval_reg u]
            exact mapInput_treeProd_subTree_anc (pc (D.qPar j.1)) u
              ⟨hB.treeParent r (D.croot j.1), hexit_mem j⟩))
  let wire (i : Fin D.numClusters) : Fin P_base.size :=
    if h : i = D.cid r then
      liftPrefB (D.cid r) ((pref (D.cid r)).reg ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
    else
      liftPrefB (D.qPar i) ((pref (D.qPar i)).reg
        ⟨hB.treeParent r (D.croot i), hexit_mem ⟨i, Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩⟩⟩)
  have hwire : ∀ i : Fin D.numClusters,
      P_base.eval FreeSemigroup.of (wire i) = D.qVal FreeSemigroup.of i := by
    intro i
    by_cases h : i = D.cid r
    · subst h
      simp only [wire, ↓reduceDIte, D.qVal_root]
      rw [hevalPrefB, D.croot_cid_root, treeProd_self]
    · simp only [wire, h, ↓reduceDIte]
      rw [D.qVal_of_ne_root FreeSemigroup.of h]
      exact hevalPrefB (D.qPar i) _
  let comp := P_base.compose top.prog wire
  let P := comp.prog
  let liftBase (t : Fin P_base.size) : Fin P.size :=
    ⟨t.1, lt_of_lt_of_le t.2 comp.size_ge⟩
  have hevalBase : ∀ t : Fin P_base.size,
      P.eval FreeSemigroup.of (liftBase t) = P_base.eval FreeSemigroup.of t :=
    fun t ↦ comp.eval_base t
  have hevalTop : ∀ (C E : Fin D.numClusters)
      (hCE : D.isTree_contractedTree.IsAncestor (D.cid r) C E),
      listProd (((top.plan C E hCE).map comp.mapIdx).map (P.eval FreeSemigroup.of))
        (map_ne_nil' _ (map_ne_nil' _ (top.plan_ne_nil C E hCE))) =
        treeProd D.isTree_contractedTree (D.qVal FreeSemigroup.of) C E := by
    intro C E hCE
    have hne_p : (top.plan C E hCE).map (top.prog.eval (D.qVal FreeSemigroup.of)) ≠ [] :=
      map_ne_nil' _ (top.plan_ne_nil C E hCE)
    have hm : ((top.plan C E hCE).map comp.mapIdx).map (P.eval FreeSemigroup.of) =
        (top.plan C E hCE).map (top.prog.eval (D.qVal FreeSemigroup.of)) := by
      rw [List.map_map]; apply List.map_congr_left; intro t _
      dsimp only [Function.comp_apply, P, comp]
      rw [P_base.eval_compose_mapIdx top.prog wire FreeSemigroup.of t]
      have hf : (fun i ↦ P_base.eval FreeSemigroup.of (wire i)) = D.qVal FreeSemigroup.of :=
        funext hwire
      rw [hf]
    rw [listProd_congr hm _ hne_p, top.correct (D.qVal FreeSemigroup.of) C E hCE]
  have hplan_ex : ∀ (u v : W) (huv : hB.IsAncestor r u v),
      ∃ (L : List (Fin P.size)) (hL : L ≠ []), L.length ≤ max k_intra (k_top + 2) ∧
        listProd (L.map (P.eval FreeSemigroup.of)) (map_ne_nil' _ hL) =
          treeProd hB FreeSemigroup.of u v := by
    intro u v huv
    by_cases hsame : D.cid u = D.cid v
    · let i := D.cid u
      have hu_c : u ∈ cl i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hv_c : v ∈ cl i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame.symm⟩
      have huv_sub : (isTree_subTree (pc i)).IsAncestor ⟨D.croot i, (pc i).root_mem⟩
          ⟨u, hu_c⟩ ⟨v, hv_c⟩ := (isAncestor_subTree_iff (pc i)).mpr huv
      let L := ((intra i).plan ⟨u, hu_c⟩ ⟨v, hv_c⟩ huv_sub).map (fun t ↦ liftBase (liftIntraB i t))
      have hL_ne : L ≠ [] := map_ne_nil' _ ((intra i).plan_ne_nil _ _ huv_sub)
      refine ⟨L, hL_ne, by
        simp only [L, List.length_map]
        exact le_trans ((intra i).plan_length_le _ _ huv_sub) (le_max_left _ _), ?_⟩
      have hne_p : ((intra i).plan ⟨u, hu_c⟩ ⟨v, hv_c⟩ huv_sub).map
          ((intra i).prog.eval FreeSemigroup.of) ≠ [] :=
        map_ne_nil' _ ((intra i).plan_ne_nil _ _ huv_sub)
      have hm : L.map (P.eval FreeSemigroup.of) =
          (((intra i).plan ⟨u, hu_c⟩ ⟨v, hv_c⟩ huv_sub).map
            ((intra i).prog.eval FreeSemigroup.of)).map
            (FreeSemigroup.lift (FreeSemigroup.of ∘ Subtype.val)) := by
        dsimp only [L]; rw [List.map_map, List.map_map]
        apply List.map_congr_left; intro t _
        dsimp only [Function.comp_apply, liftIntraB]
        rw [hevalBase, PrepProgram.eval_appendRight P1 famIntra.prog]
        exact (famIntra.eval_idx i t).trans (eval_mapInput_free Subtype.val (intra i).prog t)
      rw [listProd_congr hm _ (map_ne_nil' _ hne_p),
        listProd_map (FreeSemigroup.lift (FreeSemigroup.of ∘ Subtype.val)) hne_p,
        (intra i).correct_free _ _ huv_sub]
      exact mapInput_treeProd_subTree_anc (pc i) ⟨u, hu_c⟩ ⟨v, hv_c⟩
    · rcases D.treeProd_inter_cluster FreeSemigroup.of huv hsame with
        ⟨hch, hcid_par, _, hprod⟩ |
        ⟨D', C, hD'_ch, hC_ch, hC_anc, hcid_par, _, hprod⟩
      · have hv_ne_r : D.cid v ≠ D.cid r := hch.ne_root
        let j : {x // x ∈ nonRoots} := ⟨D.cid v, Finset.mem_erase.mpr ⟨hv_ne_r, Finset.mem_univ _⟩⟩
        have hqpar_j : D.qPar j.1 = D.cid u := (D.isChild_contracted_iff.mp hch).2
        have hu_c : u ∈ cl (D.qPar j.1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqpar_j.symm⟩
        have hv_c : v ∈ cl (D.cid v) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        let t₁ := liftBase (liftExitB j ((exitProg j).reg ⟨u, hu_c⟩))
        let t₂ := liftBase (liftPrefB (D.cid v) ((pref (D.cid v)).reg ⟨v, hv_c⟩))
        refine ⟨[t₁, t₂], List.cons_ne_nil _ _, by simp, ?_⟩
        simp only [List.map_cons, List.map_nil, listProd_cons_of_ne_nil _ (List.cons_ne_nil _ _),
          listProd_singleton]
        dsimp only [t₁, t₂]
        rw [hevalBase, hevalBase, hevalExitB j ⟨u, hu_c⟩, hevalPrefB (D.cid v) ⟨v, hv_c⟩, hprod]
      · have hD'_ne_r : D' ≠ D.cid r := hD'_ch.ne_root
        let j : {x // x ∈ nonRoots} := ⟨D', Finset.mem_erase.mpr ⟨hD'_ne_r, Finset.mem_univ _⟩⟩
        have hqpar_j : D.qPar j.1 = D.cid u := (D.isChild_contracted_iff.mp hD'_ch).2
        have hu_c : u ∈ cl (D.qPar j.1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqpar_j.symm⟩
        have hv_c : v ∈ cl (D.cid v) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        let t₁ := liftBase (liftExitB j ((exitProg j).reg ⟨u, hu_c⟩))
        let mid := (top.plan C (D.cid v) hC_anc).map comp.mapIdx
        let t₂ := liftBase (liftPrefB (D.cid v) ((pref (D.cid v)).reg ⟨v, hv_c⟩))
        let L := t₁ :: mid ++ [t₂]
        have hmid_ne : mid.map (P.eval FreeSemigroup.of) ≠ [] :=
          map_ne_nil' _ (map_ne_nil' _ (top.plan_ne_nil C (D.cid v) hC_anc))
        refine ⟨L, List.cons_ne_nil _ _, by
          simp only [L, List.length_cons, List.length_append, List.length_nil, mid, List.length_map]
          have := top.plan_length_le C (D.cid v) hC_anc
          omega, ?_⟩
        have hL_map : L.map (P.eval FreeSemigroup.of) =
            (P.eval FreeSemigroup.of t₁ :: mid.map (P.eval FreeSemigroup.of)) ++
              [P.eval FreeSemigroup.of t₂] := by
          simp [L]
        rw [listProd_congr hL_map _ (by simp),
          listProd_append (List.cons_ne_nil _ _) (List.cons_ne_nil _ _),
          listProd_cons_of_ne_nil _ hmid_ne, listProd_singleton]
        dsimp only [t₁, t₂, mid]
        rw [hevalBase, hevalBase, hevalExitB j ⟨u, hu_c⟩, hevalTop C (D.cid v) hC_anc,
          hevalPrefB (D.cid v) ⟨v, hv_c⟩, hprod]
  have hsum_cl : ∑ i : Fin D.numClusters, (cl i).card = Fintype.card W := by
    have hdisj : ((Finset.univ : Finset (Fin D.numClusters)) :
        Set (Fin D.numClusters)).PairwiseDisjoint cl := by
      intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro v hva hvb
      exact hab ((Finset.mem_filter.mp hva).2.symm.trans (Finset.mem_filter.mp hvb).2)
    have hunion : (Finset.univ : Finset (Fin D.numClusters)).biUnion cl = Finset.univ := by
      ext v; simp [cl]
    rw [← Finset.card_biUnion hdisj, hunion, Finset.card_univ]
  have hpref_sz : famPref.prog.size ≤ 2 * Fintype.card W := by
    rw [famPref.size_eq]
    calc ∑ i : Fin D.numClusters, (pref i).prog.size
        ≤ ∑ i : Fin D.numClusters, 2 * (cl i).card :=
          Finset.sum_le_sum fun i _ ↦ by simpa [Fintype.card_coe] using (pref i).size_le
      _ = 2 * ∑ i : Fin D.numClusters, (cl i).card := (Finset.mul_sum _ _ _).symm
      _ = 2 * Fintype.card W := by rw [hsum_cl]
  have hexit_sz : famExit.prog.size ≤ 4 * Fintype.card W := by
    rw [famExit.size_eq]
    have hcard_nr : Fintype.card {x // x ∈ nonRoots} = D.numClusters - 1 := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
    have hs2 : s ≤ 2 * ((s + 1) / 2) := by omega
    calc ∑ j : {x // x ∈ nonRoots}, (exitProg j).prog.size
        ≤ ∑ _j : {x // x ∈ nonRoots}, (2 * s) := by
          apply Finset.sum_le_sum; intro j _
          have h1 : (exitProg j).prog.size ≤ 2 * (cl (D.qPar j.1)).card := by
            simpa [Fintype.card_coe] using (exitProg j).size_le
          have h2 : (cl (D.qPar j.1)).card ≤ s := D.cluster_card_le (D.qPar j.1)
          omega
      _ = (D.numClusters - 1) * (2 * s) := by
          rw [Finset.sum_const, Finset.card_univ, hcard_nr, smul_eq_mul]
      _ ≤ (D.numClusters - 1) * (4 * ((s + 1) / 2)) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 4 * ((D.numClusters - 1) * ((s + 1) / 2)) := by ring
      _ ≤ 4 * Fintype.card W := Nat.mul_le_mul_left 4 (by have := D.count_bound; omega)
  refine
    ⟨{ prog := P
       plan := fun u v huv ↦ (hplan_ex u v huv).choose
       plan_ne_nil := fun u v huv ↦ (hplan_ex u v huv).choose_spec.choose
       plan_length_le := fun u v huv ↦ (hplan_ex u v huv).choose_spec.choose_spec.1
       correct_free := fun u v huv ↦ (hplan_ex u v huv).choose_spec.choose_spec.2 },
     ?_⟩
  have hcomp_sz : P.size ≤ P_base.size + top.prog.size := comp.size_le
  have hbase_sz : P_base.size = famPref.prog.size + famExit.prog.size + famIntra.prog.size := rfl
  have hintra_sz : famIntra.prog.size = ∑ i : Fin D.numClusters, (intra i).prog.size :=
    famIntra.size_eq
  change P.size ≤ _
  omega

/-! ### Growth Helpers for `λ` and `α` under Tree Binarization and 2-Level Cluster Drops -/

private theorem thirtyTwo_mul_clog_le_of_gt_1024 {M : ℕ} (hM : 1024 < M) :
    32 * Nat.clog 2 M ≤ M := by
  set c := Nat.clog 2 M
  have hc11 : 11 ≤ c := by
    by_contra hlt
    have hle := (Nat.clog_le_iff_le_pow (by decide)).mp (show c ≤ 10 by omega)
    omega
  have hprev : 2 ^ (c - 1) < M := by
    by_contra hle; push Not at hle
    have hcl : Nat.clog 2 M ≤ c - 1 := (Nat.clog_le_iff_le_pow (by decide)).mpr hle
    have hceq : Nat.clog 2 M = c := rfl
    omega
  have h32 : ∀ t : ℕ, 11 ≤ t → 32 * t ≤ 2 ^ (t - 1) := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases h11 : t < 11
      · have : t = 10 := by omega
        subst this; decide
      · have hih := ih (by omega)
        have hpow : 2 ^ (t + 1 - 1) = 2 * 2 ^ (t - 1) := by
          have : t + 1 - 1 = (t - 1) + 1 := by omega
          rw [this, pow_succ']
        omega
  exact le_trans (h32 c hc11) hprev.le

private theorem lambda_pos_of_three_le {k n : ℕ} (hn : 3 ≤ n) : 1 ≤ lambda k n := by
  by_contra h0
  rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
  · have hle := (lambda_even_le_iff i n 0).mp (by omega)
    cases i with
    | zero => rw [ackA_zero] at hle; omega
    | succ j => rw [ackA_succ_zero] at hle; omega
  · have hle := (lambda_odd_le_iff i n 0).mp (by omega)
    cases i with
    | zero => rw [ackB_zero] at hle; omega
    | succ j => rw [ackB_succ_zero] at hle; omega

private theorem two_mul_ackA_le_succ {i : ℕ} (hi : 1 ≤ i) (j : ℕ) :
    2 * ackA i j ≤ ackA i (j + 1) := by
  cases i with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      rw [ackA_one, ackA_one, pow_succ']
    | succ m' =>
      rw [ackA_succ_succ]
      calc 2 * ackA (m' + 2) j = ackA 0 (ackA (m' + 2) j) := rfl
        _ ≤ ackA (m' + 1) (ackA (m' + 2) j) := ackA_mono_left _ (Nat.zero_le _)

private theorem two_mul_ackB_le_succ {i : ℕ} (hi : 1 ≤ i) (j : ℕ) :
    2 * ackB i j ≤ ackB i (j + 1) := by
  cases i with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      rw [ackB_one, ackB_one]
      have h1 : 2 ^ j + 1 ≤ 2 ^ (j + 1) := by
        rw [pow_succ']
        have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
        omega
      calc 2 * 2 ^ (2 ^ j) = 2 ^ (2 ^ j + 1) := (pow_succ' 2 _).symm
        _ ≤ 2 ^ (2 ^ (j + 1)) := Nat.pow_le_pow_right (by decide) h1
    | succ m' =>
      rw [ackB_succ_succ]
      have hle : ackA 0 (ackB (m' + 2) j) ≤ ackB (m' + 1) (ackB (m' + 2) j) :=
        (ackA_mono_left _ (show 0 ≤ m' + 1 by omega)).trans (ackA_le_ackB (by omega) _)
      exact hle

/-- Doubling the argument increases `λ(k, ·)` by at most `1` for every `k ≥ 2`. -/
theorem lambda_two_mul_le_add_one {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    lambda k (2 * n) ≤ lambda k n + 1 := by
  rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
  · rw [lambda_even_le_iff]
    exact le_trans (Nat.mul_le_mul_left 2 ((lambda_even_le_iff i n _).mp le_rfl))
      (two_mul_ackA_le_succ (by omega) _)
  · rw [lambda_odd_le_iff]
    exact le_trans (Nat.mul_le_mul_left 2 ((lambda_odd_le_iff i n _).mp le_rfl))
      (two_mul_ackB_le_succ (by omega) _)

/-- Doubling the argument increases `α(·)` by at most `1`. -/
theorem alpha_two_mul_le_add_one (n : ℕ) : alpha (2 * n) ≤ alpha n + 1 := by
  rw [alpha_le_iff]
  by_cases ha : alpha n = 0
  · have hn : n = 0 := by
      have hle := (alpha_le_iff n 0).mp (by omega)
      rw [ackA_zero] at hle
      omega
    subst hn; simp
  · calc 2 * n ≤ 2 * ackA (alpha n) (alpha n) := Nat.mul_le_mul_left 2 (le_ackA_alpha n)
      _ ≤ ackA (alpha n) (alpha n + 1) := two_mul_ackA_le_succ (by omega) (alpha n)
      _ ≤ ackA (alpha n + 1) (alpha n + 1) := ackA_mono_left _ (Nat.le_succ _)

private theorem four_mul_alpha_sq_le {M : ℕ} (hM : 64 ≤ M) :
    4 * (alpha M) ^ 2 ≤ M := by
  by_cases hsmall : M ≤ 65536
  · have h3 : alpha M ≤ 3 := by
      rw [alpha_le_iff]
      have h65536 : 65536 ≤ ackA 3 3 := by
        have h32 : 4 ≤ ackA 3 2 := by
          rw [ackA_succ_succ, ackA_succ_succ, ackA_succ_zero]
          have h21 : ackA 2 1 = 2 := by rw [ackA_two]; decide
          have h22 : ackA 2 2 = 4 := by rw [ackA_two]; decide
          rw [h21, h22]
        rw [ackA_succ_succ]
        calc 65536 = ackA 2 4 := by rw [ackA_two]; decide
          _ ≤ ackA 2 (ackA 3 2) := ackA_mono_right 2 h32
      omega
    nlinarith
  · have ha_le : alpha M ≤ Nat.clog 2 M := by
      rw [← lambda_two, alpha_le_iff]
      have h1 : M ≤ ackA 1 (lambda 2 M) := (lambda_even_le_iff 1 M _).mp le_rfl
      have hc1 : 1 ≤ lambda 2 M := by
        rw [lambda_two]
        by_contra h0
        have := (Nat.clog_le_iff_le_pow (by decide)).mp (show Nat.clog 2 M ≤ 0 by omega)
        omega
      exact h1.trans (ackA_mono_left _ hc1)
    set c := Nat.clog 2 M
    have hc17 : 17 ≤ c := by
      by_contra hlt
      have hle := (Nat.clog_le_iff_le_pow (by decide)).mp (show c ≤ 16 by omega)
      omega
    have hprev : 2 ^ (c - 1) < M := by
      by_contra hle; push Not at hle
      have hcl : Nat.clog 2 M ≤ c - 1 := (Nat.clog_le_iff_le_pow (by decide)).mpr hle
      have hceq : Nat.clog 2 M = c := rfl
      omega
    have h4sq : ∀ t : ℕ, 17 ≤ t → 4 * t ^ 2 ≤ 2 ^ (t - 1) := by
      intro t ht
      induction t with
      | zero => omega
      | succ t ih =>
        by_cases h17 : t < 17
        · have : t = 16 := by omega
          subst this; decide
        · have hih := ih (by omega)
          have hpow : 2 ^ (t + 1 - 1) = 2 * 2 ^ (t - 1) := by
            have : t + 1 - 1 = (t - 1) + 1 := by omega
            rw [this, pow_succ']
          nlinarith
    have hsq : (alpha M) ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left ha_le 2
    have hbound := h4sq c hc17
    nlinarith

/-! ### General `k`-Step Ancestor & `2k`-Step Tree Product Schemes (`main.tex`, lines 845–974) -/

private noncomputable def ancBinSchemeKAux :
    ∀ (k : ℕ), 2 ≤ k →
      ∀ (M : ℕ) (W : Type) [Fintype W] [DecidableEq W]
        (B : SimpleGraph W) (hB : B.IsTree) (r : W),
        Fintype.card W = M → IsBinaryTree hB r →
        { A : AncTreeQueryScheme B hB r k //
          A.prog.size ≤ 2048 * k * M * lambda k M + 2048 * M } :=
  WellFounded.fix
    (C := fun k ↦ 2 ≤ k →
      ∀ (M : ℕ) (W : Type) [Fintype W] [DecidableEq W]
        (B : SimpleGraph W) (hB : B.IsTree) (r : W),
        Fintype.card W = M → IsBinaryTree hB r →
        { A : AncTreeQueryScheme B hB r k //
          A.prog.size ≤ 2048 * k * M * lambda k M + 2048 * M })
    Nat.lt_wfRel.wf
    (fun k ihk hk ↦ by
      if hk2 : k = 2 then
        intro M W _ _ B hB r hcard _
        subst hk2
        let S2 := ancScheme_of_treeScheme (treeSchemeTwo hB) r
        refine ⟨S2, ?_⟩
        have hsz := treeSchemeTwo_size_le hB
        rw [hcard, ← lambda_two M] at hsz
        dsimp only [S2]
        rw [ancScheme_of_treeScheme_prog]
        nlinarith
      else if hk3 : k = 3 then
        intro M W _ _ B hB r hcard _
        subst hk3
        let S3 := ancScheme_of_treeScheme (treeSchemeThree hB) r
        refine ⟨S3, ?_⟩
        have hsz := treeSchemeThree_size_le hB
        rw [hcard, ← lambda_three M] at hsz
        dsimp only [S3]
        rw [ancScheme_of_treeScheme_prog]
        nlinarith
      else
        have hk4 : 4 ≤ k := by omega
        have hklt : k - 2 < k := by omega
        -- Lifting `k - 2` scheme from binary trees to ANY rooted tree via Stage 1 binarization.
        have htop_gen : ∀ (U : Type) [Fintype U] [DecidableEq U]
            (G : SimpleGraph U) (hG : G.IsTree) (rG : U),
            { A : AncTreeQueryScheme G hG rG (k - 2) //
              A.prog.size ≤
                4096 * (k - 2) * Fintype.card U * (lambda (k - 2) (Fintype.card U) + 1) +
                4096 * Fintype.card U } := by
          intro U _ _ G hG rG
          let binA := ihk (k - 2) hklt (by omega) (Fintype.card (BinVert hG rG))
            (BinVert hG rG) (binTree hG rG) (isTree_binTree hG rG) (binEmbed hG rG rG)
            rfl (isBinary_binTree hG rG)
          let lifted := ancScheme_of_binScheme binA.1
          refine ⟨lifted.1, ?_⟩
          have hcardB : Fintype.card (BinVert hG rG) ≤ 2 * Fintype.card U :=
            (card_binVert_le hG rG).trans (Nat.sub_le _ _)
          have hlamB : lambda (k - 2) (Fintype.card (BinVert hG rG)) ≤
              lambda (k - 2) (Fintype.card U) + 1 :=
            (lambda_mono_right (k - 2) hcardB).trans (lambda_two_mul_le_add_one (by omega) _)
          have h1 := lifted.2.trans binA.2
          have hmul : Fintype.card (BinVert hG rG) *
              lambda (k - 2) (Fintype.card (BinVert hG rG)) ≤
              (2 * Fintype.card U) * (lambda (k - 2) (Fintype.card U) + 1) :=
            Nat.mul_le_mul hcardB hlamB
          nlinarith
        -- Two-level cluster decomposition with cluster size `s = 64 * λ(k - 2, |W|)`.
        exact WellFounded.fix
          (C := fun M ↦ ∀ (W : Type) [Fintype W] [DecidableEq W]
            (B : SimpleGraph W) (hB : B.IsTree) (r : W),
            Fintype.card W = M → IsBinaryTree hB r →
            { A : AncTreeQueryScheme B hB r k //
              A.prog.size ≤ 2048 * k * M * lambda k M + 2048 * M })
          Nat.lt_wfRel.wf
          (fun M ihM W _ _ B hB r hcard hbin ↦ by
            subst hcard
            let M := Fintype.card W
            if hM1024 : M ≤ 1024 then
              let A1 := ancTreeSchemeOne hB r
              exact ⟨{ prog := A1.prog
                       plan := A1.plan
                       plan_ne_nil := A1.plan_ne_nil
                       plan_length_le := fun u v h ↦ (A1.plan_length_le u v h).trans (by omega)
                       correct_free := A1.correct_free },
                     by
                      have hsz := ancTreeSchemeOne_size_le hB r
                      change A1.prog.size ≤ 2048 * k * M * lambda k M + 2048 * M
                      change A1.prog.size ≤ 2 * M ^ 2 at hsz
                      have h1 : 2 * M ^ 2 ≤ 2048 * M := by nlinarith
                      omega⟩
            else
              -- One-level decomposition with `s = 64 * λ(k - 2, |X|)` for `|X| > 1024`.
              have hone_level : ∀ (X : Type) [Fintype X] [DecidableEq X]
                  (GX : SimpleGraph X) (hGX : GX.IsTree) (rX : X),
                  1024 < Fintype.card X → IsBinaryTree hGX rX →
                  ∀ (D : TreeClusterDecomp hGX rX (64 * lambda (k - 2) (Fintype.card X)))
                    (intra : ∀ i : Fin D.numClusters,
                      AncTreeQueryScheme (subTree (D.parentClosed_cluster i))
                        (isTree_subTree (D.parentClosed_cluster i))
                        ⟨D.croot i, (D.parentClosed_cluster i).root_mem⟩ k),
                    { A : AncTreeQueryScheme GX hGX rX k //
                      A.prog.size ≤ (∑ i, (intra i).prog.size) + 640 * k * Fintype.card X } := by
                intro X _ _ GX hGX rX hXgt _ D intra
                let lamX := lambda (k - 2) (Fintype.card X)
                have hlamX_pos : 1 ≤ lamX := lambda_pos_of_three_le (by omega)
                let top := htop_gen (Fin D.numClusters) D.contractedTree
                  D.isTree_contractedTree (D.cid rX)
                let C := clusterDecompCombine D intra top.1
                refine ⟨{ prog := C.1.prog
                          plan := C.1.plan
                          plan_ne_nil := C.1.plan_ne_nil
                          plan_length_le := fun u v h ↦
                            (C.1.plan_length_le u v h).trans (by omega)
                          correct_free := C.1.correct_free }, ?_⟩
                have hcb : (D.numClusters - 1) * (32 * lamX) + 1 ≤ Fintype.card X := by
                  have h := D.count_bound
                  have hdiv : (64 * lamX + 1) / 2 = 32 * lamX := by omega
                  rwa [hdiv] at h
                have hclogX : 32 * Nat.clog 2 (Fintype.card X) ≤ Fintype.card X :=
                  thirtyTwo_mul_clog_le_of_gt_1024 hXgt
                have hlamX_le : 32 * lamX ≤ Fintype.card X :=
                  le_trans (Nat.mul_le_mul_left 32 (lambda_le_clog_two (by omega) _)) hclogX
                have hm_pos := D.numClusters_pos
                have hm_le_X : D.numClusters ≤ Fintype.card X := by
                  have h1 : D.numClusters - 1 ≤ (D.numClusters - 1) * (32 * lamX) :=
                    Nat.le_mul_of_pos_right _ (by omega)
                  omega
                have hm_small : 16 * D.numClusters ≤ Fintype.card X := by
                  have h1 : 32 * (D.numClusters - 1) ≤ (D.numClusters - 1) * (32 * lamX) := by
                    calc 32 * (D.numClusters - 1) = (D.numClusters - 1) * 32 := mul_comm _ _
                      _ ≤ (D.numClusters - 1) * (32 * lamX) :=
                        Nat.mul_le_mul_left _ (by omega)
                  omega
                have hm_lam : D.numClusters * (lambda (k - 2) D.numClusters + 1) ≤
                    Fintype.card X / 8 + 1 := by
                  have hlam_m : lambda (k - 2) D.numClusters ≤ lamX :=
                    lambda_mono_right (k - 2) hm_le_X
                  have hprod0 : 32 * ((D.numClusters - 1) * lamX) ≤ Fintype.card X := by linarith
                  have hprod1 : (D.numClusters - 1) * lamX ≤ Fintype.card X / 32 := by omega
                  have hprod2 : D.numClusters * (lambda (k - 2) D.numClusters + 1) ≤
                      2 * ((D.numClusters - 1) * lamX + lamX) := by
                    have hle1 : lambda (k - 2) D.numClusters + 1 ≤ 2 * lamX := by omega
                    have hm_eq : D.numClusters = (D.numClusters - 1) + 1 := by omega
                    calc D.numClusters * (lambda (k - 2) D.numClusters + 1)
                        ≤ D.numClusters * (2 * lamX) := Nat.mul_le_mul_left _ hle1
                      _ = 2 * (D.numClusters * lamX) := by ring
                      _ = 2 * ((D.numClusters - 1) * lamX + lamX) := by
                          conv_lhs => rw [hm_eq]
                          ring
                  omega
                have htop_sz : top.1.prog.size ≤
                    4096 * (k - 2) * D.numClusters * (lambda (k - 2) D.numClusters + 1) +
                      4096 * D.numClusters := by
                  simpa [Fintype.card_fin] using top.2
                have htop_bound :
                    6 * Fintype.card X + top.1.prog.size ≤ 640 * k * Fintype.card X := by
                  have h1 : 4096 * (k - 2) * D.numClusters * (lambda (k - 2) D.numClusters + 1) ≤
                      (k - 2) * (512 * Fintype.card X + 4096) := by
                    have h3 : 4096 * (Fintype.card X / 8 + 1) ≤ 512 * Fintype.card X + 4096 := by
                      omega
                    calc 4096 * (k - 2) * D.numClusters * (lambda (k - 2) D.numClusters + 1)
                        = (k - 2) * (4096 * (D.numClusters *
                            (lambda (k - 2) D.numClusters + 1))) := by ring
                      _ ≤ (k - 2) * (4096 * (Fintype.card X / 8 + 1)) :=
                          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4096 hm_lam)
                      _ ≤ (k - 2) * (512 * Fintype.card X + 4096) := Nat.mul_le_mul_left _ h3
                  have h2 : 4096 * D.numClusters ≤ 256 * Fintype.card X := by omega
                  have h4 : 4096 * (k - 2) ≤ 4 * (k - 2) * Fintype.card X := by nlinarith
                  have h5 : (k - 2) * (512 * Fintype.card X + 4096) ≤
                      516 * (k - 2) * Fintype.card X := by nlinarith
                  have hk_sub : k - 2 + 2 = k := by omega
                  nlinarith
                have hC := C.2
                change C.1.prog.size ≤ _
                omega
              let lamM := lambda (k - 2) M
              have hMgt : 1024 < M := by omega
              have hlamM_pos : 1 ≤ lamM := lambda_pos_of_three_le (by omega)
              have hsM_pos : 1 ≤ 64 * lamM := by omega
              -- Base regime `M ≤ 2^17 = 131072`: `treeSchemeTwo` has 2 ≤ k steps and
              -- size `≤ 4 * M * 17 + 2 * M = 70 * M ≤ 2048 * M`.
              if hM_small : M ≤ 131072 then
                let S2 := ancScheme_of_treeScheme (treeSchemeTwo hB) r
                exact ⟨{ prog := S2.prog
                         plan := S2.plan
                         plan_ne_nil := S2.plan_ne_nil
                         plan_length_le := fun u v h ↦ (S2.plan_length_le u v h).trans (by omega)
                         correct_free := S2.correct_free },
                       by
                        have hsz := treeSchemeTwo_size_le hB
                        have hcl : Nat.clog 2 M ≤ 17 :=
                          (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
                        change S2.prog.size ≤ 2048 * k * M * lambda k M + 2048 * M
                        dsimp only [S2]
                        rw [ancScheme_of_treeScheme_prog]
                        change (treeSchemeTwo hB).prog.size ≤ 4 * M * Nat.clog 2 M + 2 * M at hsz
                        have h1 : 4 * M * Nat.clog 2 M + 2 * M ≤ 70 * M := by nlinarith
                        omega⟩
              else if hlam_small : lamM < 2048 then
                -- `s = 64 * lamM < 131072 < M`: inside each cluster use `treeSchemeTwo`.
                let D1 := buildClusterDecomp hbin (s := 64 * lamM) hsM_pos
                let intra1 (i : Fin D1.numClusters) :
                    AncTreeQueryScheme (subTree (D1.parentClosed_cluster i))
                      (isTree_subTree (D1.parentClosed_cluster i))
                      ⟨D1.croot i, (D1.parentClosed_cluster i).root_mem⟩ k :=
                  let S2 := ancScheme_of_treeScheme
                    (treeSchemeTwo (isTree_subTree (D1.parentClosed_cluster i)))
                    ⟨D1.croot i, (D1.parentClosed_cluster i).root_mem⟩
                  { prog := S2.prog
                    plan := S2.plan
                    plan_ne_nil := S2.plan_ne_nil
                    plan_length_le := fun u v h ↦ (S2.plan_length_le u v h).trans (by omega)
                    correct_free := S2.correct_free }
                let res := hone_level W B hB r (by omega) hbin D1 intra1
                refine ⟨res.1, ?_⟩
                have hsum_cl : ∑ i : Fin D1.numClusters,
                    (Finset.univ.filter fun v : W ↦ D1.cid v = i).card = M := by
                  have hdisj : ((Finset.univ : Finset (Fin D1.numClusters)) :
                      Set (Fin D1.numClusters)).PairwiseDisjoint
                      (fun i ↦ Finset.univ.filter fun v : W ↦ D1.cid v = i) := by
                    intro a _ b _ hab
                    rw [Function.onFun, Finset.disjoint_left]
                    intro v hva hvb
                    exact hab ((Finset.mem_filter.mp hva).2.symm.trans (Finset.mem_filter.mp hvb).2)
                  have hunion : (Finset.univ : Finset (Fin D1.numClusters)).biUnion
                      (fun i ↦ Finset.univ.filter fun v : W ↦ D1.cid v = i) = Finset.univ := by
                    ext v; simp
                  rw [← Finset.card_biUnion hdisj, hunion, Finset.card_univ]
                have hintra_sum : (∑ i : Fin D1.numClusters, (intra1 i).prog.size) ≤ 70 * M := by
                  calc ∑ i : Fin D1.numClusters, (intra1 i).prog.size
                      ≤ ∑ i : Fin D1.numClusters,
                          70 * (Finset.univ.filter fun v : W ↦ D1.cid v = i).card := by
                        apply Finset.sum_le_sum; intro i _
                        have hsz := treeSchemeTwo_size_le
                          (isTree_subTree (D1.parentClosed_cluster i))
                        rw [Fintype.card_coe] at hsz
                        have hci_le : (Finset.univ.filter fun v : W ↦ D1.cid v = i).card ≤ 131072 :=
                          (D1.cluster_card_le i).trans (by omega)
                        have hcl : Nat.clog 2
                            (Finset.univ.filter fun v : W ↦ D1.cid v = i).card ≤ 17 :=
                          (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
                        dsimp only [intra1]
                        rw [ancScheme_of_treeScheme_prog]
                        nlinarith
                    _ = 70 * ∑ i : Fin D1.numClusters,
                          (Finset.univ.filter fun v : W ↦ D1.cid v = i).card :=
                        (Finset.mul_sum _ _ _).symm
                    _ = 70 * M := by rw [hsum_cl]
                have hres := res.2
                have hlam_pos : 1 ≤ lambda k M := lambda_pos_of_three_le (by omega)
                change res.1.prog.size ≤ 2048 * k * M * lambda k M + 2048 * M
                change res.1.prog.size ≤
                  (∑ i : Fin D1.numClusters, (intra1 i).prog.size) + 640 * k * M at hres
                have h1 : 2048 * k * M ≤ 2048 * k * M * lambda k M :=
                  Nat.le_mul_of_pos_right _ hlam_pos
                have h2 : 640 * k * M ≤ 2048 * k * M := by nlinarith
                omega
              else
                -- `M > 131072` and `2048 ≤ lamM`: 2-level cluster drop!
                have hlamM_ge : 2048 ≤ lamM := by omega
                have h64_drop : 64 * Nat.clog 2 (64 * lamM) ≤ lamM := by
                  have hpow : ∀ q : ℕ, 32 ≤ q → 64 * (64 * q + 63) ≤ 2 ^ q := by
                    intro q hq
                    induction q with
                    | zero => omega
                    | succ q ih =>
                      by_cases h32 : q < 32
                      · have : q = 31 := by omega
                        subst this; decide
                      · have hih := ih (by omega)
                        rw [pow_succ']; omega
                  have hq : 32 ≤ lamM / 64 := by omega
                  have h64y : 64 * lamM ≤ 2 ^ (lamM / 64) := by
                    have := hpow (lamM / 64) hq; omega
                  have hcl : Nat.clog 2 (64 * lamM) ≤ lamM / 64 :=
                    (Nat.clog_le_iff_le_pow (by decide)).mpr h64y
                  omega
                have hlam_drop : lambda k lamM + 1 ≤ lambda k M :=
                  lambda_step_add_one_le (k := k) (n := M) (by omega) (by omega)
                have hlamM_lt_M : lamM < M := lambda_lt_self (by omega) (by omega)
                let D1 := buildClusterDecomp hbin (s := 64 * lamM) hsM_pos
                let buildL1 (i : Fin D1.numClusters) :
                    { A : AncTreeQueryScheme (subTree (D1.parentClosed_cluster i))
                        (isTree_subTree (D1.parentClosed_cluster i))
                        ⟨D1.croot i, (D1.parentClosed_cluster i).root_mem⟩ k //
                      A.prog.size ≤
                        2048 * k * (Finset.univ.filter fun v : W ↦ D1.cid v = i).card *
                          (lambda k M - 1) +
                        640 * k * (Finset.univ.filter fun v : W ↦ D1.cid v = i).card +
                        2048 * (Finset.univ.filter fun v : W ↦ D1.cid v = i).card } := by
                  let Ci := Finset.univ.filter fun v : W ↦ D1.cid v = i
                  let Wi := {x : W // x ∈ Ci}
                  let hPCi := D1.parentClosed_cluster i
                  let hbi := isBinary_subTree hPCi hbin
                  if hCi_small : Ci.card ≤ 131072 then
                    let S2 := ancScheme_of_treeScheme (treeSchemeTwo (isTree_subTree hPCi))
                      ⟨D1.croot i, hPCi.root_mem⟩
                    exact ⟨{ prog := S2.prog
                             plan := S2.plan
                             plan_ne_nil := S2.plan_ne_nil
                             plan_length_le := fun u v h ↦
                               (S2.plan_length_le u v h).trans (by omega)
                             correct_free := S2.correct_free },
                           by
                            have hsz := treeSchemeTwo_size_le (isTree_subTree hPCi)
                            rw [Fintype.card_coe] at hsz
                            have hcl : Nat.clog 2 Ci.card ≤ 17 :=
                              (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
                            change S2.prog.size ≤ _
                            dsimp only [S2]
                            rw [ancScheme_of_treeScheme_prog]
                            have h1 : 4 * Ci.card * Nat.clog 2 Ci.card + 2 * Ci.card ≤
                                70 * Ci.card := by nlinarith
                            dsimp only [Ci] at h1
                            omega⟩
                  else
                    have hCi_gt : 1024 < Fintype.card Wi := by rw [Fintype.card_coe]; omega
                    let lamCi := lambda (k - 2) (Fintype.card Wi)
                    have hlamCi_pos : 1 ≤ lamCi := lambda_pos_of_three_le (by omega)
                    have hCi_le_s1 : Fintype.card Wi ≤ 64 * lamM := by
                      rw [Fintype.card_coe]; exact D1.cluster_card_le i
                    have hs2_le_lamM : 64 * lamCi ≤ lamM := by
                      calc 64 * lamCi ≤ 64 * Nat.clog 2 (Fintype.card Wi) :=
                            Nat.mul_le_mul_left 64 (lambda_le_clog_two (by omega) _)
                        _ ≤ 64 * Nat.clog 2 (64 * lamM) :=
                            Nat.mul_le_mul_left 64 (Nat.clog_mono_right 2 hCi_le_s1)
                        _ ≤ lamM := h64_drop
                    let D2 := buildClusterDecomp hbi (s := 64 * lamCi) (by omega)
                    have hD2_le : ∀ j : Fin D2.numClusters,
                        (Finset.univ.filter fun x : Wi ↦ D2.cid x = j).card ≤ 64 * lamCi :=
                      fun j ↦ D2.cluster_card_le j
                    let recL2 (j : Fin D2.numClusters) :=
                      ihM (Finset.univ.filter fun x : Wi ↦ D2.cid x = j).card
                        (show (Finset.univ.filter fun x : Wi ↦ D2.cid x = j).card < M by
                          have h1 := hD2_le j; omega)
                        {x : Wi // x ∈ Finset.univ.filter fun y : Wi ↦ D2.cid y = j}
                        (subTree (D2.parentClosed_cluster j))
                        (isTree_subTree (D2.parentClosed_cluster j))
                        ⟨D2.croot j, (D2.parentClosed_cluster j).root_mem⟩
                        (Fintype.card_coe _)
                        (isBinary_subTree (D2.parentClosed_cluster j) hbi)
                    let res2 := hone_level Wi (subTree hPCi) (isTree_subTree hPCi)
                      ⟨D1.croot i, hPCi.root_mem⟩ hCi_gt hbi D2 (fun j ↦ (recL2 j).1)
                    refine ⟨res2.1, ?_⟩
                    have hsum_c2 : ∑ j : Fin D2.numClusters,
                        (Finset.univ.filter fun x : Wi ↦ D2.cid x = j).card = Ci.card := by
                      have hdisj : ((Finset.univ : Finset (Fin D2.numClusters)) :
                          Set (Fin D2.numClusters)).PairwiseDisjoint
                          (fun j ↦ Finset.univ.filter fun x : Wi ↦ D2.cid x = j) := by
                        intro a _ b _ hab
                        rw [Function.onFun, Finset.disjoint_left]
                        intro x hxa hxb
                        exact hab ((Finset.mem_filter.mp hxa).2.symm.trans
                          (Finset.mem_filter.mp hxb).2)
                      have hunion : (Finset.univ : Finset (Fin D2.numClusters)).biUnion
                          (fun j ↦ Finset.univ.filter fun x : Wi ↦ D2.cid x = j) = Finset.univ := by
                        ext x; simp
                      rw [← Finset.card_biUnion hdisj, hunion, Finset.card_univ, Fintype.card_coe]
                    have hsum_rec2 : (∑ j : Fin D2.numClusters, (recL2 j).1.prog.size) ≤
                        2048 * k * Ci.card * (lambda k M - 1) + 2048 * Ci.card := by
                      calc ∑ j : Fin D2.numClusters, (recL2 j).1.prog.size
                          ≤ ∑ j : Fin D2.numClusters,
                              (2048 * k * (Finset.univ.filter fun x : Wi ↦ D2.cid x = j).card *
                                (lambda k M - 1) +
                               2048 * (Finset.univ.filter fun x : Wi ↦ D2.cid x = j).card) := by
                            apply Finset.sum_le_sum; intro j _
                            have h1 := (recL2 j).2
                            have hcj_le : (Finset.univ.filter fun x : Wi ↦ D2.cid x = j).card ≤
                                lamM := (hD2_le j).trans hs2_le_lamM
                            have hlj : lambda k
                                (Finset.univ.filter fun x : Wi ↦ D2.cid x = j).card ≤
                                lambda k M - 1 := by
                              have := lambda_mono_right k hcj_le; omega
                            have hmul := Nat.mul_le_mul_left
                              (2048 * k * (Finset.univ.filter fun x : Wi ↦ D2.cid x = j).card) hlj
                            omega
                        _ = (∑ j : Fin D2.numClusters,
                              (Finset.univ.filter fun x : Wi ↦ D2.cid x = j).card) *
                              (2048 * k * (lambda k M - 1) + 2048) := by
                            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
                        _ = Ci.card * (2048 * k * (lambda k M - 1) + 2048) := by rw [hsum_c2]
                        _ = 2048 * k * Ci.card * (lambda k M - 1) + 2048 * Ci.card := by ring
                    have hres2 := res2.2
                    have hcard_Wi : Fintype.card Wi = Ci.card := Fintype.card_coe Ci
                    have h640 : 640 * k * Fintype.card Wi = 640 * k * Ci.card := by rw [hcard_Wi]
                    dsimp only [Ci] at hsum_rec2 h640
                    omega
                let res1 := hone_level W B hB r (by omega) hbin D1 (fun i ↦ (buildL1 i).1)
                refine ⟨res1.1, ?_⟩
                have hsum_cl : ∑ i : Fin D1.numClusters,
                    (Finset.univ.filter fun v : W ↦ D1.cid v = i).card = M := by
                  have hdisj : ((Finset.univ : Finset (Fin D1.numClusters)) :
                      Set (Fin D1.numClusters)).PairwiseDisjoint
                      (fun i ↦ Finset.univ.filter fun v : W ↦ D1.cid v = i) := by
                    intro a _ b _ hab
                    rw [Function.onFun, Finset.disjoint_left]
                    intro v hva hvb
                    exact hab ((Finset.mem_filter.mp hva).2.symm.trans (Finset.mem_filter.mp hvb).2)
                  have hunion : (Finset.univ : Finset (Fin D1.numClusters)).biUnion
                      (fun i ↦ Finset.univ.filter fun v : W ↦ D1.cid v = i) = Finset.univ := by
                    ext v; simp
                  rw [← Finset.card_biUnion hdisj, hunion, Finset.card_univ]
                have hsum_L1 : (∑ i : Fin D1.numClusters, (buildL1 i).1.prog.size) ≤
                    2048 * k * M * (lambda k M - 1) + 640 * k * M + 2048 * M := by
                  calc ∑ i : Fin D1.numClusters, (buildL1 i).1.prog.size
                      ≤ ∑ i : Fin D1.numClusters,
                          (2048 * k * (Finset.univ.filter fun v : W ↦ D1.cid v = i).card *
                            (lambda k M - 1) +
                           640 * k * (Finset.univ.filter fun v : W ↦ D1.cid v = i).card +
                           2048 * (Finset.univ.filter fun v : W ↦ D1.cid v = i).card) :=
                        Finset.sum_le_sum fun i _ ↦ (buildL1 i).2
                    _ = (∑ i : Fin D1.numClusters,
                          (Finset.univ.filter fun v : W ↦ D1.cid v = i).card) *
                          (2048 * k * (lambda k M - 1) + 640 * k + 2048) := by
                        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
                    _ = M * (2048 * k * (lambda k M - 1) + 640 * k + 2048) := by rw [hsum_cl]
                    _ = 2048 * k * M * (lambda k M - 1) + 640 * k * M + 2048 * M := by ring
                have hres1 := res1.2
                have hsplit : 2048 * k * M * lambda k M =
                    2048 * k * M * (lambda k M - 1) + 2048 * k * M := by
                  have hpos : 1 ≤ lambda k M := by omega
                  have heq : lambda k M = (lambda k M - 1) + 1 := by omega
                  conv_lhs => rw [heq]
                  ring
                change res1.1.prog.size ≤ 2048 * k * M * lambda k M + 2048 * M
                change res1.1.prog.size ≤
                  (∑ i : Fin D1.numClusters, (buildL1 i).1.prog.size) + 640 * k * M at hres1
                have h2 : 640 * k * M + 640 * k * M ≤ 2048 * k * M := by nlinarith
                omega))

private theorem isTree_comap_equiv {V W : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) (e : V ≃ W) : (T.comap e.symm).IsTree := by
  let par : W → W := fun w ↦ e (hT.treeParent r (e.symm w))
  have hgraph : parentGraph par = T.comap e.symm := by
    ext a b
    simp only [parentGraph_adj, SimpleGraph.comap_adj, par]
    constructor
    · rintro ⟨hne, h | h⟩
      · have hne' : e.symm a ≠ r := fun hr ↦
          hne (by rw [← h, hr, hT.treeParent_root]; exact e.symm_apply_eq.mp hr)
        rw [← h, e.symm_apply_apply]
        exact (hT.isChild_treeParent hne').adj.symm
      · have hne' : e.symm b ≠ r := fun hr ↦
          hne (by rw [← h, hr, hT.treeParent_root]; exact (e.symm_apply_eq.mp hr).symm)
        rw [← h, e.symm_apply_apply]
        exact (hT.isChild_treeParent hne').adj
    · intro hadj
      refine ⟨fun h ↦ hadj.ne (congrArg e.symm h), ?_⟩
      by_cases hmem : e.symm b ∈ (hT.uniquePath r (e.symm a)).support
      · have hch : hT.IsChild r (e.symm b) (e.symm a) :=
          (hT.isChild_def r (e.symm b) (e.symm a)).mpr ⟨hadj.symm, hmem⟩
        left
        rw [hT.isAncestor_treeParent_of_isChild hch, e.apply_symm_apply]
      · have hcat : ((hT.uniquePath r (e.symm a)).concat hadj).IsPath := by
          rw [SimpleGraph.Walk.isPath_concat]
          exact ⟨hT.uniquePath_isPath _ _, hmem⟩
        have huniq := hT.uniquePath_eq_of_isPath hcat
        have hanc : hT.IsAncestor r (e.symm a) (e.symm b) := by
          rw [hT.isAncestor_def, ← huniq, SimpleGraph.Walk.support_concat, List.mem_append]
          exact Or.inl (SimpleGraph.Walk.end_mem_support _)
        have hch : hT.IsChild r (e.symm a) (e.symm b) :=
          (hT.isChild_def r (e.symm a) (e.symm b)).mpr ⟨hadj, hanc⟩
        right
        rw [hT.isAncestor_treeParent_of_isChild hch, e.apply_symm_apply]
  rw [← hgraph]
  exact isTree_parentGraph (e r) par (fun w ↦ T.vertexLength r (e.symm w))
    (by simp [par])
    (fun w hw ↦ by
      have hne : e.symm w ≠ r := fun hr ↦ hw (by rw [← hr, e.apply_symm_apply])
      have h1 := hT.vertexLength_treeParent_add_one hne
      simp only [par, e.symm_apply_apply]; omega)

private noncomputable def ancScheme_of_equiv {V W : Type*} {T : SimpleGraph V} {hT : T.IsTree}
    {r : V} {k : ℕ} (e : V ≃ W)
    (A : AncTreeQueryScheme (T.comap e.symm) (isTree_comap_equiv hT r e) (e r) k) :
    { A' : AncTreeQueryScheme T hT r k // A'.prog.size = A.prog.size } := by
  let iso : T ≃g T.comap e.symm :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp [SimpleGraph.comap] }
  have hT' := isTree_comap_equiv hT r e
  have hpath : ∀ u v : V,
      hT'.uniquePath (e u) (e v) = (hT.uniquePath u v).map iso.toHom := fun u v ↦ by
    have hp : ((hT.uniquePath u v).map iso.toHom).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
      exact (hT.uniquePath_isPath u v).support_nodup.map iso.injective
    exact (hT'.uniquePath_eq_of_isPath hp).symm
  have hanc : ∀ {u v : V}, hT.IsAncestor r u v → hT'.IsAncestor (e r) (e u) (e v) := by
    intro u v huv
    rw [hT'.isAncestor_def, hpath r v, SimpleGraph.Walk.support_map]
    exact List.mem_map.mpr ⟨u, huv, rfl⟩
  have hprod : ∀ {u v : V}, hT.IsAncestor r u v →
      treeProd hT' (FreeSemigroup.of ∘ e.symm) (e u) (e v) =
        treeProd hT FreeSemigroup.of u v := by
    intro u v huv
    obtain ⟨m, hm⟩ : ∃ m, T.vertexLength r v = m := ⟨T.vertexLength r v, rfl⟩
    induction m using Nat.strongRecOn generalizing v with
    | ind m ih =>
      by_cases heq : u = v
      · subst heq; simp [treeProd_self]
      · have hvr : v ≠ r := fun hr ↦ heq ((hT.isAncestor_root_iff).mp (hr ▸ huv))
        let p := hT.treeParent r v
        have hup : hT.IsAncestor r u p :=
          ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hvr).mp huv).resolve_left heq
        have hch : hT.IsChild r p v := hT.isChild_treeParent hvr
        have hch' : hT'.IsChild (e r) (e p) (e v) := by
          rw [hT'.isChild_def]
          exact ⟨by simpa [SimpleGraph.comap_adj] using hch.1, hanc hch.2⟩
        have hlt : T.vertexLength r p < m := by
          have := hT.vertexLength_treeParent_add_one hvr; dsimp only [p]; omega
        rw [treeProd_anc_split_child hT' _ (hanc hup) hch' (hT'.isAncestor_refl _ _),
          treeProd_anc_split_child hT _ hup hch (hT.isAncestor_refl _ _),
          ih (T.vertexLength r p) hlt hup rfl, treeProd_self, treeProd_self]
        simp
  refine
    ⟨{ prog := A.prog.mapInput e.symm
       plan := fun u v huv ↦ A.plan (e u) (e v) (hanc huv)
       plan_ne_nil := fun u v huv ↦ A.plan_ne_nil (e u) (e v) (hanc huv)
       plan_length_le := fun u v huv ↦ A.plan_length_le (e u) (e v) (hanc huv)
       correct_free := fun u v huv ↦ by
         have hm : (A.plan (e u) (e v) (hanc huv)).map
             ((A.prog.mapInput e.symm).eval FreeSemigroup.of) =
             (A.plan (e u) (e v) (hanc huv)).map
               (A.prog.eval (FreeSemigroup.of ∘ e.symm)) := by
           apply List.map_congr_left; intro t _
           exact A.prog.eval_mapInput e.symm FreeSemigroup.of t
         rw [listProd_congr hm _ (map_ne_nil' _ (A.plan_ne_nil _ _ _)),
           A.correct (FreeSemigroup.of ∘ e.symm) (e u) (e v) (hanc huv), hprod huv] },
     rfl⟩

/-- General `k`-step ancestor Tree Product scheme (`main.tex`, lines 845–971) on any finite rooted
tree `(T, r)` for every `k ≥ 2`, obtained by Stage 1 binarization + `ancBinSchemeKAux` +
`MonoidPrepProgram.elimWithOne`. -/
noncomputable def ancTreeSchemeK {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) (k : ℕ) (hk : 2 ≤ k) :
    AncTreeQueryScheme T hT r k :=
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let hT' := isTree_comap_equiv hT r e
  let binA := ancBinSchemeKAux k hk (Fintype.card (BinVert hT' (e r))) (BinVert hT' (e r))
    (binTree hT' (e r)) (isTree_binTree hT' (e r)) (binEmbed hT' (e r) (e r)) rfl
    (isBinary_binTree hT' (e r))
  (ancScheme_of_equiv e (ancScheme_of_binScheme binA.1).1).1

/-- Preprocessing size bound for `ancTreeSchemeK` (`main.tex`, lines 817–820, 972–974):
`prog.size ≤ 4096 * k * |V| * (λ(k, |V|) + 1) + 4096 * |V| = O(k n λ(k, n))`. -/
theorem ancTreeSchemeK_size_le {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) (k : ℕ) (hk : 2 ≤ k) :
    (ancTreeSchemeK hT r k hk).prog.size ≤
      4096 * k * Fintype.card V * (lambda k (Fintype.card V) + 1) + 4096 * Fintype.card V := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let hT' := isTree_comap_equiv hT r e
  let binA := ancBinSchemeKAux k hk (Fintype.card (BinVert hT' (e r))) (BinVert hT' (e r))
    (binTree hT' (e r)) (isTree_binTree hT' (e r)) (binEmbed hT' (e r) (e r)) rfl
    (isBinary_binTree hT' (e r))
  have h0 : (ancTreeSchemeK hT r k hk).prog.size = (ancScheme_of_binScheme binA.1).1.prog.size :=
    (ancScheme_of_equiv e (ancScheme_of_binScheme binA.1).1).2
  have h1 : (ancTreeSchemeK hT r k hk).prog.size ≤ binA.1.prog.size :=
    h0.le.trans (ancScheme_of_binScheme binA.1).2
  have h2 := h1.trans binA.2
  have hcardB : Fintype.card (BinVert hT' (e r)) ≤ 2 * Fintype.card V := by
    have := (card_binVert_le hT' (e r)).trans (Nat.sub_le _ _)
    simpa [Fintype.card_fin] using this
  have hlamB : lambda k (Fintype.card (BinVert hT' (e r))) ≤ lambda k (Fintype.card V) + 1 :=
    (lambda_mono_right k hcardB).trans (lambda_two_mul_le_add_one hk _)
  have hmul : Fintype.card (BinVert hT' (e r)) * lambda k (Fintype.card (BinVert hT' (e r))) ≤
      (2 * Fintype.card V) * (lambda k (Fintype.card V) + 1) :=
    Nat.mul_le_mul hcardB hlamB
  nlinarith

/-- General `2k`-step Tree Product scheme (`main.tex`, lines 817–820, 824–858, 973–974) for any
finite tree `T`, root `r`, and `k ≥ 2`. -/
noncomputable def treeSchemeTwoK {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) (k : ℕ) (hk : 2 ≤ k) :
    TreeQueryScheme T hT (2 * k) :=
  treeScheme_of_ancScheme (ancTreeSchemeK hT r k hk)

/-- Preprocessing size bound for `treeSchemeTwoK`:
`prog.size ≤ 8192 * k * |V| * (λ(k, |V|) + 1) + 8192 * |V| = O(k n λ(k, n))`. -/
theorem treeSchemeTwoK_size_le {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) (k : ℕ) (hk : 2 ≤ k) :
    (treeSchemeTwoK hT r k hk).prog.size ≤
      8192 * k * Fintype.card V * (lambda k (Fintype.card V) + 1) + 8192 * Fintype.card V := by
  rw [treeSchemeTwoK, treeScheme_of_ancScheme_size]
  have := ancTreeSchemeK_size_le hT r k hk
  linarith

/-! ### Optimal Linear-Preprocessing `O(α(n))`-Step Tree Product (`main.tex`, lines 1050–1076) -/

private theorem three_mul_clog_four_sq_add_one_le {a : ℕ} (ha : 1 ≤ a) :
    3 * Nat.clog 2 (4 * a ^ 2) + 1 ≤ 6 * a + 7 := by
  have hpow : 4 * a ^ 2 ≤ 2 ^ (2 * a + 2) := by
    have ha2 : a ≤ 2 ^ a := by
      induction a with
      | zero => omega
      | succ m _ => exact Nat.lt_two_pow_self.le
    have hsq : a ^ 2 ≤ 2 ^ (2 * a) := by
      calc a ^ 2 ≤ (2 ^ a) ^ 2 := Nat.pow_le_pow_left ha2 2
        _ = 2 ^ (2 * a) := by rw [← pow_mul, mul_comm]
    calc 4 * a ^ 2 ≤ 4 * 2 ^ (2 * a) := Nat.mul_le_mul_left 4 hsq
      _ = 2 ^ (2 * a + 2) := by rw [pow_succ', pow_succ']; ring
  have hcl : Nat.clog 2 (4 * a ^ 2) ≤ 2 * a + 2 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr hpow
  omega

private noncomputable def ancBinSchemeLinearAlpha {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} {hB : B.IsTree} {r : W} (hbin : IsBinaryTree hB r) :
    { A : AncTreeQueryScheme B hB r (6 * alpha (Fintype.card W) + 7) //
      A.prog.size ≤ 66000 * Fintype.card W } := by
  classical
  set M := Fintype.card W
  if hM64 : M < 64 then
    let A1 := ancTreeSchemeOne hB r
    exact ⟨{ prog := A1.prog
             plan := A1.plan
             plan_ne_nil := A1.plan_ne_nil
             plan_length_le := fun u v h ↦ (A1.plan_length_le u v h).trans (by omega)
             correct_free := A1.correct_free },
           by
            have hsz := ancTreeSchemeOne_size_le hB r
            change A1.prog.size ≤ 66000 * M
            change A1.prog.size ≤ 2 * M ^ 2 at hsz
            nlinarith⟩
  else
    have hM_ge : 64 ≤ M := by omega
    let a : ℕ := alpha M
    have ha1 : 1 ≤ a := by
      by_contra h0
      have hle := (alpha_le_iff M 0).mp (by omega)
      rw [ackA_zero] at hle; omega
    let s : ℕ := 4 * a ^ 2
    have hs_pos : 1 ≤ s := by
      have : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a ha1
      dsimp only [s]; omega
    let D := buildClusterDecomp hbin (s := s) hs_pos
    let intra (i : Fin D.numClusters) :
        AncTreeQueryScheme (subTree (D.parentClosed_cluster i))
          (isTree_subTree (D.parentClosed_cluster i))
          ⟨D.croot i, (D.parentClosed_cluster i).root_mem⟩ (6 * a + 7) :=
      let H := ancTreeSchemeHLD (isTree_subTree (D.parentClosed_cluster i))
        ⟨D.croot i, (D.parentClosed_cluster i).root_mem⟩
      { prog := H.prog
        plan := H.plan
        plan_ne_nil := H.plan_ne_nil
        plan_length_le := fun u v h ↦ (H.plan_length_le u v h).trans (by
          have hcard_eq : ∀ (inst : Fintype {x // x ∈ Finset.univ.filter fun v ↦ D.cid v = i}),
              @Fintype.card _ inst = (Finset.univ.filter fun v ↦ D.cid v = i).card := fun inst ↦
            @Fintype.card_coe W (Finset.univ.filter fun v ↦ D.cid v = i) inst
          have hcl' : Nat.clog 2 (Finset.univ.filter fun v ↦ D.cid v = i).card ≤
              Nat.clog 2 (4 * a ^ 2) := Nat.clog_mono_right 2 (D.cluster_card_le i)
          have h3 := three_mul_clog_four_sq_add_one_le ha1
          rw [hcard_eq]
          omega)
        correct_free := H.correct_free }
    let top := ancTreeSchemeK D.isTree_contractedTree (D.cid r) (2 * a) (by omega)
    let C := clusterDecompCombine D intra top
    refine ⟨{ prog := C.1.prog
              plan := C.1.plan
              plan_ne_nil := C.1.plan_ne_nil
              plan_length_le := fun u v h ↦ (C.1.plan_length_le u v h).trans (by omega)
              correct_free := C.1.correct_free }, ?_⟩
    have hsum_cl : ∑ i : Fin D.numClusters,
        (Finset.univ.filter fun v : W ↦ D.cid v = i).card = M := by
      have hdisj : ((Finset.univ : Finset (Fin D.numClusters)) :
          Set (Fin D.numClusters)).PairwiseDisjoint
          (fun i ↦ Finset.univ.filter fun v : W ↦ D.cid v = i) := by
        intro x _ y _ hxy
        rw [Function.onFun, Finset.disjoint_left]
        intro v hvx hvy
        exact hxy ((Finset.mem_filter.mp hvx).2.symm.trans (Finset.mem_filter.mp hvy).2)
      have hunion : (Finset.univ : Finset (Fin D.numClusters)).biUnion
          (fun i ↦ Finset.univ.filter fun v : W ↦ D.cid v = i) = Finset.univ := by
        ext v; simp
      rw [← Finset.card_biUnion hdisj, hunion, Finset.card_univ]
    have hintra_sum : (∑ i : Fin D.numClusters, (intra i).prog.size) ≤ 5 * M := by
      calc ∑ i : Fin D.numClusters, (intra i).prog.size
          ≤ ∑ i : Fin D.numClusters, 5 * (Finset.univ.filter fun v : W ↦ D.cid v = i).card := by
            apply Finset.sum_le_sum; intro i _
            have h := ancTreeSchemeHLD_size_le (isTree_subTree (D.parentClosed_cluster i))
              ⟨D.croot i, (D.parentClosed_cluster i).root_mem⟩
            have hcard : ∀ (inst : Fintype {x // x ∈ Finset.univ.filter fun v ↦ D.cid v = i}),
                @Fintype.card _ inst = (Finset.univ.filter fun v ↦ D.cid v = i).card := fun inst ↦
              @Fintype.card_coe W (Finset.univ.filter fun v ↦ D.cid v = i) inst
            exact h.trans (by rw [hcard])
        _ = 5 * ∑ i : Fin D.numClusters, (Finset.univ.filter fun v : W ↦ D.cid v = i).card :=
            (Finset.mul_sum _ _ _).symm
        _ = 5 * M := by rw [hsum_cl]
    have hcb : (D.numClusters - 1) * (2 * a ^ 2) + 1 ≤ M := by
      have h := D.count_bound
      have hdiv : (s + 1) / 2 = 2 * a ^ 2 := by dsimp only [s]; omega
      rwa [hdiv] at h
    have hm_le_M : D.numClusters ≤ M := by
      have h1 : D.numClusters - 1 ≤ (D.numClusters - 1) * (2 * a ^ 2) :=
        Nat.le_mul_of_pos_right _ (by have := Nat.one_le_pow 2 a ha1; omega)
      omega
    have htop_sz : top.prog.size ≤ 65536 * M := by
      have h1 := ancTreeSchemeK_size_le D.isTree_contractedTree (D.cid r) (2 * a) (by omega)
      rw [Fintype.card_fin] at h1
      have hlam : lambda (2 * a) D.numClusters ≤ a :=
        (lambda_mono_right (2 * a) hm_le_M).trans (lambda_two_alpha_le M)
      have h4a2 : 4 * a ^ 2 ≤ M := four_mul_alpha_sq_le hM_ge
      have hmul : (2 * a) * D.numClusters * (lambda (2 * a) D.numClusters + 1) ≤ 3 * M := by
        have hm_eq : D.numClusters = (D.numClusters - 1) + 1 := by have := D.numClusters_pos; omega
        have ha_add : lambda (2 * a) D.numClusters + 1 ≤ 2 * a := by omega
        calc (2 * a) * D.numClusters * (lambda (2 * a) D.numClusters + 1)
            ≤ (2 * a) * D.numClusters * (2 * a) := Nat.mul_le_mul_left _ ha_add
          _ = 2 * ((D.numClusters - 1) * (2 * a ^ 2)) + 4 * a ^ 2 := by
              conv_lhs => rw [hm_eq]
              ring
          _ ≤ 2 * M + M := by omega
          _ = 3 * M := by ring
      calc top.prog.size
          ≤ 4096 * (2 * a) * D.numClusters * (lambda (2 * a) D.numClusters + 1) +
              4096 * D.numClusters := h1
        _ = 4096 * ((2 * a) * D.numClusters * (lambda (2 * a) D.numClusters + 1)) +
              4096 * D.numClusters := by ring
        _ ≤ 4096 * (3 * M) + 4096 * M :=
            Nat.add_le_add (Nat.mul_le_mul_left 4096 hmul) (Nat.mul_le_mul_left 4096 hm_le_M)
        _ ≤ 65536 * M := by omega
    have hC := C.2
    change C.1.prog.size ≤ 66000 * M
    omega

/-- Optimal linear-preprocessing `O(α(n))`-step ancestor Tree Product scheme (`main.tex`,
lines 1050–1076): uses `≤ 132000 * |V| = O(n)` preprocessing and answers every ancestor query in
`≤ 6 * α(|V|) + 13 = O(α(n))` steps. -/
noncomputable def ancTreeSchemeLinearAlpha {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    AncTreeQueryScheme T hT r (6 * alpha (Fintype.card V) + 13) :=
  let binA := ancBinSchemeLinearAlpha (isBinary_binTree hT r)
  let lifted := ancScheme_of_binScheme binA.1
  { prog := lifted.1.prog
    plan := lifted.1.plan
    plan_ne_nil := lifted.1.plan_ne_nil
    plan_length_le := fun u v h ↦ (lifted.1.plan_length_le u v h).trans (by
      have hcardB : Fintype.card (BinVert hT r) ≤ 2 * Fintype.card V :=
        (card_binVert_le hT r).trans (Nat.sub_le _ _)
      have haB : alpha (Fintype.card (BinVert hT r)) ≤ alpha (Fintype.card V) + 1 :=
        (alpha_mono hcardB).trans (alpha_two_mul_le_add_one _)
      omega)
    correct_free := lifted.1.correct_free }

/-- Linear preprocessing size bound for `ancTreeSchemeLinearAlpha`:
`prog.size ≤ 132000 * |V| = O(n)`. -/
theorem ancTreeSchemeLinearAlpha_size_le {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    (ancTreeSchemeLinearAlpha hT r).prog.size ≤ 132000 * Fintype.card V := by
  let binA := ancBinSchemeLinearAlpha (isBinary_binTree hT r)
  have h1 : (ancTreeSchemeLinearAlpha hT r).prog.size ≤ binA.1.prog.size :=
    (ancScheme_of_binScheme binA.1).2
  have h2 := h1.trans binA.2
  have hcardB : Fintype.card (BinVert hT r) ≤ 2 * Fintype.card V :=
    (card_binVert_le hT r).trans (Nat.sub_le _ _)
  nlinarith

/-- Optimal linear-preprocessing `O(α(n))`-step general Tree Product scheme (`main.tex`,
lines 982–984, 1050–1076): uses `≤ 264000 * |V| = O(n)` preprocessing and answers every general
Tree Product query in `≤ 12 * α(|V|) + 26 = O(α(n))` steps. -/
noncomputable def treeSchemeLinearAlpha {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    TreeQueryScheme T hT (2 * (6 * alpha (Fintype.card V) + 13)) :=
  treeScheme_of_ancScheme (ancTreeSchemeLinearAlpha hT r)

/-- Linear preprocessing size bound for `treeSchemeLinearAlpha`:
`prog.size ≤ 264000 * |V| = O(n)`. -/
theorem treeSchemeLinearAlpha_size_le {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    (treeSchemeLinearAlpha hT r).prog.size ≤ 264000 * Fintype.card V := by
  rw [treeSchemeLinearAlpha, treeScheme_of_ancScheme_size]
  have := ancTreeSchemeLinearAlpha_size_le hT r
  omega

/-! ### Tree Product Lower Bounds via `SimpleGraph.pathGraph` (`main.tex`, lines 296–303) -/

/-- For every `n ≥ 1`, `SimpleGraph.pathGraph n` is a tree. -/
theorem isTree_pathGraph {n : ℕ} (hn : 1 ≤ n) : (SimpleGraph.pathGraph n).IsTree := by
  let par : Fin n → Fin n := fun i ↦ ⟨i.1 - 1, by omega⟩
  have hgraph : parentGraph par = SimpleGraph.pathGraph n := by
    ext u v
    simp only [parentGraph_adj, SimpleGraph.pathGraph_adj, par, Fin.ext_iff]
    constructor
    · rintro ⟨hne, h | h⟩
      · right; omega
      · left; omega
    · rintro (h | h)
      · exact ⟨by omega, Or.inr (by omega)⟩
      · exact ⟨by omega, Or.inl (by omega)⟩
  rw [← hgraph]
  exact isTree_parentGraph ⟨0, hn⟩ par (fun i ↦ i.1) (by ext; simp [par])
    (fun i hi ↦ by have : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0); dsimp [par]; omega)

/-- Any `TreeQueryScheme` on the path graph `SimpleGraph.pathGraph n` induces a
`LinearQueryScheme n k` with identical preprocessing program and step count (`main.tex`,
lines 296–303). -/
def linearScheme_of_pathTreeScheme {n k : ℕ} (hn : 1 ≤ n)
    (S : TreeQueryScheme (SimpleGraph.pathGraph n) (isTree_pathGraph hn) k) :
    LinearQueryScheme n k where
  prog := S.prog
  plan i j _ := S.plan i j
  plan_ne_nil i j _ := S.plan_ne_nil i j
  plan_length_le i j _ := S.plan_length_le i j
  correct_free i j h :=
    (S.correct_free i j).trans (treeProd_pathGraph (isTree_pathGraph hn) FreeSemigroup.of i j h)

/-- Lower bound for `k`-step Tree Product preprocessing (`main.tex`, lines 296–303):
for every `n ≥ 1`, `k ≥ 2`, and every `k`-step `TreeQueryScheme` on `SimpleGraph.pathGraph n`,
`n * λ(k, n) ≤ 37 * scheme.prog.size` (`Ω(n λ(k, n))`). -/
theorem treeQueryScheme_path_size_ge {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (S : TreeQueryScheme (SimpleGraph.pathGraph n) (isTree_pathGraph hn) k) :
    n * lambda k n ≤ 37 * S.prog.size :=
  linearQueryScheme_size_ge hk (linearScheme_of_pathTreeScheme hn S)

/-- Lower bound for linear-preprocessing Tree Product schemes (`main.tex`, lines 296–303):
any linear-preprocessing family (`prog.size ≤ c * n`) of `TreeQueryScheme`s on `pathGraph n`
requires `Ω(α(n))` query steps (`2 * α(n) - 3 ≤ k` for all sufficiently large `n`). -/
theorem treeQueryScheme_path_linear_steps_ge_alpha (c : ℕ) :
    ∃ N₀ : ℕ, ∀ (n k : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
      ∀ (S : TreeQueryScheme (SimpleGraph.pathGraph n) (isTree_pathGraph hn) k),
        S.prog.size ≤ c * n → 2 * alpha n - 3 ≤ k := by
  obtain ⟨N₀, hN₀⟩ := linearQueryScheme_linear_steps_ge_alpha c
  exact ⟨N₀, fun n k hn hge S hsz ↦
    hN₀ n k hge (linearScheme_of_pathTreeScheme hn S) hsz⟩

/-! ### Group-Inverse Remark & Minimum Queries in `(ℝ, min)` (`main.tex`, lines 383–398, 664–669) -/

/-- Remark on Assumption (2) (`main.tex`, lines 664–669): if the semigroup `(G, *)` is a group,
`n` prefix products `p j = s 0 * ... * s j` (computed linearly via `p 0 = s 0` and
`p (k + 1) = p k * s (k + 1)`) suffice to answer every Linear Product query `[i, j]` in constant
time using the group inverse (`p j` if `i = 0`, else `(p (i - 1))⁻¹ * p j`). -/
theorem group_linear_prefix_query {G : Type*} [Group G] {n : ℕ} (s : Fin n → G) :
    ∃ p : Fin n → G,
      (∀ (h0 : 0 < n), p ⟨0, h0⟩ = s ⟨0, h0⟩) ∧
      (∀ (k : ℕ) (hk : k + 1 < n),
        p ⟨k + 1, hk⟩ = p ⟨k, by omega⟩ * s ⟨k + 1, hk⟩) ∧
      (∀ (i j : Fin n) (h : i ≤ j),
        rangeProd s i j h =
          if i.1 = 0 then p j else (p ⟨i.1 - 1, by omega⟩)⁻¹ * p j) := by
  refine ⟨fun j ↦ rangeProd s ⟨0, Nat.zero_lt_of_lt j.2⟩ j (Nat.zero_le _),
    fun h0 ↦ rangeProd_self s ⟨0, h0⟩,
    fun k hk ↦ (rangeProd_succ_right s (i := ⟨0, by omega⟩) (j := ⟨k, by omega⟩)
      (Nat.zero_le _) hk).symm,
    fun i j h ↦ ?_⟩
  by_cases hi : i.1 = 0
  · simp only [hi, ↓reduceIte]
    have hi0 : i = ⟨0, Nat.zero_lt_of_lt j.2⟩ := Fin.ext hi
    subst hi0; rfl
  · simp only [hi, ↓reduceIte]
    have hsplit : rangeProd s ⟨0, Nat.zero_lt_of_lt j.2⟩ j (Nat.zero_le _) =
        rangeProd s ⟨0, Nat.zero_lt_of_lt j.2⟩ ⟨i.1 - 1, by omega⟩ (Nat.zero_le _) *
          rangeProd s i j h := by
      let m : Fin n := ⟨i.1 - 1, by omega⟩
      have hm1 : m.1 + 1 = i.1 := by dsimp [m]; omega
      have h1 := (rangeProd_split s (i := ⟨0, Nat.zero_lt_of_lt j.2⟩) (m := m) (j := j)
        (Nat.zero_le m) (by have : i.1 ≤ j.1 := h; omega)).symm
      have heq : (⟨m.1 + 1, by omega⟩ : Fin n) = i := Fin.ext hm1
      simpa [m, heq] using h1
    rw [hsplit, inv_mul_cancel_left]

/-- The commutative idempotent semigroup `(ℝ, min)` (`main.tex`, lines 383–398, 707–710),
for which Linear Product queries are Range Minimum Queries (RMQ) and Tree Product queries are
tree-path minimum queries. -/
@[ext]
structure MinReal where
  /-- Underlying real number. -/
  val : ℝ

instance instSemigroupMinReal : Semigroup MinReal where
  mul a b := ⟨min a.val b.val⟩
  mul_assoc a b c := MinReal.ext (min_assoc a.val b.val c.val)

theorem MinReal.mul_val (a b : MinReal) : (a * b).val = min a.val b.val := rfl

theorem MinReal.mul_comm (a b : MinReal) : a * b = b * a :=
  MinReal.ext (min_comm a.val b.val)

theorem MinReal.mul_self (a : MinReal) : a * a = a :=
  MinReal.ext (min_self a.val)

/-- Any `LinearQueryScheme` directly answers Range Minimum Queries on `(ℝ, min)`. -/
theorem linearQueryScheme_minReal {n k : ℕ} (S : LinearQueryScheme n k)
    (a : Fin n → ℝ) (i j : Fin n) (h : i ≤ j) :
    (listProd ((S.plan i j h).map (S.prog.eval (fun t ↦ MinReal.mk (a t))))
      (by simp [S.plan_ne_nil i j h])).val =
      (rangeProd (fun t ↦ MinReal.mk (a t)) i j h).val :=
  congrArg MinReal.val (S.correct (fun t ↦ MinReal.mk (a t)) i j h)

/-- Any `TreeQueryScheme` directly answers Tree Path Minimum Queries on `(ℝ, min)`. -/
theorem treeQueryScheme_minReal {V : Type*} {T : SimpleGraph V} {hT : T.IsTree} {k : ℕ}
    (S : TreeQueryScheme T hT k) (a : V → ℝ) (u v : V) :
    (listProd ((S.plan u v).map (S.prog.eval (fun x ↦ MinReal.mk (a x))))
      (by simp [S.plan_ne_nil u v])).val =
      (treeProd hT (fun x ↦ MinReal.mk (a x)) u v).val :=
  congrArg MinReal.val (S.correct (fun x ↦ MinReal.mk (a x)) u v)

/-! ### Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Concrete 5-vertex branching non-path tree (`0 - 1`, `0 - 2`, `0 - 3`, `1 - 4`; root `0` has
3 children so the tree is genuinely non-binary and non-path). -/
def branchingTreeFivePar : Fin 5 → Fin 5
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 1

private theorem branchingTreeFivePar_dec (w : Fin 5) (hw : w ≠ 0) :
    (branchingTreeFivePar w).1 < w.1 := by
  fin_cases w
  · exact (hw rfl).elim
  · decide
  · decide
  · decide
  · decide

/-- `parentGraph branchingTreeFivePar` is a tree on `Fin 5`. -/
theorem isTree_branchingTreeFive : (parentGraph branchingTreeFivePar).IsTree :=
  isTree_parentGraph (0 : Fin 5) branchingTreeFivePar (fun x ↦ x.1) rfl branchingTreeFivePar_dec

/-- Joint non-vacuity witness for Linear Product upper and lower bounds (`n = 8`, `k = 2, 3, 4`):
verifies `LinearQueryScheme` construction, size bounds, and `minKCovering` lower bounds
simultaneously on a non-degenerate instance. -/
theorem linear_product_nonvacuity_witness :
    let S2 := linearSchemeK 8 2 (by decide)
    let S3 := linearSchemeK 8 3 (by decide)
    let S4 := linearSchemeK 8 4 (by decide)
    let Sα := linearSchemeLinearAlpha 8
    8 * lambda 2 8 ≤ 37 * S2.prog.size ∧
    S2.prog.size ≤ 8 * 2 * 8 * lambda 2 8 + 8 * 8 ∧
    8 * lambda 3 8 ≤ 37 * S3.prog.size ∧
    8 * lambda 4 8 ≤ 37 * S4.prog.size ∧
    Sα.prog.size ≤ 21 * 8 :=
  ⟨linearQueryScheme_size_ge (by decide) (linearSchemeK 8 2 (by decide)),
    linearSchemeK_size_le 8 2 (by decide),
    linearQueryScheme_size_ge (by decide) (linearSchemeK 8 3 (by decide)),
    linearQueryScheme_size_ge (by decide) (linearSchemeK 8 4 (by decide)),
    linearSchemeLinearAlpha_size_le 8⟩

/-- Joint non-vacuity witness for Tree Product schemes on the non-binary 5-vertex tree
`parentGraph branchingTreeFivePar` and the 8-vertex path `SimpleGraph.pathGraph 8`. -/
theorem tree_product_nonvacuity_witness :
    (treeSchemeTwo isTree_branchingTreeFive).prog.size ≤
      4 * 5 * Nat.clog 2 5 + 2 * 5 ∧
    (treeSchemeThree isTree_branchingTreeFive).prog.size ≤
      120 * 5 * (Nat.clog 2 (Nat.clog 2 5) + 1) ∧
    (treeSchemeHLD isTree_branchingTreeFive 0).prog.size ≤ 10 * 5 ∧
    (treeSchemeLinearAlpha isTree_branchingTreeFive 0).prog.size ≤ 264000 * 5 ∧
    8 * lambda 4 8 ≤
      37 * (treeSchemeTwoK (isTree_pathGraph (by decide : 1 ≤ 8))
        (0 : Fin 8) 2 (by decide)).prog.size :=
  ⟨by simpa using treeSchemeTwo_size_le isTree_branchingTreeFive,
    by simpa using treeSchemeThree_size_le isTree_branchingTreeFive,
    by simpa using treeSchemeHLD_size_le isTree_branchingTreeFive 0,
    by simpa using treeSchemeLinearAlpha_size_le isTree_branchingTreeFive 0,
    treeQueryScheme_path_size_ge (n := 8) (k := 4) (by decide) (by decide)
      (treeSchemeTwoK (isTree_pathGraph (by decide : 1 ≤ 8)) (0 : Fin 8) 2 (by decide))⟩

end Papers.arxiv_2406_06321
