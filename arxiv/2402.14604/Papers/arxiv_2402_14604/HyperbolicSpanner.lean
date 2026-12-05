module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunku Park, Antoine Vigneron, "Embeddings
   and near-neighbor searching with constant additive error for hyperbolic spaces",
   arXiv:2402.14604, https://arxiv.org/abs/2402.14604. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14604.DiscreteSpanner
public import Papers.arxiv_2402_14604.ForestTCSpannerHigh
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperbolic Graph-Metric Embeddings and Purely Additive Spanners (`arXiv:2402.14604`, Section 7)

This module formalizes Section 7 of Park and Vigneron (`arXiv:2402.14604`):
- `buildSizedTreeFromSortedM`: linear-time Z-order recursive-descent parser turning each LCA-closed
  orthant vertex list into a `SizedTree (DiscPoint D)` preserving exact strict ancestor relations;
- **Corollary `cor:embed`** (`hyperbolic_graph_metric_embedding`, `main.tex:974-979`): scaling the
  discrete $2$-additive spanner edge weights by $\ln 2$ embeds any finite nonempty
  $P \subset \mathbb{H}^D$ in $2^{O(D)} n \log n$ time into a positively weighted graph metric with
  $2^{O(D)} n$ vertices and edges and $O(\log D)$ additive distortion;
- **Theorem `th:spannerH2`** (`hyperbolic_additive_spanner`, `main.tex:1017-1020`): combining the
  discrete spanner with unconditional rooted-tree $k$-TC-spanners (`SizedTree.tcSpannerM`) on each
  orthant tree and genuine hyperbolic edge weights $d_H(x, y)$ yields, in $2^{O(D)} n \log n$ time,
  an $O(k \log D)$ purely additive spanner embedded in $\mathbb{H}^D$ with $2^{O(D)} n$ Steiner
  vertices and $2^{O(D)} n \cdot \lambda_k(n)$ edges for every $k \ge 1$ and $D \ge 2$.
-/

public section

namespace Papers.arxiv_2402_14604

open Cslib.Algorithms.Lean

/-! ### Linear-time parsing of Z-order sorted orthant trees into `SizedTree (DiscPoint D)` -/

/-- Fuel-bounded recursive-descent parser extracting all strict-descendant child subtrees of `u`
from a strictly Z-order sorted list `rem`, in `≤ 2 * consumed + 1` ticks. -/
def parseChildrenAuxM {D : ℕ} :
    ℕ → DiscPoint D → List (ZOrderKey D) →
    TimeM ℕ (List (SizedTree (DiscPoint D)) × List (ZOrderKey D))
  | 0, _, rem => pure ([], rem)
  | _ + 1, _, [] => pure ([], [])
  | fuel + 1, u, x :: xs => do
    TimeM.tick 1
    if DiscPoint.IsAncestor u x.pt then
      let (chsX, afterX) ← parseChildrenAuxM fuel x.pt xs
      let tx := SizedTree.mkNode x.pt chsX
      let (moreChs, rest) ← parseChildrenAuxM fuel u afterX
      pure (tx :: moreChs, rest)
    else
      pure ([], x :: xs)

/-- Converts a strictly Z-order sorted list `Vlist` (with root `r` at its head) into a valid
`SizedTree (DiscPoint D)` in `≤ 2 * Vlist.length + 1` ticks. -/
def buildSizedTreeFromSortedM {D : ℕ} (r : DiscPoint D) (Vlist : List (ZOrderKey D)) :
    TimeM ℕ (SizedTree (DiscPoint D)) :=
  match Vlist with
  | [] => pure (SizedTree.mkNode r [])
  | _ :: rest => do
    let (chs, _) ← parseChildrenAuxM rest.length r rest
    pure (SizedTree.mkNode r chs)

private theorem parseChildrenAuxM_spec {D : ℕ} (fuel : ℕ) :
    ∀ (u : DiscPoint D) (rem : List (ZOrderKey D)),
      rem.length ≤ fuel →
      List.Pairwise (· < ·) rem →
      (∀ z ∈ rem, (⟨u⟩ : ZOrderKey D) < z) →
      let res := (parseChildrenAuxM fuel u rem).ret
      let chs := res.1
      let rest := res.2
      ∃ pref : List (ZOrderKey D),
        rem = pref ++ rest ∧
        (parseChildrenAuxM fuel u rem).time ≤ 2 * pref.length + 1 ∧
        (chs.map SizedTree.sz).sum = pref.length ∧
        (∀ ch ∈ chs, ch.Valid) ∧
        (∀ z ∈ pref, DiscPoint.IsAncestor u z.pt) ∧
        (∀ z ∈ rest, ¬ DiscPoint.IsAncestor u z.pt) ∧
        (∀ x, (∃ ch ∈ chs, SizedTree.Mem x ch) ↔ (⟨x⟩ : ZOrderKey D) ∈ pref) ∧
        (∀ a b, (∃ ch ∈ chs, SizedTree.TreeStrictAnc a b ch) ↔
          (⟨a⟩ : ZOrderKey D) ∈ pref ∧ (⟨b⟩ : ZOrderKey D) ∈ pref ∧ DiscPoint.IsAncestor a b) := by
  induction fuel with
  | zero =>
    intro u rem hle _ _
    cases rem with
    | nil =>
      refine ⟨[], rfl, by simp [parseChildrenAuxM], by simp [parseChildrenAuxM],
        by simp [parseChildrenAuxM], by simp, by simp [parseChildrenAuxM],
        by simp [parseChildrenAuxM], by simp [parseChildrenAuxM]⟩
    | cons _ _ => simp at hle
  | succ fuel ih =>
    intro u rem hle hsort hgt
    cases rem with
    | nil =>
      refine ⟨[], rfl, by simp [parseChildrenAuxM], by simp [parseChildrenAuxM],
        by simp [parseChildrenAuxM], by simp, by simp [parseChildrenAuxM],
        by simp [parseChildrenAuxM], by simp [parseChildrenAuxM]⟩
    | cons x xs =>
      simp only [parseChildrenAuxM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      have hsort' := List.pairwise_cons.mp hsort
      split_ifs with hanc_ux
      · have ih1 := ih x.pt xs (by simp at hle; omega) hsort'.2 (fun z hz => hsort'.1 z hz)
        dsimp only at ih1
        obtain ⟨pref1, hxs_eq, htm1, hsz1, hval1, hp1_anc, hrest1_not, hmem1, hanc1⟩ := ih1
        set chsX := (parseChildrenAuxM fuel x.pt xs).ret.1
        set afterX := (parseChildrenAuxM fuel x.pt xs).ret.2
        have hafter_sub : ∀ z ∈ afterX, z ∈ xs := fun z hz => by
          rw [hxs_eq]; exact List.mem_append_right _ hz
        have hafter_len : afterX.length ≤ fuel := by
          have := congrArg List.length hxs_eq
          simp only [List.length_append] at this
          simp only [List.length_cons] at hle
          omega
        have hafter_sort : List.Pairwise (· < ·) afterX := by
          rw [hxs_eq] at hsort'
          exact (List.pairwise_append.mp hsort'.2).2.1
        have hafter_gt : ∀ z ∈ afterX, (⟨u⟩ : ZOrderKey D) < z :=
          fun z hz => hgt z (List.mem_cons_of_mem _ (hafter_sub z hz))
        have ih2 := ih u afterX hafter_len hafter_sort hafter_gt
        dsimp only at ih2
        obtain ⟨pref2, hafter_eq, htm2, hsz2, hval2, hp2_anc, hrest2_not, hmem2, hanc2⟩ := ih2
        let tx := SizedTree.mkNode x.pt chsX
        have htx_v : tx.Valid := SizedTree.Valid.mkNode x.pt chsX hval1
        have htx_sz : tx.sz = 1 + pref1.length := by
          dsimp only [tx]; rw [SizedTree.mkNode_eq, SizedTree.sz_node, hsz1]
        simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
          List.map_cons, List.sum_cons]
        refine ⟨(x :: pref1) ++ pref2, ?_, ?_, ?_, ?_, ?_, hrest2_not, ?_, ?_⟩
        · conv_lhs => rw [hxs_eq, hafter_eq]
          simp [List.cons_append, List.append_assoc]; rfl
        · simp only [List.length_append, List.length_cons]
          change 1 + ((parseChildrenAuxM fuel x.pt xs).time +
            ((parseChildrenAuxM fuel u afterX).time + 0)) ≤ _
          omega
        · simp only [List.length_append, List.length_cons]
          change tx.sz + ((parseChildrenAuxM fuel u afterX).ret.1.map SizedTree.sz).sum = _
          omega
        · intro ch hch
          rcases List.mem_cons.mp hch with rfl | hch'
          · exact htx_v
          · exact hval2 ch hch'
        · intro z hz
          simp only [List.mem_append, List.mem_cons] at hz
          rcases hz with (rfl | hz1) | hz2
          · exact hanc_ux
          · exact hanc_ux.trans (hp1_anc z hz1)
          · exact hp2_anc z hz2
        · intro w
          constructor
          · rintro ⟨ch, hch, hwm⟩
            simp only [List.mem_append, List.mem_cons]
            rcases List.mem_cons.mp hch with rfl | hch'
            · rw [SizedTree.mkNode_eq, SizedTree.mem_node] at hwm
              rcases hwm with rfl | hwm'
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr ((hmem1 w).mp hwm'))
            · exact Or.inr ((hmem2 w).mp ⟨ch, hch', hwm⟩)
          · intro hw
            simp only [List.mem_append, List.mem_cons] at hw
            rcases hw with (heq | h1) | h2
            · refine ⟨tx, List.mem_cons_self .., ?_⟩
              dsimp only [tx]; rw [SizedTree.mkNode_eq, SizedTree.mem_node]
              exact Or.inl (congrArg ZOrderKey.pt heq)
            · refine ⟨tx, List.mem_cons_self .., ?_⟩
              dsimp only [tx]; rw [SizedTree.mkNode_eq, SizedTree.mem_node]
              exact Or.inr ((hmem1 w).mpr h1)
            · obtain ⟨ch, hch, hwm⟩ := (hmem2 w).mpr h2
              exact ⟨ch, List.mem_cons_of_mem _ hch, hwm⟩
        · intro a b
          have hlt_p1_p2 : ∀ y ∈ pref1, ∀ z ∈ pref2, y < z := by
            intro y hy z hz
            have hpw := List.pairwise_append.mp (by rw [← hxs_eq]; exact hsort'.2)
            exact hpw.2.2 y hy z (by rw [hafter_eq]; exact List.mem_append_left _ hz)
          constructor
          · rintro ⟨ch, hch, hab⟩
            simp only [List.mem_append, List.mem_cons]
            rcases List.mem_cons.mp hch with rfl | hch'
            · rw [SizedTree.mkNode_eq, SizedTree.treeStrictAnc_node] at hab
              rcases hab with ⟨rfl, hb⟩ | hab'
              · have hbp1 := (hmem1 b).mp hb
                exact ⟨Or.inl (Or.inl rfl), Or.inl (Or.inr hbp1), hp1_anc ⟨b⟩ hbp1⟩
              · obtain ⟨ha1, hb1, hanc⟩ := (hanc1 a b).mp hab'
                exact ⟨Or.inl (Or.inr ha1), Or.inl (Or.inr hb1), hanc⟩
            · obtain ⟨ha2, hb2, hanc⟩ := (hanc2 a b).mp ⟨ch, hch', hab⟩
              exact ⟨Or.inr ha2, Or.inr hb2, hanc⟩
          · intro hab_all
            simp only [List.mem_append, List.mem_cons] at hab_all
            rcases hab_all with ⟨(ha_eq | ha1) | ha2, (hb_eq | hb1) | hb2, hab⟩
            · exfalso
              have heq : a = b :=
                (congrArg ZOrderKey.pt ha_eq).trans (congrArg ZOrderKey.pt hb_eq).symm
              exact hab.ne heq
            · refine ⟨tx, List.mem_cons_self .., ?_⟩
              dsimp only [tx]; rw [SizedTree.mkNode_eq, SizedTree.treeStrictAnc_node]
              exact Or.inl ⟨congrArg ZOrderKey.pt ha_eq, (hmem1 b).mpr hb1⟩
            · exfalso
              have hax : a = x.pt := congrArg ZOrderKey.pt ha_eq
              rw [hax] at hab
              exact hrest1_not ⟨b⟩ (by rw [hafter_eq]; exact List.mem_append_left _ hb2) hab
            · exfalso
              have hbx : b = x.pt := congrArg ZOrderKey.pt hb_eq
              have h1 : (⟨x.pt⟩ : ZOrderKey D) < ⟨a⟩ :=
                hsort'.1 ⟨a⟩ (by rw [hxs_eq]; exact List.mem_append_left _ ha1)
              have h2 : (⟨a⟩ : ZOrderKey D) < ⟨b⟩ := zOrder_lt_of_isAncestor hab
              rw [hbx] at h2
              exact lt_asymm h1 h2
            · refine ⟨tx, List.mem_cons_self .., ?_⟩
              dsimp only [tx]; rw [SizedTree.mkNode_eq, SizedTree.treeStrictAnc_node]
              exact Or.inr ((hanc1 a b).mpr ⟨ha1, hb1, hab⟩)
            · exfalso
              have hxb : DiscPoint.IsAncestor x.pt b := (hp1_anc ⟨a⟩ ha1).trans hab
              exact hrest1_not ⟨b⟩ (by rw [hafter_eq]; exact List.mem_append_left _ hb2) hxb
            · exfalso
              have hbx : b = x.pt := congrArg ZOrderKey.pt hb_eq
              have h1 : (⟨x.pt⟩ : ZOrderKey D) < ⟨a⟩ :=
                hsort'.1 ⟨a⟩ (hafter_sub ⟨a⟩ (by rw [hafter_eq]; exact List.mem_append_left _ ha2))
              have h2 : (⟨a⟩ : ZOrderKey D) < ⟨b⟩ := zOrder_lt_of_isAncestor hab
              rw [hbx] at h2
              exact lt_asymm h1 h2
            · exfalso
              have h1 : (⟨b⟩ : ZOrderKey D) < ⟨a⟩ := hlt_p1_p2 ⟨b⟩ hb1 ⟨a⟩ ha2
              have h2 : (⟨a⟩ : ZOrderKey D) < ⟨b⟩ := zOrder_lt_of_isAncestor hab
              exact lt_asymm h1 h2
            · obtain ⟨ch, hch, hab'⟩ := (hanc2 a b).mpr ⟨ha2, hb2, hab⟩
              exact ⟨ch, List.mem_cons_of_mem _ hch, hab'⟩
      · simp only [TimeM.ret_pure, TimeM.time_pure, List.map_nil, List.sum_nil]
        refine ⟨[], rfl, by omega, rfl, by simp, by simp, fun z hz => ?_, by simp, by simp⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hanc_ux
        · intro hanc_uz
          have h1 : (⟨u⟩ : ZOrderKey D) ≤ x := (hgt x (List.mem_cons_self ..)).le
          have h2 : x ≤ z := (hsort'.1 z hz').le
          have hux : DiscPoint.IsAncestorOrEq u x.pt :=
            isAncestorOrEq_of_zOrder_between
              (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hanc_uz)) h1 h2
          rcases DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hux with heq | hstrict
          · have hlt := hgt x (List.mem_cons_self ..)
            have hx_eq : x = ⟨u⟩ := by cases x; simp [heq]
            rw [hx_eq] at hlt; exact lt_irrefl _ hlt
          · exact hanc_ux hstrict

/-- Full linear-time specification of `buildSizedTreeFromSortedM`: given any strictly Z-order sorted
list `Vlist` whose elements all lie in `subtree(r)` and include `r`, produces a valid
`SizedTree (DiscPoint D)` of size `Vlist.length` in `≤ 2 * Vlist.length + 1` ticks with exact
membership and strict-ancestor equivalence. -/
theorem buildSizedTreeFromSortedM_spec {D : ℕ} (r : DiscPoint D) (Vlist : List (ZOrderKey D))
    (hsort : List.Pairwise (· < ·) Vlist) (hr_mem : (⟨r⟩ : ZOrderKey D) ∈ Vlist)
    (hsub : ∀ x ∈ Vlist, DiscPoint.IsAncestorOrEq r x.pt) :
    let t := (buildSizedTreeFromSortedM r Vlist).ret
    t.Valid ∧
    t.sz = Vlist.length ∧
    (buildSizedTreeFromSortedM r Vlist).time ≤ 2 * Vlist.length + 1 ∧
    (∀ x, SizedTree.Mem x t ↔ (⟨x⟩ : ZOrderKey D) ∈ Vlist) ∧
    (∀ a b, SizedTree.TreeStrictAnc a b t ↔
      (⟨a⟩ : ZOrderKey D) ∈ Vlist ∧ (⟨b⟩ : ZOrderKey D) ∈ Vlist ∧ DiscPoint.IsAncestor a b) := by
  cases Vlist with
  | nil => cases hr_mem
  | cons hd rest =>
    have hsort' := List.pairwise_cons.mp hsort
    have hhd_eq : hd = ⟨r⟩ := by
      rcases List.mem_cons.mp hr_mem with heq | hr_rest
      · exact heq.symm
      · exfalso
        have h1 : hd < ⟨r⟩ := hsort'.1 ⟨r⟩ hr_rest
        have h2 : (⟨r⟩ : ZOrderKey D) ≤ hd :=
          zOrder_le_of_isAncestorOrEq (hsub hd (List.mem_cons_self ..))
        exact not_lt_of_ge h2 h1
    subst hhd_eq
    have hspec := parseChildrenAuxM_spec rest.length r rest le_rfl hsort'.2
      (fun z hz => hsort'.1 z hz)
    dsimp only at hspec
    obtain ⟨pref, hrest_eq, htm, hsz, hval, hp_anc, hrem_not, hmem, hanc⟩ := hspec
    have hrem_nil : (parseChildrenAuxM rest.length r rest).ret.2 = [] := by
      cases h2 : (parseChildrenAuxM rest.length r rest).ret.2 with
      | nil => rfl
      | cons z zs =>
        exfalso
        have hz_in : z ∈ rest := by rw [hrest_eq, h2]; simp
        have hrz := hsub z (List.mem_cons_of_mem _ hz_in)
        rcases DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hrz with heq | hstrict
        · have hlt := hsort'.1 z hz_in
          have : z = ⟨r⟩ := by cases z; simp [heq]
          rw [this] at hlt; exact lt_irrefl _ hlt
        · exact hrem_not z (by rw [h2]; simp) hstrict
    have hpref_eq : pref = rest := by
      rw [hrem_nil, List.append_nil] at hrest_eq; exact hrest_eq.symm
    subst hpref_eq
    simp only [buildSizedTreeFromSortedM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
      TimeM.time_pure, Nat.add_zero]
    set chs := (parseChildrenAuxM pref.length r pref).ret.1
    refine ⟨SizedTree.Valid.mkNode r chs hval,
      by rw [SizedTree.mkNode_eq, SizedTree.sz_node, hsz, List.length_cons]; omega,
      by simp only [List.length_cons]; omega, fun x => ?_, fun a b => ?_⟩
    · rw [SizedTree.mkNode_eq, SizedTree.mem_node, hmem, List.mem_cons]
      constructor
      · rintro (rfl | hx)
        · exact Or.inl rfl
        · exact Or.inr hx
      · rintro (heq | hx)
        · exact Or.inl (congrArg ZOrderKey.pt heq)
        · exact Or.inr hx
    · rw [SizedTree.mkNode_eq, SizedTree.treeStrictAnc_node, hmem, hanc, List.mem_cons,
        List.mem_cons]
      constructor
      · rintro (⟨rfl, hb⟩ | ⟨ha, hb, hab⟩)
        · exact ⟨Or.inl rfl, Or.inr hb, hp_anc ⟨b⟩ hb⟩
        · exact ⟨Or.inr ha, Or.inr hb, hab⟩
      · rintro ⟨ha_eq | ha, hb_eq | hb, hab⟩
        · exfalso
          exact hab.ne ((congrArg ZOrderKey.pt ha_eq).trans (congrArg ZOrderKey.pt hb_eq).symm)
        · exact Or.inl ⟨congrArg ZOrderKey.pt ha_eq, hb⟩
        · exfalso
          have hbr : b = r := congrArg ZOrderKey.pt hb_eq
          have h1 : (⟨r⟩ : ZOrderKey D) < ⟨a⟩ := hsort'.1 ⟨a⟩ ha
          have h2 : (⟨a⟩ : ZOrderKey D) < ⟨b⟩ := zOrder_lt_of_isAncestor hab
          rw [hbr] at h2; exact lt_asymm h1 h2
        · exact Or.inr ⟨ha, hb, hab⟩

/-! ### Helper lemmas: `λ_k(C * n)` scaling and walk scaling -/

private theorem clog2_le_self (m : ℕ) : Nat.clog 2 m ≤ m := by
  rw [Nat.clog_le_iff_le_pow one_lt_two]
  exact Nat.lt_two_pow_self.le

private theorem clog2_sq_add_one_le (m : ℕ) :
    Nat.clog 2 (m * m + 1) ≤ 2 * Nat.clog 2 (m + 1) := by
  have h1 : m * m + 1 ≤ (m + 1) * (m + 1) := by nlinarith
  have h2 := (Nat.clog_monotone 2 h1).trans (clog2_mul_le_add (m + 1) (m + 1))
  omega

/-- Multiplicative scaling bound on `rowInverseAckermann`: for all `k ≥ 1`, `C ≥ 1`, `n ≥ 1`,
`λ_{max 2 k}(C * n) ≤ (2 * C + 20) * λ_k(n)`. -/
theorem rowInverseAckermann_max2_mul_le {k C n : ℕ} (hk : 1 ≤ k) (hC : 1 ≤ C) (hn : 1 ≤ n) :
    rowInverseAckermann (max 2 k) (C * n) ≤ (2 * C + 20) * rowInverseAckermann k n := by
  rcases k with _ | _ | _ | _ | k'
  · omega
  · -- `k = 1`: `max 2 1 = 2`, `λ_1(n) = max 1 n = n`
    change rowInverseAckermann (max 2 1) (C * n) ≤ (2 * C + 20) * rowInverseAckermann 1 n
    have hmax : max 2 1 = 2 := by decide
    rw [hmax, rowInverseAckermann_two, rowInverseAckermann_one, Nat.max_eq_right hn]
    have h2 : Nat.clog 2 (C * n + 1) ≤ C * n + 1 := clog2_le_self _
    have h3 : (2 * C + 20) * n = 2 * (C * n) + 20 * n := by ring
    omega
  · -- `k = 2`
    change rowInverseAckermann (max 2 2) (C * n) ≤ (2 * C + 20) * rowInverseAckermann 2 n
    have hmax : max 2 2 = 2 := by decide
    rw [hmax, rowInverseAckermann_two, rowInverseAckermann_two]
    have h1 : C * n + 1 ≤ C * (n + 1) := by nlinarith
    have h2 := (Nat.clog_monotone 2 h1).trans (clog2_mul_le_add C (n + 1))
    have h3 : Nat.clog 2 C ≤ C := clog2_le_self C
    set L := Nat.clog 2 (n + 1) + 1
    have hL : 1 ≤ L := by omega
    have hmul : C ≤ C * L := Nat.le_mul_of_pos_right C hL
    have hmul2 : (2 * C + 20) * L = 2 * (C * L) + 20 * L := by ring
    omega
  · -- `k = 3`
    change rowInverseAckermann (max 2 3) (C * n) ≤ (2 * C + 20) * rowInverseAckermann 3 n
    have hmax : max 2 3 = 3 := by decide
    rw [hmax]
    have hrow_pos : 1 ≤ rowInverseAckermann 3 n := rowInverseAckermann_pos 3 n
    by_cases hbig : 1024 ≤ n ∧ C < n
    · obtain ⟨hn1024, hCn⟩ := hbig
      have hsq : C * n ≤ n * n := Nat.mul_le_mul_right n hCn.le
      have h1024_sq : 1024 ≤ n * n := by nlinarith
      have hstep1 := rowInverseAckermann_three_unfold h1024_sq
      rw [Nat.sqrt_eq] at hstep1
      have h1024_2n : 1024 ≤ 2 * n + 2 := by omega
      have hstep2 := rowInverseAckermann_three_unfold h1024_2n
      have hdrop : 2 * Nat.sqrt (2 * n + 2) + 2 ≤ n := by
        have hsq' : Nat.sqrt (2 * n + 2) * Nat.sqrt (2 * n + 2) ≤ 2 * n + 2 := Nat.sqrt_le _
        nlinarith
      have hmono := rowInverseAckermann_mono 3 hsq
      have hmono2 := rowInverseAckermann_mono 3 hdrop
      have hmul : 3 * rowInverseAckermann 3 n ≤ (2 * C + 20) * rowInverseAckermann 3 n :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · have hclog := rowInverseAckermann_le_clog (show 2 ≤ 3 by omega) (C * n)
      have hbound : Nat.clog 2 (C * n + 1) + 1 ≤ 2 * C + 20 := by
        rcases not_and_or.mp hbig with hlt | hle
        · have h1 : C * n + 1 ≤ 1024 * C := by nlinarith
          have h2 := (Nat.clog_monotone 2 h1).trans (clog2_mul_le_add 1024 C)
          have h1024 : Nat.clog 2 1024 = 10 := by decide
          have h3 : Nat.clog 2 C ≤ C := clog2_le_self C
          omega
        · push Not at hle
          have h1 : C * n + 1 ≤ C * C + 1 := by nlinarith
          have h2 := (Nat.clog_monotone 2 h1).trans (clog2_sq_add_one_le C)
          have h3 : Nat.clog 2 (C + 1) ≤ C + 1 := clog2_le_self _
          omega
      have hmul : (2 * C + 20) * 1 ≤ (2 * C + 20) * rowInverseAckermann 3 n :=
        Nat.mul_le_mul_left _ hrow_pos
      omega
  · -- `k = k' + 4`
    change rowInverseAckermann (max 2 (k' + 4)) (C * n) ≤
      (2 * C + 20) * rowInverseAckermann (k' + 4) n
    have hmax : max 2 (k' + 4) = k' + 4 := Nat.max_eq_right (by omega)
    rw [hmax]
    have hrow_pos : 1 ≤ rowInverseAckermann (k' + 4) n := rowInverseAckermann_pos _ n
    by_cases hbig : 1024 ≤ n ∧ C < n
    · obtain ⟨hn1024, hCn⟩ := hbig
      have hsq : C * n ≤ n * n := Nat.mul_le_mul_right n hCn.le
      have h1024_sq : 1024 ≤ n * n := by nlinarith
      have hstep := rowInverseAckermann_step_unfold (show 2 ≤ k' + 2 by omega) h1024_sq
      have heqk : k' + 2 + 2 = k' + 4 := by ring
      rw [heqk] at hstep
      have hprev_le : rowInverseAckermann (k' + 2) (n * n) ≤ 2 * (Nat.clog 2 (n + 1) + 1) := by
        have h1 := rowInverseAckermann_le_clog (show 2 ≤ k' + 2 by omega) (n * n)
        have h2 := clog2_sq_add_one_le n
        omega
      have hdrop : 40 * rowInverseAckermann (k' + 2) (n * n) ≤ n := by
        calc 40 * rowInverseAckermann (k' + 2) (n * n)
            ≤ 40 * (2 * (Nat.clog 2 (n + 1) + 1)) := Nat.mul_le_mul_left 40 hprev_le
          _ = 2 * (40 * (Nat.clog 2 (n + 1) + 1)) := by ring
          _ ≤ n := SizedTree.two_mul_40_clog_le hn1024
      have hmono1 := rowInverseAckermann_mono (k' + 4) hsq
      have hmono2 := rowInverseAckermann_mono (k' + 4) hdrop
      have hmul : 2 * rowInverseAckermann (k' + 4) n ≤
          (2 * C + 20) * rowInverseAckermann (k' + 4) n := Nat.mul_le_mul_right _ (by omega)
      omega
    · have hclog := rowInverseAckermann_le_clog (show 2 ≤ k' + 4 by omega) (C * n)
      have hbound : Nat.clog 2 (C * n + 1) + 1 ≤ 2 * C + 20 := by
        rcases not_and_or.mp hbig with hlt | hle
        · have h1 : C * n + 1 ≤ 1024 * C := by nlinarith
          have h2 := (Nat.clog_monotone 2 h1).trans (clog2_mul_le_add 1024 C)
          have h1024 : Nat.clog 2 1024 = 10 := by decide
          have h3 : Nat.clog 2 C ≤ C := clog2_le_self C
          omega
        · push Not at hle
          have h1 : C * n + 1 ≤ C * C + 1 := by nlinarith
          have h2 := (Nat.clog_monotone 2 h1).trans (clog2_sq_add_one_le C)
          have h3 : Nat.clog 2 (C + 1) ≤ C + 1 := clog2_le_self _
          omega
      have hmul : (2 * C + 20) * 1 ≤ (2 * C + 20) * rowInverseAckermann (k' + 4) n :=
        Nat.mul_le_mul_left _ hrow_pos
      omega

private theorem walkLength_smul {V : Type*} {G : SimpleGraph V} (c : ℝ) (wFn : Sym2 V → ℝ)
    {u v : V} (p : G.Walk u v) :
    SimpleGraph.walkLength (fun e => c * wFn e) p = c * SimpleGraph.walkLength wFn p := by
  induction p with
  | nil => simp
  | cons h rest ih =>
    rw [SimpleGraph.walkLength_cons, SimpleGraph.walkLength_cons, ih]
    ring

/-! ### Corollary `cor:embed`: Embedding `P ⊂ ℍ^D` into a positively weighted graph metric -/

/-- A positively weighted graph metric `G` and embedding `b : P → V(G)` for Corollary
`cor:embed` (`main.tex:974-979`). -/
structure HyperbolicGraphEmbedding {D : ℕ} (P : Finset (PoincareHalfSpace D)) where
  /-- Discrete vertex set of the constructed graph metric. -/
  vertices : Finset (DiscPoint D)
  /-- Undirected edge set of the constructed graph metric. -/
  edges : Finset (Sym2 (DiscPoint D))
  /-- Positively weighted connected graph structure on `vertices`. -/
  weightedGraph : SimpleGraph.WeightedGraph { v : DiscPoint D // v ∈ vertices }
  /-- Embedding mapping each point of `P` to its discrete vertex in `vertices`. -/
  mapPoint : { p : PoincareHalfSpace D // p ∈ P } → { v : DiscPoint D // v ∈ vertices }

/-- `TimeM ℕ` construction of the weighted graph metric of Corollary `cor:embed`: embeds `P` via
`embedToDisc`, runs `buildDiscreteSpannerM`, and scales every edge weight by `Real.log 2`. -/
noncomputable def buildHyperbolicGraphMetricM {D : ℕ} (P : Finset (PoincareHalfSpace D))
    (hP : P.Nonempty) : TimeM ℕ (HyperbolicGraphEmbedding P) := do
  TimeM.tick P.card
  let _ ← buildDiscreteSpannerM (P.image embedToDisc) (hP.image _)
  let S := (buildDiscreteSpannerM (P.image embedToDisc) (hP.image _)).ret
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  pure
    { vertices := S.vertices
      edges := S.edges
      weightedGraph :=
        { graph := S.weightedGraph.graph
          weight := fun e => Real.log 2 * S.weightedGraph.weight e
          weight_pos := fun _ _ h => mul_pos hlog2 (S.weightedGraph.weight_pos h)
          connected := S.weightedGraph.connected }
      mapPoint := fun p => ⟨embedToDisc p.1, S.points_subset (Finset.mem_image_of_mem _ p.2)⟩ }

/-- **Corollary `cor:embed` (`main.tex:974-979`)**: given a finite nonempty set `P ⊂ ℍ^D` (`D ≥ 2`)
of `n = P.card` points, `buildHyperbolicGraphMetricM` computes in `2^{O(D)} n log n` ticks a
positively weighted graph `G` with `2^{O(D)} n` vertices and edges and a mapping `b : P → V(G)`
such that `|d_H(p, q) - d_G(b(p), b(q))| ≤ 3 ln D + (2 + 8 ln 2)` for all `p, q ∈ P`. -/
theorem hyperbolic_graph_metric_embedding {D : ℕ} (hD : 2 ≤ D)
    (P : Finset (PoincareHalfSpace D)) (hP : P.Nonempty) :
    let m := buildHyperbolicGraphMetricM P hP
    let G := m.ret
    G.vertices.card ≤ 400 * 2 ^ (5 * D) * P.card ∧
    G.edges.card ≤ 500 * 2 ^ (5 * D) * P.card ∧
    m.time ≤ 20001 * 2 ^ (7 * D) * P.card * (Nat.clog 2 (P.card + 1) + 1) ∧
    ∀ p q : { x : PoincareHalfSpace D // x ∈ P },
      |hypDist p.1 q.1 - SimpleGraph.vertexDist G.weightedGraph.graph G.weightedGraph.weight
        (G.mapPoint p) (G.mapPoint q)| ≤ 3 * Real.log D + (2 + 8 * Real.log 2) := by
  dsimp only
  set bP := P.image embedToDisc
  have hbP_ne : bP.Nonempty := hP.image _
  have hbP_card : bP.card ≤ P.card := Finset.card_image_le
  have hbds := buildDiscreteSpannerM_bounds bP hbP_ne
  dsimp only at hbds
  set S := (buildDiscreteSpannerM bP hbP_ne).ret
  have hV : S.vertices.card ≤ 400 * 2 ^ (5 * D) * P.card :=
    hbds.1.trans (Nat.mul_le_mul_left _ hbP_card)
  have hE : S.edges.card ≤ 500 * 2 ^ (5 * D) * P.card :=
    hbds.2.1.trans (Nat.mul_le_mul_left _ hbP_card)
  have htm : (buildHyperbolicGraphMetricM P hP).time ≤
      20001 * 2 ^ (7 * D) * P.card * (Nat.clog 2 (P.card + 1) + 1) := by
    unfold buildHyperbolicGraphMetricM
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, Nat.add_zero]
    have h1 : (buildDiscreteSpannerM bP hbP_ne).time ≤
        20000 * 2 ^ (7 * D) * P.card * (Nat.clog 2 (P.card + 1) + 1) :=
      hbds.2.2.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hbP_card)
        (Nat.add_le_add_right (Nat.clog_monotone 2 (by omega)) 1))
    have h2 : P.card ≤ 2 ^ (7 * D) * P.card * (Nat.clog 2 (P.card + 1) + 1) := by
      have hp1 : 1 ≤ 2 ^ (7 * D) := Nat.one_le_two_pow
      have hp2 : 1 ≤ Nat.clog 2 (P.card + 1) + 1 := by omega
      calc P.card ≤ 2 ^ (7 * D) * P.card := Nat.le_mul_of_pos_left _ hp1
        _ ≤ 2 ^ (7 * D) * P.card * (Nat.clog 2 (P.card + 1) + 1) := Nat.le_mul_of_pos_right _ hp2
    have hsum : 20001 * 2 ^ (7 * D) * P.card * (Nat.clog 2 (P.card + 1) + 1) =
        2 ^ (7 * D) * P.card * (Nat.clog 2 (P.card + 1) + 1) +
        20000 * 2 ^ (7 * D) * P.card * (Nat.clog 2 (P.card + 1) + 1) := by ring
    change P.card + (buildDiscreteSpannerM bP hbP_ne).time ≤ _
    omega
  refine ⟨hV, hE, htm, fun p q => ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set bp : { v : DiscPoint D // v ∈ S.vertices } :=
    ⟨embedToDisc p.1, S.points_subset (Finset.mem_image_of_mem _ p.2)⟩
  set bq : { v : DiscPoint D // v ∈ S.vertices } :=
    ⟨embedToDisc q.1, S.points_subset (Finset.mem_image_of_mem _ q.2)⟩
  set wScaled : Sym2 { v : DiscPoint D // v ∈ S.vertices } → ℝ :=
    fun e => Real.log 2 * S.weightedGraph.weight e
  have hwScaled_nn : ∀ ⦃a b : { v : DiscPoint D // v ∈ S.vertices }⦄,
      S.weightedGraph.graph.Adj a b → 0 ≤ wScaled s(a, b) := fun _ _ h =>
    mul_nonneg hlog2.le (S.weightedGraph.weight_nonneg h)
  -- Lower bound: `Real.log 2 * d1(b(p), b(q)) ≤ vertexDist G wScaled bp bq`
  have hlo : Real.log 2 * (d1 bp.1 bq.1 : ℝ) ≤
      SimpleGraph.vertexDist S.weightedGraph.graph wScaled bp bq := by
    obtain ⟨w, -, hw⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist
      hwScaled_nn (S.weightedGraph.connected bp bq)
    rw [← hw, walkLength_smul]
    exact mul_le_mul_of_nonneg_left (discreteSpanner_d1_le_walkLength S w) hlog2.le
  -- Upper bound: `vertexDist G wScaled bp bq ≤ Real.log 2 * d2(b(p), b(q))`
  have hhi : SimpleGraph.vertexDist S.weightedGraph.graph wScaled bp bq ≤
      Real.log 2 * (d2 bp.1 bq.1 : ℝ) := by
    obtain ⟨w, hw⟩ := discreteSpanner_exists_walk_eq_d2 S
      (Finset.mem_image_of_mem _ p.2) (Finset.mem_image_of_mem _ q.2)
    have hle := SimpleGraph.vertexDist_le hwScaled_nn w
    rw [walkLength_smul, hw] at hle
    exact hle
  have hemb := embed_additive_distortion_explicit hD p.1 q.1
  have hemb1 := abs_le.mp hemb.1
  have hemb2 := abs_le.mp hemb.2
  change |hypDist p.1 q.1 - SimpleGraph.vertexDist S.weightedGraph.graph wScaled bp bq| ≤ _
  rw [abs_le]
  constructor
  · linarith [hemb2.1, hhi]
  · linarith [hemb1.2, hlo, hlog2]

/-! ### Theorem `th:spannerH2`: Purely additive `O(k log D)` spanner embedded in `ℍ^D` -/

/-- A purely additive spanner embedded in `ℍ^D` (`main.tex:988-1020`): a genuine
`SimpleGraph.WeightedGraph` on a finite subset `vertices ⊇ P` of `PoincareHalfSpace D` whose edge
weights equal the exact hyperbolic distance `hypDist`. -/
structure HyperbolicAdditiveSpanner {D : ℕ} (P : Finset (PoincareHalfSpace D)) where
  /-- Finite vertex set in `ℍ^D` containing `P` plus Steiner vertices. -/
  vertices : Finset (PoincareHalfSpace D)
  points_subset : P ⊆ vertices
  /-- Undirected edge set of the embedded hyperbolic spanner. -/
  edges : Finset (Sym2 (PoincareHalfSpace D))
  edges_valid : ∀ u v, s(u, v) ∈ edges → u ∈ vertices ∧ v ∈ vertices ∧ u ≠ v
  /-- Connected weighted graph on `vertices` weighted by exact `hypDist`. -/
  weightedGraph : SimpleGraph.WeightedGraph { x : PoincareHalfSpace D // x ∈ vertices }
  adj_iff : ∀ u v : { x : PoincareHalfSpace D // x ∈ vertices },
    weightedGraph.graph.Adj u v ↔ s(u.1, v.1) ∈ edges
  weight_eq : ∀ u v : { x : PoincareHalfSpace D // x ∈ vertices },
    weightedGraph.graph.Adj u v → weightedGraph.weight s(u, v) = hypDist u.1 v.1

/-- Runs `filterSubtreeM` → `mergeSort` → `buildSizedTreeFromSortedM` → `tcSpannerM k'` on every
orthant root `r ∈ rs` of a `DiscreteSpanner`. -/
def buildOrthantsTCM {D : ℕ} (k' : ℕ) (vertsList : List (DiscPoint D)) :
    List (DiscPoint D) → TimeM ℕ (List (DiscPoint D × DiscPoint D))
  | [] => pure []
  | r :: rs => do
    let sub ← filterSubtreeM r vertsList
    let sorted ← TimeM.mergeSort (sub.map ZOrderKey.mk)
    let tree ← buildSizedTreeFromSortedM r sorted
    let es1 ← SizedTree.tcSpannerM k' tree
    let es2 ← buildOrthantsTCM k' vertsList rs
    pure (es1 ++ es2)

/-- Emits attachment edges `(p, (embedToDisc p).toPoincare)` for every `p ∈ ps` with
`p ≠ (embedToDisc p).toPoincare`, in `ps.length` ticks. -/
noncomputable def attachPointsM {D : ℕ} :
    List (PoincareHalfSpace D) → TimeM ℕ (List (PoincareHalfSpace D × PoincareHalfSpace D))
  | [] => pure []
  | p :: ps => do
    TimeM.tick 1
    let rest ← attachPointsM ps
    @ite _ (p = (embedToDisc p).toPoincare) (Classical.propDecidable _)
      (pure rest) (pure ((p, (embedToDisc p).toPoincare) :: rest))

private theorem attachPointsM_spec {D : ℕ} (ps : List (PoincareHalfSpace D)) :
    (attachPointsM ps).ret.length ≤ ps.length ∧
    (attachPointsM ps).time = ps.length ∧
    (∀ e ∈ (attachPointsM ps).ret,
      e.1 ∈ ps ∧ e.2 = (embedToDisc e.1).toPoincare ∧ e.1 ≠ e.2) ∧
    (∀ p ∈ ps, p ≠ (embedToDisc p).toPoincare →
      (p, (embedToDisc p).toPoincare) ∈ (attachPointsM ps).ret) := by
  classical
  induction ps with
  | nil => simp [attachPointsM]
  | cons p ps ih =>
    simp only [attachPointsM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs with heq
    · simp only [TimeM.ret_pure, TimeM.time_pure]
      refine ⟨by omega, by omega, fun e he => ?_, fun q hq hne => ?_⟩
      · obtain ⟨h1, h2, h3⟩ := ih.2.2.1 e he
        exact ⟨List.mem_cons_of_mem _ h1, h2, h3⟩
      · rcases List.mem_cons.mp hq with rfl | hq'
        · exact absurd heq hne
        · exact ih.2.2.2 q hq' hne
    · simp only [TimeM.ret_pure, TimeM.time_pure, List.length_cons]
      refine ⟨by omega, by omega, fun e he => ?_, fun q hq hne => ?_⟩
      · rcases List.mem_cons.mp he with rfl | he'
        · exact ⟨List.mem_cons_self .., rfl, heq⟩
        · obtain ⟨h1, h2, h3⟩ := ih.2.2.1 e he'
          exact ⟨List.mem_cons_of_mem _ h1, h2, h3⟩
      · rcases List.mem_cons.mp hq with rfl | hq'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih.2.2.2 q hq' hne)

private theorem mergeSort_pairwise_lt_of_nodup {α : Type} [LinearOrder α]
    (l : List α) (hnd : l.Nodup) :
    List.Pairwise (· < ·) (TimeM.mergeSort l).ret := by
  have hle : List.Pairwise (· ≤ ·) (TimeM.mergeSort l).ret :=
    TimeM.mergeSort_sorted l
  have hnd' : (TimeM.mergeSort l).ret.Nodup :=
    (TimeM.mergeSort_perm l).nodup_iff.mpr hnd
  rw [List.pairwise_iff_getElem] at hle ⊢
  intro i j hi hj hij
  have h1 := hle i j hi hj hij
  have hne : (TimeM.mergeSort l).ret[i] ≠ (TimeM.mergeSort l).ret[j] := by
    intro heq
    have := (List.nodup_iff_injective_getElem.mp hnd') (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
    simp at this; omega
  exact lt_of_le_of_ne h1 hne

private theorem buildOrthantsTCM_spec {D : ℕ} (k' : ℕ) (hk' : 2 ≤ k')
    (V : Finset (DiscPoint D)) (rs : List (DiscPoint D))
    (hrs_in : ∀ r ∈ rs, r ∈ V) :
    let es := (buildOrthantsTCM k' V.toList rs).ret
    es.length ≤ rs.length * (20 * V.card * rowInverseAckermann k' V.card) ∧
    (buildOrthantsTCM k' V.toList rs).time ≤
      rs.length * (V.card + V.card * Nat.clog 2 V.card + (2 * V.card + 1) +
        16 * V.card * (Nat.clog 2 (V.card + 1) + 1)) ∧
    (∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V ∧ DiscPoint.IsAncestor e.1 e.2) ∧
    (∀ r ∈ rs, ∀ u ∈ V, ∀ v ∈ V,
      DiscPoint.IsAncestorOrEq r u → DiscPoint.IsAncestor u v →
      SizedTree.ReachIn es k' u v) := by
  induction rs with
  | nil => simp [buildOrthantsTCM]
  | cons r rs ih =>
    have hih := ih (fun r' hr' => hrs_in r' (List.mem_cons_of_mem _ hr'))
    set sub := (filterSubtreeM r V.toList).ret
    have hsub_eq : sub = V.toList.filter (fun p => decide (DiscPoint.IsAncestorOrEq r p)) :=
      filterSubtreeM_ret r V.toList
    have hsub_len : sub.length ≤ V.card := by
      rw [hsub_eq]; exact (List.length_filter_le _ _).trans (by simp)
    have hsub_nd : (sub.map ZOrderKey.mk).Nodup := by
      rw [List.nodup_map_iff (fun a b h => congrArg ZOrderKey.pt h), hsub_eq]
      exact (Finset.nodup_toList V).filter _
    set sorted := (TimeM.mergeSort (sub.map ZOrderKey.mk)).ret
    have hsort_lt : List.Pairwise (· < ·) sorted := mergeSort_pairwise_lt_of_nodup _ hsub_nd
    have hsort_len : sorted.length = sub.length := by
      rw [show sorted = (TimeM.mergeSort (sub.map ZOrderKey.mk)).ret from rfl,
        TimeM.mergeSort_same_length, List.length_map]
    have hsort_mem :
        ∀ x : ZOrderKey D, x ∈ sorted ↔ x.pt ∈ V ∧ DiscPoint.IsAncestorOrEq r x.pt := by
      intro x
      rw [(TimeM.mergeSort_perm _).mem_iff, List.mem_map]
      constructor
      · rintro ⟨p, hp, rfl⟩
        rw [hsub_eq, List.mem_filter, Finset.mem_toList, decide_eq_true_eq] at hp
        exact hp
      · rintro ⟨hxV, hrx⟩
        refine ⟨x.pt, ?_, by cases x; rfl⟩
        rw [hsub_eq, List.mem_filter, Finset.mem_toList, decide_eq_true_eq]
        exact ⟨hxV, hrx⟩
    have hr_sort : (⟨r⟩ : ZOrderKey D) ∈ sorted :=
      (hsort_mem ⟨r⟩).mpr
        ⟨hrs_in r (List.mem_cons_self ..), DiscPoint.isAncestorOrEq_of_ancestor r 0⟩
    have hsort_sub : ∀ x ∈ sorted, DiscPoint.IsAncestorOrEq r x.pt :=
      fun x hx => ((hsort_mem x).mp hx).2
    have htree := buildSizedTreeFromSortedM_spec r sorted hsort_lt hr_sort hsort_sub
    dsimp only at htree
    set tree := (buildSizedTreeFromSortedM r sorted).ret
    have htc := SizedTree.tcSpannerM_spec k' hk' tree htree.1
    have htree_sz_le : tree.sz ≤ V.card := by rw [htree.2.1, hsort_len]; exact hsub_len
    have htc_len : (SizedTree.tcSpannerM k' tree).ret.length ≤
        20 * V.card * rowInverseAckermann k' V.card :=
      htc.1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 20 htree_sz_le)
        (rowInverseAckermann_mono k' htree_sz_le))
    have hfilt_tm : (filterSubtreeM r V.toList).time ≤ V.card := by
      have := filterSubtreeM_time r V.toList; rwa [Finset.length_toList] at this
    have hms_tm : (TimeM.mergeSort (sub.map ZOrderKey.mk)).time ≤ V.card * Nat.clog 2 V.card := by
      have h1 := TimeM.mergeSort_time (sub.map ZOrderKey.mk)
      rw [List.length_map] at h1
      exact h1.trans (Nat.mul_le_mul hsub_len (Nat.clog_monotone 2 hsub_len))
    have htc_tm : (SizedTree.tcSpannerM k' tree).time ≤
        16 * V.card * (Nat.clog 2 (V.card + 1) + 1) :=
      htc.2.1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 16 htree_sz_le)
        (Nat.add_le_add_right (Nat.clog_monotone 2 (by omega)) 1))
    simp only [buildOrthantsTCM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
      List.length_append, List.length_cons, List.mem_append]
    set E1 := 20 * V.card * rowInverseAckermann k' V.card
    set T1 := V.card + V.card * Nat.clog 2 V.card + (2 * V.card + 1) +
      16 * V.card * (Nat.clog 2 (V.card + 1) + 1)
    have hm1 : (rs.length + 1) * E1 = E1 + rs.length * E1 := by ring
    have hm2 : (rs.length + 1) * T1 = T1 + rs.length * T1 := by ring
    refine ⟨?_, ?_, fun e he => ?_, fun r' hr' u hu v hv hr'u huv => ?_⟩
    · change (SizedTree.tcSpannerM k' tree).ret.length +
        (buildOrthantsTCM k' V.toList rs).ret.length ≤ _
      omega
    · change (filterSubtreeM r V.toList).time +
        ((TimeM.mergeSort (sub.map ZOrderKey.mk)).time +
        ((buildSizedTreeFromSortedM r sorted).time +
        ((SizedTree.tcSpannerM k' tree).time +
        ((buildOrthantsTCM k' V.toList rs).time + 0)))) ≤ _
      omega
    · rcases he with h1 | h2
      · have hanc := (htree.2.2.2.2 e.1 e.2).mp (htc.2.2.1 e h1)
        exact ⟨((hsort_mem ⟨e.1⟩).mp hanc.1).1, ((hsort_mem ⟨e.2⟩).mp hanc.2.1).1, hanc.2.2⟩
      · exact hih.2.2.1 e h2
    · rcases List.mem_cons.mp hr' with rfl | hr''
      · have hu_s : (⟨u⟩ : ZOrderKey D) ∈ sorted := (hsort_mem ⟨u⟩).mpr ⟨hu, hr'u⟩
        have hv_s : (⟨v⟩ : ZOrderKey D) ∈ sorted :=
          (hsort_mem ⟨v⟩).mpr ⟨hv, hr'u.trans
            (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr huv))⟩
        have htr : SizedTree.TreeStrictAnc u v tree :=
          (htree.2.2.2.2 u v).mpr ⟨hu_s, hv_s, huv⟩
        exact (htc.2.2.2 u v htr).mono_edges (fun _ h => List.mem_append_left _ h)
      · exact (hih.2.2.2 r' hr'' u hu v hv hr'u huv).mono_edges
          (fun _ h => List.mem_append_right _ h)

/-- Computational pipeline for constructing the hyperbolic purely additive spanner of Theorem
`th:spannerH2` (`main.tex:1017-1020`) in `TimeM ℕ`. -/
noncomputable def buildHyperbolicSpannerRawM {D : ℕ} (k : ℕ) (P : Finset (PoincareHalfSpace D))
    (hP : P.Nonempty) :
    TimeM ℕ (DiscreteSpanner (P.image embedToDisc) ×
      List (DiscPoint D × DiscPoint D) ×
      List (PoincareHalfSpace D × PoincareHalfSpace D)) := do
  TimeM.tick P.card
  let S ← buildDiscreteSpannerM (P.image embedToDisc) (hP.image _)
  let tcEdges ← buildOrthantsTCM (max 2 k) S.vertices.toList S.activeRoots.toList
  let pEdges ← attachPointsM P.toList
  pure (S, tcEdges, pEdges)

/-- Full `TimeM ℕ` hyperbolic purely additive spanner builder returning a genuine
`HyperbolicAdditiveSpanner P`. -/
noncomputable def buildHyperbolicSpannerM {D : ℕ} (k : ℕ) (P : Finset (PoincareHalfSpace D))
    (hP : P.Nonempty) : TimeM ℕ (HyperbolicAdditiveSpanner P) := by
  classical
  let bP := P.image embedToDisc
  let hbP : bP.Nonempty := hP.image _
  let S := (buildDiscreteSpannerM bP hbP).ret
  let tcEdges := (buildOrthantsTCM (max 2 k) S.vertices.toList S.activeRoots.toList).ret
  let pEdges := (attachPointsM P.toList).ret
  let V : Finset (PoincareHalfSpace D) := P ∪ S.vertices.image DiscPoint.toPoincare
  let eTC : Finset (Sym2 (PoincareHalfSpace D)) :=
    (tcEdges.map fun e => s(e.1.toPoincare, e.2.toPoincare)).toFinset
  let eH : Finset (Sym2 (PoincareHalfSpace D)) :=
    S.horizEdges.image (Sym2.map DiscPoint.toPoincare)
  let eP : Finset (Sym2 (PoincareHalfSpace D)) :=
    (pEdges.map fun e => s(e.1, e.2)).toFinset
  let E : Finset (Sym2 (PoincareHalfSpace D)) := eTC ∪ eH ∪ eP
  have htc_spec := buildOrthantsTCM_spec (max 2 k) (le_max_left 2 k) S.vertices
    S.activeRoots.toList (fun r hr => S.activeRoots_subset_vertices (Finset.mem_toList.mp hr))
  have hp_spec := attachPointsM_spec P.toList
  have hE_valid : ∀ u v, s(u, v) ∈ E → u ∈ V ∧ v ∈ V ∧ u ≠ v := by
    intro u v huv
    simp only [E, Finset.mem_union] at huv
    rcases huv with (h1 | h2) | h3
    · simp only [eTC, List.mem_toFinset, List.mem_map] at h1
      obtain ⟨e, he, hsym⟩ := h1
      obtain ⟨h1V, h2V, hanc⟩ := htc_spec.2.2.1 e he
      have hu1 : e.1.toPoincare ∈ V :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ h1V)
      have hv1 : e.2.toPoincare ∈ V :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ h2V)
      have hne : e.1.toPoincare ≠ e.2.toPoincare := fun h =>
        hanc.ne (DiscPoint.toPoincare_injective h)
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hu1, hv1, hne⟩
      · exact ⟨hv1, hu1, hne.symm⟩
    · simp only [eH, Finset.mem_image] at h2
      obtain ⟨e, he, hmap⟩ := h2
      induction e using Sym2.ind with
      | _ a b =>
        change s(a.toPoincare, b.toPoincare) = s(u, v) at hmap
        obtain ⟨haV, hbV, hab⟩ := S.edges_valid a b (S.horizEdges_subset he)
        have ha : a.toPoincare ∈ V := Finset.mem_union_right _ (Finset.mem_image_of_mem _ haV)
        have hb : b.toPoincare ∈ V := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hbV)
        have hne : a.toPoincare ≠ b.toPoincare := fun h => hab (DiscPoint.toPoincare_injective h)
        rcases Sym2.eq_iff.mp hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨ha, hb, hne⟩
        · exact ⟨hb, ha, hne.symm⟩
    · simp only [eP, List.mem_toFinset, List.mem_map] at h3
      obtain ⟨e, he, hsym⟩ := h3
      obtain ⟨hp1, hp2, hne⟩ := hp_spec.2.2.1 e he
      have h1V : e.1 ∈ V := Finset.mem_union_left _ (Finset.mem_toList.mp hp1)
      have h2V : e.2 ∈ V := by
        rw [hp2]
        exact Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (S.points_subset
            (Finset.mem_image_of_mem _ (Finset.mem_toList.mp hp1))))
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h1V, h2V, hne⟩
      · exact ⟨h2V, h1V, hne.symm⟩
  let G : SimpleGraph { x : PoincareHalfSpace D // x ∈ V } :=
    { Adj := fun u v => s(u.1, v.1) ∈ E
      symm := ⟨fun u v h => by rwa [Sym2.eq_swap]⟩
      loopless := ⟨fun u h => (hE_valid u.1 u.1 h).2.2 rfl⟩ }
  let wFn : Sym2 { x : PoincareHalfSpace D // x ∈ V } → ℝ :=
    Sym2.lift ⟨fun u v => hypDist u.1 v.1, fun u v => hypDist_comm u.1 v.1⟩
  have hreach_walk : ∀ (a b : DiscPoint D) (ha : a ∈ S.vertices) (hb : b ∈ S.vertices) (hops : ℕ),
      SizedTree.ReachIn tcEdges hops a b →
      ∃ w : G.Walk ⟨a.toPoincare, Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)⟩
        ⟨b.toPoincare, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb)⟩,
        w.length ≤ hops := by
    intro a b ha hb hops hreach
    induction hreach with
    | refl u _ => exact ⟨.nil, by simp⟩
    | @step u mid v h' he hrest ih =>
      obtain ⟨_, hmidV, _⟩ := htc_spec.2.2.1 (u, mid) he
      obtain ⟨wrest, hwlen⟩ := ih hmidV hb
      have hadj : G.Adj ⟨u.toPoincare, Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)⟩
          ⟨mid.toPoincare, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmidV)⟩ := by
        change s(u.toPoincare, mid.toPoincare) ∈ E
        simp only [E, Finset.mem_union]; left; left
        simp only [eTC, List.mem_toFinset, List.mem_map]
        exact ⟨(u, mid), he, rfl⟩
      exact ⟨.cons hadj wrest, by simp; omega⟩
  have hG_conn : G.Connected := by
    obtain ⟨p₀, hp₀⟩ := hP
    have hne : Nonempty { x : PoincareHalfSpace D // x ∈ V } :=
      ⟨⟨p₀, Finset.mem_union_left _ hp₀⟩⟩
    -- Every vertex reaches its orthant root, and all active roots are pairwise adjacent
    have hto_root : ∀ x : { x : PoincareHalfSpace D // x ∈ V },
        ∃ (r : DiscPoint D) (hr : r ∈ S.activeRoots), ∃ w : G.Walk x
          ⟨r.toPoincare, Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (S.activeRoots_subset_vertices hr))⟩,
          True := by
      intro x
      have hdisc_to_root : ∀ (a : DiscPoint D) (ha : a ∈ S.vertices),
          ∃ (r : DiscPoint D) (hr : r ∈ S.activeRoots),
            Nonempty (G.Walk ⟨a.toPoincare, Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)⟩
              ⟨r.toPoincare, Finset.mem_union_right _
                (Finset.mem_image_of_mem _ (S.activeRoots_subset_vertices hr))⟩) := by
        intro a ha
        obtain ⟨r, hr, hra⟩ := S.vertices_cover a ha
        refine ⟨r, hr, ?_⟩
        rcases DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hra with rfl | hstrict
        · exact ⟨.nil⟩
        · have hreach := htc_spec.2.2.2 r (Finset.mem_toList.mpr hr) r
            (S.activeRoots_subset_vertices hr) a ha
            (DiscPoint.isAncestorOrEq_of_ancestor r 0) hstrict
          obtain ⟨w, _⟩ := hreach_walk r a (S.activeRoots_subset_vertices hr) ha _ hreach
          exact ⟨w.reverse⟩
      rcases Finset.mem_union.mp x.2 with hxP | hxD
      · set a := embedToDisc x.1
        have haV : a ∈ S.vertices := S.points_subset (Finset.mem_image_of_mem _ hxP)
        obtain ⟨r, hr, ⟨w1⟩⟩ := hdisc_to_root a haV
        refine ⟨r, hr, ?_, trivial⟩
        by_cases heq : x.1 = a.toPoincare
        · have hsub :
              x = ⟨a.toPoincare, Finset.mem_union_right _ (Finset.mem_image_of_mem _ haV)⟩ :=
            Subtype.ext heq
          exact hsub ▸ w1
        · have hadj : G.Adj x
              ⟨a.toPoincare, Finset.mem_union_right _ (Finset.mem_image_of_mem _ haV)⟩ := by
            change s(x.1, a.toPoincare) ∈ E
            simp only [E, Finset.mem_union]; right
            simp only [eP, List.mem_toFinset, List.mem_map]
            exact ⟨(x.1, a.toPoincare),
              hp_spec.2.2.2 x.1 (Finset.mem_toList.mpr hxP) heq, rfl⟩
          exact .cons hadj w1
      · obtain ⟨a, haV, hax⟩ := Finset.mem_image.mp hxD
        obtain ⟨r, hr, ⟨w1⟩⟩ := hdisc_to_root a haV
        have hsub : x = ⟨a.toPoincare, Finset.mem_union_right _ (Finset.mem_image_of_mem _ haV)⟩ :=
          Subtype.ext hax.symm
        exact ⟨r, hr, hsub ▸ w1, trivial⟩
    refine ⟨fun x y => ?_⟩
    obtain ⟨rx, hrx, wx, _⟩ := hto_root x
    obtain ⟨ry, hry, wy, _⟩ := hto_root y
    by_cases heq : rx = ry
    · subst heq; exact ⟨wx.append wy.reverse⟩
    · have hadj : G.Adj
          ⟨rx.toPoincare, Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (S.activeRoots_subset_vertices hrx))⟩
          ⟨ry.toPoincare, Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (S.activeRoots_subset_vertices hry))⟩ := by
        change s(rx.toPoincare, ry.toPoincare) ∈ E
        simp only [E, Finset.mem_union]; left; right
        simp only [eH, Finset.mem_image]
        exact ⟨s(rx, ry), S.activeRoots_horiz rx hrx ry hry heq, rfl⟩
      exact ⟨wx.append (.cons hadj wy.reverse)⟩
  exact buildHyperbolicSpannerRawM k P hP >>= fun _ => pure
    { vertices := V
      points_subset := Finset.subset_union_left
      edges := E
      edges_valid := hE_valid
      weightedGraph :=
        { graph := G
          weight := wFn
          weight_pos := fun u v h => by
            change 0 < hypDist u.1 v.1
            exact dist_pos.mpr (fun heq => (hE_valid u.1 v.1 h).2.2 (congrArg Subtype.val heq))
          connected := hG_conn }
      adj_iff := fun _ _ => Iff.rfl
      weight_eq := fun _ _ _ => rfl }

private theorem buildHyperbolicSpannerM_vertices_card_sub_le {D : ℕ} (k : ℕ)
    (P : Finset (PoincareHalfSpace D)) (hP : P.Nonempty) :
    (buildHyperbolicSpannerM k P hP).ret.vertices.card - P.card ≤
      (buildDiscreteSpannerM (P.image embedToDisc) (hP.image _)).ret.vertices.card := by
  classical
  change (P ∪ (buildDiscreteSpannerM (P.image embedToDisc) (hP.image _)).ret.vertices.image
    DiscPoint.toPoincare).card - P.card ≤ _
  have hu := Finset.card_union_le P
    ((buildDiscreteSpannerM (P.image embedToDisc) (hP.image _)).ret.vertices.image
      DiscPoint.toPoincare)
  have himg := Finset.card_image_le
    (s := (buildDiscreteSpannerM (P.image embedToDisc) (hP.image _)).ret.vertices)
    (f := DiscPoint.toPoincare)
  omega

private theorem buildHyperbolicSpannerM_edges_card_le {D : ℕ} (k : ℕ)
    (P : Finset (PoincareHalfSpace D)) (hP : P.Nonempty) :
    let S := (buildDiscreteSpannerM (P.image embedToDisc) (hP.image _)).ret
    (buildHyperbolicSpannerM k P hP).ret.edges.card ≤
      (buildOrthantsTCM (max 2 k) S.vertices.toList S.activeRoots.toList).ret.length +
      S.horizEdges.card + (attachPointsM P.toList).ret.length := by
  classical
  dsimp only
  set S := (buildDiscreteSpannerM (P.image embedToDisc) (hP.image _)).ret
  set tcEdges := (buildOrthantsTCM (max 2 k) S.vertices.toList S.activeRoots.toList).ret
  set pEdges := (attachPointsM P.toList).ret
  change ((tcEdges.map fun e => s(e.1.toPoincare, e.2.toPoincare)).toFinset ∪
    S.horizEdges.image (Sym2.map DiscPoint.toPoincare) ∪
    (pEdges.map fun e => s(e.1, e.2)).toFinset).card ≤ _
  have hu1 := Finset.card_union_le
    ((tcEdges.map fun e => s(e.1.toPoincare, e.2.toPoincare)).toFinset ∪
      S.horizEdges.image (Sym2.map DiscPoint.toPoincare))
    (pEdges.map fun e => s(e.1, e.2)).toFinset
  have hu2 := Finset.card_union_le
    (tcEdges.map fun e => s(e.1.toPoincare, e.2.toPoincare)).toFinset
    (S.horizEdges.image (Sym2.map DiscPoint.toPoincare))
  have he1 : (tcEdges.map fun e => s(e.1.toPoincare, e.2.toPoincare)).toFinset.card ≤
      tcEdges.length := (List.toFinset_card_le _).trans (by rw [List.length_map])
  have he2 : (S.horizEdges.image (Sym2.map DiscPoint.toPoincare)).card ≤ S.horizEdges.card :=
    Finset.card_image_le
  have he3 : (pEdges.map fun e => s(e.1, e.2)).toFinset.card ≤ pEdges.length :=
    (List.toFinset_card_le _).trans (by rw [List.length_map])
  omega

private theorem buildHyperbolicSpannerM_mem_vertices_disc {D : ℕ} (k : ℕ)
    (P : Finset (PoincareHalfSpace D)) (hP : P.Nonempty) {a : DiscPoint D}
    (ha : a ∈ (buildDiscreteSpannerM (P.image embedToDisc) (hP.image _)).ret.vertices) :
    a.toPoincare ∈ (buildHyperbolicSpannerM k P hP).ret.vertices := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)

private theorem buildHyperbolicSpannerM_mem_edges_tc {D : ℕ} (k : ℕ)
    (P : Finset (PoincareHalfSpace D)) (hP : P.Nonempty) {a b : DiscPoint D}
    (he : (a, b) ∈
      (buildOrthantsTCM (max 2 k)
        (buildDiscreteSpannerM (P.image embedToDisc) (hP.image _)).ret.vertices.toList
        (buildDiscreteSpannerM (P.image embedToDisc) (hP.image _)).ret.activeRoots.toList).ret) :
    s(a.toPoincare, b.toPoincare) ∈ (buildHyperbolicSpannerM k P hP).ret.edges := by
  classical
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  rw [List.mem_toFinset, List.mem_map]
  exact ⟨(a, b), he, rfl⟩

private theorem buildHyperbolicSpannerM_mem_edges_horiz {D : ℕ} (k : ℕ)
    (P : Finset (PoincareHalfSpace D)) (hP : P.Nonempty) {a b : DiscPoint D}
    (he : s(a, b) ∈ (buildDiscreteSpannerM (P.image embedToDisc) (hP.image _)).ret.horizEdges) :
    s(a.toPoincare, b.toPoincare) ∈ (buildHyperbolicSpannerM k P hP).ret.edges := by
  classical
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  rw [Finset.mem_image]
  exact ⟨s(a, b), he, rfl⟩

private theorem buildHyperbolicSpannerM_mem_edges_attach {D : ℕ} (k : ℕ)
    (P : Finset (PoincareHalfSpace D)) (hP : P.Nonempty) {x y : PoincareHalfSpace D}
    (he : (x, y) ∈ (attachPointsM P.toList).ret) :
    s(x, y) ∈ (buildHyperbolicSpannerM k P hP).ret.edges := by
  classical
  apply Finset.mem_union_right
  rw [List.mem_toFinset, List.mem_map]
  exact ⟨(x, y), he, rfl⟩

private theorem hypDist_le_walkLength {D : ℕ} {P : Finset (PoincareHalfSpace D)}
    (H : HyperbolicAdditiveSpanner P) {u v : { x : PoincareHalfSpace D // x ∈ H.vertices }}
    (w : H.weightedGraph.graph.Walk u v) :
    hypDist u.1 v.1 ≤ SimpleGraph.walkLength H.weightedGraph.weight w := by
  induction w with
  | nil => simp [hypDist_self]
  | @cons a b c hadj rest ih =>
    rw [SimpleGraph.walkLength_cons, H.weight_eq a b hadj]
    linarith [hypDist_triangle a.1 b.1 c.1, ih]

/-- **Theorem `th:spannerH2` (`main.tex:1017-1020`)**: for every `D ≥ 2`, integer `k ≥ 1`, and
finite nonempty set `P ⊂ ℍ^D` of size `n = P.card`, `buildHyperbolicSpannerM k P hP` constructs
in `2^{O(D)} n log n` ticks a purely additive spanner `H` embedded in `ℍ^D` (with exact hyperbolic
edge weights `hypDist`) having:
- at most `400 * 2 ^ (5 * D) * n` Steiner vertices (`H.vertices.card - P.card`),
- at most `10 ^ 7 * 2 ^ (11 * D) * n * λ_k(n)` edges,
- construction time at most `10 ^ 6 * 2 ^ (7 * D) * n * (Nat.clog 2 (n + 1) + 1)`, and
- for every `p, q ∈ P`: `d_H(p, q) ≤ d_H^graph(p, q) ≤ d_H(p, q) + 72 * k * ln D`. -/
theorem hyperbolic_additive_spanner {D : ℕ} (hD : 2 ≤ D) (k : ℕ) (hk : 1 ≤ k)
    (P : Finset (PoincareHalfSpace D)) (hP : P.Nonempty) :
    let m := buildHyperbolicSpannerM k P hP
    let H := m.ret
    let n := P.card
    H.vertices.card - P.card ≤ 400 * 2 ^ (5 * D) * n ∧
    H.edges.card ≤ 10 ^ 7 * 2 ^ (11 * D) * n * rowInverseAckermann k n ∧
    m.time ≤ 10 ^ 6 * 2 ^ (7 * D) * n * (Nat.clog 2 (n + 1) + 1) ∧
    (∀ p (hp : p ∈ P), ∀ q (hq : q ∈ P),
      hypDist p q ≤ SimpleGraph.vertexDist H.weightedGraph.graph H.weightedGraph.weight
        ⟨p, H.points_subset hp⟩ ⟨q, H.points_subset hq⟩ ∧
      SimpleGraph.vertexDist H.weightedGraph.graph H.weightedGraph.weight
        ⟨p, H.points_subset hp⟩ ⟨q, H.points_subset hq⟩ ≤
        hypDist p q + (72 * (k : ℝ)) * Real.log D) := by
  classical
  dsimp only
  set n := P.card
  have hn_pos : 1 ≤ n := Finset.card_pos.mpr hP
  set bP := P.image embedToDisc
  have hbP_ne : bP.Nonempty := hP.image _
  have hbP_card : bP.card ≤ n := Finset.card_image_le
  have hbds := buildDiscreteSpannerM_bounds bP hbP_ne
  dsimp only at hbds
  set S := (buildDiscreteSpannerM bP hbP_ne).ret
  set k' := max 2 k
  have hk'_ge2 : 2 ≤ k' := le_max_left 2 k
  have hk'_le : k' ≤ 2 * k := by omega
  have hS_V : S.vertices.card ≤ 400 * 2 ^ (5 * D) * n :=
    hbds.1.trans (Nat.mul_le_mul_left _ hbP_card)
  have hS_E : S.edges.card ≤ 500 * 2 ^ (5 * D) * n :=
    hbds.2.1.trans (Nat.mul_le_mul_left _ hbP_card)
  have hS_roots : S.activeRoots.toList.length ≤ 2 ^ D := by
    rw [Finset.length_toList]
    calc S.activeRoots.card ≤ (orthantRoots D S.rootLevel).card :=
          Finset.card_le_card S.activeRoots_subset
      _ = 2 ^ (D - 1) := card_orthantRoots D S.rootLevel
      _ ≤ 2 ^ D := Nat.pow_le_pow_right (by omega) (Nat.sub_le D 1)
  have htc_spec := buildOrthantsTCM_spec k' hk'_ge2 S.vertices S.activeRoots.toList
    (fun r hr => S.activeRoots_subset_vertices (Finset.mem_toList.mp hr))
  have hp_spec := attachPointsM_spec P.toList
  set tcEdges := (buildOrthantsTCM k' S.vertices.toList S.activeRoots.toList).ret
  set pEdges := (attachPointsM P.toList).ret
  -- 1. Steiner vertex count
  have hSteiner : (buildHyperbolicSpannerM k P hP).ret.vertices.card - P.card ≤
      400 * 2 ^ (5 * D) * n :=
    (buildHyperbolicSpannerM_vertices_card_sub_le k P hP).trans hS_V
  -- 2. Edge count
  set A := 2 ^ D
  have hA_pos : 1 ≤ A := Nat.one_le_two_pow
  have hA5 : A ^ 5 = 2 ^ (5 * D) := by rw [show A = 2 ^ D from rfl, ← pow_mul, Nat.mul_comm]
  have hA7 : A ^ 7 = 2 ^ (7 * D) := by rw [show A = 2 ^ D from rfl, ← pow_mul, Nat.mul_comm]
  have hA11 : A ^ 11 = 2 ^ (11 * D) := by rw [show A = 2 ^ D from rfl, ← pow_mul, Nat.mul_comm]
  have hEdges : (buildHyperbolicSpannerM k P hP).ret.edges.card ≤
      10 ^ 7 * 2 ^ (11 * D) * n * rowInverseAckermann k n := by
    have hcard : (buildHyperbolicSpannerM k P hP).ret.edges.card ≤
        tcEdges.length + S.horizEdges.card + pEdges.length :=
      buildHyperbolicSpannerM_edges_card_le k P hP
    have he2 : S.horizEdges.card ≤ 500 * A ^ 5 * n :=
      (Finset.card_le_card S.horizEdges_subset).trans (by rw [← hA5] at hS_E; exact hS_E)
    have he3 : pEdges.length ≤ n := hp_spec.1.trans (by simp [n])
    have hrow_sc : rowInverseAckermann k' S.vertices.card ≤
        (800 * A ^ 5 + 20) * rowInverseAckermann k n := by
      have hC_pos : 1 ≤ 400 * A ^ 5 := Nat.mul_pos (by omega) (Nat.one_le_pow 5 A hA_pos)
      have hmono := rowInverseAckermann_mono k' (show S.vertices.card ≤ 400 * A ^ 5 * n by
        rw [hA5]; exact hS_V)
      have hsc := rowInverseAckermann_max2_mul_le hk hC_pos hn_pos
      have heq : 2 * (400 * A ^ 5) + 20 = 800 * A ^ 5 + 20 := by ring
      rw [heq] at hsc
      exact hmono.trans hsc
    have htc_bd : tcEdges.length ≤ 6600000 * A ^ 11 * n * rowInverseAckermann k n := by
      have h820 : 800 * A ^ 5 + 20 ≤ 820 * A ^ 5 := by
        have : 1 ≤ A ^ 5 := Nat.one_le_pow 5 A hA_pos; omega
      have hSV' : S.vertices.card ≤ 400 * A ^ 5 * n := by rw [hA5]; exact hS_V
      calc tcEdges.length
          ≤ S.activeRoots.toList.length *
              (20 * S.vertices.card * rowInverseAckermann k' S.vertices.card) := htc_spec.1
        _ ≤ A * (20 * (400 * A ^ 5 * n) * ((820 * A ^ 5) * rowInverseAckermann k n)) :=
            Nat.mul_le_mul hS_roots (Nat.mul_le_mul (Nat.mul_le_mul_left 20 hSV')
              (hrow_sc.trans (Nat.mul_le_mul_right _ h820)))
        _ = 6560000 * A ^ 11 * n * rowInverseAckermann k n := by ring
        _ ≤ 6600000 * A ^ 11 * n * rowInverseAckermann k n :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    have hrow_pos : 1 ≤ rowInverseAckermann k n := rowInverseAckermann_pos k n
    have hA5_le : A ^ 5 ≤ A ^ 11 := Nat.pow_le_pow_right hA_pos (by omega)
    have h1_le : 1 ≤ A ^ 11 := Nat.one_le_pow 11 A hA_pos
    have he2' : 500 * A ^ 5 * n ≤ 500 * A ^ 11 * n * rowInverseAckermann k n := by
      calc 500 * A ^ 5 * n ≤ 500 * A ^ 11 * n :=
            Nat.mul_le_mul_right n (Nat.mul_le_mul_left 500 hA5_le)
        _ ≤ 500 * A ^ 11 * n * rowInverseAckermann k n := Nat.le_mul_of_pos_right _ hrow_pos
    have he3' : n ≤ A ^ 11 * n * rowInverseAckermann k n := by
      calc n ≤ A ^ 11 * n := Nat.le_mul_of_pos_left n h1_le
        _ ≤ A ^ 11 * n * rowInverseAckermann k n := Nat.le_mul_of_pos_right _ hrow_pos
    have htot : 6600000 * A ^ 11 * n * rowInverseAckermann k n +
        500 * A ^ 11 * n * rowInverseAckermann k n + A ^ 11 * n * rowInverseAckermann k n ≤
        10 ^ 7 * 2 ^ (11 * D) * n * rowInverseAckermann k n := by
      rw [← hA11]
      set Z := A ^ 11 * n * rowInverseAckermann k n
      have h1 : 6600000 * A ^ 11 * n * rowInverseAckermann k n = 6600000 * Z := by ring
      have h2 : 500 * A ^ 11 * n * rowInverseAckermann k n = 500 * Z := by ring
      have h3 : 10 ^ 7 * A ^ 11 * n * rowInverseAckermann k n = 10 ^ 7 * Z := by ring
      omega
    omega
  -- 3. Time bound
  have hTime : (buildHyperbolicSpannerM k P hP).time ≤
      10 ^ 6 * 2 ^ (7 * D) * n * (Nat.clog 2 (n + 1) + 1) := by
    unfold buildHyperbolicSpannerM buildHyperbolicSpannerRawM
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, Nat.add_zero]
    set L0 := Nat.clog 2 (n + 1) + 1
    have hL0_pos : 1 ≤ L0 := by omega
    have hD_le_A : D ≤ A := Nat.lt_two_pow_self.le
    have hSV' : S.vertices.card ≤ 400 * A ^ 5 * n := by rw [hA5]; exact hS_V
    have hlogSV : Nat.clog 2 (S.vertices.card + 1) + 1 ≤ 16 * A * L0 := by
      have hsz : S.vertices.card + 1 ≤ 512 * A ^ 5 * (n + 1) := by
        have : 1 ≤ A ^ 5 := Nat.one_le_pow 5 A hA_pos; nlinarith [hSV']
      have h1 := (Nat.clog_monotone 2 hsz).trans (clog2_mul_le_add (512 * A ^ 5) (n + 1))
      have h2 := clog2_mul_le_add 512 (A ^ 5)
      have h512 : Nat.clog 2 512 = 9 := by decide
      have hA5log : Nat.clog 2 (A ^ 5) = 5 * D := by
        rw [hA5]; exact Nat.clog_pow 2 (5 * D) one_lt_two
      set AL0 := A * L0
      have hAL0_pos : 1 ≤ AL0 := Nat.mul_pos hA_pos hL0_pos
      have h5D : 5 * D ≤ 5 * AL0 := by
        calc 5 * D ≤ 5 * A := Nat.mul_le_mul_left 5 hD_le_A
          _ ≤ 5 * A * L0 := Nat.le_mul_of_pos_right _ hL0_pos
          _ = 5 * AL0 := by ring
      have hL0_le : L0 ≤ AL0 := Nat.le_mul_of_pos_left L0 hA_pos
      have h16 : 16 * A * L0 = 16 * AL0 := by ring
      omega
    have ht_S : (buildDiscreteSpannerM bP hbP_ne).time ≤ 20000 * A ^ 7 * n * L0 := by
      rw [hA7]
      exact hbds.2.2.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hbP_card)
        (Nat.add_le_add_right (Nat.clog_monotone 2 (by omega)) 1))
    have ht_tc : (buildOrthantsTCM k' S.vertices.toList S.activeRoots.toList).time ≤
        200000 * A ^ 7 * n * L0 := by
      set Vc := S.vertices.card
      have hVc_pos : 1 ≤ Vc := by
        obtain ⟨p₀, hp₀⟩ := hP
        exact Finset.card_pos.mpr ⟨embedToDisc p₀, S.points_subset (Finset.mem_image_of_mem _ hp₀)⟩
      have hlog_le : Nat.clog 2 Vc ≤ Nat.clog 2 (Vc + 1) + 1 :=
        (Nat.clog_monotone 2 (Nat.le_succ Vc)).trans (Nat.le_succ _)
      have hinner : Vc + Vc * Nat.clog 2 Vc + (2 * Vc + 1) +
          16 * Vc * (Nat.clog 2 (Vc + 1) + 1) ≤ 21 * Vc * (Nat.clog 2 (Vc + 1) + 1) := by
        have h1 : Vc * Nat.clog 2 Vc ≤ Vc * (Nat.clog 2 (Vc + 1) + 1) :=
          Nat.mul_le_mul_left Vc hlog_le
        have h2 : 4 * Vc ≤ 4 * Vc * (Nat.clog 2 (Vc + 1) + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        set Q := Vc * (Nat.clog 2 (Vc + 1) + 1)
        have h16Q : 16 * Vc * (Nat.clog 2 (Vc + 1) + 1) = 16 * Q := by ring
        have h4Q : 4 * Vc * (Nat.clog 2 (Vc + 1) + 1) = 4 * Q := by ring
        have h21Q : 21 * Vc * (Nat.clog 2 (Vc + 1) + 1) = 21 * Q := by ring
        omega
      calc (buildOrthantsTCM k' S.vertices.toList S.activeRoots.toList).time
          ≤ S.activeRoots.toList.length * (21 * Vc * (Nat.clog 2 (Vc + 1) + 1)) :=
            htc_spec.2.1.trans (Nat.mul_le_mul_left _ hinner)
        _ ≤ A * (21 * (400 * A ^ 5 * n) * (16 * A * L0)) :=
            Nat.mul_le_mul hS_roots (Nat.mul_le_mul (Nat.mul_le_mul_left 21 hSV') hlogSV)
        _ = 134400 * A ^ 7 * n * L0 := by ring
        _ ≤ 200000 * A ^ 7 * n * L0 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    have ht_p : (attachPointsM P.toList).time = n := by rw [hp_spec.2.1, Finset.length_toList]
    have hn_le : n ≤ A ^ 7 * n * L0 := by
      have : 1 ≤ A ^ 7 := Nat.one_le_pow 7 A hA_pos
      calc n ≤ A ^ 7 * n := Nat.le_mul_of_pos_left n this
        _ ≤ A ^ 7 * n * L0 := Nat.le_mul_of_pos_right _ hL0_pos
    set U := A ^ 7 * n * L0
    have hU_eq : 10 ^ 6 * 2 ^ (7 * D) * n * L0 = 10 ^ 6 * U := by rw [← hA7]; ring
    have h1 : 20000 * A ^ 7 * n * L0 = 20000 * U := by ring
    have h2 : 200000 * A ^ 7 * n * L0 = 200000 * U := by ring
    change P.card + ((buildDiscreteSpannerM bP hbP_ne).time +
      ((buildOrthantsTCM k' S.vertices.toList S.activeRoots.toList).time +
      (attachPointsM P.toList).time)) ≤ _
    omega
  -- 4. Metric lower & upper bounds for every `p, q ∈ P`
  refine ⟨hSteiner, hEdges, hTime, fun p hp q hq => ?_⟩
  set H := (buildHyperbolicSpannerM k P hP).ret
  have hSV_sub : ∀ x ∈ S.vertices, x.toPoincare ∈ H.vertices := fun _ hx =>
    buildHyperbolicSpannerM_mem_vertices_disc k P hP hx
  have hlo : hypDist p q ≤ SimpleGraph.vertexDist H.weightedGraph.graph H.weightedGraph.weight
      ⟨p, H.points_subset hp⟩ ⟨q, H.points_subset hq⟩ := by
    obtain ⟨w, -, hw⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist
      H.weightedGraph.weight_nonneg (H.weightedGraph.connected _ _)
    rw [← hw]
    exact hypDist_le_walkLength H w
  refine ⟨hlo, ?_⟩
  -- Build explicit short walk `p → b(p) → ... → b(q) → q`
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le_D : Real.log 2 ≤ Real.log D :=
    Real.log_le_log two_pos (by exact_mod_cast hD)
  have hone_lt_2log2 : (1 : ℝ) < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  set Cstep : ℝ := Real.log D + 2 + 6 * Real.log 2
  have hCstep_le : Cstep ≤ 11 * Real.log D := by linarith
  -- Any `≤ r`-hop directed TC path `a → ... → b` gives a walk in `H` of length
  -- `≤ ln 2 * d1 a b + r * Cstep`
  have htc_walk : ∀ (hops : ℕ) (a b : DiscPoint D) (ha : a ∈ S.vertices) (hb : b ∈ S.vertices),
      SizedTree.ReachIn tcEdges hops a b →
      ∃ w : H.weightedGraph.graph.Walk
        ⟨a.toPoincare, hSV_sub a ha⟩ ⟨b.toPoincare, hSV_sub b hb⟩,
        SimpleGraph.walkLength H.weightedGraph.weight w ≤
          Real.log 2 * (d1 a b : ℝ) + (hops : ℝ) * Cstep := by
    intro hops a b ha hb hreach
    induction hreach with
    | refl u h' =>
      refine ⟨.nil, ?_⟩
      simp only [SimpleGraph.walkLength_nil, d1_self, Nat.cast_zero, mul_zero, zero_add]
      exact mul_nonneg (Nat.cast_nonneg h') (by linarith)
    | @step u mid v h' he hrest ih =>
      obtain ⟨huV, hmidV, hanc_um⟩ := htc_spec.2.2.1 (u, mid) he
      obtain ⟨wrest, hwrest⟩ := ih hmidV hb
      have hadj : H.weightedGraph.graph.Adj
          ⟨u.toPoincare, hSV_sub u ha⟩ ⟨mid.toPoincare, hSV_sub mid hmidV⟩ :=
        (H.adj_iff _ _).mpr (buildHyperbolicSpannerM_mem_edges_tc k P hP he)
      -- Also `mid` is an ancestor-or-equal of `v` by induction on `hrest`
      have hmid_anc_v : DiscPoint.IsAncestorOrEq mid v := by
        clear ih wrest hwrest hadj he huV hanc_um hb hmidV
        induction hrest with
        | refl _ _ => exact DiscPoint.isAncestorOrEq_of_ancestor _ 0
        | step he' _ ih' =>
          have h1 := (htc_spec.2.2.1 _ he').2.2
          exact (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr h1)).trans ih'
      have hu_anc_v : DiscPoint.IsAncestorOrEq u v :=
        (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hanc_um)).trans hmid_anc_v
      have hd1_add : d1 u mid + d1 mid v = d1 u v := by
        rw [d1_comm u mid, d1_of_isAncestorOrEq
              (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hanc_um)),
            d1_comm mid v, d1_of_isAncestorOrEq hmid_anc_v,
            d1_comm u v, d1_of_isAncestorOrEq hu_anc_v]
        have l1 : mid.level < u.level := hanc_um.level_lt
        have l2 := (DiscPoint.isAncestorOrEq_iff.mp hmid_anc_v).1
        dsimp only
        omega
      have hedge_bd : hypDist u.toPoincare mid.toPoincare ≤
          Real.log 2 * (d1 u mid : ℝ) + Cstep := by
        have := (hypDist_sub_log2_d1_bounds hD u mid).2
        linarith
      refine ⟨.cons hadj wrest, ?_⟩
      rw [SimpleGraph.walkLength_cons, H.weight_eq _ _ hadj]
      have hd1_r : (d1 u mid : ℝ) + (d1 mid v : ℝ) = (d1 u v : ℝ) := by exact_mod_cast hd1_add
      push_cast
      nlinarith [hedge_bd, hwrest, hd1_r, hlog2_pos]
  -- Vertical walk for ANY `IsAncestorOrEq a b` in `S.vertices`
  have hvert_walk : ∀ (a b : DiscPoint D) (ha : a ∈ S.vertices) (hb : b ∈ S.vertices),
      DiscPoint.IsAncestorOrEq a b →
      ∃ w : H.weightedGraph.graph.Walk
        ⟨a.toPoincare, hSV_sub a ha⟩ ⟨b.toPoincare, hSV_sub b hb⟩,
        SimpleGraph.walkLength H.weightedGraph.weight w ≤
          Real.log 2 * (d1 a b : ℝ) + (k' : ℝ) * Cstep := by
    intro a b ha hb hab
    rcases DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hab with rfl | hstrict
    · refine ⟨.nil, ?_⟩
      simp only [SimpleGraph.walkLength_nil, d1_self, Nat.cast_zero, mul_zero, zero_add]
      exact mul_nonneg (Nat.cast_nonneg k') (by linarith)
    · obtain ⟨r, hr, hra⟩ := S.vertices_cover a ha
      have hreach := htc_spec.2.2.2 r (Finset.mem_toList.mpr hr) a ha b hb hra hstrict
      exact htc_walk k' a b ha hb hreach
  -- Attachment walk from `x ∈ P` to `(embedToDisc x).toPoincare`
  have hattach : ∀ (x : PoincareHalfSpace D) (hx : x ∈ P),
      ∃ w : H.weightedGraph.graph.Walk ⟨x, H.points_subset hx⟩
        ⟨(embedToDisc x).toPoincare,
          hSV_sub _ (S.points_subset (Finset.mem_image_of_mem _ hx))⟩,
        SimpleGraph.walkLength H.weightedGraph.weight w ≤ Real.log D := by
    intro x hx
    have hlogD_nn : 0 ≤ Real.log D := by linarith
    by_cases heq : x = (embedToDisc x).toPoincare
    · have hsub : (⟨x, H.points_subset hx⟩ : { z // z ∈ H.vertices }) =
          ⟨(embedToDisc x).toPoincare,
            hSV_sub _ (S.points_subset (Finset.mem_image_of_mem _ hx))⟩ :=
        Subtype.ext heq
      rw [hsub]
      exact ⟨.nil, by simp [hlogD_nn]⟩
    · have hadj : H.weightedGraph.graph.Adj ⟨x, H.points_subset hx⟩
          ⟨(embedToDisc x).toPoincare,
            hSV_sub _ (S.points_subset (Finset.mem_image_of_mem _ hx))⟩ :=
        (H.adj_iff _ _).mpr (buildHyperbolicSpannerM_mem_edges_attach k P hP
          (hp_spec.2.2.2 x (Finset.mem_toList.mpr hx) heq))
      refine ⟨.cons hadj .nil, ?_⟩
      rw [SimpleGraph.walkLength_cons, SimpleGraph.walkLength_nil, add_zero, H.weight_eq _ _ hadj]
      exact (hypDist_embed_lt_log hD x).le
  -- Combine `p → b(p) → b(q) → q`
  set a := embedToDisc p
  set b := embedToDisc q
  have ha_bP : a ∈ bP := Finset.mem_image_of_mem _ hp
  have hb_bP : b ∈ bP := Finset.mem_image_of_mem _ hq
  have haV : a ∈ S.vertices := S.points_subset ha_bP
  have hbV : b ∈ S.vertices := S.points_subset hb_bP
  obtain ⟨wp, hwp⟩ := hattach p hp
  obtain ⟨wq, hwq⟩ := hattach q hq
  -- Middle walk `a.toPoincare → b.toPoincare` of length `≤ ln 2 * d2 a b + (2 * k' + 1) * Cstep`
  have hmid : ∃ wm : H.weightedGraph.graph.Walk
      ⟨a.toPoincare, hSV_sub a haV⟩ ⟨b.toPoincare, hSV_sub b hbV⟩,
      SimpleGraph.walkLength H.weightedGraph.weight wm ≤
        Real.log 2 * (d2 a b : ℝ) + (2 * (k' : ℝ) + 1) * Cstep := by
    have hC_nn : 0 ≤ Cstep := by linarith
    by_cases hba : DiscPoint.IsAncestorOrEq b a
    · obtain ⟨w, hw⟩ := hvert_walk b a hbV haV hba
      refine ⟨w.reverse, ?_⟩
      rw [SimpleGraph.walkLength_reverse]
      have hd : d1 b a = d2 a b := by
        rw [d1_comm, d1_of_isAncestorOrEq hba, d2_of_isAncestorOrEq hba]
      rw [hd] at hw
      have hk'_nn : 0 ≤ (k' : ℝ) := Nat.cast_nonneg k'
      nlinarith
    · by_cases hab : DiscPoint.IsAncestorOrEq a b
      · obtain ⟨w, hw⟩ := hvert_walk a b haV hbV hab
        refine ⟨w, ?_⟩
        have hd : d1 a b = d2 a b := by
          rw [d1_comm, d1_of_isAncestorOrEq hab, d2_comm, d2_of_isAncestorOrEq hab]
        rw [hd] at hw
        have hk'_nn : 0 ≤ (k' : ℝ) := Nat.cast_nonneg k'
        nlinarith
      · have hbr := S.bridge_mem_horizEdges a ha_bP b hb_bP hba hab
        have hval := S.edges_valid _ _ (S.horizEdges_subset hbr)
        set u := bridgeLeft a b
        set v := bridgeRight a b
        obtain ⟨w1, hw1⟩ := hvert_walk u a hval.1 haV (bridgeLeft_isAncestorOrEq a b)
        obtain ⟨w2, hw2⟩ := hvert_walk v b hval.2.1 hbV (bridgeRight_isAncestorOrEq a b)
        have hadj : H.weightedGraph.graph.Adj
            ⟨u.toPoincare, hSV_sub u hval.1⟩ ⟨v.toPoincare, hSV_sub v hval.2.1⟩ :=
          (H.adj_iff _ _).mpr (buildHyperbolicSpannerM_mem_edges_horiz k P hP hbr)
        refine ⟨w1.reverse.append (.cons hadj w2), ?_⟩
        rw [SimpleGraph.walkLength_append, SimpleGraph.walkLength_reverse,
          SimpleGraph.walkLength_cons, H.weight_eq _ _ hadj]
        have hbr_bd : hypDist u.toPoincare v.toPoincare ≤ Real.log 2 * (d1 u v : ℝ) + Cstep := by
          have := (hypDist_sub_log2_d1_bounds hD u v).2; linarith
        have hnbr : DiscPoint.IsHorizNeighbor u v := bridgeLeft_isHorizNeighbor_bridgeRight hba hab
        have hd1_uv : d1 u v = 1 :=
          le_antisymm ((d1_le_horizDist hnbr.1).trans
            (DiscPoint.isHorizNeighbor_iff_horizDist_eq_one.mp hnbr).2.le)
            (d1_pos_of_ne hnbr.2.1)
        have hd1_au : d1 u a = (bridgeLevel a b - a.level).toNat := by
          rw [d1_comm, d1_of_isAncestorOrEq (bridgeLeft_isAncestorOrEq a b), bridgeLeft_level]
        have hd1_bv : d1 v b = (bridgeLevel a b - b.level).toNat := by
          rw [d1_comm, d1_of_isAncestorOrEq (bridgeRight_isAncestorOrEq a b), bridgeRight_level]
        have hd2_sum : (d1 u a : ℝ) + (d1 u v : ℝ) + (d1 v b : ℝ) = (d2 a b : ℝ) := by
          rw [hd1_au, hd1_uv, hd1_bv, d2_eq_of_incomparable hba hab]
          push_cast; ring
        nlinarith [hw1, hw2, hbr_bd, hd2_sum, hlog2_pos]
  obtain ⟨wm, hwm⟩ := hmid
  let wtot := wp.append (wm.append wq.reverse)
  have hvd_le := SimpleGraph.vertexDist_le H.weightedGraph.weight_nonneg wtot
  rw [SimpleGraph.walkLength_append, SimpleGraph.walkLength_append,
    SimpleGraph.walkLength_reverse] at hvd_le
  have hemb := (abs_le.mp (embed_additive_distortion_explicit hD p q).2).1
  have hk'_r : (k' : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hk'_le
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogD_nn : 0 ≤ Real.log D := by linarith
  have h28 : (2 * (k' : ℝ) + 1) * Cstep ≤ (44 * (k : ℝ) + 11) * Real.log D := by
    calc (2 * (k' : ℝ) + 1) * Cstep
        ≤ (2 * (2 * (k : ℝ)) + 1) * (11 * Real.log D) :=
          mul_le_mul (by linarith) hCstep_le (by linarith) (by linarith)
      _ = (44 * (k : ℝ) + 11) * Real.log D := by ring
  nlinarith [hvd_le, hwp, hwm, hwq, hemb, h28, hlog2_le_D, hone_lt_2log2, hk_r, hlogD_nn]

end Papers.arxiv_2402_14604
