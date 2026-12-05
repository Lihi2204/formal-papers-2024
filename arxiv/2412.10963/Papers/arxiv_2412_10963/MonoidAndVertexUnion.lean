module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Kharoof, "The geometry of simplicial
   distributions on suspension scenarios", arXiv:2412.10963 (v1),
   https://arxiv.org/abs/2412.10963v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_10963/README.md. -/

public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Papers.arxiv_2412_10963.Contextuality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Vertex Characterization on Unions, Monoid Structure, and Group Action

Formalizes the equivalence of the paper's connectedness and finite-generation predicates with
Mathlib's `SSet.IsConnected` and `SSet.Finite`, the vertex-support characterization on unions of
subcomplexes (Proposition 2.20), and the convolution monoid
structure and deterministic group action on $\mathrm{sDist}(X, \Delta_{\mathbb{Z}_m})$ from
Section 2.4 of `arXiv:2412.10963v1`.

## Main declarations

- `Papers.arxiv_2412_10963.isConnectedSSet_iff_isConnected`,
  `Papers.arxiv_2412_10963.isFinitelyGeneratedSSet_iff_finite`: equivalence of the line-chain
  connectedness and finite-generation predicates with `SSet.IsConnected` and `SSet.Finite`.
- `Papers.arxiv_2412_10963.iConvexComb_mem_convHull`,
  `Papers.arxiv_2412_10963.convexCombPair_mem_convHull`,
  `Papers.arxiv_2412_10963.exists_mem_convHull_vsupp_of_supportLe`,
  `Papers.arxiv_2412_10963.self_mem_convHull_vsupp`,
  `Papers.arxiv_2412_10963.isVertex_iff_unique_of_union`: convex-hull closure, support-bounded
  decomposition into vertices, and the vertex characterization on unions $X = A \cup B$.
- `Papers.arxiv_2412_10963.distConv`, `Papers.arxiv_2412_10963.distConvPow`,
  `Papers.arxiv_2412_10963.avgElem`, `Papers.arxiv_2412_10963.avgShift`,
  `Papers.arxiv_2412_10963.avgId`, `Papers.arxiv_2412_10963.distConv_avgElem`,
  `Papers.arxiv_2412_10963.distConv_single_avgElem`,
  `Papers.arxiv_2412_10963.distConv_uniformStdSimplex_left`,
  `Papers.arxiv_2412_10963.distConv_uniformStdSimplex_right`: convolution product on standard
  simplices, the average group in $D(\mathbb{Z}_m^2)$, and absorption of uniform distributions.
- `Papers.arxiv_2412_10963.sDistMul`, `Papers.arxiv_2412_10963.sMapZero`,
  `Papers.arxiv_2412_10963.sMapAdd`, `Papers.arxiv_2412_10963.sMapNeg`,
  `Papers.arxiv_2412_10963.sMapAct`, `Papers.arxiv_2412_10963.sMapActConvexEquiv`,
  `Papers.arxiv_2412_10963.isVertex_sMapAct_iff`,
  `Papers.arxiv_2412_10963.SupportLe.sDistMul`,
  `Papers.arxiv_2412_10963.vsupp_sMapAct`: degreewise convolution product on
  $\mathrm{sDist}(X, \Delta_{\mathbb{Z}_m})$, action of $\mathbf{sSet}(X, \Delta_{\mathbb{Z}_m})$,
  support-preorder compatibility, and vertex-support equivariance.

## Source correspondence

- Section 2.3, Section 2.4, and Section 3.2 of
  `main.tex` (`arXiv:2412.10963v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_10963

open CategoryTheory Simplicial Opposite

/-! ### 0. Pointwise Algebraic and Finiteness Instances on $\Delta_{\mathbb{Z}_m}$ -/

/-- Pointwise `AddCommGroup` structure on the $k$-simplices of $\Delta_{\mathbb{Z}_m}$. -/
instance instAddCommGroupDeltaZModObj (m : ℕ) (k : SimplexCategoryᵒᵖ) :
    AddCommGroup ((deltaZMod m).obj k) :=
  inferInstanceAs (AddCommGroup (Fin (k.unop.len + 1) → ZMod m))

/-- Canonical `Fintype` instance on the $k$-simplices of $\Delta_{\mathbb{Z}_m}$ for $m \ne 0$. -/
instance instFintypeDeltaZModObj (m : ℕ) [NeZero m] (k : SimplexCategoryᵒᵖ) :
    Fintype ((deltaZMod m).obj k) :=
  inferInstanceAs (Fintype (Fin (k.unop.len + 1) → ZMod m))

/-- Canonical `DecidableEq` instance on the $k$-simplices of $\Delta_{\mathbb{Z}_m}$. -/
instance instDecidableEqDeltaZModObj (m : ℕ) (k : SimplexCategoryᵒᵖ) :
    DecidableEq ((deltaZMod m).obj k) :=
  inferInstanceAs (DecidableEq (Fin (k.unop.len + 1) → ZMod m))

/-! ### 1. Connectedness and Finite Generation Equivalences -/

private lemma piZero_mk_δ_sub_eq {X : SSet.{0}} (s : X _⦋1⦌) (d : Fin 2) :
    SSet.π₀.mk (X.δ (1 - d) s) = SSet.π₀.mk (X.δ d s) := by
  fin_cases d
  · exact SSet.π₀.sound (SSet.Edge.mk' s)
  · exact (SSet.π₀.sound (SSet.Edge.mk' s)).symm

private def ChainFromTo (X : SSet.{0}) :
    X _⦋0⦌ → X _⦋0⦌ → List (X _⦋1⦌ × Fin 2) → Prop
  | u, v, [] => u = v
  | u, v, (s, d) :: rest => u = X.δ (1 - d) s ∧ ChainFromTo X (X.δ d s) v rest

private lemma finTwo_one_sub_one_sub (d : Fin 2) : 1 - (1 - d) = d := by
  fin_cases d <;> decide

private lemma finTwo_eq_one_sub_of_ne {d₁ d₂ : Fin 2} (h : d₁ ≠ d₂) : d₂ = 1 - d₁ := by
  fin_cases d₁ <;> fin_cases d₂ <;> simp_all

private lemma chainFromTo_append {X : SSet.{0}} {u v w : X _⦋0⦌}
    {L₁ L₂ : List (X _⦋1⦌ × Fin 2)}
    (h₁ : ChainFromTo X u v L₁) (h₂ : ChainFromTo X v w L₂) :
    ChainFromTo X u w (L₁ ++ L₂) := by
  induction L₁ generalizing u with
  | nil =>
    cases h₁
    exact h₂
  | cons hd tl ih =>
    rcases hd with ⟨s, d⟩
    exact ⟨h₁.1, ih h₁.2⟩

private lemma chainFromTo_reverse {X : SSet.{0}} {u v : X _⦋0⦌}
    {L : List (X _⦋1⦌ × Fin 2)} (h : ChainFromTo X u v L) :
    ChainFromTo X v u (L.reverse.map fun p ↦ (p.1, 1 - p.2)) := by
  induction L generalizing u with
  | nil =>
    cases h
    rfl
  | cons hd tl ih =>
    rcases hd with ⟨s, d⟩
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    refine chainFromTo_append (ih h.2) ?_
    exact ⟨by rw [finTwo_one_sub_one_sub], h.1.symm⟩

private lemma chainFromTo_of_eqvGen {X : SSet.{0}} {u v : X _⦋0⦌}
    (h : Relation.EqvGen SSet.π₀Rel u v) :
    ∃ L : List (X _⦋1⦌ × Fin 2), ChainFromTo X u v L := by
  induction h with
  | rel x y hrel =>
    rcases hrel with ⟨e⟩
    exact ⟨[(e.edge, 0)], ⟨e.src_eq.symm, e.tgt_eq⟩⟩
  | refl x =>
    exact ⟨[], rfl⟩
  | symm x y _ ih =>
    rcases ih with ⟨L, hL⟩
    exact ⟨_, chainFromTo_reverse hL⟩
  | trans x y z _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨L₁, hL₁⟩
    rcases ih₂ with ⟨L₂, hL₂⟩
    exact ⟨L₁ ++ L₂, chainFromTo_append hL₁ hL₂⟩

private lemma chainFromTo_append_elim {X : SSet.{0}} {u v : X _⦋0⦌}
    {L₁ L₂ : List (X _⦋1⦌ × Fin 2)} (h : ChainFromTo X u v (L₁ ++ L₂)) :
    ∃ w : X _⦋0⦌, ChainFromTo X u w L₁ ∧ ChainFromTo X w v L₂ := by
  induction L₁ generalizing u with
  | nil =>
    exact ⟨u, rfl, h⟩
  | cons hd tl ih =>
    rcases hd with ⟨s, d⟩
    rcases ih h.2 with ⟨w, hw₁, hw₂⟩
    exact ⟨w, ⟨h.1, hw₁⟩, hw₂⟩

private lemma exists_split_of_not_nodup_fst {α β : Type*} (L : List (α × β))
    (h : ¬ (L.map Prod.fst).Nodup) :
    ∃ (L₁ L₂ L₃ : List (α × β)) (a : α) (b₁ b₂ : β),
      L = L₁ ++ (a, b₁) :: (L₂ ++ (a, b₂) :: L₃) := by
  induction L with
  | nil => exact absurd List.nodup_nil h
  | cons hd tl ih =>
    rcases hd with ⟨a, b₁⟩
    rw [List.map_cons, List.nodup_cons] at h
    by_cases hmem : a ∈ tl.map Prod.fst
    · rcases List.mem_map.1 hmem with ⟨⟨a', b₂⟩, hp_mem, rfl⟩
      rcases List.append_of_mem hp_mem with ⟨L₂, L₃, rfl⟩
      exact ⟨[], L₂, L₃, a', b₁, b₂, rfl⟩
    · have htl : ¬ (tl.map Prod.fst).Nodup := fun hnd ↦ h ⟨hmem, hnd⟩
      rcases ih htl with ⟨L₁, L₂, L₃, a', b₁', b₂', rfl⟩
      exact ⟨(a, b₁) :: L₁, L₂, L₃, a', b₁', b₂', rfl⟩

private lemma exists_nodup_chainFromTo {X : SSet.{0}} {u v : X _⦋0⦌}
    (L : List (X _⦋1⦌ × Fin 2)) (hL : ChainFromTo X u v L) :
    ∃ L' : List (X _⦋1⦌ × Fin 2), ChainFromTo X u v L' ∧ (L'.map Prod.fst).Nodup := by
  suffices ∀ n : ℕ, ∀ L : List (X _⦋1⦌ × Fin 2), L.length = n → ChainFromTo X u v L →
      ∃ L' : List (X _⦋1⦌ × Fin 2), ChainFromTo X u v L' ∧ (L'.map Prod.fst).Nodup from
    this L.length L rfl hL
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro L hlen hchain
    by_cases hnd : (L.map Prod.fst).Nodup
    · exact ⟨L, hchain, hnd⟩
    · rcases exists_split_of_not_nodup_fst L hnd with ⟨L₁, L₂, L₃, s, d₁, d₂, rfl⟩
      rcases chainFromTo_append_elim hchain with ⟨w₁, hL₁, hw₁_eq, hrest₂⟩
      rcases chainFromTo_append_elim hrest₂ with ⟨w₂, _, _, hL₃⟩
      by_cases hdir : d₁ = d₂
      · subst hdir
        have hlt : (L₁ ++ (s, d₁) :: L₃).length < n := by
          rw [← hlen]
          simp only [List.length_append, List.length_cons]
          omega
        exact ih _ hlt _ rfl (chainFromTo_append hL₁ ⟨hw₁_eq, hL₃⟩)
      · have hflip : d₂ = 1 - d₁ := finTwo_eq_one_sub_of_ne hdir
        have hlt : (L₁ ++ L₃).length < n := by
          rw [← hlen]
          simp only [List.length_append, List.length_cons]
          omega
        refine ih _ hlt _ rfl (chainFromTo_append hL₁ ?_)
        rwa [hw₁_eq, ← hflip]

private lemma chainFromTo_getElem_head {X : SSet.{0}} {u v : X _⦋0⦌}
    {L : List (X _⦋1⦌ × Fin 2)} (hL : ChainFromTo X u v L) (hpos : 0 < L.length) :
    u = X.δ ((1 : Fin 2) - L[0].2) L[0].1 := by
  cases L with
  | nil => exact absurd hpos (Nat.lt_irrefl 0)
  | cons hd tl => exact hL.1

private lemma chainFromTo_getElem_last {X : SSet.{0}} {u v : X _⦋0⦌}
    {L : List (X _⦋1⦌ × Fin 2)} (hL : ChainFromTo X u v L) (hpos : 0 < L.length) :
    v = X.δ L[L.length - 1].2 L[L.length - 1].1 := by
  induction L generalizing u with
  | nil => exact absurd hpos (Nat.lt_irrefl 0)
  | cons hd tl ih =>
    cases tl with
    | nil => exact hL.2.symm
    | cons hd2 tl2 => exact ih hL.2 (Nat.succ_pos _)

private lemma chainFromTo_getElem_adj {X : SSet.{0}} {u v : X _⦋0⦌}
    {L : List (X _⦋1⦌ × Fin 2)} (hL : ChainFromTo X u v L)
    (r : ℕ) (hr : r + 1 < L.length) :
    X.δ L[r].2 L[r].1 = X.δ ((1 : Fin 2) - L[r + 1].2) L[r + 1].1 := by
  induction L generalizing u r with
  | nil => exact absurd hr (Nat.not_lt_zero _)
  | cons hd tl ih =>
    cases r with
    | zero =>
      cases tl with
      | nil => simp at hr
      | cons hd2 tl2 => exact hL.2.1
    | succ r' => exact ih hL.2 r' (Nat.lt_of_succ_lt_succ hr)

/-- The line-chain connectedness predicate `IsConnectedSSet X` is equivalent to Mathlib's
`SSet.IsConnected X`. -/
theorem isConnectedSSet_iff_isConnected (X : SSet.{0}) :
    IsConnectedSSet X ↔ X.IsConnected := by
  rw [isConnectedSSet_iff, SSet.isConnected_iff]
  constructor
  · rintro ⟨⟨x₀⟩, hconn⟩
    refine ⟨⟨fun a b ↦ ?_⟩, SSet.Nonempty.mk x₀⟩
    induction a using SSet.π₀.rec with
    | mk u =>
      induction b using SSet.π₀.rec with
      | mk v =>
        rcases hconn u v with rfl | ⟨k, hk, σ, dir, hchain, hu, hv⟩
        · rfl
        · rw [isLineChain_iff] at hchain
          have hstep : ∀ (r : ℕ) (hr : r < k),
              SSet.π₀.mk u = SSet.π₀.mk (X.δ (dir ⟨r, hr⟩) (σ ⟨r, hr⟩)) := by
            intro r
            induction r with
            | zero =>
              intro hr
              rw [hu]
              exact piZero_mk_δ_sub_eq (σ ⟨0, hr⟩) (dir ⟨0, hr⟩)
            | succ r ih =>
              intro hr
              have hr0 : r < k := Nat.lt_of_succ_lt hr
              calc
                SSet.π₀.mk u = SSet.π₀.mk (X.δ (dir ⟨r, hr0⟩) (σ ⟨r, hr0⟩)) := ih hr0
                _ = SSet.π₀.mk (X.δ (1 - dir ⟨r + 1, hr⟩) (σ ⟨r + 1, hr⟩)) := by
                  rw [hchain.2 ⟨r, hr0⟩ hr]
                _ = SSet.π₀.mk (X.δ (dir ⟨r + 1, hr⟩) (σ ⟨r + 1, hr⟩)) :=
                  piZero_mk_δ_sub_eq (σ ⟨r + 1, hr⟩) (dir ⟨r + 1, hr⟩)
          rw [hv]
          exact hstep (k - 1) (Nat.sub_lt hk Nat.one_pos)
  · rintro ⟨_, _⟩
    refine ⟨inferInstance, fun u v ↦ ?_⟩
    have hmk : SSet.π₀.mk u = SSet.π₀.mk v := Subsingleton.elim _ _
    rw [SSet.π₀.mk_eq_mk_iff] at hmk
    rcases chainFromTo_of_eqvGen hmk with ⟨L₀, hL₀⟩
    rcases exists_nodup_chainFromTo L₀ hL₀ with ⟨L, hL, hnd⟩
    cases hlen : L.length with
    | zero =>
      have hnil : L = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      exact Or.inl hL
    | succ k' =>
      right
      have hpos : 0 < L.length := by omega
      refine ⟨L.length, hpos, fun i ↦ L[i.val].1, fun i ↦ L[i.val].2, ?_, ?_, ?_⟩
      · rw [isLineChain_iff]
        refine ⟨?_, fun r hr ↦ chainFromTo_getElem_adj hL r.val hr⟩
        intro i j hij
        rw [List.nodup_iff_injective_get] at hnd
        have hget : (L.map Prod.fst).get ⟨i.val, by simp⟩ =
            (L.map Prod.fst).get ⟨j.val, by simp⟩ := by
          simpa [List.get_eq_getElem] using hij
        exact Fin.ext (by simpa using congrArg Fin.val (hnd hget))
      · exact chainFromTo_getElem_head hL hpos
      · exact chainFromTo_getElem_last hL hpos

/-- The finite-generation predicate `IsFinitelyGeneratedSSet X` is equivalent to Mathlib's
`SSet.Finite X`. -/
theorem isFinitelyGeneratedSSet_iff_finite (X : SSet.{0}) :
    IsFinitelyGeneratedSSet X ↔ X.Finite := by
  classical
  rw [isFinitelyGeneratedSSet_iff]
  constructor
  · rintro ⟨G, hG⟩
    have htop : (⨆ g : G, SSet.Subcomplex.ofSimplex g.1.2 : X.Subcomplex) = ⊤ := by
      refine le_antisymm le_top fun m x _ ↦ ?_
      induction m using Opposite.rec with
      | op m =>
        induction m using SimplexCategory.rec with
        | _ n =>
          rcases hG n x with ⟨g, hg, θ, hθ⟩
          rw [Subfunctor.iSup_obj, Set.mem_iUnion]
          exact ⟨⟨g, hg⟩, (SSet.Subcomplex.mem_ofSimplex_obj_iff g.2 x).2 ⟨θ, hθ⟩⟩
    have hfin_sup : SSet.Finite (⨆ g : G, SSet.Subcomplex.ofSimplex g.1.2 :) :=
      (SSet.finite_iSup_iff (fun g : G ↦ SSet.Subcomplex.ofSimplex g.1.2)).2 fun _ ↦
        inferInstance
    rw [htop] at hfin_sup
    exact (SSet.finite_subcomplex_top_iff X).1 hfin_sup
  · intro hfin
    have : Fintype X.N := Fintype.ofFinite X.N
    refine ⟨Finset.univ.image fun s : X.N ↦ (⟨s.dim, s.simplex⟩ : Σ d : ℕ, X _⦋d⦌), ?_⟩
    intro n x
    obtain ⟨m, f, _, y, rfl⟩ := X.exists_nonDegenerate x
    refine ⟨⟨m, y.1⟩, ?_, f, rfl⟩
    exact Finset.mem_image.2 ⟨SSet.N.mk y.1 y.2, Finset.mem_univ _, rfl⟩

/-! ### 2. Convex Hull Closure and Vertex Characterization on Unions -/

/-- The convex hull `convHull S` is closed under arbitrary indexed formal convex combinations. -/
theorem iConvexComb_mem_convHull {A : Type*} [Convexity.ConvexSpace ℝ A] {S : Set A} {ι : Type*}
    (w : Convexity.StdSimplex ℝ ι) (f : ι → A) (hf : ∀ i, f i ∈ convHull S) :
    Convexity.iConvexComb w f ∈ convHull S := by
  have hf' : ∀ i, ∃ u : Convexity.StdSimplex ℝ S, Convexity.iConvexComb u Subtype.val = f i :=
    fun i ↦ (mem_convHull_iff S (f i)).1 (hf i)
  choose u hu using hf'
  rw [mem_convHull_iff]
  refine ⟨Convexity.iConvexComb w u, ?_⟩
  rw [← Convexity.iConvexComb_assoc]
  exact Convexity.iConvexComb_congr fun i _ ↦ hu i

/-- The convex hull `convHull S` is closed under binary convex combinations. -/
theorem convexCombPair_mem_convHull {A : Type*} [Convexity.ConvexSpace ℝ A] {S : Set A}
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) {a b : A}
    (ha : a ∈ convHull S) (hb : b ∈ convHull S) :
    Convexity.convexCombPair s t hs ht hst a b ∈ convHull S := by
  rw [Convexity.convexCombPair_def]
  refine iConvexComb_mem_convHull _ _ fun i ↦ ?_
  fin_cases i
  · exact ha
  · exact hb

/-- Every distribution in the convex hull of $\mathrm{Vsupp}(p)$ satisfies the support preorder
$q \preceq p$. -/
theorem supportLe_of_mem_convHull_vsupp {X Y : SSet.{0}} {p q : sDist X Y}
    (hq : q ∈ convHull (Vsupp p)) : SupportLe q p := by
  rw [mem_convHull_iff] at hq
  rcases hq with ⟨w, rfl⟩
  rw [supportLe_iff]
  intro n x y hne
  have hsum : w.weights.sum (fun r c ↦ c * (r.1.app (op ⦋n⦌) x).weights y) ≠ 0 := by
    rwa [← sDist.weights_iConvexComb_app]
  obtain ⟨r, _, hr_ne⟩ : ∃ r ∈ w.weights.support,
      w.weights r * (r.1.app (op ⦋n⦌) x).weights y ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hsum (Finset.sum_eq_zero hall)
  exact (supportLe_iff _ _).1 ((mem_vsupp_iff).1 r.2).2 n x y (right_ne_zero_of_mul hr_ne)

private lemma supportLe_left_of_convexCombPair {X Y : SSet.{0}} {r b c : sDist X Y}
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hr : r = Convexity.convexCombPair t (1 - t) ht0.le (sub_nonneg.2 ht1.le)
      (add_sub_cancel _ _) b c) :
    SupportLe b r := by
  rw [supportLe_iff]
  intro n x y hb
  rw [← sDist.prob_def] at hb ⊢
  have hprob := congrArg (fun d : sDist X Y ↦ d.prob x y) hr
  rw [sDist.prob_convexCombPair] at hprob
  have hb_pos : 0 < b.prob x y := lt_of_le_of_ne (b.prob_nonneg x y) (Ne.symm hb)
  have hc_nonneg : 0 ≤ (1 - t) * c.prob x y :=
    mul_nonneg (sub_nonneg.2 ht1.le) (c.prob_nonneg x y)
  have hr_pos : 0 < r.prob x y := by
    rw [hprob]
    exact add_pos_of_pos_of_nonneg (mul_pos ht0 hb_pos) hc_nonneg
  exact hr_pos.ne'

private lemma supportLe_right_of_convexCombPair {X Y : SSet.{0}} {r b c : sDist X Y}
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hr : r = Convexity.convexCombPair t (1 - t) ht0.le (sub_nonneg.2 ht1.le)
      (add_sub_cancel _ _) b c) :
    SupportLe c r := by
  rw [supportLe_iff]
  intro n x y hc
  rw [← sDist.prob_def] at hc ⊢
  have hprob := congrArg (fun d : sDist X Y ↦ d.prob x y) hr
  rw [sDist.prob_convexCombPair] at hprob
  have hc_pos : 0 < c.prob x y := lt_of_le_of_ne (c.prob_nonneg x y) (Ne.symm hc)
  have hb_nonneg : 0 ≤ t * b.prob x y := mul_nonneg ht0.le (b.prob_nonneg x y)
  have hr_pos : 0 < r.prob x y := by
    rw [hprob]
    exact add_pos_of_nonneg_of_pos hb_nonneg (mul_pos (sub_pos.2 ht1) hc_pos)
  exact hr_pos.ne'

private noncomputable def affineLineSimplex {α : Type*} [Fintype α]
    (P Q R : Convexity.StdSimplex ℝ α) (t : ℝ)
    (hnonneg : ∀ y : α, 0 ≤ P.weights y + t * (Q.weights y - R.weights y)) :
    Convexity.StdSimplex ℝ α where
  weights := Finsupp.onFinset Finset.univ
    (fun y ↦ P.weights y + t * (Q.weights y - R.weights y))
    (fun _ _ ↦ Finset.mem_univ _)
  nonneg := fun y ↦ hnonneg y
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    change ∑ y : α, (P.weights y + t * (Q.weights y - R.weights y)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      P.total_of_fintype, Q.total_of_fintype, R.total_of_fintype]
    ring

/-- Construct a simplicial distribution along the affine line $r + \alpha (b - c)$ once every
coordinate is nonnegative. -/
private noncomputable def affineLineSDist {X : SSet.{0}} {m : ℕ} [NeZero m]
    (r b c : sDist X (deltaZMod m)) (α : ℝ)
    (hnonneg : ∀ (k : SimplexCategoryᵒᵖ) (x : X.obj k) (y : (deltaZMod m).obj k),
      0 ≤ (r.app k x).weights y + α * ((b.app k x).weights y - (c.app k x).weights y)) :
    sDist X (deltaZMod m) where
  app k := ↾fun x ↦ affineLineSimplex (r.app k x) (b.app k x) (c.app k x) α (hnonneg k x)
  naturality k₁ k₂ f := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    ext y
    change (affineLineSimplex (r.app k₂ (X.map f x)) (b.app k₂ (X.map f x)) (c.app k₂ (X.map f x))
        α (hnonneg k₂ (X.map f x))).weights y =
      ((affineLineSimplex (r.app k₁ x) (b.app k₁ x) (c.app k₁ x) α
        (hnonneg k₁ x)).map ((deltaZMod m).map f)).weights y
    rw [Convexity.StdSimplex.weights_map_apply]
    change (r.app k₂ (X.map f x)).weights y +
        α * ((b.app k₂ (X.map f x)).weights y - (c.app k₂ (X.map f x)).weights y) =
      ∑ z : (deltaZMod m).obj k₁ with (deltaZMod m).map f z = y,
        ((r.app k₁ x).weights z + α * ((b.app k₁ x).weights z - (c.app k₁ x).weights z))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hmap : ∀ d : sDist X (deltaZMod m),
        (d.app k₂ (X.map f x)).weights y =
          ∑ z : (deltaZMod m).obj k₁ with (deltaZMod m).map f z = y, (d.app k₁ x).weights z :=
      fun d ↦ by
        rw [d.app_map f x, Convexity.StdSimplex.weights_map_apply]
    rw [hmap r, hmap b, hmap c]

private lemma affineLineSDist_prob {X : SSet.{0}} {m : ℕ} [NeZero m]
    (r b c : sDist X (deltaZMod m)) (α : ℝ) (hnonneg) {n : ℕ} (x : X _⦋n⦌)
    (y : (deltaZMod m) _⦋n⦌) :
    (affineLineSDist r b c α hnonneg).prob x y =
      r.prob x y + α * (b.prob x y - c.prob x y) := by
  rw [sDist.prob_def, sDist.prob_def, sDist.prob_def, sDist.prob_def]
  rfl

private lemma affineLine_nonneg_of_generators {X : SSet.{0}} {m : ℕ} [NeZero m]
    (G : Finset (Σ d : ℕ, X _⦋d⦌))
    (hG : ∀ (n : ℕ) (x : X _⦋n⦌), ∃ g ∈ G, ∃ θ : ⦋n⦌ ⟶ ⦋g.1⦌, X.map θ.op g.2 = x)
    (r b c : sDist X (deltaZMod m)) (α : ℝ)
    (hgen : ∀ g ∈ G, ∀ z : (deltaZMod m) _⦋g.1⦌,
      0 ≤ r.prob g.2 z + α * (b.prob g.2 z - c.prob g.2 z)) :
    ∀ (k : SimplexCategoryᵒᵖ) (x : X.obj k) (y : (deltaZMod m).obj k),
      0 ≤ (r.app k x).weights y + α * ((b.app k x).weights y - (c.app k x).weights y) := by
  intro k x y
  induction k using Opposite.rec with
  | op k =>
    induction k using SimplexCategory.rec with
    | _ n =>
      rcases hG n x with ⟨g, hg, θ, rfl⟩
      have hmap : ∀ d : sDist X (deltaZMod m),
          (d.app (op ⦋n⦌) (X.map θ.op g.2)).weights y =
            ∑ z : (deltaZMod m) _⦋g.1⦌ with (deltaZMod m).map θ.op z = y, d.prob g.2 z :=
        fun d ↦ by
          rw [d.app_map θ.op g.2, Convexity.StdSimplex.weights_map_apply]
          simp only [sDist.prob_def]
      rw [hmap r, hmap b, hmap c, ← Finset.sum_sub_distrib, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_nonneg fun z _ ↦ hgen g hg z

private noncomputable def actSupp {X : SSet.{0}} {m : ℕ} [NeZero m]
    (G : Finset (Σ d : ℕ, X _⦋d⦌)) (r : sDist X (deltaZMod m)) :
    Finset (Σ g : G, (deltaZMod m) _⦋g.1.1⦌) :=
  by
    classical
    exact Finset.univ.filter fun z ↦ r.prob z.1.1.2 z.2 ≠ 0

private lemma mem_actSupp_iff {X : SSet.{0}} {m : ℕ} [NeZero m]
    (G : Finset (Σ d : ℕ, X _⦋d⦌)) (r : sDist X (deltaZMod m))
    (z : Σ g : G, (deltaZMod m) _⦋g.1.1⦌) :
    z ∈ actSupp G r ↔ r.prob z.1.1.2 z.2 ≠ 0 := by
  classical
  simp [actSupp]

private lemma exists_extremal_step {X : SSet.{0}} {m : ℕ} [NeZero m]
    (G : Finset (Σ d : ℕ, X _⦋d⦌))
    (hG : ∀ (n : ℕ) (x : X _⦋n⦌), ∃ g ∈ G, ∃ θ : ⦋n⦌ ⟶ ⦋g.1⦌, X.map θ.op g.2 = x)
    (r b c : sDist X (deltaZMod m)) (hbr : SupportLe b r) (hcr : SupportLe c r)
    (hneg : ∃ g ∈ G, ∃ z : (deltaZMod m) _⦋g.1⦌, b.prob g.2 z - c.prob g.2 z < 0) :
    ∃ (α : ℝ) (q : sDist X (deltaZMod m)),
      0 < α ∧
      (∀ (n : ℕ) (x : X _⦋n⦌) (y : (deltaZMod m) _⦋n⦌),
        q.prob x y = r.prob x y + α * (b.prob x y - c.prob x y)) ∧
      SupportLe q r ∧ (actSupp G q).card < (actSupp G r).card := by
  classical
  have hr_ne_of_diff : ∀ (g : G) (z : (deltaZMod m) _⦋g.1.1⦌),
      b.prob g.1.2 z ≠ c.prob g.1.2 z → r.prob g.1.2 z ≠ 0 := by
    intro g z hne hr0
    have hb0 : b.prob g.1.2 z = 0 := by
      by_contra hb
      exact (supportLe_iff _ _).1 hbr g.1.1 g.1.2 z (by rwa [← sDist.prob_def])
        (by rwa [← sDist.prob_def])
    have hc0 : c.prob g.1.2 z = 0 := by
      by_contra hc
      exact (supportLe_iff _ _).1 hcr g.1.1 g.1.2 z (by rwa [← sDist.prob_def])
        (by rwa [← sDist.prob_def])
    exact hne (hb0.trans hc0.symm)
  let Sneg : Finset (Σ g : G, (deltaZMod m) _⦋g.1.1⦌) :=
    (actSupp G r).filter fun z ↦ b.prob z.1.1.2 z.2 - c.prob z.1.1.2 z.2 < 0
  have hSneg_ne : Sneg.Nonempty := by
    rcases hneg with ⟨g₀, hg₀, z₀, hz₀⟩
    refine ⟨⟨⟨g₀, hg₀⟩, z₀⟩, Finset.mem_filter.2 ⟨(mem_actSupp_iff G r _).2 ?_, hz₀⟩⟩
    exact hr_ne_of_diff ⟨g₀, hg₀⟩ z₀ (sub_ne_zero.1 hz₀.ne)
  obtain ⟨zPos, hzPos_mem, hzPos_min⟩ := Finset.exists_min_image Sneg
    (fun z ↦ r.prob z.1.1.2 z.2 / (c.prob z.1.1.2 z.2 - b.prob z.1.1.2 z.2)) hSneg_ne
  set α : ℝ := r.prob zPos.1.1.2 zPos.2 / (c.prob zPos.1.1.2 zPos.2 - b.prob zPos.1.1.2 zPos.2)
  have hα_pos : 0 < α := by
    have h1 : r.prob zPos.1.1.2 zPos.2 ≠ 0 :=
      (mem_actSupp_iff G r zPos).1 (Finset.mem_filter.1 hzPos_mem).1
    have h2 : 0 < c.prob zPos.1.1.2 zPos.2 - b.prob zPos.1.1.2 zPos.2 := by
      linarith [(Finset.mem_filter.1 hzPos_mem).2]
    exact div_pos (lt_of_le_of_ne (r.prob_nonneg _ _) (Ne.symm h1)) h2
  have hnonneg := affineLine_nonneg_of_generators G hG r b c α fun g hg z ↦ by
    by_cases hsign : b.prob g.2 z - c.prob g.2 z < 0
    · have hz_mem : (⟨⟨g, hg⟩, z⟩ : Σ g : G, (deltaZMod m) _⦋g.1.1⦌) ∈ Sneg :=
        Finset.mem_filter.2 ⟨(mem_actSupp_iff G r _).2
          (hr_ne_of_diff ⟨g, hg⟩ z (sub_ne_zero.1 hsign.ne)), hsign⟩
      have hden : 0 < c.prob g.2 z - b.prob g.2 z := by linarith
      have hmul : α * (c.prob g.2 z - b.prob g.2 z) ≤ r.prob g.2 z :=
        (le_div_iff₀ hden).1 (hzPos_min _ hz_mem)
      linarith
    · exact add_nonneg (r.prob_nonneg _ _) (mul_nonneg hα_pos.le (not_lt.1 hsign))
  let q : sDist X (deltaZMod m) := affineLineSDist r b c α hnonneg
  have hqr : SupportLe q r := by
    rw [supportLe_iff]
    intro n x y hne hr0
    rw [← sDist.prob_def] at hne hr0
    have hb0 : b.prob x y = 0 := by
      by_contra hb
      exact (supportLe_iff _ _).1 hbr n x y (by rwa [← sDist.prob_def])
        (by rwa [← sDist.prob_def])
    have hc0 : c.prob x y = 0 := by
      by_contra hc
      exact (supportLe_iff _ _).1 hcr n x y (by rwa [← sDist.prob_def])
        (by rwa [← sDist.prob_def])
    have hq0 : q.prob x y = 0 := by
      rw [affineLineSDist_prob, hb0, hc0, hr0]
      ring
    exact hne hq0
  have hcard : (actSupp G q).card < (actSupp G r).card := by
    refine Finset.card_lt_card ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
    · refine (mem_actSupp_iff G r z).2 ?_
      rw [sDist.prob_def]
      exact (supportLe_iff _ _).1 hqr z.1.1.1 z.1.1.2 z.2
        (by rw [← sDist.prob_def]; exact (mem_actSupp_iff G q z).1 hz)
    · have hz_ne : q.prob zPos.1.1.2 zPos.2 ≠ 0 :=
        (mem_actSupp_iff G q zPos).1 (hsub (Finset.mem_filter.1 hzPos_mem).1)
      have hden : c.prob zPos.1.1.2 zPos.2 - b.prob zPos.1.1.2 zPos.2 ≠ 0 := by
        linarith [(Finset.mem_filter.1 hzPos_mem).2]
      have hz_zero : q.prob zPos.1.1.2 zPos.2 = 0 := by
        rw [affineLineSDist_prob]
        dsimp [α]
        field_simp [hden]
        ring
      exact hz_ne hz_zero
  exact ⟨α, q, hα_pos, fun n x y ↦ affineLineSDist_prob r b c α hnonneg x y, hqr, hcard⟩

/-- On a finitely generated simplicial set with outcome space $\Delta_{\mathbb{Z}_m}$, every
simplicial distribution $r$ supported inside $s$ ($r \preceq s$) lies in the convex hull of
$\mathrm{Vsupp}(s)$. -/
theorem exists_mem_convHull_vsupp_of_supportLe {X : SSet.{0}} (hX : IsFinitelyGeneratedSSet X)
    (m : ℕ) [NeZero m] {r s : sDist X (deltaZMod m)} (hrs : SupportLe r s) :
    r ∈ convHull (Vsupp s) := by
  classical
  rw [isFinitelyGeneratedSSet_iff] at hX
  rcases hX with ⟨G, hG⟩
  suffices ∀ N : ℕ, ∀ r : sDist X (deltaZMod m),
      (actSupp G r).card = N → SupportLe r s → r ∈ convHull (Vsupp s) from
    this (actSupp G r).card r rfl hrs
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro r hcard hrs
    by_cases hv : IsVertex r
    · exact subset_convHull (Vsupp s) ((mem_vsupp_iff).2 ⟨hv, hrs⟩)
    · rw [isVertex_iff] at hv
      push Not at hv
      rcases hv with ⟨b, c, t, ht0, ht1, hr_eq, hbc⟩
      have hbr : SupportLe b r := supportLe_left_of_convexCombPair ht0 ht1 hr_eq
      have hcr : SupportLe c r := supportLe_right_of_convexCombPair ht0 ht1 hr_eq
      have hdiff_ex : ∃ g ∈ G, ∃ z : (deltaZMod m) _⦋g.1⦌, b.prob g.2 z ≠ c.prob g.2 z := by
        by_contra hall
        push Not at hall
        apply hbc
        apply sDist.ext
        intro n x
        rcases hG n x with ⟨g, hg, θ, rfl⟩
        rw [b.app_map θ.op g.2, c.app_map θ.op g.2]
        congr 1
        ext z
        simpa [sDist.prob_def] using hall g hg z
      rcases hdiff_ex with ⟨g₀, hg₀, z₀, hz₀⟩
      have hex_neg : ∀ u v : sDist X (deltaZMod m), u.prob g₀.2 z₀ ≠ v.prob g₀.2 z₀ →
          ∃ g ∈ G, ∃ z : (deltaZMod m) _⦋g.1⦌, u.prob g.2 z - v.prob g.2 z < 0 := by
        intro u v huv
        have hsum : ∑ z : (deltaZMod m) _⦋g₀.1⦌, (u.prob g₀.2 z - v.prob g₀.2 z) = 0 := by
          rw [Finset.sum_sub_distrib]
          have hu1 : ∑ z : (deltaZMod m) _⦋g₀.1⦌, u.prob g₀.2 z = 1 := by
            simp only [sDist.prob_def]
            exact (u.app (op ⦋g₀.1⦌) g₀.2).total_of_fintype
          have hv1 : ∑ z : (deltaZMod m) _⦋g₀.1⦌, v.prob g₀.2 z = 1 := by
            simp only [sDist.prob_def]
            exact (v.app (op ⦋g₀.1⦌) g₀.2).total_of_fintype
          linarith
        refine ⟨g₀, hg₀, ?_⟩
        by_contra hnone
        push Not at hnone
        have hall0 : ∀ z ∈ (Finset.univ : Finset ((deltaZMod m) _⦋g₀.1⦌)),
            u.prob g₀.2 z - v.prob g₀.2 z = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hnone z).1 hsum
        exact huv (sub_eq_zero.1 (hall0 z₀ (Finset.mem_univ _)))
      obtain ⟨aPos, qPos, haPos_pos, hqPos_prob, hqPos_le, hcardPos⟩ :=
        exists_extremal_step G hG r b c hbr hcr (hex_neg b c hz₀)
      obtain ⟨β, qNeg, hβ_pos, hqNeg_prob, hqNeg_le, hcardNeg⟩ :=
        exists_extremal_step G hG r c b hcr hbr (hex_neg c b hz₀.symm)
      have hqPos_mem : qPos ∈ convHull (Vsupp s) :=
        ih (actSupp G qPos).card (hcard ▸ hcardPos) qPos rfl (hqPos_le.trans hrs)
      have hqNeg_mem : qNeg ∈ convHull (Vsupp s) :=
        ih (actSupp G qNeg).card (hcard ▸ hcardNeg) qNeg rfl (hqNeg_le.trans hrs)
      have hsum_pos : 0 < aPos + β := add_pos haPos_pos hβ_pos
      have hlam_nonneg : 0 ≤ β / (aPos + β) := div_nonneg hβ_pos.le hsum_pos.le
      have hmu_nonneg : 0 ≤ aPos / (aPos + β) := div_nonneg haPos_pos.le hsum_pos.le
      have hlam_add : β / (aPos + β) + aPos / (aPos + β) = 1 := by
        field_simp [hsum_pos.ne']
        ring
      have hr_comb : r = Convexity.convexCombPair (β / (aPos + β)) (aPos / (aPos + β))
          hlam_nonneg hmu_nonneg hlam_add qPos qNeg := by
        apply sDist.ext_prob
        intro n x y
        rw [sDist.prob_convexCombPair, hqPos_prob n x y, hqNeg_prob n x y]
        field_simp [hsum_pos.ne']
        ring
      rw [hr_comb]
      exact convexCombPair_mem_convHull hlam_nonneg hmu_nonneg hlam_add hqPos_mem hqNeg_mem

/-- On a finitely generated simplicial set with outcome space $\Delta_{\mathbb{Z}_m}$, every
simplicial distribution $p$ lies in the convex hull of its vertex support $\mathrm{Vsupp}(p)$. -/
theorem self_mem_convHull_vsupp {X : SSet.{0}} (hX : IsFinitelyGeneratedSSet X)
    (m : ℕ) [NeZero m] (p : sDist X (deltaZMod m)) :
    p ∈ convHull (Vsupp p) :=
  exists_mem_convHull_vsupp_of_supportLe hX m (SupportLe.refl p)

/-- On a finitely generated simplicial set with outcome space $\Delta_{\mathbb{Z}_m}$, a vertex
$p$ is the unique distribution supported inside $p$ ($q \preceq p \implies q = p$). -/
theorem eq_of_isVertex_of_supportLe {X : SSet.{0}} (hX : IsFinitelyGeneratedSSet X)
    (m : ℕ) [NeZero m] {p q : sDist X (deltaZMod m)} (hp : IsVertex p) (hqp : SupportLe q p) :
    q = p := by
  classical
  rw [isFinitelyGeneratedSSet_iff] at hX
  rcases hX with ⟨G, hG⟩
  by_cases hne : (actSupp G p).Nonempty
  · obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
      Finset.exists_min_image (actSupp G p) (fun z ↦ p.prob z.1.1.2 z.2) hne
    set ε : ℝ := p.prob z₀.1.1.2 z₀.2
    have hε_pos : 0 < ε :=
      lt_of_le_of_ne (p.prob_nonneg _ _) (Ne.symm ((mem_actSupp_iff G p z₀).1 hz₀_mem))
    have hnonneg := affineLine_nonneg_of_generators G hG p p q ε fun g hg z ↦ by
      by_cases hpz : p.prob g.2 z = 0
      · have hqz : q.prob g.2 z = 0 := by
          by_contra hq
          exact (supportLe_iff _ _).1 hqp g.1 g.2 z (by rwa [← sDist.prob_def])
            (by rwa [← sDist.prob_def])
        rw [hpz, hqz]
        linarith
      · have hz_mem : (⟨⟨g, hg⟩, z⟩ : Σ g : G, (deltaZMod m) _⦋g.1.1⦌) ∈ actSupp G p :=
          (mem_actSupp_iff G p _).2 hpz
        have hε_le : ε ≤ p.prob g.2 z := hz₀_min _ hz_mem
        have hq_le : q.prob g.2 z ≤ 1 := q.prob_le_one g.2 z
        nlinarith
    let r : sDist X (deltaZMod m) := affineLineSDist p p q ε hnonneg
    have h1ε_pos : 0 < 1 + ε := by linarith
    have ht0 : 0 < (1 + ε)⁻¹ := inv_pos.2 h1ε_pos
    have ht1 : (1 + ε)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]
      exact Or.inr (by linarith)
    have hp_comb : p = Convexity.convexCombPair (1 + ε)⁻¹ (1 - (1 + ε)⁻¹) ht0.le
        (sub_nonneg.2 ht1.le) (add_sub_cancel _ _) r q := by
      apply sDist.ext_prob
      intro n x y
      rw [sDist.prob_convexCombPair, affineLineSDist_prob]
      field_simp [h1ε_pos.ne']
      ring
    have hrq : r = q := (isVertex_iff p).1 hp r q (1 + ε)⁻¹ ht0 ht1 hp_comb
    rw [hrq, Convexity.convexCombPair_same] at hp_comb
    exact hp_comb.symm
  · apply sDist.ext
    intro n x
    rcases hG n x with ⟨g, hg, θ, rfl⟩
    obtain ⟨y, hy⟩ := (p.app (op ⦋g.1⦌) g.2).support_weights_nonempty
    exact (hne ⟨⟨⟨g, hg⟩, y⟩, (mem_actSupp_iff G p _).2
      (by rw [sDist.prob_def]; exact Finsupp.mem_support_iff.1 hy)⟩).elim

/-- Vertex characterization on a union of subcomplexes $X = A \cup B$: on a finitely generated
simplicial set $X$ with $A \sqcup B = \top$, a distribution $p \in \mathrm{sDist}(X,
\Delta_{\mathbb{Z}_m})$ is a vertex if and only if $p$ is the unique distribution whose
restrictions to $A$ and $B$ belong to $\mathrm{conv}(\mathrm{Vsupp}(p|_A))$ and
$\mathrm{conv}(\mathrm{Vsupp}(p|_B))$, respectively. -/
theorem isVertex_iff_unique_of_union {X : SSet.{0}} (hX : IsFinitelyGeneratedSSet X)
    (A B : X.Subcomplex) (hAB : A ⊔ B = ⊤) (m : ℕ) [NeZero m]
    (p : sDist X (deltaZMod m)) :
    IsVertex p ↔
      ((restrictSDist A p ∈ convHull (Vsupp (restrictSDist A p)) ∧
          restrictSDist B p ∈ convHull (Vsupp (restrictSDist B p))) ∧
        ∀ q : sDist X (deltaZMod m),
          restrictSDist A q ∈ convHull (Vsupp (restrictSDist A p)) →
          restrictSDist B q ∈ convHull (Vsupp (restrictSDist B p)) →
          q = p) := by
  have hXfin : X.Finite := (isFinitelyGeneratedSSet_iff_finite X).1 hX
  have hA : IsFinitelyGeneratedSSet A := (isFinitelyGeneratedSSet_iff_finite A).2 inferInstance
  have hB : IsFinitelyGeneratedSSet B := (isFinitelyGeneratedSSet_iff_finite B).2 inferInstance
  have hrew : ∀ (C : X.Subcomplex) (d : sDist X (deltaZMod m)) {n : ℕ}
      (x : (C : SSet.{0}) _⦋n⦌) (y : (deltaZMod m) _⦋n⦌),
      ((restrictSDist C d).app (op ⦋n⦌) x).weights y = (d.app (op ⦋n⦌) x.1).weights y :=
    fun C d _ x y ↦ by rw [← sDist.prob_def, restrictSDist_prob, sDist.prob_def]
  constructor
  · intro hp
    refine ⟨⟨self_mem_convHull_vsupp hA m _, self_mem_convHull_vsupp hB m _⟩, ?_⟩
    intro q hAq hBq
    have hAq_le : SupportLe (restrictSDist A q) (restrictSDist A p) :=
      supportLe_of_mem_convHull_vsupp hAq
    have hBq_le : SupportLe (restrictSDist B q) (restrictSDist B p) :=
      supportLe_of_mem_convHull_vsupp hBq
    have hqp : SupportLe q p := by
      rw [supportLe_iff]
      intro n x y hqxy
      have hx : x ∈ (A ⊔ B).obj (op ⦋n⦌) := by
        rw [hAB]
        trivial
      rcases hx with hxA | hxB
      · have h := (supportLe_iff _ _).1 hAq_le n ⟨x, hxA⟩ y
        rw [hrew A q, hrew A p] at h
        exact h hqxy
      · have h := (supportLe_iff _ _).1 hBq_le n ⟨x, hxB⟩ y
        rw [hrew B q, hrew B p] at h
        exact h hqxy
    exact eq_of_isVertex_of_supportLe hX m hp hqp
  · rintro ⟨_, huniq⟩
    rw [isVertex_iff]
    intro b c t ht0 ht1 hp_eq
    have hbp : SupportLe b p := supportLe_left_of_convexCombPair ht0 ht1 hp_eq
    have hcp : SupportLe c p := supportLe_right_of_convexCombPair ht0 ht1 hp_eq
    have hrestrict_le : ∀ (C : X.Subcomplex) {r : sDist X (deltaZMod m)},
        SupportLe r p → SupportLe (restrictSDist C r) (restrictSDist C p) := by
      intro C r hrp
      rw [supportLe_iff]
      intro n x y h
      rw [hrew C r] at h
      rw [hrew C p]
      exact (supportLe_iff _ _).1 hrp n x.1 y h
    have hb_eq : b = p := huniq b
      (exists_mem_convHull_vsupp_of_supportLe hA m (hrestrict_le A hbp))
      (exists_mem_convHull_vsupp_of_supportLe hB m (hrestrict_le B hbp))
    have hc_eq : c = p := huniq c
      (exists_mem_convHull_vsupp_of_supportLe hA m (hrestrict_le A hcp))
      (exists_mem_convHull_vsupp_of_supportLe hB m (hrestrict_le B hcp))
    exact hb_eq.trans hc_eq.symm

/-! ### 3. Convolution Product on Standard Simplices and Examples -/

/-- Convolution product $P \ast Q \in D(G)$ of two finitely supported probability distributions on
an additive monoid $G$, given by $(P \ast Q)(a) = \sum_{a_1 + a_2 = a} P(a_1) Q(a_2)$. -/
noncomputable def distConv {G : Type*} [AddMonoid G]
    (P Q : Convexity.StdSimplex ℝ G) : Convexity.StdSimplex ℝ G :=
  Convexity.iConvexComb P (fun a₁ ↦ Q.map (a₁ + ·))

theorem distConv_def {G : Type*} [AddMonoid G]
    (P Q : Convexity.StdSimplex ℝ G) :
    distConv P Q = Convexity.iConvexComb P (fun a₁ ↦ Q.map (a₁ + ·)) := by rfl

/-- General `Finsupp.sum` weight formula for the convolution product `distConv P Q`. -/
theorem distConv_weights_sum {G : Type*} [AddMonoid G]
    (P Q : Convexity.StdSimplex ℝ G) (a : G) :
    (distConv P Q).weights a =
      P.weights.sum (fun a₁ r₁ ↦
        Q.weights.sum (fun a₂ r₂ ↦ Finsupp.single (a₁ + a₂) (r₁ * r₂) a)) := by
  rw [distConv_def, Convexity.StdSimplex.weights_iConvexComb, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun a₁ _ ↦ ?_
  rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Convexity.StdSimplex.weights_map,
    Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
  classical
  simp only [Finsupp.single_apply, mul_ite, mul_zero]

/-- On an additive group $G$, the convolution weight at $a \in G$ simplifies to
$\sum_{a_1} P(a_1) Q(-a_1 + a)$. -/
theorem distConv_weights_apply_group {G : Type*} [AddGroup G]
    (P Q : Convexity.StdSimplex ℝ G) (a : G) :
    (distConv P Q).weights a =
      P.weights.sum (fun a₁ r₁ ↦ r₁ * Q.weights (-a₁ + a)) := by
  rw [distConv_def, Convexity.StdSimplex.weights_iConvexComb, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun a₁ _ ↦ ?_
  rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  have ha : a = a₁ + (-a₁ + a) := (add_neg_cancel_left a₁ a).symm
  conv_lhs => rw [ha]
  rw [Convexity.StdSimplex.weights_map_apply_of_injective (add_right_injective a₁)]

/-- Finite-sum formula $(P \ast Q)(a) = \sum_{a_1 + a_2 = a} P(a_1) Q(a_2)$ on a finite additive
monoid $G$. -/
@[simp]
theorem distConv_weights_apply {G : Type*} [AddMonoid G] [Fintype G] [DecidableEq G]
    (P Q : Convexity.StdSimplex ℝ G) (a : G) :
    (distConv P Q).weights a =
      ∑ x : G × G with x.1 + x.2 = a, P.weights x.1 * Q.weights x.2 := by
  rw [distConv_weights_sum, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  have hinner : ∀ a₁ : G,
      Q.weights.sum (fun a₂ r₂ ↦ Finsupp.single (a₁ + a₂) (P.weights a₁ * r₂) a) =
        ∑ a₂ : G, if a₁ + a₂ = a then P.weights a₁ * Q.weights a₂ else 0 := by
    intro a₁
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    simp [Finsupp.single_apply]
  simp_rw [hinner]
  rw [Finset.sum_filter, Fintype.sum_prod_type]

/-- Associativity of the convolution product: $(P \ast Q) \ast R = P \ast (Q \ast R)$. -/
theorem distConv_assoc {G : Type*} [AddMonoid G]
    (P Q R : Convexity.StdSimplex ℝ G) :
    distConv (distConv P Q) R = distConv P (distConv Q R) := by
  rw [distConv_def, distConv_def, distConv_def, distConv_def, ← Convexity.iConvexComb_assoc]
  refine Convexity.iConvexComb_congr fun a₁ _ ↦ ?_
  rw [Convexity.iConvexComb_map, Convexity.map_iConvexComb]
  refine Convexity.iConvexComb_congr fun a₂ _ ↦ ?_
  change R.map (a₁ + a₂ + ·) = (R.map (a₂ + ·)).map (a₁ + ·)
  rw [Convexity.StdSimplex.map_map]
  congr 1
  funext a₃
  exact add_assoc a₁ a₂ a₃

/-- Right unit law for convolution: $P \ast \delta^0 = P$. -/
@[simp]
theorem distConv_single_zero {G : Type*} [AddMonoid G]
    (P : Convexity.StdSimplex ℝ G) :
    distConv P (Convexity.StdSimplex.single 0) = P := by
  rw [distConv_def]
  have h : (fun a₁ : G ↦ (Convexity.StdSimplex.single (R := ℝ) (0 : G)).map (a₁ + ·)) =
      Convexity.StdSimplex.single := by
    funext a₁
    rw [Convexity.StdSimplex.map_single, add_zero]
  rw [h, Convexity.StdSimplex.iConvexComb_single]

/-- Left unit law for convolution: $\delta^0 \ast Q = Q$. -/
@[simp]
theorem single_zero_distConv {G : Type*} [AddMonoid G]
    (Q : Convexity.StdSimplex ℝ G) :
    distConv (Convexity.StdSimplex.single 0) Q = Q := by
  rw [distConv_def, Convexity.iConvexComb_single]
  have h : ((0 : G) + ·) = id := funext zero_add
  rw [h, Convexity.StdSimplex.map_id]

/-- Convolution of point masses: $\delta^a \ast \delta^b = \delta^{a + b}$. -/
@[simp]
theorem distConv_single_add_single {G : Type*} [AddMonoid G] (a b : G) :
    distConv (Convexity.StdSimplex.single a) (Convexity.StdSimplex.single b) =
      Convexity.StdSimplex.single (a + b) := by
  rw [distConv_def, Convexity.iConvexComb_single, Convexity.StdSimplex.map_single]

/-- Push-forward along an additive monoid homomorphism commutes with convolution. -/
theorem distConv_map_addMonoidHom {G H : Type*} [AddMonoid G] [AddMonoid H]
    (f : G →+ H) (P Q : Convexity.StdSimplex ℝ G) :
    (distConv P Q).map f = distConv (P.map f) (Q.map f) := by
  rw [distConv_def, distConv_def, Convexity.map_iConvexComb, Convexity.iConvexComb_map]
  refine Convexity.iConvexComb_congr fun a₁ _ ↦ ?_
  change (Q.map (a₁ + ·)).map f = (Q.map f).map (f a₁ + ·)
  rw [Convexity.StdSimplex.map_map, Convexity.StdSimplex.map_map]
  congr 1
  funext a₂
  exact f.map_add a₁ a₂

/-- Convolution preserves indexed convex combinations in its first argument. -/
theorem distConv_iConvexComb_left {G ι : Type*} [AddMonoid G]
    (w : Convexity.StdSimplex ℝ ι) (P : ι → Convexity.StdSimplex ℝ G)
    (Q : Convexity.StdSimplex ℝ G) :
    distConv (Convexity.iConvexComb w P) Q =
      Convexity.iConvexComb w (fun i ↦ distConv (P i) Q) := by
  rw [distConv_def, ← Convexity.iConvexComb_assoc]
  rfl

/-- Convolution preserves indexed convex combinations in its second argument. -/
theorem distConv_iConvexComb_right {G ι : Type*} [AddMonoid G]
    (P : Convexity.StdSimplex ℝ G) (w : Convexity.StdSimplex ℝ ι)
    (Q : ι → Convexity.StdSimplex ℝ G) :
    distConv P (Convexity.iConvexComb w Q) =
      Convexity.iConvexComb w (fun i ↦ distConv P (Q i)) := by
  rw [distConv_def]
  have hmap : (fun a₁ : G ↦ (Convexity.iConvexComb w Q).map (a₁ + ·)) =
      fun a₁ : G ↦ Convexity.iConvexComb w (fun i ↦ (Q i).map (a₁ + ·)) := by
    funext a₁
    rw [Convexity.map_iConvexComb]
    rfl
  rw [hmap, Convexity.iConvexComb_comm]
  rfl

/-- Convolution is affine (preserves binary convex combinations) in its first argument. -/
theorem distConv_convexCombPair_left {G : Type*} [AddMonoid G]
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (P₁ P₂ Q : Convexity.StdSimplex ℝ G) :
    distConv (Convexity.convexCombPair s t hs ht hst P₁ P₂) Q =
      Convexity.convexCombPair s t hs ht hst (distConv P₁ Q) (distConv P₂ Q) := by
  rw [Convexity.convexCombPair_def, Convexity.convexCombPair_def, distConv_iConvexComb_left]
  refine Convexity.iConvexComb_congr fun i _ ↦ ?_
  fin_cases i <;> rfl

/-- Convolution is affine (preserves binary convex combinations) in its second argument. -/
theorem distConv_convexCombPair_right {G : Type*} [AddMonoid G]
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (P Q₁ Q₂ : Convexity.StdSimplex ℝ G) :
    distConv P (Convexity.convexCombPair s t hs ht hst Q₁ Q₂) =
      Convexity.convexCombPair s t hs ht hst (distConv P Q₁) (distConv P Q₂) := by
  rw [Convexity.convexCombPair_def, Convexity.convexCombPair_def, distConv_iConvexComb_right]
  refine Convexity.iConvexComb_congr fun i _ ↦ ?_
  fin_cases i <;> rfl

/-- Iterated convolution power $P^{\ast k}$ on an additive monoid $G$, with
$P^{\ast 0} = \delta^0$ and $P^{\ast (k + 1)} = P^{\ast k} \ast P$. -/
noncomputable def distConvPow {G : Type*} [AddMonoid G]
    (P : Convexity.StdSimplex ℝ G) : ℕ → Convexity.StdSimplex ℝ G
  | 0 => Convexity.StdSimplex.single 0
  | k + 1 => distConv (distConvPow P k) P

@[simp]
theorem distConvPow_zero {G : Type*} [AddMonoid G] (P : Convexity.StdSimplex ℝ G) :
    distConvPow P 0 = Convexity.StdSimplex.single 0 := by rfl

@[simp]
theorem distConvPow_succ {G : Type*} [AddMonoid G] (P : Convexity.StdSimplex ℝ G) (k : ℕ) :
    distConvPow P (k + 1) = distConv (distConvPow P k) P := by rfl

theorem distConvPow_one {G : Type*} [AddMonoid G] (P : Convexity.StdSimplex ℝ G) :
    distConvPow P 1 = P := by
  rw [distConvPow_succ, distConvPow_zero, single_zero_distConv]

/-- The element $S^j \in D(\mathbb{Z}_m^2)$ of the average group, assigning weight $1/m$ to every
pair $(a, a + j)$ and $0$ otherwise. -/
noncomputable def avgElem (m : ℕ) [NeZero m] (j : ZMod m) :
    Convexity.StdSimplex ℝ (ZMod m × ZMod m) :=
  (uniformStdSimplex (ZMod m)).map (fun a ↦ (a, a + j))

theorem avgElem_def (m : ℕ) [NeZero m] (j : ZMod m) :
    avgElem m j = (uniformStdSimplex (ZMod m)).map (fun a ↦ (a, a + j)) := by rfl

@[simp, grind =]
theorem avgElem_weights_apply (m : ℕ) [NeZero m] (j : ZMod m) (x : ZMod m × ZMod m) :
    (avgElem m j).weights x = if x.2 = x.1 + j then (m : ℝ)⁻¹ else 0 := by
  rw [avgElem_def]
  have hinj : Function.Injective (fun a : ZMod m ↦ (a, a + j)) :=
    fun _ _ h ↦ (Prod.mk.inj h).1
  split_ifs with h
  · have hx : x = (x.1, x.1 + j) := Prod.ext rfl h
    conv_lhs => rw [hx]
    rw [Convexity.StdSimplex.weights_map_apply_of_injective hinj,
      uniformStdSimplex_weights_apply, ZMod.card]
  · refine (Convexity.StdSimplex.mem_range_map_iff (fun a : ZMod m ↦ (a, a + j)) _).1
      ⟨uniformStdSimplex (ZMod m), rfl⟩ x ?_
    rintro ⟨a, ha⟩
    have h1 : a = x.1 := congrArg Prod.fst ha
    have h2 : a + j = x.2 := congrArg Prod.snd ha
    exact h (h2.symm.trans (by rw [h1]))

/-- The generator $S = S^1 \in D(\mathbb{Z}_m^2)$ of the average group. -/
noncomputable def avgShift (m : ℕ) [NeZero m] : Convexity.StdSimplex ℝ (ZMod m × ZMod m) :=
  avgElem m 1

theorem avgShift_def (m : ℕ) [NeZero m] : avgShift m = avgElem m 1 := by rfl

/-- The identity element $I = S^0 = S^m \in D(\mathbb{Z}_m^2)$ of the average group. -/
noncomputable def avgId (m : ℕ) [NeZero m] : Convexity.StdSimplex ℝ (ZMod m × ZMod m) :=
  avgElem m 0

theorem avgId_def (m : ℕ) [NeZero m] : avgId m = avgElem m 0 := by rfl

/-- Multiplication in the average group: $S^j \ast S^k = S^{j + k}$. -/
theorem distConv_avgElem (m : ℕ) [NeZero m] (j k : ZMod m) :
    distConv (avgElem m j) (avgElem m k) = avgElem m (j + k) := by
  ext ⟨a, b⟩
  rw [distConv_weights_apply_group, avgElem_weights_apply,
    Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _), Fintype.sum_prod_type]
  have hterm : ∀ a₁ : ZMod m,
      (∑ b₁ : ZMod m, (avgElem m j).weights (a₁, b₁) *
        (avgElem m k).weights (-(a₁, b₁) + (a, b))) =
      (m : ℝ)⁻¹ * (if b = a + (j + k) then (m : ℝ)⁻¹ else 0) := by
    intro a₁
    have hsingle : ∀ b₁ : ZMod m,
        (avgElem m j).weights (a₁, b₁) * (avgElem m k).weights (-(a₁, b₁) + (a, b)) =
        if b₁ = a₁ + j then (m : ℝ)⁻¹ * (if b = a + (j + k) then (m : ℝ)⁻¹ else 0) else 0 := by
      intro b₁
      rw [avgElem_weights_apply, avgElem_weights_apply]
      dsimp only [Prod.neg_mk, Prod.mk_add_mk]
      by_cases h₁ : b₁ = a₁ + j
      · subst h₁
        have hiff : (-(a₁ + j) + b = -a₁ + a + k) ↔ (b = a + (j + k)) := by
          constructor <;> intro h
          · calc
              b = (a₁ + j) + (-(a₁ + j) + b) := by ring
              _ = (a₁ + j) + (-a₁ + a + k) := by rw [h]
              _ = a + (j + k) := by ring
          · rw [h]
            ring
        simp only [↓reduceIte, hiff]
      · simp [h₁]
    simp_rw [hsingle]
    simp
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  split_ifs
  · field_simp [hm]
  · simp

/-- Iterated convolution of $S$ with itself $k \ge 1$ times equals $S^k$. -/
theorem distConvPow_avgShift (m : ℕ) [NeZero m] {k : ℕ} (hk : 1 ≤ k) :
    distConvPow (avgShift m) k = avgElem m (k : ZMod m) := by
  induction k with
  | zero => exact absurd hk (by decide)
  | succ k ih =>
    cases k with
    | zero => simp [avgShift_def]
    | succ k' =>
      rw [distConvPow_succ, ih (Nat.succ_pos _), avgShift_def, distConv_avgElem]
      simp [Nat.cast_add]

/-- In the average group of $D(\mathbb{Z}_m^2)$, $S^{\ast m} = I$. -/
theorem distConvPow_avgShift_self (m : ℕ) [NeZero m] :
    distConvPow (avgShift m) m = avgId m := by
  rw [distConvPow_avgShift m (Nat.pos_of_ne_zero (NeZero.ne m)), ZMod.natCast_self, avgId_def]

/-- Action of $\mathbb{Z}_m^2$ on the average group:
$\delta^{(c, d)} \ast S^j = S^{j + d - c}$. -/
theorem distConv_single_avgElem (m : ℕ) [NeZero m] (c d j : ZMod m) :
    distConv (Convexity.StdSimplex.single (c, d)) (avgElem m j) = avgElem m (j + d - c) := by
  ext ⟨a, b⟩
  rw [distConv_weights_apply_group, Convexity.StdSimplex.weights_single,
    Finsupp.sum_single_index (zero_mul _), one_mul, avgElem_weights_apply, avgElem_weights_apply]
  dsimp only [Prod.neg_mk, Prod.mk_add_mk]
  have hiff : (-d + b = -c + a + j) ↔ (b = a + (j + d - c)) := by
    constructor <;> intro h
    · calc
        b = d + (-d + b) := by ring
        _ = d + (-c + a + j) := by rw [h]
        _ = a + (j + d - c) := by ring
    · rw [h]
      ring
  simp only [hiff]

/-- On a finite additive group $G$, the uniform distribution absorbs any distribution on the
right: $U \ast P = U$. -/
theorem distConv_uniformStdSimplex_left {G : Type*} [AddGroup G] [Fintype G] [Nonempty G]
    (P : Convexity.StdSimplex ℝ G) :
    distConv (uniformStdSimplex G) P = uniformStdSimplex G := by
  ext a
  rw [distConv_weights_apply_group, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
  simp only [uniformStdSimplex_weights_apply, ← Finset.mul_sum]
  have hbij : ∑ a₁ : G, P.weights (-a₁ + a) = ∑ x : G, P.weights x :=
    Fintype.sum_equiv
      { toFun := fun a₁ ↦ -a₁ + a
        invFun := fun x ↦ a - x
        left_inv := fun a₁ ↦ by simp [sub_eq_add_neg]
        right_inv := fun x ↦ by simp [sub_eq_add_neg] }
      _ _ fun _ ↦ rfl
  rw [hbij, P.total_of_fintype, mul_one]

/-- On a finite additive group $G$, the uniform distribution absorbs any distribution on the left:
$P \ast U = U$. -/
theorem distConv_uniformStdSimplex_right {G : Type*} [AddGroup G] [Fintype G] [Nonempty G]
    (P : Convexity.StdSimplex ℝ G) :
    distConv P (uniformStdSimplex G) = uniformStdSimplex G := by
  rw [distConv_def]
  have hshift : ∀ a₁ : G, (uniformStdSimplex G).map (a₁ + ·) = uniformStdSimplex G := by
    intro a₁
    ext b
    have hb : b = a₁ + (-a₁ + b) := (add_neg_cancel_left a₁ b).symm
    conv_lhs => rw [hb]
    rw [Convexity.StdSimplex.weights_map_apply_of_injective (add_right_injective a₁),
      uniformStdSimplex_weights_apply, uniformStdSimplex_weights_apply]
  have hfun : (fun a₁ : G ↦ (uniformStdSimplex G).map (a₁ + ·)) =
      fun _ ↦ uniformStdSimplex G := funext hshift
  rw [hfun, Convexity.iConvexComb_const]

/-! ### 4. Monoid Structure on $\mathrm{sDist}(X, \Delta_{\mathbb{Z}_m})$ and Group Action -/

private def deltaZModMapAddHom (m : ℕ) {k₁ k₂ : SimplexCategoryᵒᵖ} (f : k₁ ⟶ k₂) :
    (deltaZMod m).obj k₁ →+ (deltaZMod m).obj k₂ where
  toFun := (deltaZMod m).map f
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Degreewise convolution product $p \cdot q \in \mathrm{sDist}(X, \Delta_{\mathbb{Z}_m})$ given
by $(p \cdot q)_x = p_x \ast q_x$. -/
noncomputable def sDistMul {X : SSet.{0}} {m : ℕ}
    (p q : sDist X (deltaZMod m)) : sDist X (deltaZMod m) where
  app k := ↾fun x ↦ distConv (p.app k x) (q.app k x)
  naturality k₁ k₂ f := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    change distConv (p.app k₂ (X.map f x)) (q.app k₂ (X.map f x)) =
      (distConv (p.app k₁ x) (q.app k₁ x)).map ((deltaZMod m).map f)
    rw [p.app_map f x, q.app_map f x]
    exact (distConv_map_addMonoidHom (deltaZModMapAddHom m f) (p.app k₁ x) (q.app k₁ x)).symm

@[simp, grind =]
theorem sDistMul_app {X : SSet.{0}} {m : ℕ} (p q : sDist X (deltaZMod m))
    (k : SimplexCategoryᵒᵖ) (x : X.obj k) :
    (sDistMul p q).app k x = distConv (p.app k x) (q.app k x) := by rfl

theorem sDistMul_eval {X : SSet.{0}} {m : ℕ} (p q : sDist X (deltaZMod m))
    {n : ℕ} (x : X _⦋n⦌) :
    (sDistMul p q).eval x = distConv (p.eval x) (q.eval x) := by
  rw [sDist.eval_apply, sDist.eval_apply, sDist.eval_apply, sDistMul_app]

@[simp, grind =]
theorem sDistMul_prob {X : SSet.{0}} {m : ℕ} [NeZero m]
    (p q : sDist X (deltaZMod m)) {n : ℕ} (x : X _⦋n⦌) (y : (deltaZMod m) _⦋n⦌) :
    (sDistMul p q).prob x y =
      ∑ z : (deltaZMod m) _⦋n⦌ × (deltaZMod m) _⦋n⦌ with z.1 + z.2 = y,
        p.prob x z.1 * q.prob x z.2 := by
  rw [sDist.prob_def, sDistMul_app, distConv_weights_apply]
  simp only [sDist.prob_def]

/-- Associativity of multiplication on $\mathrm{sDist}(X, \Delta_{\mathbb{Z}_m})$. -/
theorem sDistMul_assoc {X : SSet.{0}} {m : ℕ}
    (p q r : sDist X (deltaZMod m)) :
    sDistMul (sDistMul p q) r = sDistMul p (sDistMul q r) := by
  apply sDist.ext
  intro n x
  exact distConv_assoc (p.app (op ⦋n⦌) x) (q.app (op ⦋n⦌) x) (r.app (op ⦋n⦌) x)

/-- Multiplication on $\mathrm{sDist}(X, \Delta_{\mathbb{Z}_m})$ preserves binary convex
combinations in its first argument. -/
theorem sDistMul_convexCombPair_left {X : SSet.{0}} {m : ℕ}
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (p₁ p₂ q : sDist X (deltaZMod m)) :
    sDistMul (Convexity.convexCombPair s t hs ht hst p₁ p₂) q =
      Convexity.convexCombPair s t hs ht hst (sDistMul p₁ q) (sDistMul p₂ q) := by
  apply sDist.ext
  intro n x
  rw [sDistMul_app, sDist.convexCombPair_app, sDist.convexCombPair_app,
    sDistMul_app, sDistMul_app, distConv_convexCombPair_left]

/-- Multiplication on $\mathrm{sDist}(X, \Delta_{\mathbb{Z}_m})$ preserves binary convex
combinations in its second argument. -/
theorem sDistMul_convexCombPair_right {X : SSet.{0}} {m : ℕ}
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (p q₁ q₂ : sDist X (deltaZMod m)) :
    sDistMul p (Convexity.convexCombPair s t hs ht hst q₁ q₂) =
      Convexity.convexCombPair s t hs ht hst (sDistMul p q₁) (sDistMul p q₂) := by
  apply sDist.ext
  intro n x
  rw [sDistMul_app, sDist.convexCombPair_app, sDist.convexCombPair_app,
    sDistMul_app, sDistMul_app, distConv_convexCombPair_right]

/-- Multiplication on $\mathrm{sDist}(X, \Delta_{\mathbb{Z}_m})$ preserves indexed convex
combinations in its first argument. -/
theorem sDistMul_iConvexComb_left {X : SSet.{0}} {m : ℕ} {ι : Type*}
    (w : Convexity.StdSimplex ℝ ι) (p : ι → sDist X (deltaZMod m))
    (q : sDist X (deltaZMod m)) :
    sDistMul (Convexity.iConvexComb w p) q =
      Convexity.iConvexComb w (fun i ↦ sDistMul (p i) q) := by
  apply sDist.ext
  intro n x
  rw [sDistMul_app, sDist.iConvexComb_app, sDist.iConvexComb_app, distConv_iConvexComb_left]
  rfl

/-- Multiplication on $\mathrm{sDist}(X, \Delta_{\mathbb{Z}_m})$ preserves indexed convex
combinations in its second argument. -/
theorem sDistMul_iConvexComb_right {X : SSet.{0}} {m : ℕ} {ι : Type*}
    (p : sDist X (deltaZMod m)) (w : Convexity.StdSimplex ℝ ι)
    (q : ι → sDist X (deltaZMod m)) :
    sDistMul p (Convexity.iConvexComb w q) =
      Convexity.iConvexComb w (fun i ↦ sDistMul p (q i)) := by
  apply sDist.ext
  intro n x
  rw [sDistMul_app, sDist.iConvexComb_app, sDist.iConvexComb_app, distConv_iConvexComb_right]
  rfl

/-- Subcomplex restriction commutes with multiplication on
$\mathrm{sDist}(X, \Delta_{\mathbb{Z}_m})$. -/
theorem restrictSDist_sDistMul {X : SSet.{0}} {m : ℕ} (A : X.Subcomplex)
    (p q : sDist X (deltaZMod m)) :
    restrictSDist A (sDistMul p q) = sDistMul (restrictSDist A p) (restrictSDist A q) := by
  apply sDist.ext
  intro n x
  rw [restrictSDist_apply, sDistMul_app, restrictSDist_apply, restrictSDist_apply]
  rfl

/-- The zero simplicial map $0 \colon X \to \Delta_{\mathbb{Z}_m}$. -/
def sMapZero (X : SSet.{0}) (m : ℕ) : X ⟶ deltaZMod m where
  app _ := ↾fun _ ↦ 0

@[simp, grind =]
theorem sMapZero_app (X : SSet.{0}) (m : ℕ) (k : SimplexCategoryᵒᵖ) (x : X.obj k) :
    (sMapZero X m).app k x = 0 := by rfl

/-- Pointwise sum $\varphi + \psi \colon X \to \Delta_{\mathbb{Z}_m}$ of simplicial maps. -/
def sMapAdd {X : SSet.{0}} {m : ℕ} (φ ψ : X ⟶ deltaZMod m) : X ⟶ deltaZMod m where
  app k := ↾fun x ↦ φ.app k x + ψ.app k x
  naturality k₁ k₂ f := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    change φ.app k₂ (X.map f x) + ψ.app k₂ (X.map f x) =
      (deltaZMod m).map f (φ.app k₁ x + ψ.app k₁ x)
    rw [NatTrans.naturality_apply φ f x, NatTrans.naturality_apply ψ f x]
    rfl

@[simp, grind =]
theorem sMapAdd_app {X : SSet.{0}} {m : ℕ} (φ ψ : X ⟶ deltaZMod m)
    (k : SimplexCategoryᵒᵖ) (x : X.obj k) :
    (sMapAdd φ ψ).app k x = φ.app k x + ψ.app k x := by rfl

/-- Pointwise negation $-\varphi \colon X \to \Delta_{\mathbb{Z}_m}$ of a simplicial map. -/
def sMapNeg {X : SSet.{0}} {m : ℕ} (φ : X ⟶ deltaZMod m) : X ⟶ deltaZMod m where
  app k := ↾fun x ↦ -φ.app k x
  naturality k₁ k₂ f := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    change -φ.app k₂ (X.map f x) = (deltaZMod m).map f (-φ.app k₁ x)
    rw [NatTrans.naturality_apply φ f x]
    rfl

@[simp, grind =]
theorem sMapNeg_app {X : SSet.{0}} {m : ℕ} (φ : X ⟶ deltaZMod m)
    (k : SimplexCategoryᵒᵖ) (x : X.obj k) :
    (sMapNeg φ).app k x = -φ.app k x := by rfl

@[simp]
theorem sMapAdd_neg_cancel {X : SSet.{0}} {m : ℕ} (φ : X ⟶ deltaZMod m) :
    sMapAdd φ (sMapNeg φ) = sMapZero X m := by
  apply SSet.hom_ext
  intro k
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  change φ.app k x + -φ.app k x = 0
  exact add_neg_cancel _

@[simp]
theorem neg_sMapAdd_cancel {X : SSet.{0}} {m : ℕ} (φ : X ⟶ deltaZMod m) :
    sMapAdd (sMapNeg φ) φ = sMapZero X m := by
  apply SSet.hom_ext
  intro k
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  change -φ.app k x + φ.app k x = 0
  exact neg_add_cancel _

/-- Action $\varphi \cdot q = \delta^\varphi \cdot q$ of a simplicial map
$\varphi \colon X \to \Delta_{\mathbb{Z}_m}$ on
$q \in \mathrm{sDist}(X, \Delta_{\mathbb{Z}_m})$. -/
noncomputable def sMapAct {X : SSet.{0}} {m : ℕ}
    (φ : X ⟶ deltaZMod m) (q : sDist X (deltaZMod m)) : sDist X (deltaZMod m) :=
  sDistMul (detDist φ) q

theorem sMapAct_def {X : SSet.{0}} {m : ℕ}
    (φ : X ⟶ deltaZMod m) (q : sDist X (deltaZMod m)) :
    sMapAct φ q = sDistMul (detDist φ) q := by rfl

@[simp, grind =]
theorem sMapAct_app {X : SSet.{0}} {m : ℕ}
    (φ : X ⟶ deltaZMod m) (q : sDist X (deltaZMod m))
    (k : SimplexCategoryᵒᵖ) (x : X.obj k) :
    (sMapAct φ q).app k x = (q.app k x).map (φ.app k x + ·) := by
  rw [sMapAct_def, sDistMul_app, detDist_app, distConv_def, Convexity.iConvexComb_single]

/-- Translation formula $(\varphi \cdot q)_x(y) = q_x(y - \varphi_x)$. -/
@[simp, grind =]
theorem sMapAct_prob {X : SSet.{0}} {m : ℕ}
    (φ : X ⟶ deltaZMod m) (q : sDist X (deltaZMod m))
    {n : ℕ} (x : X _⦋n⦌) (y : (deltaZMod m) _⦋n⦌) :
    (sMapAct φ q).prob x y = q.prob x (y - φ.app (op ⦋n⦌) x) := by
  rw [sDist.prob_def, sDist.prob_def, sMapAct_app]
  have hy : y = φ.app (op ⦋n⦌) x + (y - φ.app (op ⦋n⦌) x) := (add_sub_cancel _ _).symm
  conv_lhs => rw [hy]
  exact Convexity.StdSimplex.weights_map_apply_of_injective
    (add_right_injective (φ.app (op ⦋n⦌) x)) (q.app (op ⦋n⦌) x) _

/-- Identity law for the group action: $0 \cdot q = q$. -/
@[simp]
theorem zero_sMapAct {X : SSet.{0}} {m : ℕ} (q : sDist X (deltaZMod m)) :
    sMapAct (sMapZero X m) q = q := by
  apply sDist.ext
  intro n x
  rw [sMapAct_def, sDistMul_app, detDist_app, sMapZero_app, single_zero_distConv]

/-- Associativity law for the group action:
$(\varphi + \psi) \cdot q = \varphi \cdot (\psi \cdot q)$. -/
theorem add_sMapAct {X : SSet.{0}} {m : ℕ}
    (φ ψ : X ⟶ deltaZMod m) (q : sDist X (deltaZMod m)) :
    sMapAct (sMapAdd φ ψ) q = sMapAct φ (sMapAct ψ q) := by
  have hdet : sDistMul (detDist φ) (detDist ψ) = detDist (sMapAdd φ ψ) := by
    apply sDist.ext
    intro n x
    rw [sDistMul_app, detDist_app, detDist_app, detDist_app, distConv_single_add_single,
      sMapAdd_app]
  rw [sMapAct_def, sMapAct_def, sMapAct_def, ← hdet, sDistMul_assoc]

@[simp]
theorem neg_sMapAct_sMapAct {X : SSet.{0}} {m : ℕ}
    (φ : X ⟶ deltaZMod m) (q : sDist X (deltaZMod m)) :
    sMapAct (sMapNeg φ) (sMapAct φ q) = q := by
  rw [← add_sMapAct, neg_sMapAdd_cancel, zero_sMapAct]

@[simp]
theorem sMapAct_neg_sMapAct {X : SSet.{0}} {m : ℕ}
    (φ : X ⟶ deltaZMod m) (q : sDist X (deltaZMod m)) :
    sMapAct φ (sMapAct (sMapNeg φ) q) = q := by
  rw [← add_sMapAct, sMapAdd_neg_cancel, zero_sMapAct]

/-- The action $q \mapsto \varphi \cdot q$ of a simplicial map
$\varphi \colon X \to \Delta_{\mathbb{Z}_m}$ is an automorphism in $\mathbf{Conv}$. -/
noncomputable def sMapActConvexEquiv {X : SSet.{0}} {m : ℕ} (φ : X ⟶ deltaZMod m) :
    ConvexEquiv (sDist X (deltaZMod m)) (sDist X (deltaZMod m)) where
  toFun := sMapAct φ
  invFun := sMapAct (sMapNeg φ)
  left_inv := neg_sMapAct_sMapAct φ
  right_inv := sMapAct_neg_sMapAct φ
  isAffineMap_toFun :=
    { map_sConvexComb := fun w ↦ by
        rw [sMapAct_def, ← Convexity.iConvexComb_id, sDistMul_iConvexComb_right,
          ← Convexity.iConvexComb_id, Convexity.iConvexComb_map]
        rfl }

@[simp, grind =]
theorem sMapActConvexEquiv_apply {X : SSet.{0}} {m : ℕ}
    (φ : X ⟶ deltaZMod m) (q : sDist X (deltaZMod m)) :
    sMapActConvexEquiv φ q = sMapAct φ q := by rfl

@[simp, grind =]
theorem sMapActConvexEquiv_symm_apply {X : SSet.{0}} {m : ℕ}
    (φ : X ⟶ deltaZMod m) (q : sDist X (deltaZMod m)) :
    (sMapActConvexEquiv φ).symm q = sMapAct (sMapNeg φ) q := by
  apply (sMapActConvexEquiv φ).toEquiv.injective
  change sMapActConvexEquiv φ ((sMapActConvexEquiv φ).symm q) =
    sMapActConvexEquiv φ (sMapAct (sMapNeg φ) q)
  rw [ConvexEquiv.apply_symm_apply', sMapActConvexEquiv_apply, sMapAct_neg_sMapAct]

/-- The group action of $\mathbf{sSet}(X, \Delta_{\mathbb{Z}_m})$ preserves and reflects vertices.
-/
@[simp]
theorem isVertex_sMapAct_iff {X : SSet.{0}} {m : ℕ}
    (φ : X ⟶ deltaZMod m) (q : sDist X (deltaZMod m)) :
    IsVertex (sMapAct φ q) ↔ IsVertex q :=
  (sMapActConvexEquiv φ).isVertex_iff q

/-- Subcomplex restriction intertwines the group action:
$(\varphi \cdot q)|_A = \varphi|_A \cdot q|_A$. -/
theorem restrictSDist_sMapAct {X : SSet.{0}} {m : ℕ} (A : X.Subcomplex)
    (φ : X ⟶ deltaZMod m) (q : sDist X (deltaZMod m)) :
    restrictSDist A (sMapAct φ q) = sMapAct (A.ι ≫ φ) (restrictSDist A q) := by
  apply sDist.ext
  intro n x
  rw [restrictSDist_apply, sMapAct_app, restrictSDist_apply]
  change (sMapAct φ q).app (op ⦋n⦌) x.1 = _
  rw [sMapAct_app]
  rfl

/-- Compatibility of the support preorder $\preceq$ with multiplication on
$\mathrm{sDist}(X, \Delta_{\mathbb{Z}_m})$: if $\tilde{p} \preceq p$ and $\tilde{q} \preceq q$,
then $\tilde{p} \cdot \tilde{q} \preceq p \cdot q$. -/
theorem SupportLe.sDistMul {X : SSet.{0}} {m : ℕ}
    {p' p q' q : sDist X (deltaZMod m)}
    (hp : SupportLe p' p) (hq : SupportLe q' q) :
    SupportLe (sDistMul p' q') (sDistMul p q) := by
  rw [supportLe_iff]
  intro n x y hne
  rw [sDistMul_app, distConv_weights_apply_group] at hne ⊢
  obtain ⟨y₁, _, hy₁_ne⟩ : ∃ y₁ ∈ (p'.app (op ⦋n⦌) x).weights.support,
      (p'.app (op ⦋n⦌) x).weights y₁ * (q'.app (op ⦋n⦌) x).weights (-y₁ + y) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finset.sum_eq_zero hall)
  have hp1_ne : (p.app (op ⦋n⦌) x).weights y₁ ≠ 0 :=
    (supportLe_iff _ _).1 hp n x y₁ (left_ne_zero_of_mul hy₁_ne)
  have hq2_ne : (q.app (op ⦋n⦌) x).weights (-y₁ + y) ≠ 0 :=
    (supportLe_iff _ _).1 hq n x (-y₁ + y) (right_ne_zero_of_mul hy₁_ne)
  have hp1_pos : 0 < (p.app (op ⦋n⦌) x).weights y₁ :=
    lt_of_le_of_ne ((p.app (op ⦋n⦌) x).weights_nonneg y₁) (Ne.symm hp1_ne)
  have hq2_pos : 0 < (q.app (op ⦋n⦌) x).weights (-y₁ + y) :=
    lt_of_le_of_ne ((q.app (op ⦋n⦌) x).weights_nonneg (-y₁ + y)) (Ne.symm hq2_ne)
  have hprod_pos : 0 < (p.app (op ⦋n⦌) x).weights y₁ * (q.app (op ⦋n⦌) x).weights (-y₁ + y) :=
    mul_pos hp1_pos hq2_pos
  have hle : (p.app (op ⦋n⦌) x).weights y₁ * (q.app (op ⦋n⦌) x).weights (-y₁ + y) ≤
      (p.app (op ⦋n⦌) x).weights.sum (fun z r ↦ r * (q.app (op ⦋n⦌) x).weights (-z + y)) := by
    rw [Finsupp.sum]
    exact Finset.single_le_sum
      (f := fun z ↦ (p.app (op ⦋n⦌) x).weights z * (q.app (op ⦋n⦌) x).weights (-z + y))
      (fun z _ ↦ mul_nonneg ((p.app (op ⦋n⦌) x).weights_nonneg z)
        ((q.app (op ⦋n⦌) x).weights_nonneg (-z + y)))
      (Finsupp.mem_support_iff.2 hp1_ne)
  exact (lt_of_lt_of_le hprod_pos hle).ne'

/-- Equivariance of vertex support under the action of
$\mathbf{sSet}(X, \Delta_{\mathbb{Z}_m})$:
$\mathrm{Vsupp}(\varphi \cdot p) = \varphi \cdot \mathrm{Vsupp}(p)$. -/
theorem vsupp_sMapAct {X : SSet.{0}} {m : ℕ}
    (φ : X ⟶ deltaZMod m) (p : sDist X (deltaZMod m)) :
    Vsupp (sMapAct φ p) = sMapAct φ '' Vsupp p := by
  have hsub : ∀ (ψ : X ⟶ deltaZMod m) (r : sDist X (deltaZMod m)),
      sMapAct ψ '' Vsupp r ⊆ Vsupp (sMapAct ψ r) := by
    rintro ψ r _ ⟨q, hq, rfl⟩
    rw [mem_vsupp_iff] at hq ⊢
    exact ⟨(isVertex_sMapAct_iff ψ q).2 hq.1, (SupportLe.refl (detDist ψ)).sDistMul hq.2⟩
  refine Set.Subset.antisymm ?_ (hsub φ p)
  intro r hr
  refine ⟨sMapAct (sMapNeg φ) r, ?_, sMapAct_neg_sMapAct φ r⟩
  have hmem := hsub (sMapNeg φ) (sMapAct φ p) ⟨r, hr, rfl⟩
  rwa [neg_sMapAct_sMapAct] at hmem

end Papers.arxiv_2412_10963
