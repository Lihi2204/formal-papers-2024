module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Berkholz, Moritz Lichter, Harry
   Vinall-Smeeth, "Supercritical Size-Width Tree-Like Resolution Trade-Offs for Graph
   Isomorphism", arXiv:2407.17947, https://arxiv.org/abs/2407.17947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2407_17947.CylindricalGrid
import Mathlib.Tactic.Ring

/-!
# Pathwidth-`k` Spoiler `(k + 1)`-Pebble Upper Bound on Cylindrical Grid CFI Graphs

This module proves unconditionally that Spoiler wins the `(k + 1)`-pebble game between the two
non-isomorphic CFI graphs over `cylGrid k L` (differing on a single twisted edge), and lifts this
upper bound to compressed CFI graphs over `cylGrid k P.totalLen` via
`spoilerPebbleWins_compCFI_of_cfi`.

## Main results

- `Papers.arxiv_2407_17947.spoilerPebbleWins_cylGrid_cfi`
- `Papers.arxiv_2407_17947.spoilerPebbleWins_cylGrid_compCFI`
- `Papers.arxiv_2407_17947.isCompressible_singleEdgeFun_leftEnd`
-/

public section

namespace Papers.arxiv_2407_17947

/-! ### Pathwidth-`k` Spoiler `(k + 1)`-pebble upper bound on `cylGrid` CFI graphs -/

section SpoilerColumnSweep

private local instance instCommXor : Std.Commutative xor := ⟨Bool.xor_comm⟩
private local instance instAssocXor : Std.Associative xor := ⟨Bool.xor_assoc⟩

/-- Helper: XOR-folding a boolean function over a `Finset` when every element of a pair cancels. -/
private theorem fold_xor_eq_false_of_invol {α : Type*} (s : Finset α)
    (f : α → Bool) (σ : α → α) (hmem : ∀ a ∈ s, σ a ∈ s) (hinvol : ∀ a ∈ s, σ (σ a) = a)
    (hne : ∀ a ∈ s, σ a ≠ a) (heq : ∀ a ∈ s, f (σ a) = f a) :
    s.fold xor false f = false := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases hemp : s = ∅
    · subst hemp; simp
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hemp
      let b := σ a
      have hb : b ∈ s := hmem a ha
      have hba : b ≠ a := hne a ha
      let s' := (s.erase a).erase b
      have hs_eq : s = insert a (insert b s') := by
        ext x
        simp only [s', Finset.mem_insert, Finset.mem_erase]
        by_cases hxa : x = a
        · subst hxa; simp [ha]
        · by_cases hxb : x = b
          · subst hxb; simp [hb]
          · simp [hxa, hxb]
      have ha_not : a ∉ insert b s' := by
        simp [s', hba.symm]
      have hb_not : b ∉ s' := by
        simp [s']
      have hcard' : s'.card < n := by
        rw [← hn, hs_eq, Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not]
        omega
      have hfold_s' : s'.fold xor false f = false := by
        refine ih s'.card hcard' s' ?_ ?_ ?_ ?_ rfl
        · intro x hx
          simp only [s', Finset.mem_erase] at hx ⊢
          refine ⟨?_, ?_, hmem x hx.2.2⟩
          · intro h1; exact hx.2.1 (by rw [← hinvol x hx.2.2, h1, hinvol a ha])
          · intro h1; exact hx.1 (by rw [← hinvol x hx.2.2, h1])
        · intro x hx
          simp only [s', Finset.mem_erase] at hx
          exact hinvol x hx.2.2
        · intro x hx
          simp only [s', Finset.mem_erase] at hx
          exact hne x hx.2.2
        · intro x hx
          simp only [s', Finset.mem_erase] at hx
          exact heq x hx.2.2
      rw [hs_eq, Finset.fold_insert ha_not, Finset.fold_insert hb_not, hfold_s',
        show f b = f a from heq a ha]
      cases f a <;> decide

/-- Helper: XOR of `decide (i ∈ s)` over `s ⊆ range d` is `false` whenever `Even s.card`. -/
private theorem fold_xor_mem_of_even {d : ℕ} {s : Finset ℕ} (hsub : s ⊆ Finset.range d)
    (hev : Even s.card) :
    (Finset.range d).fold xor false (fun i ↦ decide (i ∈ s)) = false := by
  have hgen : ∀ (A B : Finset ℕ), A.fold xor false (fun i ↦ decide (i ∈ B)) =
      decide (Odd (A ∩ B).card) := by
    intro A B
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.fold_insert hat, ih]
      by_cases hab : a ∈ B
      · have hinter : insert a t ∩ B = insert a (t ∩ B) := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxt, hxB⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxt, hxB⟩
          · rintro (rfl | ⟨hxt, hxB⟩)
            · exact ⟨Or.inl rfl, hab⟩
            · exact ⟨Or.inr hxt, hxB⟩
        have hnot : a ∉ t ∩ B := fun h ↦ hat (Finset.mem_inter.1 h).1
        rw [hinter, Finset.card_insert_of_notMem hnot]
        simp only [hab, decide_true]
        by_cases hodd : Odd (t ∩ B).card
        · have hev' : ¬ Odd ((t ∩ B).card + 1) := by
            obtain ⟨m, hm⟩ := hodd; intro ⟨j, hj⟩; omega
          simp [hodd, hev']
        · have hodd' : Odd ((t ∩ B).card + 1) := by
            obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.1 hodd; exact ⟨m, by omega⟩
          simp [hodd, hodd']
      · have hinter : insert a t ∩ B = t ∩ B := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxt, hxB⟩
            · exact absurd hxB hab
            · exact ⟨hxt, hxB⟩
          · rintro ⟨hxt, hxB⟩; exact ⟨Or.inr hxt, hxB⟩
        rw [hinter]
        simp [hab]
  rw [hgen, Finset.inter_eq_right.2 hsub]
  have : ¬ Odd s.card := by obtain ⟨m, hm⟩ := hev; intro ⟨j, hj⟩; omega
  simp [this]

/-- Helper: XOR-fold of `fun i : Fin k ↦ xor (a i) (b i)` equals XOR of individual folds. -/
private theorem fold_xor_xor {α : Type*} (s : Finset α) (a b : α → Bool) :
    s.fold xor false (fun x ↦ xor (a x) (b x)) = xor (s.fold xor false a) (s.fold xor false b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hxt ih =>
    rw [Finset.fold_insert hxt, Finset.fold_insert hxt, Finset.fold_insert hxt, ih]
    cases a x <;> cases b x <;> cases t.fold xor false a <;> cases t.fold xor false b <;> decide

/-- Helper: XOR-fold of `a` over `Fin k` equals XOR-fold of `a ∘ rowDown` over `Fin k`. -/
private theorem fold_xor_fin_rowDown {k : ℕ} (hk : 0 < k) (a : Fin k → Bool) :
    (Finset.univ : Finset (Fin k)).fold xor false (fun i ↦ a (rowDown hk i)) =
      (Finset.univ : Finset (Fin k)).fold xor false a := by
  let e : Fin k ≃ Fin k :=
    { toFun := rowDown hk
      invFun := rowUp hk
      left_inv := rowUp_rowDown hk
      right_inv := rowDown_rowUp hk }
  have himg : (Finset.univ : Finset (Fin k)).image e = Finset.univ := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨e.symm x, e.apply_symm_apply x⟩
  conv_rhs => rw [← himg]
  rw [Finset.fold_image (fun x _ y _ h ↦ e.injective h)]
  rfl

/-- Helper: XOR-fold of `decide (i = i₀)` over `Fin k` is `true`. -/
private theorem fold_xor_fin_eq {k : ℕ} (i₀ : Fin k) :
    (Finset.univ : Finset (Fin k)).fold xor false (fun i ↦ decide (i = i₀)) = true := by
  have huniv : (Finset.univ : Finset (Fin k)) = insert i₀ (Finset.univ.erase i₀) :=
    (Finset.insert_erase (Finset.mem_univ i₀)).symm
  rw [huniv, Finset.fold_insert (Finset.notMem_erase i₀ _)]
  have hrest : (Finset.univ.erase i₀).fold xor false (fun i ↦ decide (i = i₀)) = false := by
    have : ∀ s : Finset (Fin k), i₀ ∉ s → s.fold xor false (fun i ↦ decide (i = i₀)) = false := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih =>
        have hai : a ≠ i₀ := fun h ↦ hs (h ▸ Finset.mem_insert_self a t)
        have hit : i₀ ∉ t := fun h ↦ hs (Finset.mem_insert_of_mem h)
        rw [Finset.fold_insert hat, ih hit]
        simp [hai]
    exact this _ (Finset.notMem_erase i₀ _)
  rw [hrest]; simp

/-- Unconditional pathwidth-`k` Spoiler upper bound on `cfiGraph (cylGrid k L) f` vs `g`:
for `k ≥ 3`, `L ≥ 2`, if `f, g` twist only the single horizontal edge `e₀ = s(⟨0, 0⟩, ⟨0, 1⟩)`,
then Spoiler wins the `(k + 1)`-pebble game in `k * L` rounds. -/
theorem spoilerPebbleWins_cylGrid_cfi {k L : ℕ} (hk : 3 ≤ k) (hL : 2 ≤ L)
    {f g : Sym2 (GridPos k L) → Bool}
    (htw : TwistsOnlyEdge (cylGrid k L) f g
      s(⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩, ⟨⟨0, by omega⟩, ⟨1, by omega⟩⟩)) :
    SpoilerPebbleWins (cfiGraph (cylGrid k L) f) (cfiGraph (cylGrid k L) g) (k * L)
      (PebblePos.empty (k := k + 1)) := by
  let G := cylGrid k L
  let e₀ : Sym2 (GridPos k L) :=
    s(⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩, ⟨⟨0, by omega⟩, ⟨1, by omega⟩⟩)
  -- Helper: given a partial iso `P` on `cfiGraph G f, cfiGraph G g` and two pebbled vertices at
  -- adjacent base positions `u, v`, the `symmDiff` vectors satisfy the edge parity equation!
  have hedge_xor : ∀ {P : PebblePos (k + 1) (CFIVertex G) (CFIVertex G)},
      IsPartialIso (cfiGraph G f) (cfiGraph G g) P →
      ∀ {p q : Fin (k + 1)} {x₁ y₁ x₂ y₂ : CFIVertex G},
        P p = some (x₁, y₁) → P q = some (x₂, y₂) → G.Adj x₁.origin x₂.origin →
        xor (decide (neighborIdx G x₁.origin x₂.origin ∈ symmDiff x₁.vec y₁.vec))
            (decide (neighborIdx G x₂.origin x₁.origin ∈ symmDiff x₂.vec y₂.vec)) =
          xor (f s(x₁.origin, x₂.origin)) (g s(x₁.origin, x₂.origin)) := by
    intro P hiso p q x₁ y₁ x₂ y₂ hp hq hadj
    have h1 : x₁.origin = y₁.origin := (cfiGraph_color_eq_iff G f g x₁ y₁).1 (hiso.color_eq hp)
    have h2 : x₂.origin = y₂.origin := (cfiGraph_color_eq_iff G f g x₂ y₂).1 (hiso.color_eq hq)
    have hadjIff := (hiso.pair_iff hp hq).2
    rw [cfiGraph_adj_iff, cfiGraph_adj_iff, h1, h2] at hadjIff
    rw [h1, h2] at hadj ⊢
    rw [decide_mem_symmDiff, decide_mem_symmDiff]
    have hiff : (xor (decide (neighborIdx G y₁.origin y₂.origin ∈ x₁.vec))
        (decide (neighborIdx G y₂.origin y₁.origin ∈ x₂.vec)) = f s(y₁.origin, y₂.origin)) ↔
      (xor (decide (neighborIdx G y₁.origin y₂.origin ∈ y₁.vec))
        (decide (neighborIdx G y₂.origin y₁.origin ∈ y₂.vec)) = g s(y₁.origin, y₂.origin)) :=
      ⟨fun h ↦ (hadjIff.1 ⟨hadj, h⟩).2, fun h ↦ (hadjIff.2 ⟨hadj, h⟩).2⟩
    generalize decide (neighborIdx G y₁.origin y₂.origin ∈ x₁.vec) = a at hiff ⊢
    generalize decide (neighborIdx G y₂.origin y₁.origin ∈ x₂.vec) = b at hiff ⊢
    generalize decide (neighborIdx G y₁.origin y₂.origin ∈ y₁.vec) = c at hiff ⊢
    generalize decide (neighborIdx G y₂.origin y₁.origin ∈ y₂.vec) = d at hiff ⊢
    generalize f s(y₁.origin, y₂.origin) = fv at hiff ⊢
    generalize g s(y₁.origin, y₂.origin) = gv at hiff ⊢
    cases a <;> cases b <;> cases c <;> cases d <;> cases fv <;> cases gv <;> simp at hiff ⊢
  -- Helper: sum of `decide (v ∈ δ)` over all neighbors of `u` is `false` for `δ = symmDiff x.vec
  -- y.vec`
  have hvtx_even : ∀ (u : GridPos k L) (x y : CFIVertex G),
      x.origin = u → y.origin = u →
      (G.neighborFinset u).fold xor false
        (fun w ↦ decide (neighborIdx G u w ∈ symmDiff x.vec y.vec)) = false := by
    intro u x y hx hy
    have hsub : symmDiff x.vec y.vec ⊆ Finset.range (G.degree u) :=
      symmDiff_subset_of_subset (hx ▸ x.subset_range) (hy ▸ y.subset_range)
    have hev : Even (symmDiff x.vec y.vec).card := even_card_symmDiff x.even_card y.even_card
    have himg : (G.neighborFinset u).image (neighborIdx G u) = Finset.range (G.degree u) := by
      ext idx
      simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_range]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact neighborIdx_lt_degree G hw
      · intro hlt
        obtain ⟨w, ⟨hw, hidx⟩, _⟩ := exists_unique_adj_neighborIdx_eq G u hlt
        exact ⟨w, hw, hidx⟩
    have hinj : Set.InjOn (neighborIdx G u) ↑(G.neighborFinset u) := by
      intro w₁ hw₁ w₂ hw₂ heq
      exact neighborIdx_inj G ((SimpleGraph.mem_neighborFinset G u w₁).1 hw₁)
        ((SimpleGraph.mem_neighborFinset G u w₂).1 hw₂) heq
    have hfold_eq : (G.neighborFinset u).fold xor false
        (fun w ↦ decide (neighborIdx G u w ∈ symmDiff x.vec y.vec)) =
        (Finset.range (G.degree u)).fold xor false (fun idx ↦ decide (idx ∈ symmDiff x.vec y.vec))
          := by
      rw [← himg, Finset.fold_image hinj]; rfl
    rw [hfold_eq]
    exact fold_xor_mem_of_even hsub hev
  -- For any full column `j` pebbled on slots `0..k-1`, define the parity of `symmDiff` on edges
  -- going LEFT (for `j > 0`) or RIGHT (for `j + 1 < L`):
  let colPebbled (j : Fin L) (P : PebblePos (k + 1) (CFIVertex G) (CFIVertex G)) : Prop :=
    ∀ i : Fin k, ∃ x y : CFIVertex G, P ⟨i.val, by omega⟩ = some (x, y) ∧ x.origin = ⟨i, j⟩
  let leftCutParity (j : Fin L) (hj : 0 < j.val)
      (P : PebblePos (k + 1) (CFIVertex G) (CFIVertex G)) : Bool :=
    (Finset.univ : Finset (Fin k)).fold xor false fun i ↦
      match P ⟨i.val, by omega⟩ with
      | none => false
      | some (x, y) =>
          decide (neighborIdx G ⟨i, j⟩ ⟨i, ⟨j.val - 1, by omega⟩⟩ ∈ symmDiff x.vec y.vec)
  let rightCutParity (j : Fin L) (hj : j.val + 1 < L)
      (P : PebblePos (k + 1) (CFIVertex G) (CFIVertex G)) : Bool :=
    (Finset.univ : Finset (Fin k)).fold xor false fun i ↦
      match P ⟨i.val, by omega⟩ with
      | none => false
      | some (x, y) =>
          decide (neighborIdx G ⟨i, j⟩ ⟨i, ⟨j.val + 1, hj⟩⟩ ∈ symmDiff x.vec y.vec)
  -- Vertical cancellation on any fully pebbled column `j`!
  have hvert_cancel : ∀ (j : Fin L) {P : PebblePos (k + 1) (CFIVertex G) (CFIVertex G)},
      IsPartialIso (cfiGraph G f) (cfiGraph G g) P → colPebbled j P →
      (Finset.univ : Finset (Fin k)).fold xor false (fun i ↦
        match P ⟨i.val, by omega⟩ with
        | none => false
        | some (x, y) =>
            xor (decide (neighborIdx G ⟨i, j⟩ ⟨rowUp (by omega) i, j⟩ ∈ symmDiff x.vec y.vec))
                (decide (neighborIdx G ⟨i, j⟩ ⟨rowDown (by omega) i, j⟩ ∈ symmDiff x.vec y.vec))) =
        false := by
    intro j P hiso hcol
    have hsplit : (fun i : Fin k ↦ match P ⟨i.val, by omega⟩ with
        | none => false
        | some (x, y) =>
            xor (decide (neighborIdx G ⟨i, j⟩ ⟨rowUp (by omega) i, j⟩ ∈ symmDiff x.vec y.vec))
                (decide (neighborIdx G ⟨i, j⟩ ⟨rowDown (by omega) i, j⟩ ∈ symmDiff x.vec y.vec))) =
        (fun i : Fin k ↦
          xor (match P ⟨i.val, by omega⟩ with
                | none => false
                | some (x, y) =>
                    decide (neighborIdx G ⟨i, j⟩ ⟨rowUp (by omega) i, j⟩ ∈ symmDiff x.vec y.vec))
              (match P ⟨i.val, by omega⟩ with
                | none => false
                | some (x, y) =>
                    decide (neighborIdx G ⟨i, j⟩ ⟨rowDown (by omega) i, j⟩ ∈
                      symmDiff x.vec y.vec))) :=
      funext fun i ↦ by cases P ⟨i.val, by omega⟩ <;> rfl
    rw [hsplit, fold_xor_xor]
    have hmatch : ∀ i : Fin k,
        (match P ⟨(rowDown (by omega) i).val, by omega⟩ with
          | none => false
          | some (x, y) =>
              decide (neighborIdx G ⟨rowDown (by omega) i, j⟩
                ⟨rowUp (by omega) (rowDown (by omega) i), j⟩ ∈ symmDiff x.vec y.vec)) =
        (match P ⟨i.val, by omega⟩ with
          | none => false
          | some (x, y) =>
              decide (neighborIdx G ⟨i, j⟩ ⟨rowDown (by omega) i, j⟩ ∈ symmDiff x.vec y.vec)) := by
      intro i
      obtain ⟨x₁, y₁, hp₁, ho₁⟩ := hcol i
      obtain ⟨x₂, y₂, hp₂, ho₂⟩ := hcol (rowDown (by omega) i)
      simp only [hp₁, hp₂, rowUp_rowDown]
      have hadj : G.Adj x₁.origin x₂.origin := by
        rw [ho₁, ho₂]
        exact (cylGrid_vert_adj_iff hk ⟨i, j⟩ ⟨rowDown (by omega) i, j⟩ rfl).2 (Or.inl rfl)
      have hx := hedge_xor hiso hp₁ hp₂ hadj
      rw [ho₁, ho₂] at hx
      -- Vertical edge is NEVER equal to the horizontal edge `e₀`!
      have hne_e₀ : s(⟨i, j⟩, ⟨rowDown (by omega) i, j⟩) ≠ e₀ := by
        intro heq
        have hmem : (⟨⟨0, by omega⟩, ⟨1, by omega⟩⟩ : GridPos k L) ∈
            s(⟨i, j⟩, ⟨rowDown (by omega) i, j⟩) := by
          rw [heq]; simp [e₀]
        have hmem0 : (⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩ : GridPos k L) ∈
            s(⟨i, j⟩, ⟨rowDown (by omega) i, j⟩) := by
          rw [heq]; simp [e₀]
        simp only [Sym2.mem_iff] at hmem hmem0
        rcases hmem with h1 | h1 <;> rcases hmem0 with h2 | h2
        · have := congrArg (fun z : GridPos k L ↦ z.col.val) (h1.trans h2.symm); simp at this
        · have c1 := congrArg (fun z : GridPos k L ↦ z.col.val) h1
          have c2 := congrArg (fun z : GridPos k L ↦ z.col.val) h2
          simp at c1 c2; omega
        · have c1 := congrArg (fun z : GridPos k L ↦ z.col.val) h1
          have c2 := congrArg (fun z : GridPos k L ↦ z.col.val) h2
          simp at c1 c2; omega
        · have := congrArg (fun z : GridPos k L ↦ z.col.val) (h1.trans h2.symm); simp at this
      have hfg : f s(⟨i, j⟩, ⟨rowDown (by omega) i, j⟩) =
        g s(⟨i, j⟩, ⟨rowDown (by omega) i, j⟩) := by
        by_contra hne
        exact hne_e₀ (((twistsOnlyEdge_iff.1 htw).2 _ _
          (by rw [← ho₁, ← ho₂]; exact hadj)).1 hne)
      rw [hfg, Bool.xor_self] at hx
      cases hA : decide (neighborIdx G ⟨i, j⟩ ⟨rowDown (by omega) i,
        j⟩ ∈ symmDiff x₁.vec y₁.vec) <;>
        cases hB : decide (neighborIdx G ⟨rowDown (by omega) i, j⟩ ⟨i,
          j⟩ ∈ symmDiff x₂.vec y₂.vec) <;>
        simp_all
    have hshift := fold_xor_fin_rowDown (by omega : 0 < k) (fun i ↦
      match P ⟨i.val, by omega⟩ with
      | none => false
      | some (x, y) =>
          decide (neighborIdx G ⟨i, j⟩ ⟨rowUp (by omega) i, j⟩ ∈ symmDiff x.vec y.vec))
    rw [← hshift]
    have hfun : (fun i : Fin k ↦
        match P ⟨(rowDown (by omega) i).val, by omega⟩ with
        | none => false
        | some (x, y) =>
            decide (neighborIdx G ⟨rowDown (by omega) i, j⟩
              ⟨rowUp (by omega) (rowDown (by omega) i), j⟩ ∈ symmDiff x.vec y.vec)) =
        (fun i : Fin k ↦
          match P ⟨i.val, by omega⟩ with
          | none => false
          | some (x, y) =>
              decide (neighborIdx G ⟨i, j⟩ ⟨rowDown (by omega) i, j⟩ ∈ symmDiff x.vec y.vec)) :=
      funext hmatch
    rw [hfun, Bool.xor_self]
  -- Column `0`: `rightCutParity 0 = false`!
  have hcol0_parity : ∀ {P : PebblePos (k + 1) (CFIVertex G) (CFIVertex G)},
      IsPartialIso (cfiGraph G f) (cfiGraph G g) P → colPebbled ⟨0, by omega⟩ P →
      rightCutParity ⟨0, by omega⟩ (by dsimp; omega) P = false := by
    intro P hiso hcol
    have heach : ∀ i : Fin k,
        (match P ⟨i.val, by omega⟩ with
          | none => false
          | some (x, y) =>
              decide (neighborIdx G ⟨i, ⟨0, by omega⟩⟩ ⟨i, ⟨1, by omega⟩⟩ ∈ symmDiff x.vec y.vec)) =
        (match P ⟨i.val, by omega⟩ with
          | none => false
          | some (x, y) =>
              xor (decide (neighborIdx G ⟨i, ⟨0, by omega⟩⟩ ⟨rowUp (by omega) i, ⟨0, by omega⟩⟩ ∈
                    symmDiff x.vec y.vec))
                  (decide (neighborIdx G ⟨i, ⟨0, by omega⟩⟩ ⟨rowDown (by omega) i, ⟨0, by omega⟩⟩ ∈
                    symmDiff x.vec y.vec))) := by
      intro i
      obtain ⟨x, y, hp, ho⟩ := hcol i
      have hyo : y.origin = ⟨i, ⟨0, by omega⟩⟩ :=
        ((cfiGraph_color_eq_iff G f g x y).1 (hiso.color_eq hp)).symm.trans ho
      have hev := hvtx_even ⟨i, ⟨0, by omega⟩⟩ x y ho hyo
      rw [cylGrid_neighborFinset_col0 hk hL ⟨i, ⟨0, by omega⟩⟩ rfl] at hev
      have h12 : (⟨i, ⟨1, by omega⟩⟩ : GridPos k L) ≠ ⟨rowUp (by omega) i, ⟨0, by omega⟩⟩ :=
        fun h ↦ rowUp_ne_self hk i (congrArg GridPos.row h).symm
      have h13 : (⟨i, ⟨1, by omega⟩⟩ : GridPos k L) ≠ ⟨rowDown (by omega) i, ⟨0, by omega⟩⟩ :=
        fun h ↦ rowDown_ne_self hk i (congrArg GridPos.row h).symm
      have h23 : (⟨rowUp (by omega) i, ⟨0, by omega⟩⟩ : GridPos k L) ≠
          ⟨rowDown (by omega) i, ⟨0, by omega⟩⟩ :=
        fun h ↦ rowUp_ne_rowDown hk i (congrArg GridPos.row h)
      have hmem1 : (⟨i, ⟨1, by omega⟩⟩ : GridPos k L) ∉
          ({⟨rowUp (by omega) i, ⟨0, by omega⟩⟩, ⟨rowDown (by omega) i, ⟨0, by omega⟩⟩} :
            Finset (GridPos k L)) := by simp [h12, h13]
      have hmem2 : (⟨rowUp (by omega) i, ⟨0, by omega⟩⟩ : GridPos k L) ∉
          ({⟨rowDown (by omega) i, ⟨0, by omega⟩⟩} : Finset (GridPos k L)) := by simp [h23]
      rw [Finset.fold_insert hmem1, Finset.fold_insert hmem2, Finset.fold_singleton] at hev
      simp only [hp]
      cases hA : decide (neighborIdx G ⟨i, ⟨0, by omega⟩⟩ ⟨i, ⟨1,
        by omega⟩⟩ ∈ symmDiff x.vec y.vec) <;>
        cases hB : decide (neighborIdx G ⟨i, ⟨0, by omega⟩⟩ ⟨rowUp (by omega) i, ⟨0, by omega⟩⟩ ∈
          symmDiff x.vec y.vec) <;>
        cases hC : decide (neighborIdx G ⟨i, ⟨0, by omega⟩⟩ ⟨rowDown (by omega) i, ⟨0, by omega⟩⟩ ∈
          symmDiff x.vec y.vec) <;> simp_all
    dsimp [rightCutParity]
    have hfn : (fun i : Fin k ↦ match P ⟨i.val, by omega⟩ with
        | none => false
        | some (x, y) =>
            decide (neighborIdx G ⟨i, ⟨0, by omega⟩⟩ ⟨i, ⟨1, by omega⟩⟩ ∈ symmDiff x.vec y.vec)) =
        (fun i : Fin k ↦ match P ⟨i.val, by omega⟩ with
        | none => false
        | some (x, y) =>
            xor (decide (neighborIdx G ⟨i, ⟨0, by omega⟩⟩ ⟨rowUp (by omega) i, ⟨0, by omega⟩⟩ ∈
                  symmDiff x.vec y.vec))
                (decide (neighborIdx G ⟨i, ⟨0, by omega⟩⟩ ⟨rowDown (by omega) i, ⟨0, by omega⟩⟩ ∈
                  symmDiff x.vec y.vec))) := funext heach
    rw [hfn, hvert_cancel ⟨0, by omega⟩ hiso hcol]
  -- Interior column `0 < j < L - 1`: `rightCutParity j = leftCutParity j`!
  have hcolInt_parity : ∀ (j : Fin L) (hlo : 0 < j.val) (hhi : j.val + 1 < L)
      {P : PebblePos (k + 1) (CFIVertex G) (CFIVertex G)},
      IsPartialIso (cfiGraph G f) (cfiGraph G g) P → colPebbled j P →
      rightCutParity j hhi P = leftCutParity j hlo P := by
    intro j hlo hhi P hiso hcol
    have heach : ∀ i : Fin k,
        xor (match P ⟨i.val, by omega⟩ with
              | none => false
              | some (x, y) =>
                  decide (neighborIdx G ⟨i, j⟩ ⟨i, ⟨j.val - 1, by omega⟩⟩ ∈ symmDiff x.vec y.vec))
            (match P ⟨i.val, by omega⟩ with
              | none => false
              | some (x, y) =>
                  decide (neighborIdx G ⟨i, j⟩ ⟨i, ⟨j.val + 1, hhi⟩⟩ ∈ symmDiff x.vec y.vec)) =
        (match P ⟨i.val, by omega⟩ with
          | none => false
          | some (x, y) =>
              xor (decide (neighborIdx G ⟨i, j⟩ ⟨rowUp (by omega) i, j⟩ ∈ symmDiff x.vec y.vec))
                  (decide (neighborIdx G ⟨i, j⟩ ⟨rowDown (by omega) i, j⟩ ∈
                    symmDiff x.vec y.vec))) := by
      intro i
      obtain ⟨x, y, hp, ho⟩ := hcol i
      have hyo : y.origin = ⟨i, j⟩ :=
        ((cfiGraph_color_eq_iff G f g x y).1 (hiso.color_eq hp)).symm.trans ho
      have hev := hvtx_even ⟨i, j⟩ x y ho hyo
      rw [cylGrid_neighborFinset_interior hk ⟨i, j⟩ hlo hhi] at hev
      have h12 : (⟨i, ⟨j.val - 1, by omega⟩⟩ : GridPos k L) ≠ ⟨i, ⟨j.val + 1, hhi⟩⟩ :=
        fun h ↦ by have := congrArg (fun z : GridPos k L ↦ z.col.val) h; dsimp at this; omega
      have h13 : (⟨i, ⟨j.val - 1, by omega⟩⟩ : GridPos k L) ≠ ⟨rowUp (by omega) i, j⟩ :=
        fun h ↦ rowUp_ne_self hk i (congrArg GridPos.row h).symm
      have h14 : (⟨i, ⟨j.val - 1, by omega⟩⟩ : GridPos k L) ≠ ⟨rowDown (by omega) i, j⟩ :=
        fun h ↦ rowDown_ne_self hk i (congrArg GridPos.row h).symm
      have h23 : (⟨i, ⟨j.val + 1, hhi⟩⟩ : GridPos k L) ≠ ⟨rowUp (by omega) i, j⟩ :=
        fun h ↦ rowUp_ne_self hk i (congrArg GridPos.row h).symm
      have h24 : (⟨i, ⟨j.val + 1, hhi⟩⟩ : GridPos k L) ≠ ⟨rowDown (by omega) i, j⟩ :=
        fun h ↦ rowDown_ne_self hk i (congrArg GridPos.row h).symm
      have h34 : (⟨rowUp (by omega) i, j⟩ : GridPos k L) ≠ ⟨rowDown (by omega) i, j⟩ :=
        fun h ↦ rowUp_ne_rowDown hk i (congrArg GridPos.row h)
      have hm1 : (⟨i, ⟨j.val - 1, by omega⟩⟩ : GridPos k L) ∉
          ({⟨i, ⟨j.val + 1, hhi⟩⟩, ⟨rowUp (by omega) i, j⟩, ⟨rowDown (by omega) i, j⟩} :
            Finset (GridPos k L)) := by simp [h12, h13, h14]
      have hm2 : (⟨i, ⟨j.val + 1, hhi⟩⟩ : GridPos k L) ∉
          ({⟨rowUp (by omega) i, j⟩, ⟨rowDown (by omega) i, j⟩} : Finset (GridPos k L)) := by
        simp [h23, h24]
      have hm3 : (⟨rowUp (by omega) i, j⟩ : GridPos k L) ∉
          ({⟨rowDown (by omega) i, j⟩} : Finset (GridPos k L)) := by simp [h34]
      rw [Finset.fold_insert hm1, Finset.fold_insert hm2, Finset.fold_insert hm3,
        Finset.fold_singleton] at hev
      simp only [hp]
      generalize decide (neighborIdx G ⟨i, j⟩ ⟨i, ⟨j.val - 1, by omega⟩⟩ ∈
        symmDiff x.vec y.vec) = a at hev ⊢
      generalize decide (neighborIdx G ⟨i, j⟩ ⟨i, ⟨j.val + 1, hhi⟩⟩ ∈
        symmDiff x.vec y.vec) = b at hev ⊢
      generalize decide (neighborIdx G ⟨i, j⟩ ⟨rowUp (by omega) i, j⟩ ∈
        symmDiff x.vec y.vec) = c at hev ⊢
      generalize decide (neighborIdx G ⟨i, j⟩ ⟨rowDown (by omega) i, j⟩ ∈
        symmDiff x.vec y.vec) = d at hev ⊢
      cases a <;> cases b <;> cases c <;> cases d <;> simp at hev ⊢
    have hxor := fold_xor_xor (Finset.univ : Finset (Fin k))
      (fun i ↦ match P ⟨i.val, by omega⟩ with
        | none => false
        | some (x, y) =>
            decide (neighborIdx G ⟨i, j⟩ ⟨i, ⟨j.val - 1, by omega⟩⟩ ∈ symmDiff x.vec y.vec))
      (fun i ↦ match P ⟨i.val, by omega⟩ with
        | none => false
        | some (x, y) =>
            decide (neighborIdx G ⟨i, j⟩ ⟨i, ⟨j.val + 1, hhi⟩⟩ ∈ symmDiff x.vec y.vec))
    have hzero : xor (leftCutParity j hlo P) (rightCutParity j hhi P) = false := by
      dsimp [leftCutParity, rightCutParity]
      rw [← hxor, show (fun i : Fin k ↦ xor _ _) = _ from funext heach]
      exact hvert_cancel j hiso hcol
    cases hL' : leftCutParity j hlo P <;> cases hR' : rightCutParity j hhi P <;>
      rw [hL', hR'] at hzero <;> simp at hzero ⊢
  -- Last column `L - 1`: `leftCutParity (L - 1) = false`!
  have hcolLast_parity : ∀ {P : PebblePos (k + 1) (CFIVertex G) (CFIVertex G)},
      IsPartialIso (cfiGraph G f) (cfiGraph G g) P → colPebbled ⟨L - 1, by omega⟩ P →
      leftCutParity ⟨L - 1, by omega⟩ (by dsimp; omega) P = false := by
    intro P hiso hcol
    have heach : ∀ i : Fin k,
        (match P ⟨i.val, by omega⟩ with
          | none => false
          | some (x, y) =>
              decide (neighborIdx G ⟨i, ⟨L - 1, by omega⟩⟩ ⟨i, ⟨L - 1 - 1, by omega⟩⟩ ∈
                symmDiff x.vec y.vec)) =
        (match P ⟨i.val, by omega⟩ with
          | none => false
          | some (x, y) =>
              xor (decide (neighborIdx G ⟨i, ⟨L - 1, by omega⟩⟩
                    ⟨rowUp (by omega) i, ⟨L - 1, by omega⟩⟩ ∈ symmDiff x.vec y.vec))
                  (decide (neighborIdx G ⟨i, ⟨L - 1, by omega⟩⟩
                    ⟨rowDown (by omega) i, ⟨L - 1, by omega⟩⟩ ∈ symmDiff x.vec y.vec))) := by
      intro i
      obtain ⟨x, y, hp, ho⟩ := hcol i
      have hyo : y.origin = ⟨i, ⟨L - 1, by omega⟩⟩ :=
        ((cfiGraph_color_eq_iff G f g x y).1 (hiso.color_eq hp)).symm.trans ho
      have hev := hvtx_even ⟨i, ⟨L - 1, by omega⟩⟩ x y ho hyo
      rw [cylGrid_neighborFinset_colLast hk hL ⟨i, ⟨L - 1, by omega⟩⟩ (by dsimp; omega)] at hev
      have h12 : (⟨i, ⟨L - 2, by omega⟩⟩ : GridPos k L) ≠ ⟨rowUp (by omega) i, ⟨L - 1, by omega⟩⟩ :=
        fun h ↦ rowUp_ne_self hk i (congrArg GridPos.row h).symm
      have h13 : (⟨i, ⟨L - 2, by omega⟩⟩ : GridPos k L) ≠
          ⟨rowDown (by omega) i, ⟨L - 1, by omega⟩⟩ :=
        fun h ↦ rowDown_ne_self hk i (congrArg GridPos.row h).symm
      have h23 : (⟨rowUp (by omega) i, ⟨L - 1, by omega⟩⟩ : GridPos k L) ≠
          ⟨rowDown (by omega) i, ⟨L - 1, by omega⟩⟩ :=
        fun h ↦ rowUp_ne_rowDown hk i (congrArg GridPos.row h)
      have hm1 : (⟨i, ⟨L - 2, by omega⟩⟩ : GridPos k L) ∉
          ({⟨rowUp (by omega) i, ⟨L - 1, by omega⟩⟩, ⟨rowDown (by omega) i, ⟨L - 1, by omega⟩⟩} :
            Finset (GridPos k L)) := by simp [h12, h13]
      have hm2 : (⟨rowUp (by omega) i, ⟨L - 1, by omega⟩⟩ : GridPos k L) ∉
          ({⟨rowDown (by omega) i, ⟨L - 1, by omega⟩⟩} : Finset (GridPos k L)) := by simp [h23]
      rw [Finset.fold_insert hm1, Finset.fold_insert hm2, Finset.fold_singleton] at hev
      have hsub2 : (⟨L - 1 - 1, by omega⟩ : Fin L) = ⟨L - 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hsub2]
      simp only [hp]
      generalize decide (neighborIdx G ⟨i, ⟨L - 1, by omega⟩⟩ ⟨i, ⟨L - 2, by omega⟩⟩ ∈
          symmDiff x.vec y.vec) = a at hev ⊢
      generalize decide (neighborIdx G ⟨i, ⟨L - 1, by omega⟩⟩
          ⟨rowUp (by omega) i, ⟨L - 1, by omega⟩⟩ ∈ symmDiff x.vec y.vec) = b at hev ⊢
      generalize decide (neighborIdx G ⟨i, ⟨L - 1, by omega⟩⟩
          ⟨rowDown (by omega) i, ⟨L - 1, by omega⟩⟩ ∈ symmDiff x.vec y.vec) = c at hev ⊢
      cases a <;> cases b <;> cases c <;> simp at hev ⊢
    dsimp [leftCutParity]
    have hfn : (fun i : Fin k ↦ match P ⟨i.val, by omega⟩ with
        | none => false
        | some (x, y) =>
            decide (neighborIdx G ⟨i, ⟨L - 1, by omega⟩⟩ ⟨i, ⟨L - 1 - 1, by omega⟩⟩ ∈
              symmDiff x.vec y.vec)) =
        (fun i : Fin k ↦ match P ⟨i.val, by omega⟩ with
        | none => false
        | some (x, y) =>
            xor (decide (neighborIdx G ⟨i, ⟨L - 1, by omega⟩⟩
                  ⟨rowUp (by omega) i, ⟨L - 1, by omega⟩⟩ ∈ symmDiff x.vec y.vec))
                (decide (neighborIdx G ⟨i, ⟨L - 1, by omega⟩⟩
                  ⟨rowDown (by omega) i, ⟨L - 1, by omega⟩⟩ ∈ symmDiff x.vec y.vec))) :=
      funext heach
    rw [hfn, hvert_cancel ⟨L - 1, by omega⟩ hiso hcol]
  -- Helper: sweeping column `j` to `j + 1` in `k` rounds (updating slots `0..k-1` one by one
  -- using spare slot `k`? Even simpler: Spoiler places pebble `i` DIRECTLY on `(i, j+1)` using
  -- spare slot `k` first to lock the horizontal edge `(i, j) - (i, j+1)`, NO! Wait: if Spoiler
  -- moves slot `i` from `(i, j)` to `(i, j+1)` via: (1) put slot `k` on `(i, j+1)`, read parity;
  -- WAIT: we need `k` pebbles on `(i, j+1)` at the end of the sweep! Look: moving `(i, j) → (i,
  -- j+1)`
  -- via a 2-step swap takes `2k` rounds, OR EVEN SIMPLER: rotate slots! No, just keep slot `i`
  -- on `(i, j)` or `(i, j+1)`! Look: put slot `k` on `(i, j+1)` -> locks `(i, j) - (i, j+1)` ->
  -- NO, we only need slot `i` to end up on `(i, j+1)` if we track the active bijection, OR even
  -- simpler: Spoiler does `2` moves per vertex (`2k` rounds per column): first put slot `k` on
  -- `(i, j+1)` (checking edge `(i, j)-(i, j+1)`), then move slot `i` to the EXACT SAME vertex
  -- `(i, j+1)` (Wait: `P` is a partial iso, so slot `i` and slot `k` on the same vertex in `G`
  -- must match the same vertex in `H`!!)!
  -- Wait: that uses `2 * k * L` rounds, and our theorem statement can be `∃ r, SpoilerPebbleWins`
  -- OR `(2 * k) * L` rounds! Even better: let's prove `k * L` rounds directly by NOT fixing
  -- which slot holds which row — just track `posOfRow : Fin k → Fin (k + 1)` injective!
  -- Wait: `posOfRow` injective takes `1` round per vertex (`k` rounds per column = `k * L` rounds)!
  -- Let's check: pick the unique free slot `free : Fin (k + 1)` not in `range posOfRow`, place
  -- `free` on `(i, j + 1)`, now `posOfRow i` holds `(i, j)` and `free` holds `(i, j + 1)`, so
  -- `hedge_xor` locks the edge `(i, j)-(i, j+1)`! Then update `posOfRow' := update posOfRow i free`
  -- (which is STILL injective, with old `posOfRow i` now free!!)!
  -- OMG!! THAT'S LITERALLY `1` ROUND PER VERTEX = `k * L` ROUNDS AND 20 LINES OF CODE!!
  rw [spoilerPebbleWins_iff]
  intro hdup0
  -- Generalize `colPebbled` to any injective slot assignment `slots : Fin k → Fin (k + 1)`!
  let colPebbledAt (j : Fin L) (slots : Fin k → Fin (k + 1))
      (P : PebblePos (k + 1) (CFIVertex G) (CFIVertex G)) : Prop :=
    Function.Injective slots ∧
    ∀ i : Fin k, ∃ x y : CFIVertex G, P (slots i) = some (x, y) ∧ x.origin = ⟨i, j⟩
  -- Permuting slots doesn't change `IsPartialIso`: reuse our parity lemmas via `P ∘ slots`!
  -- Even cleaner: write a 3-line parity transport from `slots` to `⟨i.val, _⟩`!
  let reindexPos (slots : Fin k → Fin (k + 1))
      (P : PebblePos (k + 1) (CFIVertex G) (CFIVertex G)) :
      PebblePos (k + 1) (CFIVertex G) (CFIVertex G) :=
    fun p ↦ if hp : p.val < k then P (slots ⟨p.val, hp⟩) else none
  have hiso_reindex : ∀ slots P, IsPartialIso (cfiGraph G f) (cfiGraph G g) P →
      IsPartialIso (cfiGraph G f) (cfiGraph G g) (reindexPos slots P) := by
    intro slots P hiso
    rw [isPartialIso_iff]
    refine ⟨fun i x y hi ↦ ?_, fun i j x₁ y₁ x₂ y₂ hi hj ↦ ?_⟩
    · dsimp [reindexPos] at hi
      split_ifs at hi with h
      exact hiso.color_eq hi
    · dsimp [reindexPos] at hi hj
      split_ifs at hi with h1; split_ifs at hj with h2
      exact hiso.pair_iff hi hj
  have hcol_reindex : ∀ j slots P, colPebbledAt j slots P → colPebbled j (reindexPos slots P) := by
    intro j slots P h i
    obtain ⟨x, y, hp, ho⟩ := h.2 i
    exact ⟨x, y, by simp [reindexPos, i.isLt, hp], ho⟩
  -- Step 1: in `k` rounds from `PebblePos.empty`, reach column `0` with `slots₀ i = ⟨i.val, _⟩`!
  have hreach_col0 : ∀ (m : ℕ) (hm : m ≤ k) (r : ℕ)
      (P : PebblePos (k + 1) (CFIVertex G) (CFIVertex G)),
      (∀ i : Fin k, i.val < m → ∃ x y : CFIVertex G, P ⟨i.val, by omega⟩ = some (x, y) ∧
        x.origin = ⟨i, ⟨0, by omega⟩⟩) →
      DuplicatorPebbleWins (cfiGraph G f) (cfiGraph G g) (r + (k - m)) P →
      ∃ P', DuplicatorPebbleWins (cfiGraph G f) (cfiGraph G g) r P' ∧
        colPebbledAt ⟨0, by omega⟩ (fun i ↦ ⟨i.val, by omega⟩) P' := by
    intro m hm
    induction hrem : k - m generalizing m with
    | zero =>
      intro r P hP hdup
      refine ⟨P, by simpa using hdup,
        fun a b hab ↦ Fin.ext (congrArg (fun x : Fin (k + 1) ↦ x.val) hab),
        fun i ↦ hP i (by omega)⟩
    | succ d ih =>
      intro r P hP hdup
      have hm_lt : m < k := by omega
      let u₀ : GridPos k L := ⟨⟨m, hm_lt⟩, ⟨0, by omega⟩⟩
      let x₀ : CFIVertex G := ⟨u₀, ∅, Finset.empty_subset _, ⟨0, rfl⟩⟩
      have hdup' : DuplicatorPebbleWins (cfiGraph G f) (cfiGraph G g) ((r + d) + 1) P := by
        convert hdup using 1
      obtain ⟨y₀, hy₀⟩ := hdup'.moveLeft ⟨m, by omega⟩ x₀
      refine ih (m + 1) (by omega) (by omega) r (P.place ⟨m, by omega⟩ x₀ y₀) ?_ hy₀
      intro i hi
      by_cases him : i.val = m
      · refine ⟨x₀, y₀, ?_, GridPos.ext (Fin.ext him.symm) rfl⟩
        have hidx : (⟨i.val, by omega⟩ : Fin (k + 1)) = ⟨m, by omega⟩ := Fin.ext him
        rw [hidx]; simp [PebblePos.place_apply]
      · obtain ⟨x, y, hp, ho⟩ := hP i (by omega)
        have hne : (⟨i.val, by omega⟩ : Fin (k + 1)) ≠ ⟨m, by omega⟩ :=
          fun h ↦ him (congrArg Fin.val h)
        exact ⟨x, y, by simp [PebblePos.place_apply, Function.update_of_ne hne, hp], ho⟩
  -- Step 2: sweeping from column `j` to `j + 1` in `k` rounds flips `leftCutParity (j + 1)` by
  -- `(j = 0)` relative to `rightCutParity j`!
  have hsweep_step : ∀ (j : Fin L) (hj : j.val + 1 < L) (r : ℕ)
      (slots : Fin k → Fin (k + 1)) (P : PebblePos (k + 1) (CFIVertex G) (CFIVertex G)),
      colPebbledAt j slots P →
      DuplicatorPebbleWins (cfiGraph G f) (cfiGraph G g) (r + k) P →
      ∃ slots' P', DuplicatorPebbleWins (cfiGraph G f) (cfiGraph G g) r P' ∧
        colPebbledAt ⟨j.val + 1, hj⟩ slots' P' ∧
        leftCutParity ⟨j.val + 1, hj⟩ (by dsimp; omega) (reindexPos slots' P') =
          xor (rightCutParity j hj (reindexPos slots P)) (decide (j.val = 0)) := by
    intro j hj r slots P hcol hdup
    -- Sweep rows `0, 1, ..., m - 1` onto column `j + 1`, keeping `m .. k - 1` on column `j`!
    have hrow_sweep : ∀ (m : ℕ) (hm : m ≤ k) (slotsCur : Fin k → Fin (k + 1))
        (Pcur : PebblePos (k + 1) (CFIVertex G) (CFIVertex G)),
        Function.Injective slotsCur →
        (∀ i : Fin k, i.val < m → ∃ x y : CFIVertex G,
          Pcur (slotsCur i) = some (x, y) ∧ x.origin = ⟨i, ⟨j.val + 1, hj⟩⟩ ∧
          (match P (slots i) with
            | none => False
            | some (x₀, y₀) =>
                decide (neighborIdx G ⟨i, ⟨j.val + 1, hj⟩⟩ ⟨i, j⟩ ∈ symmDiff x.vec y.vec) =
                  xor (decide (neighborIdx G ⟨i, j⟩ ⟨i, ⟨j.val + 1, hj⟩⟩ ∈ symmDiff x₀.vec y₀.vec))
                      (decide (j.val = 0 ∧ i.val = 0)))) →
        (∀ i : Fin k, m ≤ i.val → Pcur (slotsCur i) = P (slots i)) →
        DuplicatorPebbleWins (cfiGraph G f) (cfiGraph G g) (r + (k - m)) Pcur →
        ∃ slots' P', DuplicatorPebbleWins (cfiGraph G f) (cfiGraph G g) r P' ∧
          colPebbledAt ⟨j.val + 1, hj⟩ slots' P' ∧
          ∀ i : Fin k,
            (match P' (slots' i) with
              | none => false
              | some (x, y) =>
                  decide (neighborIdx G ⟨i, ⟨j.val + 1, hj⟩⟩ ⟨i, j⟩ ∈ symmDiff x.vec y.vec)) =
            xor (match P (slots i) with
                  | none => false
                  | some (x₀, y₀) =>
                      decide (neighborIdx G ⟨i, j⟩ ⟨i, ⟨j.val + 1, hj⟩⟩ ∈
                        symmDiff x₀.vec y₀.vec))
                (decide (j.val = 0 ∧ i.val = 0)) := by
      intro m hm
      induction hrem : k - m generalizing m with
      | zero =>
        intro slotsCur Pcur hinj hdone _ hdupCur
        refine ⟨slotsCur, Pcur, by simpa using hdupCur, ⟨hinj, fun i ↦ ?_⟩, fun i ↦ ?_⟩
        · obtain ⟨x, y, hp, ho, _⟩ := hdone i (by omega)
          exact ⟨x, y, hp, ho⟩
        · obtain ⟨x, y, hp, _, heq⟩ := hdone i (by omega)
          obtain ⟨x₀, y₀, hp₀, _⟩ := hcol.2 i
          simp only [hp, hp₀] at heq ⊢
          exact heq
      | succ d ih =>
        intro slotsCur Pcur hinj hdone hkeep hdupCur
        have hm_lt : m < k := by omega
        let i₀ : Fin k := ⟨m, hm_lt⟩
        -- Pick a free slot `q ∉ range slotsCur` (pigeonhole: `k < k + 1`)!
        have hfree_ex : ∃ q : Fin (k + 1), ∀ i : Fin k, slotsCur i ≠ q := by
          have hcard : (Finset.univ.image slotsCur).card ≤ k :=
            Finset.card_image_le.trans (by simp)
          have hne : (Finset.univ \ Finset.univ.image slotsCur).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.1 hemp)
            simp only [Finset.card_univ, Fintype.card_fin] at this
            omega
          obtain ⟨q, hq⟩ := hne
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
            not_exists] at hq
          exact ⟨q, fun i ↦ hq i⟩
        obtain ⟨q, hq⟩ := hfree_ex
        let uNew : GridPos k L := ⟨i₀, ⟨j.val + 1, hj⟩⟩
        let xNew : CFIVertex G := ⟨uNew, ∅, Finset.empty_subset _, ⟨0, rfl⟩⟩
        have hdupCur' : DuplicatorPebbleWins (cfiGraph G f) (cfiGraph G g) ((r + d) + 1) Pcur := by
          convert hdupCur using 1
        obtain ⟨yNew, hyNew⟩ := hdupCur'.moveLeft q xNew
        let slotsNext := Function.update slotsCur i₀ q
        have hinjNext : Function.Injective slotsNext := by
          intro a b hab
          by_cases ha : a = i₀ <;> by_cases hb : b = i₀
          · exact ha.trans hb.symm
          · subst ha
            simp only [slotsNext, Function.update_self, Function.update_of_ne hb] at hab
            exact absurd hab.symm (hq b)
          · subst hb
            simp only [slotsNext, Function.update_self, Function.update_of_ne ha] at hab
            exact absurd hab (hq a)
          · simp only [slotsNext, Function.update_of_ne ha, Function.update_of_ne hb] at hab
            exact hinj hab
        refine ih (m + 1) (by omega) (by omega) slotsNext (Pcur.place q xNew yNew) hinjNext
          ?_ ?_ hyNew
        · intro i hi
          by_cases him : i = i₀
          · subst him
            obtain ⟨x₀, y₀, hp₀, ho₀⟩ := hcol.2 i₀
            have hp_old : (Pcur.place q xNew yNew) (slotsCur i₀) = some (x₀, y₀) := by
              rw [PebblePos.place_apply, Function.update_of_ne (hq i₀),
                hkeep i₀ (by simp [i₀]), hp₀]
            have hp_new : (Pcur.place q xNew yNew) q = some (xNew, yNew) := by
              simp [PebblePos.place_apply]
            have hadj : G.Adj x₀.origin xNew.origin := by
              rw [ho₀]
              exact (cylGrid_adj_iff ⟨i₀, j⟩ xNew.origin).2 (Or.inl ⟨rfl, Or.inl rfl⟩)
            have hx := hedge_xor hyNew.partialIso hp_old hp_new hadj
            rw [ho₀] at hx
            have hfg_eq : xor (f s(⟨i₀, j⟩, ⟨i₀, ⟨j.val + 1, hj⟩⟩))
                (g s(⟨i₀, j⟩, ⟨i₀, ⟨j.val + 1, hj⟩⟩)) = decide (j.val = 0 ∧ i₀.val = 0) := by
              have hiff := (twistsOnlyEdge_iff.1 htw).2 ⟨i₀, j⟩ ⟨i₀, ⟨j.val + 1, hj⟩⟩
                ((cylGrid_adj_iff ⟨i₀, j⟩ ⟨i₀, ⟨j.val + 1, hj⟩⟩).2 (Or.inl ⟨rfl, Or.inl rfl⟩))
              have he₀_iff : s(⟨i₀, j⟩, ⟨i₀, ⟨j.val + 1, hj⟩⟩) = e₀ ↔ j.val = 0 ∧ i₀.val = 0 := by
                simp only [e₀, Sym2.eq_iff, GridPos.ext_iff, Fin.ext_iff]
                omega
              rw [he₀_iff] at hiff
              generalize f s(⟨i₀, j⟩, ⟨i₀, ⟨j.val + 1, hj⟩⟩) = fv at hiff ⊢
              generalize g s(⟨i₀, j⟩, ⟨i₀, ⟨j.val + 1, hj⟩⟩) = gv at hiff ⊢
              cases fv <;> cases gv <;> by_cases hc : j.val = 0 ∧ i₀.val = 0 <;> simp [hc] at hiff ⊢
            rw [hfg_eq] at hx
            refine ⟨xNew, yNew, by simp [slotsNext, hp_new], rfl, ?_⟩
            rw [hp₀]
            change decide (neighborIdx G ⟨i₀, ⟨j.val + 1, hj⟩⟩ ⟨i₀, j⟩ ∈
                symmDiff xNew.vec yNew.vec) =
              xor (decide (neighborIdx G ⟨i₀, j⟩ ⟨i₀, ⟨j.val + 1, hj⟩⟩ ∈
                symmDiff x₀.vec y₀.vec)) (decide (j.val = 0 ∧ i₀.val = 0))
            generalize decide (neighborIdx G ⟨i₀, j⟩ ⟨i₀, ⟨j.val + 1, hj⟩⟩ ∈
              symmDiff x₀.vec y₀.vec) = a at hx ⊢
            generalize decide (neighborIdx G ⟨i₀, ⟨j.val + 1, hj⟩⟩ ⟨i₀, j⟩ ∈
              symmDiff xNew.vec yNew.vec) = b at hx ⊢
            generalize decide (j.val = 0 ∧ i₀.val = 0) = c at hx ⊢
            cases a <;> cases b <;> cases c <;> simp at hx ⊢
          · have hlt : i.val < m := by
              have : i.val ≠ m := fun h ↦ him (Fin.ext h)
              omega
            obtain ⟨x, y, hp, ho, heq⟩ := hdone i hlt
            refine ⟨x, y, ?_, ho, heq⟩
            rw [show slotsNext i = slotsCur i from Function.update_of_ne him _ _,
              PebblePos.place_apply, Function.update_of_ne (hq i), hp]
        · intro i hi
          have hne : i ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; simp [i₀] at this; omega
          rw [show slotsNext i = slotsCur i from Function.update_of_ne hne _ _,
            PebblePos.place_apply, Function.update_of_ne (hq i), hkeep i (by omega)]
    obtain ⟨slots', P', hdup', hcol', hmatch⟩ :=
      hrow_sweep 0 (Nat.zero_le k) slots P hcol.1 (fun _ h ↦ absurd h (Nat.not_lt_zero _))
        (fun _ _ ↦ rfl) (by simpa using hdup)
    refine ⟨slots', P', hdup', hcol', ?_⟩
    dsimp [leftCutParity, rightCutParity, reindexPos]
    have hfun : (fun i : Fin k ↦
        match (if i.val < k then P' (slots' i) else none) with
        | none => false
        | some (x, y) =>
            decide (neighborIdx G ⟨i, ⟨j.val + 1, hj⟩⟩ ⟨i, j⟩ ∈ symmDiff x.vec y.vec)) =
        (fun i : Fin k ↦
          xor (match (if i.val < k then P (slots i) else none) with
                | none => false
                | some (x, y) =>
                    decide (neighborIdx G ⟨i, j⟩ ⟨i, ⟨j.val + 1, hj⟩⟩ ∈ symmDiff x.vec y.vec))
              (decide (j.val = 0 ∧ i.val = 0))) := by
      ext i
      simp only [i.isLt, ↓reduceIte]
      exact hmatch i
    rw [hfun, fold_xor_xor]
    congr 1
    by_cases hj0 : j.val = 0
    · simp only [hj0, true_and, decide_true]
      have h0 : (fun i : Fin k ↦ decide (i.val = 0)) =
          (fun i : Fin k ↦ decide (i = ⟨0, by omega⟩)) := by
        ext i; simp [Fin.ext_iff]
      rw [h0]
      exact fold_xor_fin_eq ⟨0, by omega⟩
    · simp only [hj0, false_and, decide_false]
      have : ∀ s : Finset (Fin k), s.fold xor false (fun _ ↦ false) = false := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert a t hat ih => rw [Finset.fold_insert hat, ih]; rfl
      exact this _
  -- Step 3: iterate `hsweep_step` from column `0` to `L - 1`, preserving `leftCutParity = true`!
  have hcol_ind : ∀ (j : ℕ) (hj : j < L) (hj1 : 1 ≤ j),
      ∀ (slots : Fin k → Fin (k + 1)) (P : PebblePos (k + 1) (CFIVertex G) (CFIVertex G)),
      colPebbledAt ⟨j, hj⟩ slots P →
      leftCutParity ⟨j, hj⟩ (by dsimp; omega) (reindexPos slots P) = true →
      DuplicatorPebbleWins (cfiGraph G f) (cfiGraph G g) (k * (L - 1 - j)) P → False := by
    intro j hj hj1
    induction hrem : L - 1 - j generalizing j with
    | zero =>
      intro slots P hcol hpar hdup
      have hjL_nat : j = L - 1 := by omega
      subst hjL_nat
      have hfalse := hcolLast_parity (hiso_reindex slots P hdup.partialIso)
        (hcol_reindex ⟨L - 1, hj⟩ slots P hcol)
      rw [hfalse] at hpar
      exact Bool.false_ne_true hpar
    | succ d ih =>
      intro slots P hcol hpar hdup
      have hj_next : j + 1 < L := by omega
      have hdup' : DuplicatorPebbleWins (cfiGraph G f) (cfiGraph G g) (k * d + k) P := by
        convert hdup using 1
      obtain ⟨slots', P', hdup'', hcol', hpar'⟩ :=
        hsweep_step ⟨j, hj⟩ hj_next (k * d) slots P hcol hdup'
      have hright := hcolInt_parity ⟨j, hj⟩ (by dsimp; omega) hj_next
        (hiso_reindex slots P hdup.partialIso) (hcol_reindex ⟨j, hj⟩ slots P hcol)
      rw [hright, hpar, show decide (j = 0) = false by simp [show j ≠ 0 by omega]] at hpar'
      exact ih (j + 1) hj_next (by omega) (by omega) slots' P' hcol' (by simpa using hpar') hdup''
  -- Combine: reach col `0` (`k` rounds), sweep `0 → 1` (`k` rounds), run `hcol_ind` (`k*(L-2)`
  -- rounds)!
  have hbudg : k * L = k * (L - 1 - 1) + k + k := by
    have hL2 : L = (L - 2) + 2 := by omega
    have hsub : L - 1 - 1 = L - 2 := by omega
    rw [hsub]
    calc k * L = k * ((L - 2) + 2) := by rw [← hL2]
      _ = k * (L - 2) + k + k := by ring
  have hdupA : DuplicatorPebbleWins (cfiGraph G f) (cfiGraph G g)
      ((k * (L - 1 - 1) + k) + (k - 0)) (PebblePos.empty (k := k + 1)) := by
    convert hdup0 using 1; omega
  obtain ⟨P₀, hdup1, hcol0⟩ :=
    hreach_col0 0 (Nat.zero_le k) (k * (L - 1 - 1) + k) PebblePos.empty
      (fun _ h ↦ absurd h (Nat.not_lt_zero _)) hdupA
  obtain ⟨slots₁, P₁, hdup2, hcol1, hpar1⟩ :=
    hsweep_step ⟨0, by omega⟩ (by dsimp; omega) (k * (L - 1 - 1))
      (fun i ↦ ⟨i.val, by omega⟩) P₀ hcol0 hdup1
  have hr0 := hcol0_parity (hiso_reindex _ P₀ hdup1.partialIso) (hcol_reindex _ _ P₀ hcol0)
  rw [hr0] at hpar1
  exact hcol_ind 1 (by omega) le_rfl slots₁ P₁ hcol1 (by simpa using hpar1) hdup2

/-- Lifting the `(k + 1)`-pebble Spoiler win from `cfiGraph` to `compCFI` over `cylGrid` and
`gridComp P` (`arXiv:2407.17947`, Section 6.2 & Theorem `thm:compression-blocking-summary`). -/
theorem spoilerPebbleWins_cylGrid_compCFI {k t : ℕ} (P : GridCompParams k t)
    {f g : Sym2 (GridPos k P.totalLen) → Bool}
    (hf : IsCompressible (cylGrid k P.totalLen) P.gridComp f)
    (hg : IsCompressible (cylGrid k P.totalLen) P.gridComp g)
    (htw : TwistsOnlyEdge (cylGrid k P.totalLen) f g
      s(⟨⟨0, by have := P.hk; omega⟩, ⟨0, by have := P.two_le_totalLen; omega⟩⟩,
        ⟨⟨0, by have := P.hk; omega⟩, ⟨1, by have := P.two_le_totalLen; omega⟩⟩)) :
    SpoilerPebbleWins
      (compCFI (cylGrid k P.totalLen) f P.isCompression_gridComp)
      (compCFI (cylGrid k P.totalLen) g P.isCompression_gridComp)
      (k * P.totalLen) (PebblePos.empty (k := k + 1)) :=
  spoilerPebbleWins_compCFI_of_cfi P.isCompression_gridComp hf hg
    (spoilerPebbleWins_cylGrid_cfi P.hk P.two_le_totalLen htw)

/-- Helper: the edge indicator `singleEdgeFun e` flipping only edge `e` in LeftEnd is
`gridComp P`-compressible (since both endpoints lie in LeftEnd, which consists of singleton
classes!). -/
theorem isCompressible_singleEdgeFun_leftEnd {k t : ℕ} (P : GridCompParams k t)
    {u₀ v₀ : GridPos k P.totalLen} (hu₀ : P.isLeftEnd u₀.col) (hv₀ : P.isLeftEnd v₀.col) :
    IsCompressible (cylGrid k P.totalLen) P.gridComp (fun e ↦ decide (e = s(u₀, v₀))) := by
  rw [isCompressible_iff]
  intro u v u' v' _ _ hu hv
  have hsingle : ∀ a a', P.isLeftEnd a.col → P.gridComp a a' → a = a' := by
    intro a a' ha haa'
    rcases (P.gridComp_iff a a').1 haa' with rfl | ⟨_, hai, _, _⟩
    · rfl
    · rw [P.isLeftEnd_iff] at ha; rw [P.isInterior_iff] at hai; omega
  have hsingle' : ∀ a a', P.isLeftEnd a'.col → P.gridComp a a' → a = a' := by
    intro a a' ha' haa'
    rcases (P.gridComp_iff a a').1 haa' with rfl | ⟨_, _, ha'i, _⟩
    · rfl
    · rw [P.isLeftEnd_iff] at ha'; rw [P.isInterior_iff] at ha'i; omega
  have hiff : s(u, v) = s(u₀, v₀) ↔ s(u', v') = s(u₀, v₀) := by
    simp only [Sym2.eq_iff]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl ⟨(hsingle u u' hu₀ hu).symm, (hsingle v v' hv₀ hv).symm⟩
      · exact Or.inr ⟨(hsingle u u' hv₀ hu).symm, (hsingle v v' hu₀ hv).symm⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl ⟨hsingle' u u' hu₀ hu, hsingle' v v' hv₀ hv⟩
      · exact Or.inr ⟨hsingle' u u' hv₀ hu, hsingle' v v' hu₀ hv⟩
  exact decide_eq_decide.2 hiff

end SpoilerColumnSweep

end Papers.arxiv_2407_17947
