module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sigal Gottlieb, Zachary J. Grant, "A review
   of high order strong stability preserving two-derivative explicit, implicit, and IMEX
   methods", arXiv:2412.15142 (arXiv:2412.15142v1), https://arxiv.org/abs/2412.15142. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2412_15142.Defs
public import PaperLib.NumericalAnalysis.TimeIntegration.ButcherTree

/-!
# Rooted Butcher Trees and Algebraic Order Conditions (`MDRKMethod`)

B-series rooted-tree order theory (`MDRKMethod.stageTreeWeight`, `MDRKMethod.treeWeight`,
`MDRKMethod.HasBSeriesOrder`) over canonical `ButcherTree` from
`PaperLib.NumericalAnalysis.TimeIntegration.ButcherTree`, compatibility with
`ButcherTableau.IsOrder`, and exact algebraic characterizations `IsOrderOne` through `IsOrderFive`
for `arXiv:2412.15142v1` under standard Lean axioms.

## Main declarations

- Child-list differentiation operations on canonical `ButcherTree`: `ButcherTreeOps.derivChoices`,
  `ButcherTreeOps.derivProdSum`, `ButcherTreeOps.bushyTree`.
- Elementary weights and B-series order: `MDRKMethod.stageTreeWeight`, `MDRKMethod.treeWeight`,
  `MDRKMethod.HasBSeriesOrder`, `MDRKMethod.hasBSeriesOrder_ofButcherTableau_iff`.
- Algebraic order conditions and tree equivalences: `MDRKMethod.IsOrderOne`–`IsOrderFive`,
  `MDRKMethod.trueOrderFiveTree4`, `MDRKMethod.printedOrderFiveTree4`,
  `MDRKMethod.hasBSeriesOrder_zero_iff`–`five_iff`, `MDRKMethod.HasBSeriesOrder.isOrderFive`.

## Source correspondence

- `SSP_MDRKreview.tex` (`arXiv:2412.15142v1`, Appendix A
  `\label{OC-MDRK}`): `MDRKMethod.HasBSeriesOrder`, `MDRKMethod.IsOrderOne`–`Five`,
  `MDRKMethod.printedOrderFiveTree4`.

## Formalization Notes

In Appendix A, the fourth fifth-order condition prints $\dot{\mathbf{b}}^T
\mathbf{A} \mathbf{c}$ in place of the B-series term $\dot{\mathbf{b}}^T \mathbf{A}
\dot{\mathbf{c}}$; both expressions are formalized (`MDRKMethod.IsOrderFive` and
`MDRKMethod.printedOrderFiveTree4`) for direct comparison in `README.md#formalization-notes`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2412_15142

namespace ButcherTreeOps

/-- All ways of differentiating one direct child `t_k = .node us` of a child list `ts` by splicing
`us` in place of `t_k`. -/
def derivChoices : List ButcherTree → List (List ButcherTree)
  | [] => []
  | (.node us) :: rest => (us ++ rest) :: (derivChoices rest).map (.node us :: ·)

@[simp, grind =] lemma derivChoices_nil : derivChoices [] = [] := by rfl

@[simp, grind =] lemma derivChoices_cons (us : List ButcherTree) (rest : List ButcherTree) :
    derivChoices (.node us :: rest) =
      (us ++ rest) :: (derivChoices rest).map (.node us :: ·) := by rfl

/-- Sum over `derivChoices ts` of the product of `g` on each derived child list. -/
def derivProdSum (g : ButcherTree → ℝ) (ts : List ButcherTree) : ℝ :=
  ((derivChoices ts).map (fun ds ↦ (ds.map g).prod)).sum

@[simp, grind =] lemma derivProdSum_nil (g : ButcherTree → ℝ) :
    derivProdSum g [] = 0 := by rfl

@[simp, grind =] lemma derivProdSum_cons (g : ButcherTree → ℝ) (us : List ButcherTree)
    (rest : List ButcherTree) :
    derivProdSum g (.node us :: rest) =
      (us.map g).prod * (rest.map g).prod + g (.node us) * derivProdSum g rest := by
  simp only [derivProdSum, derivChoices_cons, List.map_cons, List.sum_cons, List.map_append,
    List.prod_append, List.map_map]
  congr 1
  induction derivChoices rest with
  | nil => simp
  | cons ds dss ih => simp [List.sum_cons, ih, mul_add]

@[simp, grind =] lemma derivProdSum_leaf_cons (g : ButcherTree → ℝ) (rest : List ButcherTree) :
    derivProdSum g (ButcherTree.leaf :: rest) =
      (rest.map g).prod + g ButcherTree.leaf * derivProdSum g rest := by
  conv_lhs => rw [ButcherTree.leaf_def]
  rw [derivProdSum_cons]
  simp [← ButcherTree.leaf_def]

/-- Permutation invariance of `derivProdSum` over child lists. -/
theorem derivProdSum_perm (g : ButcherTree → ℝ) {ts us : List ButcherTree} (h : ts.Perm us) :
    derivProdSum g ts = derivProdSum g us := by
  induction h with
  | nil => rfl
  | @cons x ts us h ih =>
    cases x with
    | node vs => simp only [derivProdSum_cons, h.map g |>.prod_eq, ih]
  | @swap x y l =>
    cases x with
    | node vs =>
      cases y with
      | node ws => simp only [derivProdSum_cons, List.map_cons, List.prod_cons]; ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private lemma prod_map_eq_of_forall₂ {g : ButcherTree → ℝ} {n : ℕ}
    (hg : ∀ {u v : ButcherTree}, u.order < n → u.IsTreeIso v → g u = g v) :
    ∀ {xs ys : List ButcherTree}, (xs.map ButcherTree.order).sum < n →
      List.Forall₂ ButcherTree.IsTreeIso xs ys → (xs.map g).prod = (ys.map g).prod
  | [], [], _, .nil => rfl
  | a :: xs, b :: ys, hsum, .cons hab hrest => by
    simp only [List.map_cons, List.sum_cons] at hsum
    have hlt_a : a.order < n := by omega
    have hlt_xs : (xs.map ButcherTree.order).sum < n := by omega
    simp only [List.map_cons, List.prod_cons, hg hlt_a hab,
      prod_map_eq_of_forall₂ hg hlt_xs hrest]

/-- Unordered-isomorphism invariance of `derivProdSum` under order-bounded `IsTreeIso`
invariance of `g`. -/
lemma derivProdSum_iso (g : ButcherTree → ℝ) (n : ℕ)
    (hg : ∀ {u v : ButcherTree}, u.order < n → u.IsTreeIso v → g u = g v) :
    ∀ {xs ys : List ButcherTree}, (xs.map ButcherTree.order).sum < n →
      List.Forall₂ ButcherTree.IsTreeIso xs ys → derivProdSum g xs = derivProdSum g ys
  | [], [], _, .nil => rfl
  | .node vs₁ :: xs, .node vs₂ :: ys, hsum,
      .cons (@ButcherTree.IsTreeIso.node _ _ ws' hperm hfor) hrest => by
    simp only [List.map_cons, List.sum_cons] at hsum
    have hlt_node : (ButcherTree.node vs₁).order < n := by omega
    have hlt_vs₁ : (vs₁.map ButcherTree.order).sum < n := by
      have := ButcherTree.order_node vs₁; omega
    have hlt_ws' : (ws'.map ButcherTree.order).sum < n := by
      rwa [← (hperm.map ButcherTree.order).sum_eq]
    have hlt_xs : (xs.map ButcherTree.order).sum < n := by omega
    have hprod_vs : (vs₁.map g).prod = (vs₂.map g).prod :=
      (hperm.map g).prod_eq.trans (prod_map_eq_of_forall₂ hg hlt_ws' hfor)
    have hprod_xs : (xs.map g).prod = (ys.map g).prod :=
      prod_map_eq_of_forall₂ hg hlt_xs hrest
    simp only [derivProdSum_cons, hprod_vs, hprod_xs, hg hlt_node (.node hperm hfor),
      derivProdSum_iso g n hg hlt_xs hrest]

/-- The bushy tree `τ_n = [τ, ..., τ]` of order `n + 1` (single root with `n` leaves). -/
def bushyTree (n : ℕ) : ButcherTree :=
  .node (List.replicate n ButcherTree.leaf)

lemma bushyTree_def (n : ℕ) :
    bushyTree n = .node (List.replicate n ButcherTree.leaf) := by rfl

@[simp, grind =] lemma order_bushyTree (n : ℕ) : (bushyTree n).order = n + 1 := by
  simp [bushyTree, ButcherTree.order_node, ButcherTree.order_leaf, List.map_replicate,
    List.sum_replicate, Nat.add_comm]

@[simp, grind =] lemma density_bushyTree (n : ℕ) : (bushyTree n).density = n + 1 := by
  simp [bushyTree, ButcherTree.density_node, ButcherTree.order_node, ButcherTree.order_leaf,
    ButcherTree.density_leaf, List.map_replicate, List.prod_replicate, List.sum_replicate,
    Nat.add_comm]

@[simp, grind =] lemma derivProdSum_replicate_leaf (g : ButcherTree → ℝ) (n : ℕ) :
    derivProdSum g (List.replicate n ButcherTree.leaf) =
      (n : ℝ) * (g ButcherTree.leaf) ^ (n - 1) := by
  induction n with
  | zero => simp [ButcherTree.leaf_def]
  | succ k ih =>
    cases k with
    | zero => simp [List.replicate, ButcherTree.leaf_def]
    | succ m =>
      rw [List.replicate_succ]
      conv_lhs => rw [ButcherTree.leaf_def]
      rw [derivProdSum_cons, ← ButcherTree.leaf_def, ih]
      simp only [List.map_nil, List.prod_nil, one_mul, List.map_replicate, List.prod_replicate,
        Nat.add_sub_cancel]
      push_cast; ring

end ButcherTreeOps

namespace MDRKMethod

section BSeriesOrder
variable {s : ℕ}

/-- Stage abscissa vector `c` expressed as `A *ᵥ 1`. -/
lemma c_eq_mulVec_one (M : MDRKMethod s) : M.c = M.A *ᵥ 1 := by
  ext i; simp [c_apply, Matrix.mulVec, dotProduct]

/-- Second-derivative abscissa vector `cdot` expressed as `Adot *ᵥ 1`. -/
lemma cdot_eq_mulVec_one (M : MDRKMethod s) : M.cdot = M.Adot *ᵥ 1 := by
  ext i; simp [cdot_apply, Matrix.mulVec, dotProduct]

/-- Every subtree appearing in `ButcherTreeOps.derivChoices ts` has smaller `sizeOf` than
`.node ts`. -/
lemma sizeOf_lt_of_mem_derivChoices {ts ds : List ButcherTree} {d : ButcherTree}
    (hds : ds ∈ ButcherTreeOps.derivChoices ts) (hd : d ∈ ds) :
    sizeOf d < sizeOf (ButcherTree.node ts) := by
  have h1 : ∀ (us : List ButcherTree) {ds' : List ButcherTree} {x : ButcherTree},
      ds' ∈ ButcherTreeOps.derivChoices us → x ∈ ds' → sizeOf x < sizeOf us := by
    intro us
    induction us with
    | nil => intro _ _ h; simp at h
    | cons a rest ih =>
      intro ds' x hds' hx
      cases a with
      | node vs =>
        simp only [ButcherTreeOps.derivChoices_cons, List.mem_cons, List.mem_map] at hds'
        rcases hds' with rfl | ⟨es, hes, rfl⟩
        · simp only [List.mem_append] at hx
          rcases hx with hx1 | hx2
          · have hlt := List.sizeOf_lt_of_mem hx1
            have hcons := List.sizeOf_lt_of_mem
              (List.mem_cons_self : ButcherTree.node vs ∈ ButcherTree.node vs :: rest)
            have hnode : sizeOf vs < sizeOf (ButcherTree.node vs) := by
              simp [ButcherTree.node.sizeOf_spec]
            exact hlt.trans (hnode.trans hcons)
          · have hlt := List.sizeOf_lt_of_mem hx2
            have hcons : sizeOf rest < sizeOf (ButcherTree.node vs :: rest) := by simp_wf
            omega
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx_es
          · exact List.sizeOf_lt_of_mem List.mem_cons_self
          · have hih := ih hes hx_es
            have hcons : sizeOf rest < sizeOf (ButcherTree.node vs :: rest) := by simp_wf
            omega
  have hlt := h1 ts hds hd
  have hnode : sizeOf ts < sizeOf (ButcherTree.node ts) := by simp_wf
  omega

/-- Stage elementary weight `Φ_i(t)` of a `ButcherTree` `t` for an `MDRKMethod s`. -/
def stageTreeWeight (M : MDRKMethod s) : ButcherTree → Fin s → ℝ
  | .node ts =>
    M.A *ᵥ (fun j ↦ (ts.attach.map (fun ⟨c, _⟩ ↦ stageTreeWeight M c j)).prod) +
      M.Adot *ᵥ (fun j ↦
        ((ButcherTreeOps.derivChoices ts).attach.map (fun ⟨ds, _⟩ ↦
          (ds.attach.map (fun ⟨d, _⟩ ↦ stageTreeWeight M d j)).prod)).sum)
termination_by t => sizeOf t
decreasing_by
  · have := List.sizeOf_lt_of_mem (by assumption); simp_wf; omega
  · exact sizeOf_lt_of_mem_derivChoices ‹_› ‹_›

/-- Unfolding formula for `stageTreeWeight` on `.node ts`. -/
lemma stageTreeWeight_node (M : MDRKMethod s) (ts : List ButcherTree) :
    M.stageTreeWeight (.node ts) =
      M.A *ᵥ (fun j ↦ (ts.map (fun c ↦ M.stageTreeWeight c j)).prod) +
        M.Adot *ᵥ (fun j ↦ ButcherTreeOps.derivProdSum (fun d ↦ M.stageTreeWeight d j) ts) := by
  conv_lhs => rw [stageTreeWeight]
  congr 1
  · congr 1; ext j; simp
  · congr 1; ext j; simp [ButcherTreeOps.derivProdSum]

@[simp, grind =] lemma stageTreeWeight_leaf (M : MDRKMethod s) :
    M.stageTreeWeight ButcherTree.leaf = M.c := by
  rw [ButcherTree.leaf_def, stageTreeWeight_node, c_eq_mulVec_one]
  ext i; simp [Matrix.mulVec, dotProduct]

/-- Output elementary weight `Φ(t)` of a `ButcherTree` `t` for an `MDRKMethod s`. -/
def treeWeight (M : MDRKMethod s) : ButcherTree → ℝ
  | .node ts =>
    M.b ⬝ᵥ (fun j ↦ (ts.map (fun c ↦ stageTreeWeight M c j)).prod) +
      M.bdot ⬝ᵥ (fun j ↦ ButcherTreeOps.derivProdSum (fun d ↦ stageTreeWeight M d j) ts)

/-- Unfolding formula for `treeWeight` on `.node ts`. -/
lemma treeWeight_node (M : MDRKMethod s) (ts : List ButcherTree) :
    M.treeWeight (.node ts) =
      M.b ⬝ᵥ (fun j ↦ (ts.map (fun c ↦ M.stageTreeWeight c j)).prod) +
        M.bdot ⬝ᵥ (fun j ↦ ButcherTreeOps.derivProdSum (fun d ↦ M.stageTreeWeight d j) ts) := by rfl

/-- Permutation invariance of `stageTreeWeight` on child lists. -/
lemma stageTreeWeight_perm (M : MDRKMethod s) {ts us : List ButcherTree} (h : ts.Perm us) :
    M.stageTreeWeight (.node ts) = M.stageTreeWeight (.node us) := by
  rw [stageTreeWeight_node, stageTreeWeight_node]
  congr 1 <;> congr 1 <;> ext j
  · exact (h.map _).prod_eq
  · exact ButcherTreeOps.derivProdSum_perm _ h

/-- Permutation invariance of `treeWeight` on child lists. -/
lemma treeWeight_perm (M : MDRKMethod s) {ts us : List ButcherTree} (h : ts.Perm us) :
    M.treeWeight (.node ts) = M.treeWeight (.node us) := by
  rw [treeWeight_node, treeWeight_node]
  congr 1 <;> congr 1 <;> ext j
  · exact (h.map _).prod_eq
  · exact ButcherTreeOps.derivProdSum_perm _ h

/-- Unordered tree-isomorphism invariance (`ButcherTree.IsTreeIso`) of `stageTreeWeight`. -/
theorem stageTreeWeight_iso (M : MDRKMethod s) :
    ∀ {t u : ButcherTree}, t.IsTreeIso u → M.stageTreeWeight t = M.stageTreeWeight u := by
  suffices h : ∀ (n : ℕ) (t u : ButcherTree), t.order = n → t.IsTreeIso u →
      M.stageTreeWeight t = M.stageTreeWeight u from
    fun {t u} hiso ↦ h _ t u rfl hiso
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t u hord hiso
    cases hiso with
    | @node ts us ws hperm hfor =>
      have hts_perm : M.stageTreeWeight (.node ts) = M.stageTreeWeight (.node ws) :=
        M.stageTreeWeight_perm hperm
      have hsum : (ws.map ButcherTree.order).sum < n := by
        rw [← (hperm.map ButcherTree.order).sum_eq, ← hord, ButcherTree.order_node]; omega
      have hcoord : ∀ j : Fin s, ∀ {a b : ButcherTree}, a.order < n → a.IsTreeIso b →
          M.stageTreeWeight a j = M.stageTreeWeight b j := fun j {_ _} ha hab ↦
        congrFun (ih _ ha _ _ rfl hab) j
      have hws_us : M.stageTreeWeight (.node ws) = M.stageTreeWeight (.node us) := by
        rw [stageTreeWeight_node, stageTreeWeight_node]
        congr 1 <;> congr 1 <;> ext j
        · exact ButcherTreeOps.prod_map_eq_of_forall₂ (hcoord j) hsum hfor
        · exact ButcherTreeOps.derivProdSum_iso _ n (hcoord j) hsum hfor
      exact hts_perm.trans hws_us

/-- Unordered tree-isomorphism invariance (`ButcherTree.IsTreeIso`) of `treeWeight`. -/
theorem treeWeight_iso (M : MDRKMethod s) {t u : ButcherTree} (h : t.IsTreeIso u) :
    M.treeWeight t = M.treeWeight u := by
  cases h with
  | @node ts us ws hperm hfor =>
    have hts_perm : M.treeWeight (.node ts) = M.treeWeight (.node ws) := M.treeWeight_perm hperm
    let n := (ws.map ButcherTree.order).sum + 1
    have hsum : (ws.map ButcherTree.order).sum < n := Nat.lt_succ_self _
    have hcoord : ∀ j : Fin s, ∀ {a b : ButcherTree}, a.order < n → a.IsTreeIso b →
        M.stageTreeWeight a j = M.stageTreeWeight b j := fun j {_ _} _ hab ↦
      congrFun (M.stageTreeWeight_iso hab) j
    refine hts_perm.trans ?_
    rw [treeWeight_node, treeWeight_node]
    congr 1 <;> congr 1 <;> ext j
    · exact ButcherTreeOps.prod_map_eq_of_forall₂ (hcoord j) hsum hfor
    · exact ButcherTreeOps.derivProdSum_iso _ n (hcoord j) hsum hfor

/-- For a classical 1-derivative `ButcherTableau s`, `(ofButcherTableau T).stageTreeWeight τ`
equals `T.matrix *ᵥ T.elemWeight τ`. -/
theorem stageTreeWeight_ofButcherTableau (T : ButcherTableau s) :
    ∀ τ : ButcherTree, (ofButcherTableau T).stageTreeWeight τ = T.matrix *ᵥ T.elemWeight τ := by
  suffices h : ∀ (n : ℕ) (τ : ButcherTree), τ.order = n →
      (ofButcherTableau T).stageTreeWeight τ = T.matrix *ᵥ T.elemWeight τ from
    fun τ ↦ h τ.order τ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro τ hτ
    cases τ with
    | node cs =>
      rw [stageTreeWeight_node, ofButcherTableau_A, ofButcherTableau_Adot,
        Matrix.zero_mulVec, add_zero]
      congr 1; ext j
      rw [ButcherTableau.elemWeight_node]
      refine congrArg List.prod (List.map_congr_left fun c hc ↦ ?_)
      have hlt : c.order < n := hτ ▸ ButcherTree.order_mem_lt hc
      have hcw := congrFun (ih c.order hlt c rfl) j
      simpa [Matrix.mulVec, dotProduct] using hcw

/-- For a classical 1-derivative `ButcherTableau s`, `(ofButcherTableau T).treeWeight τ` equals
`T.treeWeight τ`. -/
theorem treeWeight_ofButcherTableau (T : ButcherTableau s) (τ : ButcherTree) :
    (ofButcherTableau T).treeWeight τ = T.treeWeight τ := by
  cases τ with
  | node cs =>
    rw [treeWeight_node, ofButcherTableau_b, ofButcherTableau_bdot,
      zero_dotProduct, add_zero, ButcherTableau.treeWeight_apply]
    simp only [dotProduct, ButcherTableau.elemWeight_node]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (T.weights j * ·) (congrArg List.prod ?_)
    refine List.map_congr_left fun c _ ↦ ?_
    simpa [Matrix.mulVec, dotProduct] using congrFun (stageTreeWeight_ofButcherTableau T c) j

/-- B-series order `P`: every `ButcherTree` `t` of order `|t| ≤ P` has elementary weight
`1 / γ(t)`. -/
def HasBSeriesOrder (M : MDRKMethod s) (P : ℕ) : Prop :=
  ∀ t : ButcherTree, t.order ≤ P → M.treeWeight t = 1 / (t.density : ℝ)

lemma hasBSeriesOrder_def (M : MDRKMethod s) (P : ℕ) :
    M.HasBSeriesOrder P =
      (∀ t : ButcherTree, t.order ≤ P → M.treeWeight t = 1 / (t.density : ℝ)) := by rfl

@[simp, grind =] lemma hasBSeriesOrder_iff {M : MDRKMethod s} {P : ℕ} :
    M.HasBSeriesOrder P ↔
      ∀ t : ButcherTree, t.order ≤ P → M.treeWeight t = 1 / (t.density : ℝ) := Iff.rfl

/-- Compatibility between `HasBSeriesOrder` on `ofButcherTableau T` and `ButcherTableau.IsOrder`. -/
theorem hasBSeriesOrder_ofButcherTableau_iff (T : ButcherTableau s) (p : ℕ) :
    (ofButcherTableau T).HasBSeriesOrder p ↔ T.IsOrder p := by
  simp only [hasBSeriesOrder_iff, ButcherTableau.isOrder_iff, treeWeight_ofButcherTableau]

/-- Downward monotonicity of `HasBSeriesOrder` in the order bound `P`. -/
theorem HasBSeriesOrder.mono {M : MDRKMethod s} {P Q : ℕ} (hPQ : Q ≤ P)
    (hP : M.HasBSeriesOrder P) : M.HasBSeriesOrder Q :=
  fun t ht ↦ hP t (ht.trans hPQ)

/-- Algebraic order-1 condition: `b ⬝ᵥ 1 = 1`. -/
def IsOrderOne (M : MDRKMethod s) : Prop := M.b ⬝ᵥ 1 = 1

lemma isOrderOne_def (M : MDRKMethod s) : M.IsOrderOne = (M.b ⬝ᵥ 1 = 1) := by rfl

@[simp, grind =] lemma isOrderOne_iff {M : MDRKMethod s} : M.IsOrderOne ↔ M.b ⬝ᵥ 1 = 1 := Iff.rfl

/-- Algebraic order-2 conditions: `IsOrderOne` and `b ⬝ᵥ c + bdot ⬝ᵥ 1 = 1 / 2`. -/
def IsOrderTwo (M : MDRKMethod s) : Prop :=
  M.IsOrderOne ∧ M.b ⬝ᵥ M.c + M.bdot ⬝ᵥ 1 = 1 / 2

lemma isOrderTwo_def (M : MDRKMethod s) :
    M.IsOrderTwo = (M.IsOrderOne ∧ M.b ⬝ᵥ M.c + M.bdot ⬝ᵥ 1 = 1 / 2) := by rfl

@[simp, grind =] lemma isOrderTwo_iff {M : MDRKMethod s} :
    M.IsOrderTwo ↔ M.IsOrderOne ∧ M.b ⬝ᵥ M.c + M.bdot ⬝ᵥ 1 = 1 / 2 := Iff.rfl

/-- Every `IsOrderTwo` method satisfies `IsOrderOne`. -/
theorem IsOrderTwo.isOrderOne {M : MDRKMethod s} (h : M.IsOrderTwo) : M.IsOrderOne := h.1

/-- Algebraic order-3 conditions (`IsOrderTwo` together with the two order-3 tree equations). -/
def IsOrderThree (M : MDRKMethod s) : Prop :=
  M.IsOrderTwo ∧
    M.b ⬝ᵥ (M.c ^ 2) + 2 * (M.bdot ⬝ᵥ M.c) = 1 / 3 ∧
    M.b ⬝ᵥ (M.A *ᵥ M.c) + M.b ⬝ᵥ M.cdot + M.bdot ⬝ᵥ M.c = 1 / 6

lemma isOrderThree_def (M : MDRKMethod s) :
    M.IsOrderThree = (M.IsOrderTwo ∧
      M.b ⬝ᵥ (M.c ^ 2) + 2 * (M.bdot ⬝ᵥ M.c) = 1 / 3 ∧
      M.b ⬝ᵥ (M.A *ᵥ M.c) + M.b ⬝ᵥ M.cdot + M.bdot ⬝ᵥ M.c = 1 / 6) := by rfl

@[simp, grind =] lemma isOrderThree_iff {M : MDRKMethod s} :
    M.IsOrderThree ↔ M.IsOrderTwo ∧
      M.b ⬝ᵥ (M.c ^ 2) + 2 * (M.bdot ⬝ᵥ M.c) = 1 / 3 ∧
      M.b ⬝ᵥ (M.A *ᵥ M.c) + M.b ⬝ᵥ M.cdot + M.bdot ⬝ᵥ M.c = 1 / 6 := Iff.rfl

/-- Every `IsOrderThree` method satisfies `IsOrderTwo`. -/
theorem IsOrderThree.isOrderTwo {M : MDRKMethod s} (h : M.IsOrderThree) : M.IsOrderTwo := h.1

/-- Algebraic order-4 conditions (`IsOrderThree` together with the four order-4 tree equations). -/
def IsOrderFour (M : MDRKMethod s) : Prop :=
  M.IsOrderThree ∧
    M.b ⬝ᵥ (M.c ^ 3) + 3 * (M.bdot ⬝ᵥ (M.c ^ 2)) = 1 / 4 ∧
    (M.b ⬝ᵥ (M.c * (M.A *ᵥ M.c)) + M.b ⬝ᵥ (M.c * M.cdot) + M.bdot ⬝ᵥ (M.c ^ 2) +
      M.bdot ⬝ᵥ (M.A *ᵥ M.c) + M.bdot ⬝ᵥ M.cdot) = 1 / 8 ∧
    (M.b ⬝ᵥ (M.A *ᵥ (M.c ^ 2)) + 2 * (M.b ⬝ᵥ (M.Adot *ᵥ M.c)) +
      M.bdot ⬝ᵥ (M.c ^ 2)) = 1 / 12 ∧
    (M.b ⬝ᵥ (M.A *ᵥ (M.A *ᵥ M.c)) + M.b ⬝ᵥ (M.A *ᵥ M.cdot) + M.b ⬝ᵥ (M.Adot *ᵥ M.c) +
      M.bdot ⬝ᵥ (M.A *ᵥ M.c) + M.bdot ⬝ᵥ M.cdot) = 1 / 24

lemma isOrderFour_def (M : MDRKMethod s) :
    M.IsOrderFour = (M.IsOrderThree ∧
      M.b ⬝ᵥ (M.c ^ 3) + 3 * (M.bdot ⬝ᵥ (M.c ^ 2)) = 1 / 4 ∧
      (M.b ⬝ᵥ (M.c * (M.A *ᵥ M.c)) + M.b ⬝ᵥ (M.c * M.cdot) + M.bdot ⬝ᵥ (M.c ^ 2) +
        M.bdot ⬝ᵥ (M.A *ᵥ M.c) + M.bdot ⬝ᵥ M.cdot) = 1 / 8 ∧
      (M.b ⬝ᵥ (M.A *ᵥ (M.c ^ 2)) + 2 * (M.b ⬝ᵥ (M.Adot *ᵥ M.c)) +
        M.bdot ⬝ᵥ (M.c ^ 2)) = 1 / 12 ∧
      (M.b ⬝ᵥ (M.A *ᵥ (M.A *ᵥ M.c)) + M.b ⬝ᵥ (M.A *ᵥ M.cdot) + M.b ⬝ᵥ (M.Adot *ᵥ M.c) +
        M.bdot ⬝ᵥ (M.A *ᵥ M.c) + M.bdot ⬝ᵥ M.cdot) = 1 / 24) := by rfl

@[simp, grind =] lemma isOrderFour_iff {M : MDRKMethod s} :
    M.IsOrderFour ↔ M.IsOrderThree ∧
      M.b ⬝ᵥ (M.c ^ 3) + 3 * (M.bdot ⬝ᵥ (M.c ^ 2)) = 1 / 4 ∧
      (M.b ⬝ᵥ (M.c * (M.A *ᵥ M.c)) + M.b ⬝ᵥ (M.c * M.cdot) + M.bdot ⬝ᵥ (M.c ^ 2) +
        M.bdot ⬝ᵥ (M.A *ᵥ M.c) + M.bdot ⬝ᵥ M.cdot) = 1 / 8 ∧
      (M.b ⬝ᵥ (M.A *ᵥ (M.c ^ 2)) + 2 * (M.b ⬝ᵥ (M.Adot *ᵥ M.c)) +
        M.bdot ⬝ᵥ (M.c ^ 2)) = 1 / 12 ∧
      (M.b ⬝ᵥ (M.A *ᵥ (M.A *ᵥ M.c)) + M.b ⬝ᵥ (M.A *ᵥ M.cdot) + M.b ⬝ᵥ (M.Adot *ᵥ M.c) +
        M.bdot ⬝ᵥ (M.A *ᵥ M.c) + M.bdot ⬝ᵥ M.cdot) = 1 / 24 := Iff.rfl

/-- Every `IsOrderFour` method satisfies `IsOrderThree`. -/
theorem IsOrderFour.isOrderThree {M : MDRKMethod s} (h : M.IsOrderFour) : M.IsOrderThree := h.1

/-- True B-series elementary weight of the fourth order-5 tree `[τ, [[τ]]]` (whose penultimate
term is `bdot ⬝ᵥ (A *ᵥ cdot)`). -/
def trueOrderFiveTree4 (M : MDRKMethod s) : ℝ :=
  M.b ⬝ᵥ (M.c * (M.A *ᵥ (M.A *ᵥ M.c))) + M.b ⬝ᵥ (M.c * (M.A *ᵥ M.cdot)) +
    M.b ⬝ᵥ (M.c * (M.Adot *ᵥ M.c)) + M.bdot ⬝ᵥ (M.c * (M.A *ᵥ M.c)) +
    M.bdot ⬝ᵥ (M.c * M.cdot) + M.bdot ⬝ᵥ (M.A *ᵥ (M.A *ᵥ M.c)) +
    M.bdot ⬝ᵥ (M.A *ᵥ M.cdot) + M.bdot ⬝ᵥ (M.Adot *ᵥ M.c)

lemma trueOrderFiveTree4_def (M : MDRKMethod s) :
    M.trueOrderFiveTree4 =
      M.b ⬝ᵥ (M.c * (M.A *ᵥ (M.A *ᵥ M.c))) + M.b ⬝ᵥ (M.c * (M.A *ᵥ M.cdot)) +
        M.b ⬝ᵥ (M.c * (M.Adot *ᵥ M.c)) + M.bdot ⬝ᵥ (M.c * (M.A *ᵥ M.c)) +
        M.bdot ⬝ᵥ (M.c * M.cdot) + M.bdot ⬝ᵥ (M.A *ᵥ (M.A *ᵥ M.c)) +
        M.bdot ⬝ᵥ (M.A *ᵥ M.cdot) + M.bdot ⬝ᵥ (M.Adot *ᵥ M.c) := by rfl

/-- Variant expression for the fourth order-5 tree replacing `bdot ⬝ᵥ (A *ᵥ cdot)` with
`bdot ⬝ᵥ (A *ᵥ c)`. -/
def printedOrderFiveTree4 (M : MDRKMethod s) : ℝ :=
  M.b ⬝ᵥ (M.c * (M.A *ᵥ (M.A *ᵥ M.c))) + M.b ⬝ᵥ (M.c * (M.A *ᵥ M.cdot)) +
    M.b ⬝ᵥ (M.c * (M.Adot *ᵥ M.c)) + M.bdot ⬝ᵥ (M.c * (M.A *ᵥ M.c)) +
    M.bdot ⬝ᵥ (M.c * M.cdot) + M.bdot ⬝ᵥ (M.A *ᵥ (M.A *ᵥ M.c)) +
    M.bdot ⬝ᵥ (M.A *ᵥ M.c) + M.bdot ⬝ᵥ (M.Adot *ᵥ M.c)

lemma printedOrderFiveTree4_def (M : MDRKMethod s) :
    M.printedOrderFiveTree4 =
      M.b ⬝ᵥ (M.c * (M.A *ᵥ (M.A *ᵥ M.c))) + M.b ⬝ᵥ (M.c * (M.A *ᵥ M.cdot)) +
        M.b ⬝ᵥ (M.c * (M.Adot *ᵥ M.c)) + M.bdot ⬝ᵥ (M.c * (M.A *ᵥ M.c)) +
        M.bdot ⬝ᵥ (M.c * M.cdot) + M.bdot ⬝ᵥ (M.A *ᵥ (M.A *ᵥ M.c)) +
        M.bdot ⬝ᵥ (M.A *ᵥ M.c) + M.bdot ⬝ᵥ (M.Adot *ᵥ M.c) := by rfl

/-- Exact difference `printedOrderFiveTree4 - trueOrderFiveTree4 = bdot ⬝ᵥ (A *ᵥ (c - cdot))`. -/
theorem printedOrderFiveTree4_sub_true (M : MDRKMethod s) :
    M.printedOrderFiveTree4 - M.trueOrderFiveTree4 = M.bdot ⬝ᵥ (M.A *ᵥ (M.c - M.cdot)) := by
  simp only [printedOrderFiveTree4, trueOrderFiveTree4, Matrix.mulVec_sub, dotProduct_sub]; ring

/-- True algebraic order-5 conditions (`IsOrderFour` together with the nine B-series equations of
order 5, matching `HasBSeriesOrder M 5`). -/
def IsOrderFive (M : MDRKMethod s) : Prop :=
  M.IsOrderFour ∧
    M.b ⬝ᵥ (M.c ^ 4) + 4 * (M.bdot ⬝ᵥ (M.c ^ 3)) = 1 / 5 ∧
    (M.b ⬝ᵥ (M.c ^ 2 * (M.A *ᵥ M.c)) + M.b ⬝ᵥ (M.c ^ 2 * M.cdot) + M.bdot ⬝ᵥ (M.c ^ 3) +
      2 * (M.bdot ⬝ᵥ (M.c * (M.A *ᵥ M.c))) + 2 * (M.bdot ⬝ᵥ (M.c * M.cdot))) = 1 / 10 ∧
    (M.b ⬝ᵥ (M.c * (M.A *ᵥ (M.c ^ 2))) + 2 * (M.b ⬝ᵥ (M.c * (M.Adot *ᵥ M.c))) +
      M.bdot ⬝ᵥ (M.c ^ 3) + M.bdot ⬝ᵥ (M.A *ᵥ (M.c ^ 2)) +
      2 * (M.bdot ⬝ᵥ (M.Adot *ᵥ M.c))) = 1 / 15 ∧
    M.trueOrderFiveTree4 = 1 / 30 ∧
    (M.b ⬝ᵥ ((M.A *ᵥ M.c) ^ 2) + 2 * (M.b ⬝ᵥ (M.cdot * (M.A *ᵥ M.c))) +
      M.b ⬝ᵥ (M.cdot ^ 2) + 2 * (M.bdot ⬝ᵥ (M.c * (M.A *ᵥ M.c))) +
      2 * (M.bdot ⬝ᵥ (M.c * M.cdot))) = 1 / 20 ∧
    (M.b ⬝ᵥ (M.A *ᵥ (M.c ^ 3)) + 3 * (M.b ⬝ᵥ (M.Adot *ᵥ (M.c ^ 2))) +
      M.bdot ⬝ᵥ (M.c ^ 3)) = 1 / 20 ∧
    (M.b ⬝ᵥ (M.A *ᵥ (M.c * (M.A *ᵥ M.c))) + M.b ⬝ᵥ (M.A *ᵥ (M.c * M.cdot)) +
      M.b ⬝ᵥ (M.Adot *ᵥ (M.c ^ 2)) + M.b ⬝ᵥ (M.Adot *ᵥ (M.A *ᵥ M.c)) +
      M.b ⬝ᵥ (M.Adot *ᵥ M.cdot) + M.bdot ⬝ᵥ (M.c * (M.A *ᵥ M.c)) +
      M.bdot ⬝ᵥ (M.c * M.cdot)) = 1 / 40 ∧
    (M.b ⬝ᵥ (M.A *ᵥ (M.A *ᵥ (M.c ^ 2))) + 2 * (M.b ⬝ᵥ (M.A *ᵥ (M.Adot *ᵥ M.c))) +
      M.b ⬝ᵥ (M.Adot *ᵥ (M.c ^ 2)) + M.bdot ⬝ᵥ (M.A *ᵥ (M.c ^ 2)) +
      2 * (M.bdot ⬝ᵥ (M.Adot *ᵥ M.c))) = 1 / 60 ∧
    (M.b ⬝ᵥ (M.A *ᵥ (M.A *ᵥ (M.A *ᵥ M.c))) + M.b ⬝ᵥ (M.A *ᵥ (M.A *ᵥ M.cdot)) +
      M.b ⬝ᵥ (M.A *ᵥ (M.Adot *ᵥ M.c)) + M.b ⬝ᵥ (M.Adot *ᵥ (M.A *ᵥ M.c)) +
      M.b ⬝ᵥ (M.Adot *ᵥ M.cdot) + M.bdot ⬝ᵥ (M.A *ᵥ (M.A *ᵥ M.c)) +
      M.bdot ⬝ᵥ (M.A *ᵥ M.cdot) + M.bdot ⬝ᵥ (M.Adot *ᵥ M.c)) = 1 / 120

lemma isOrderFive_iff {M : MDRKMethod s} : M.IsOrderFive ↔
    M.IsOrderFour ∧ M.b ⬝ᵥ (M.c ^ 4) + 4 * (M.bdot ⬝ᵥ (M.c ^ 3)) = 1 / 5 ∧
    (M.b ⬝ᵥ (M.c ^ 2 * (M.A *ᵥ M.c)) + M.b ⬝ᵥ (M.c ^ 2 * M.cdot) + M.bdot ⬝ᵥ (M.c ^ 3) +
      2 * (M.bdot ⬝ᵥ (M.c * (M.A *ᵥ M.c))) + 2 * (M.bdot ⬝ᵥ (M.c * M.cdot))) = 1 / 10 ∧
    (M.b ⬝ᵥ (M.c * (M.A *ᵥ (M.c ^ 2))) + 2 * (M.b ⬝ᵥ (M.c * (M.Adot *ᵥ M.c))) +
      M.bdot ⬝ᵥ (M.c ^ 3) + M.bdot ⬝ᵥ (M.A *ᵥ (M.c ^ 2)) +
      2 * (M.bdot ⬝ᵥ (M.Adot *ᵥ M.c))) = 1 / 15 ∧ M.trueOrderFiveTree4 = 1 / 30 ∧
    (M.b ⬝ᵥ ((M.A *ᵥ M.c) ^ 2) + 2 * (M.b ⬝ᵥ (M.cdot * (M.A *ᵥ M.c))) + M.b ⬝ᵥ (M.cdot ^ 2) +
      2 * (M.bdot ⬝ᵥ (M.c * (M.A *ᵥ M.c))) + 2 * (M.bdot ⬝ᵥ (M.c * M.cdot))) = 1 / 20 ∧
    (M.b ⬝ᵥ (M.A *ᵥ (M.c ^ 3)) + 3 * (M.b ⬝ᵥ (M.Adot *ᵥ (M.c ^ 2))) +
      M.bdot ⬝ᵥ (M.c ^ 3)) = 1 / 20 ∧
    (M.b ⬝ᵥ (M.A *ᵥ (M.c * (M.A *ᵥ M.c))) + M.b ⬝ᵥ (M.A *ᵥ (M.c * M.cdot)) +
      M.b ⬝ᵥ (M.Adot *ᵥ (M.c ^ 2)) + M.b ⬝ᵥ (M.Adot *ᵥ (M.A *ᵥ M.c)) +
      M.b ⬝ᵥ (M.Adot *ᵥ M.cdot) + M.bdot ⬝ᵥ (M.c * (M.A *ᵥ M.c)) +
      M.bdot ⬝ᵥ (M.c * M.cdot)) = 1 / 40 ∧
    (M.b ⬝ᵥ (M.A *ᵥ (M.A *ᵥ (M.c ^ 2))) + 2 * (M.b ⬝ᵥ (M.A *ᵥ (M.Adot *ᵥ M.c))) +
      M.b ⬝ᵥ (M.Adot *ᵥ (M.c ^ 2)) + M.bdot ⬝ᵥ (M.A *ᵥ (M.c ^ 2)) +
      2 * (M.bdot ⬝ᵥ (M.Adot *ᵥ M.c))) = 1 / 60 ∧
    (M.b ⬝ᵥ (M.A *ᵥ (M.A *ᵥ (M.A *ᵥ M.c))) + M.b ⬝ᵥ (M.A *ᵥ (M.A *ᵥ M.cdot)) +
      M.b ⬝ᵥ (M.A *ᵥ (M.Adot *ᵥ M.c)) + M.b ⬝ᵥ (M.Adot *ᵥ (M.A *ᵥ M.c)) +
      M.b ⬝ᵥ (M.Adot *ᵥ M.cdot) + M.bdot ⬝ᵥ (M.A *ᵥ (M.A *ᵥ M.c)) +
      M.bdot ⬝ᵥ (M.A *ᵥ M.cdot) + M.bdot ⬝ᵥ (M.Adot *ᵥ M.c)) = 1 / 120 := Iff.rfl

/-- Every `IsOrderFive` method satisfies `IsOrderFour`. -/
theorem IsOrderFive.isOrderFour {M : MDRKMethod s} (h : M.IsOrderFive) : M.IsOrderFour := h.1

/-- The single-vertex rooted tree `τ` (order 1). -/
abbrev t1 : ButcherTree := ButcherTree.leaf
/-- The 2-vertex rooted tree `[τ]` (order 2). -/
abbrev t2 : ButcherTree := .node [t1]
/-- The bushy 3-vertex tree `[τ, τ]` (order 3). -/
abbrev t3_1 : ButcherTree := .node [t1, t1]
/-- The tall 3-vertex tree `[[τ]]` (order 3). -/
abbrev t3_2 : ButcherTree := .node [t2]
/-- The bushy 4-vertex tree `[τ, τ, τ]` (order 4). -/
abbrev t4_1 : ButcherTree := .node [t1, t1, t1]
/-- The mixed 4-vertex tree `[τ, [τ]]` (order 4). -/
abbrev t4_2 : ButcherTree := .node [t1, t2]
/-- The 4-vertex tree `[[τ, τ]]` (order 4). -/
abbrev t4_3 : ButcherTree := .node [t3_1]
/-- The tall 4-vertex tree `[[[τ]]]` (order 4). -/
abbrev t4_4 : ButcherTree := .node [t3_2]
/-- The bushy 5-vertex tree `[τ, τ, τ, τ]` (order 5). -/
abbrev t5_1 : ButcherTree := .node [t1, t1, t1, t1]
/-- The 5-vertex tree `[τ, τ, [τ]]` (order 5). -/
abbrev t5_2 : ButcherTree := .node [t1, t1, t2]
/-- The 5-vertex tree `[τ, [τ, τ]]` (order 5). -/
abbrev t5_3 : ButcherTree := .node [t1, t3_1]
/-- The 5-vertex tree `[τ, [[τ]]]` (order 5). -/
abbrev t5_4 : ButcherTree := .node [t1, t3_2]
/-- The 5-vertex tree `[[τ], [τ]]` (order 5). -/
abbrev t5_5 : ButcherTree := .node [t2, t2]
/-- The 5-vertex tree `[[τ, τ, τ]]` (order 5). -/
abbrev t5_6 : ButcherTree := .node [t4_1]
/-- The 5-vertex tree `[[τ, [τ]]]` (order 5). -/
abbrev t5_7 : ButcherTree := .node [t4_2]
/-- The 5-vertex tree `[[[τ, τ]]]` (order 5). -/
abbrev t5_8 : ButcherTree := .node [t4_3]
/-- The tall 5-vertex tree `[[[[τ]]]]` (order 5). -/
abbrev t5_9 : ButcherTree := .node [t4_4]

/-- Closed-form `treeWeight` on the bushy tree `ButcherTreeOps.bushyTree n`. -/
theorem treeWeight_bushyTree (M : MDRKMethod s) (n : ℕ) :
    M.treeWeight (ButcherTreeOps.bushyTree n) =
      M.b ⬝ᵥ (M.c ^ n) + (n : ℝ) * (M.bdot ⬝ᵥ (M.c ^ (n - 1))) := by
  rw [ButcherTreeOps.bushyTree_def, treeWeight_node]
  have h1 : (fun j : Fin s ↦ ((List.replicate n t1).map
      (fun c ↦ M.stageTreeWeight c j)).prod) = M.c ^ n := by ext j; simp [t1]
  have h2 : (fun j : Fin s ↦ ButcherTreeOps.derivProdSum
      (fun d ↦ M.stageTreeWeight d j) (List.replicate n t1)) =
      (n : ℝ) • (M.c ^ (n - 1)) := by
    ext j; simp [t1, ButcherTreeOps.derivProdSum_replicate_leaf]
  rw [h1, h2, dotProduct_smul, smul_eq_mul]

/-- Formula for `stageTreeWeight` on the order-2 tree `t2`. -/
lemma stageTreeWeight_t2 (M : MDRKMethod s) :
    M.stageTreeWeight t2 = M.A *ᵥ M.c + M.cdot := by
  rw [t2, stageTreeWeight_node, cdot_eq_mulVec_one]
  congr 1 <;> congr 1 <;> ext j <;> simp [t1]

/-- Formula for `stageTreeWeight` on the order-3 bushy tree `t3_1`. -/
lemma stageTreeWeight_t3_1 (M : MDRKMethod s) :
    M.stageTreeWeight t3_1 = M.A *ᵥ (M.c ^ 2) + (2 : ℝ) • (M.Adot *ᵥ M.c) := by
  rw [t3_1, stageTreeWeight_node, ← Matrix.mulVec_smul]
  congr 1 <;> congr 1 <;> ext j <;> simp [t1, sq, two_mul]

/-- Formula for `stageTreeWeight` on the order-3 tall tree `t3_2`. -/
lemma stageTreeWeight_t3_2 (M : MDRKMethod s) :
    M.stageTreeWeight t3_2 = M.A *ᵥ (M.A *ᵥ M.c + M.cdot) + M.Adot *ᵥ M.c := by
  rw [t3_2, stageTreeWeight_node]; congr 1 <;> congr 1 <;> ext j
  · simp [stageTreeWeight_t2]
  · simp [t2, t1]

/-- Formula for `stageTreeWeight` on the order-4 bushy tree `t4_1`. -/
lemma stageTreeWeight_t4_1 (M : MDRKMethod s) :
    M.stageTreeWeight t4_1 = M.A *ᵥ (M.c ^ 3) + (3 : ℝ) • (M.Adot *ᵥ (M.c ^ 2)) := by
  rw [t4_1, stageTreeWeight_node, ← Matrix.mulVec_smul]; congr 1 <;> congr 1 <;> ext j
  · simp [t1]; ring
  · simp [t1, sq]; ring

/-- Formula for `stageTreeWeight` on `t4_2`. -/
lemma stageTreeWeight_t4_2 (M : MDRKMethod s) :
    M.stageTreeWeight t4_2 =
      M.A *ᵥ (M.c * (M.A *ᵥ M.c + M.cdot)) + M.Adot *ᵥ (M.c ^ 2 + (M.A *ᵥ M.c + M.cdot)) := by
  rw [t4_2, stageTreeWeight_node]; congr 1 <;> congr 1 <;> ext j
  · simp [t1, stageTreeWeight_t2]
  · rw [t1, ButcherTreeOps.derivProdSum_leaf_cons]
    simp [stageTreeWeight_t2, t2, sq]; ring

/-- Formula for `stageTreeWeight` on `t4_3`. -/
lemma stageTreeWeight_t4_3 (M : MDRKMethod s) :
    M.stageTreeWeight t4_3 =
      M.A *ᵥ (M.A *ᵥ (M.c ^ 2) + (2 : ℝ) • (M.Adot *ᵥ M.c)) + M.Adot *ᵥ (M.c ^ 2) := by
  rw [t4_3, stageTreeWeight_node]; congr 1 <;> congr 1 <;> ext j
  · simp [stageTreeWeight_t3_1]
  · simp [t3_1, t1, sq]

/-- Formula for `stageTreeWeight` on the order-4 tall tree `t4_4`. -/
lemma stageTreeWeight_t4_4 (M : MDRKMethod s) :
    M.stageTreeWeight t4_4 =
      M.A *ᵥ (M.A *ᵥ (M.A *ᵥ M.c + M.cdot) + M.Adot *ᵥ M.c) +
        M.Adot *ᵥ (M.A *ᵥ M.c + M.cdot) := by
  rw [t4_4, stageTreeWeight_node]; congr 1 <;> congr 1 <;> ext j
  · simp [stageTreeWeight_t3_2]
  · rw [t3_2, ButcherTreeOps.derivProdSum_cons, ButcherTreeOps.derivProdSum_nil]
    simp [stageTreeWeight_t2]

/-- Closed-form `treeWeight` on `t1`. -/
theorem treeWeight_t1 (M : MDRKMethod s) : M.treeWeight t1 = M.b ⬝ᵥ 1 := by
  rw [t1, ButcherTree.leaf_def]
  simpa [ButcherTreeOps.bushyTree_def] using treeWeight_bushyTree M 0

/-- Closed-form `treeWeight` on `t2`. -/
theorem treeWeight_t2 (M : MDRKMethod s) : M.treeWeight t2 = M.b ⬝ᵥ M.c + M.bdot ⬝ᵥ 1 := by
  simpa [t2, ButcherTreeOps.bushyTree_def] using treeWeight_bushyTree M 1

/-- Closed-form `treeWeight` on `t3_1`. -/
theorem treeWeight_t3_1 (M : MDRKMethod s) :
    M.treeWeight t3_1 = M.b ⬝ᵥ (M.c ^ 2) + 2 * (M.bdot ⬝ᵥ M.c) := by
  simpa [t3_1, ButcherTreeOps.bushyTree_def] using treeWeight_bushyTree M 2

/-- Closed-form `treeWeight` on `t3_2`. -/
theorem treeWeight_t3_2 (M : MDRKMethod s) :
    M.treeWeight t3_2 = M.b ⬝ᵥ (M.A *ᵥ M.c) + M.b ⬝ᵥ M.cdot + M.bdot ⬝ᵥ M.c := by
  rw [t3_2, treeWeight_node]
  have h1 : (fun j : Fin s ↦ ([t2].map (fun c ↦ M.stageTreeWeight c j)).prod) =
      M.A *ᵥ M.c + M.cdot := by ext j; simp [stageTreeWeight_t2]
  have h2 : (fun j : Fin s ↦
      ButcherTreeOps.derivProdSum (fun d ↦ M.stageTreeWeight d j) [t2]) =
      M.c := by ext j; simp [t2, t1]
  rw [h1, h2, dotProduct_add]

/-- Closed-form `treeWeight` on `t4_1`. -/
theorem treeWeight_t4_1 (M : MDRKMethod s) :
    M.treeWeight t4_1 = M.b ⬝ᵥ (M.c ^ 3) + 3 * (M.bdot ⬝ᵥ (M.c ^ 2)) := by
  simpa [t4_1, ButcherTreeOps.bushyTree_def] using treeWeight_bushyTree M 3

/-- Closed-form `treeWeight` on `t4_2`. -/
theorem treeWeight_t4_2 (M : MDRKMethod s) :
    M.treeWeight t4_2 = M.b ⬝ᵥ (M.c * (M.A *ᵥ M.c)) + M.b ⬝ᵥ (M.c * M.cdot) +
      M.bdot ⬝ᵥ (M.c ^ 2) + M.bdot ⬝ᵥ (M.A *ᵥ M.c) + M.bdot ⬝ᵥ M.cdot := by
  rw [t4_2, treeWeight_node]
  have h1 : (fun j : Fin s ↦ ([t1, t2].map (fun c ↦ M.stageTreeWeight c j)).prod) =
      M.c * (M.A *ᵥ M.c) + M.c * M.cdot := by ext j; simp [t1, stageTreeWeight_t2, mul_add]
  have h2 : (fun j : Fin s ↦
      ButcherTreeOps.derivProdSum (fun d ↦ M.stageTreeWeight d j) [t1, t2]) =
      M.c ^ 2 + (M.A *ᵥ M.c + M.cdot) := by
    ext j; rw [t1, ButcherTreeOps.derivProdSum_leaf_cons]
    simp [stageTreeWeight_t2, t2, sq]; ring
  rw [h1, h2, dotProduct_add, dotProduct_add, dotProduct_add]; ring

/-- Closed-form `treeWeight` on `t4_3`. -/
theorem treeWeight_t4_3 (M : MDRKMethod s) :
    M.treeWeight t4_3 =
      M.b ⬝ᵥ (M.A *ᵥ (M.c ^ 2)) + 2 * (M.b ⬝ᵥ (M.Adot *ᵥ M.c)) + M.bdot ⬝ᵥ (M.c ^ 2) := by
  rw [t4_3, treeWeight_node]
  have h1 : (fun j : Fin s ↦ ([t3_1].map (fun c ↦ M.stageTreeWeight c j)).prod) =
      M.A *ᵥ (M.c ^ 2) + (2 : ℝ) • (M.Adot *ᵥ M.c) := by ext j; simp [stageTreeWeight_t3_1]
  have h2 : (fun j : Fin s ↦
      ButcherTreeOps.derivProdSum (fun d ↦ M.stageTreeWeight d j) [t3_1]) =
      M.c ^ 2 := by ext j; simp [t3_1, t1, sq]
  rw [h1, h2, dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- Closed-form `treeWeight` on `t4_4`. -/
theorem treeWeight_t4_4 (M : MDRKMethod s) :
    M.treeWeight t4_4 = M.b ⬝ᵥ (M.A *ᵥ (M.A *ᵥ M.c)) + M.b ⬝ᵥ (M.A *ᵥ M.cdot) +
      M.b ⬝ᵥ (M.Adot *ᵥ M.c) + M.bdot ⬝ᵥ (M.A *ᵥ M.c) + M.bdot ⬝ᵥ M.cdot := by
  rw [t4_4, treeWeight_node]
  have h1 : (fun j : Fin s ↦ ([t3_2].map (fun c ↦ M.stageTreeWeight c j)).prod) =
      M.A *ᵥ (M.A *ᵥ M.c) + M.A *ᵥ M.cdot + M.Adot *ᵥ M.c := by
    ext j; simp [stageTreeWeight_t3_2, Matrix.mulVec_add]
  have h2 : (fun j : Fin s ↦
      ButcherTreeOps.derivProdSum (fun d ↦ M.stageTreeWeight d j) [t3_2]) =
      M.A *ᵥ M.c + M.cdot := by
    ext j; rw [t3_2, ButcherTreeOps.derivProdSum_cons, ButcherTreeOps.derivProdSum_nil]
    simp [stageTreeWeight_t2]
  rw [h1, h2, dotProduct_add, dotProduct_add, dotProduct_add]; ring

/-- Closed-form `treeWeight` on `t5_1`. -/
theorem treeWeight_t5_1 (M : MDRKMethod s) :
    M.treeWeight t5_1 = M.b ⬝ᵥ (M.c ^ 4) + 4 * (M.bdot ⬝ᵥ (M.c ^ 3)) := by
  simpa [t5_1, ButcherTreeOps.bushyTree_def] using treeWeight_bushyTree M 4

/-- Closed-form `treeWeight` on `t5_2`. -/
theorem treeWeight_t5_2 (M : MDRKMethod s) :
    M.treeWeight t5_2 = M.b ⬝ᵥ (M.c ^ 2 * (M.A *ᵥ M.c)) + M.b ⬝ᵥ (M.c ^ 2 * M.cdot) +
      M.bdot ⬝ᵥ (M.c ^ 3) + 2 * (M.bdot ⬝ᵥ (M.c * (M.A *ᵥ M.c))) +
      2 * (M.bdot ⬝ᵥ (M.c * M.cdot)) := by
  rw [t5_2, treeWeight_node]
  have h1 : (fun j : Fin s ↦ ([t1, t1, t2].map (fun c ↦ M.stageTreeWeight c j)).prod) =
      M.c ^ 2 * (M.A *ᵥ M.c) + M.c ^ 2 * M.cdot := by
    ext j; simp [t1, stageTreeWeight_t2, sq]; ring
  have h2 : (fun j : Fin s ↦
      ButcherTreeOps.derivProdSum (fun d ↦ M.stageTreeWeight d j) [t1, t1, t2]) =
      M.c ^ 3 + (2 : ℝ) • (M.c * (M.A *ᵥ M.c)) + (2 : ℝ) • (M.c * M.cdot) := by
    ext j
    simp only [t1, ButcherTreeOps.derivProdSum_leaf_cons, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, stageTreeWeight_leaf, Pi.add_apply, Pi.pow_apply,
      Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    rw [stageTreeWeight_t2]
    simp [t2, pow_succ]; ring
  rw [h1, h2]; simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring

/-- Closed-form `treeWeight` on `t5_3`. -/
theorem treeWeight_t5_3 (M : MDRKMethod s) :
    M.treeWeight t5_3 = M.b ⬝ᵥ (M.c * (M.A *ᵥ (M.c ^ 2))) + 2 * (M.b ⬝ᵥ (M.c * (M.Adot *ᵥ M.c))) +
      M.bdot ⬝ᵥ (M.c ^ 3) + M.bdot ⬝ᵥ (M.A *ᵥ (M.c ^ 2)) + 2 * (M.bdot ⬝ᵥ (M.Adot *ᵥ M.c)) := by
  rw [t5_3, treeWeight_node]
  have h1 : (fun j : Fin s ↦ ([t1, t3_1].map (fun c ↦ M.stageTreeWeight c j)).prod) =
      M.c * (M.A *ᵥ (M.c ^ 2)) + (2 : ℝ) • (M.c * (M.Adot *ᵥ M.c)) := by
    ext j; simp [t1, stageTreeWeight_t3_1, mul_add]; ring
  have h2 : (fun j : Fin s ↦
      ButcherTreeOps.derivProdSum (fun d ↦ M.stageTreeWeight d j) [t1, t3_1]) =
      M.c ^ 3 + M.A *ᵥ (M.c ^ 2) + (2 : ℝ) • (M.Adot *ᵥ M.c) := by
    ext j
    simp only [t1, ButcherTreeOps.derivProdSum_leaf_cons, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, stageTreeWeight_leaf, Pi.add_apply, Pi.pow_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [stageTreeWeight_t3_1]
    simp [t3_1, pow_succ]; ring
  rw [h1, h2]; simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring

/-- Closed-form `treeWeight` on `t5_4`. -/
theorem treeWeight_t5_4 (M : MDRKMethod s) : M.treeWeight t5_4 = M.trueOrderFiveTree4 := by
  rw [t5_4, treeWeight_node, trueOrderFiveTree4]
  have h1 : (fun j : Fin s ↦ ([t1, t3_2].map (fun c ↦ M.stageTreeWeight c j)).prod) =
      M.c * (M.A *ᵥ (M.A *ᵥ M.c)) + M.c * (M.A *ᵥ M.cdot) + M.c * (M.Adot *ᵥ M.c) := by
    ext j; simp [t1, stageTreeWeight_t3_2, Matrix.mulVec_add]; ring
  have h2 : (fun j : Fin s ↦
      ButcherTreeOps.derivProdSum (fun d ↦ M.stageTreeWeight d j) [t1, t3_2]) =
      M.c * (M.A *ᵥ M.c) + M.c * M.cdot + M.A *ᵥ (M.A *ᵥ M.c) + M.A *ᵥ M.cdot +
        M.Adot *ᵥ M.c := by
    ext j
    simp only [t1, ButcherTreeOps.derivProdSum_leaf_cons, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, stageTreeWeight_leaf, Pi.add_apply, Pi.mul_apply]
    rw [stageTreeWeight_t3_2, t3_2, ButcherTreeOps.derivProdSum_cons,
      ButcherTreeOps.derivProdSum_nil]
    simp [stageTreeWeight_t2, Matrix.mulVec_add]; ring
  rw [h1, h2]; simp only [dotProduct_add]; ring

/-- Closed-form `treeWeight` on `t5_5`. -/
theorem treeWeight_t5_5 (M : MDRKMethod s) :
    M.treeWeight t5_5 = M.b ⬝ᵥ ((M.A *ᵥ M.c) ^ 2) + 2 * (M.b ⬝ᵥ (M.cdot * (M.A *ᵥ M.c))) +
      M.b ⬝ᵥ (M.cdot ^ 2) + 2 * (M.bdot ⬝ᵥ (M.c * (M.A *ᵥ M.c))) +
      2 * (M.bdot ⬝ᵥ (M.c * M.cdot)) := by
  rw [t5_5, treeWeight_node]
  have h1 : (fun j : Fin s ↦ ([t2, t2].map (fun c ↦ M.stageTreeWeight c j)).prod) =
      (M.A *ᵥ M.c) ^ 2 + (2 : ℝ) • (M.cdot * (M.A *ᵥ M.c)) + M.cdot ^ 2 := by
    ext j; simp [stageTreeWeight_t2, sq]; ring
  have h2 : (fun j : Fin s ↦
      ButcherTreeOps.derivProdSum (fun d ↦ M.stageTreeWeight d j) [t2, t2]) =
      (2 : ℝ) • (M.c * (M.A *ᵥ M.c)) + (2 : ℝ) • (M.c * M.cdot) := by
    ext j
    simp only [t2, ButcherTreeOps.derivProdSum_cons, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, stageTreeWeight_leaf, ButcherTreeOps.derivProdSum_nil, mul_zero,
      add_zero, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    rw [← t2, stageTreeWeight_t2]; simp; ring
  rw [h1, h2]; simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring

/-- Closed-form `treeWeight` on `t5_6`. -/
theorem treeWeight_t5_6 (M : MDRKMethod s) :
    M.treeWeight t5_6 =
      M.b ⬝ᵥ (M.A *ᵥ (M.c ^ 3)) + 3 * (M.b ⬝ᵥ (M.Adot *ᵥ (M.c ^ 2))) + M.bdot ⬝ᵥ (M.c ^ 3) := by
  rw [t5_6, treeWeight_node]
  have h1 : (fun j : Fin s ↦ ([t4_1].map (fun c ↦ M.stageTreeWeight c j)).prod) =
      M.A *ᵥ (M.c ^ 3) + (3 : ℝ) • (M.Adot *ᵥ (M.c ^ 2)) := by ext j; simp [stageTreeWeight_t4_1]
  have h2 : (fun j : Fin s ↦
      ButcherTreeOps.derivProdSum (fun d ↦ M.stageTreeWeight d j) [t4_1]) =
      M.c ^ 3 := by ext j; simp [t4_1, t1]; ring
  rw [h1, h2, dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- Closed-form `treeWeight` on `t5_7`. -/
theorem treeWeight_t5_7 (M : MDRKMethod s) :
    M.treeWeight t5_7 = M.b ⬝ᵥ (M.A *ᵥ (M.c * (M.A *ᵥ M.c))) + M.b ⬝ᵥ (M.A *ᵥ (M.c * M.cdot)) +
      M.b ⬝ᵥ (M.Adot *ᵥ (M.c ^ 2)) + M.b ⬝ᵥ (M.Adot *ᵥ (M.A *ᵥ M.c)) +
      M.b ⬝ᵥ (M.Adot *ᵥ M.cdot) + M.bdot ⬝ᵥ (M.c * (M.A *ᵥ M.c)) + M.bdot ⬝ᵥ (M.c * M.cdot) := by
  rw [t5_7, treeWeight_node]
  have h1 : (fun j : Fin s ↦ ([t4_2].map (fun c ↦ M.stageTreeWeight c j)).prod) =
      M.A *ᵥ (M.c * (M.A *ᵥ M.c)) + M.A *ᵥ (M.c * M.cdot) + M.Adot *ᵥ (M.c ^ 2) +
        M.Adot *ᵥ (M.A *ᵥ M.c) + M.Adot *ᵥ M.cdot := by
    ext j; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      stageTreeWeight_t4_2, mul_add, Matrix.mulVec_add, Pi.add_apply]; ring
  have h2 : (fun j : Fin s ↦
      ButcherTreeOps.derivProdSum (fun d ↦ M.stageTreeWeight d j) [t4_2]) =
      M.c * (M.A *ᵥ M.c) + M.c * M.cdot := by
    ext j
    simp only [t4_2, ButcherTreeOps.derivProdSum_cons, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ButcherTreeOps.derivProdSum_nil, mul_zero, add_zero,
      t1, stageTreeWeight_leaf, Pi.add_apply, Pi.mul_apply]
    rw [stageTreeWeight_t2]; simp [mul_add]
  rw [h1, h2]; simp only [dotProduct_add]; ring

/-- Closed-form `treeWeight` on `t5_8`. -/
theorem treeWeight_t5_8 (M : MDRKMethod s) :
    M.treeWeight t5_8 = M.b ⬝ᵥ (M.A *ᵥ (M.A *ᵥ (M.c ^ 2))) + 2 * (M.b ⬝ᵥ (M.A *ᵥ (M.Adot *ᵥ M.c))) +
      M.b ⬝ᵥ (M.Adot *ᵥ (M.c ^ 2)) + M.bdot ⬝ᵥ (M.A *ᵥ (M.c ^ 2)) +
      2 * (M.bdot ⬝ᵥ (M.Adot *ᵥ M.c)) := by
  rw [t5_8, treeWeight_node]
  have h1 : (fun j : Fin s ↦ ([t4_3].map (fun c ↦ M.stageTreeWeight c j)).prod) =
      M.A *ᵥ (M.A *ᵥ (M.c ^ 2)) + (2 : ℝ) • (M.A *ᵥ (M.Adot *ᵥ M.c)) + M.Adot *ᵥ (M.c ^ 2) := by
    ext j; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      stageTreeWeight_t4_3, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply]
  have h2 : (fun j : Fin s ↦
      ButcherTreeOps.derivProdSum (fun d ↦ M.stageTreeWeight d j) [t4_3]) =
      M.A *ᵥ (M.c ^ 2) + (2 : ℝ) • (M.Adot *ᵥ M.c) := by
    ext j
    simp only [t4_3, ButcherTreeOps.derivProdSum_cons, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ButcherTreeOps.derivProdSum_nil, mul_zero, add_zero]
    rw [stageTreeWeight_t3_1]
  rw [h1, h2]; simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring

/-- Closed-form `treeWeight` on `t5_9`. -/
theorem treeWeight_t5_9 (M : MDRKMethod s) :
    M.treeWeight t5_9 = M.b ⬝ᵥ (M.A *ᵥ (M.A *ᵥ (M.A *ᵥ M.c))) + M.b ⬝ᵥ (M.A *ᵥ (M.A *ᵥ M.cdot)) +
      M.b ⬝ᵥ (M.A *ᵥ (M.Adot *ᵥ M.c)) + M.b ⬝ᵥ (M.Adot *ᵥ (M.A *ᵥ M.c)) +
      M.b ⬝ᵥ (M.Adot *ᵥ M.cdot) + M.bdot ⬝ᵥ (M.A *ᵥ (M.A *ᵥ M.c)) +
      M.bdot ⬝ᵥ (M.A *ᵥ M.cdot) + M.bdot ⬝ᵥ (M.Adot *ᵥ M.c) := by
  rw [t5_9, treeWeight_node]
  have h1 : (fun j : Fin s ↦ ([t4_4].map (fun c ↦ M.stageTreeWeight c j)).prod) =
      M.A *ᵥ (M.A *ᵥ (M.A *ᵥ M.c)) + M.A *ᵥ (M.A *ᵥ M.cdot) + M.A *ᵥ (M.Adot *ᵥ M.c) +
        M.Adot *ᵥ (M.A *ᵥ M.c) + M.Adot *ᵥ M.cdot := by
    ext j; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      stageTreeWeight_t4_4, Matrix.mulVec_add, Pi.add_apply]; ring
  have h2 : (fun j : Fin s ↦
      ButcherTreeOps.derivProdSum (fun d ↦ M.stageTreeWeight d j) [t4_4]) =
      M.A *ᵥ (M.A *ᵥ M.c) + M.A *ᵥ M.cdot + M.Adot *ᵥ M.c := by
    ext j
    simp only [t4_4, ButcherTreeOps.derivProdSum_cons, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ButcherTreeOps.derivProdSum_nil, mul_zero, add_zero]
    rw [stageTreeWeight_t3_2, Matrix.mulVec_add]
  rw [h1, h2]; simp only [dotProduct_add]; ring

/-- Order-0 B-series conditions hold vacuously for every `MDRKMethod s`. -/
theorem hasBSeriesOrder_zero_iff (M : MDRKMethod s) : M.HasBSeriesOrder 0 ↔ True := by
  simp only [hasBSeriesOrder_iff, iff_true]
  intro τ hτ; have := τ.order_pos; omega

/-- Inductive step decomposition of `HasBSeriesOrder (p + 1)`. -/
theorem hasBSeriesOrder_succ_iff {M : MDRKMethod s} {p : ℕ} :
    M.HasBSeriesOrder (p + 1) ↔
      M.HasBSeriesOrder p ∧
        ∀ τ ∈ ButcherTree.treesOfOrder (p + 1), M.treeWeight τ = 1 / (τ.density : ℝ) := by
  refine ⟨fun h ↦ ⟨h.mono (Nat.le_succ p),
    fun τ hτ ↦ h τ (le_of_eq (ButcherTree.mem_treesOfOrder_iff.mp hτ))⟩, fun ⟨hp, hsucc⟩ τ hτ ↦ ?_⟩
  rcases Nat.lt_or_eq_of_le hτ with hlt | heq
  · exact hp τ (Nat.lt_succ_iff.mp hlt)
  · exact hsucc τ (ButcherTree.mem_treesOfOrder_iff.mpr heq)

private lemma hasBSeriesOrder_succ_order_iff {M : MDRKMethod s} {p : ℕ} :
    M.HasBSeriesOrder (p + 1) ↔
      M.HasBSeriesOrder p ∧
        ∀ τ : ButcherTree, τ.order = p + 1 → M.treeWeight τ = 1 / (τ.density : ℝ) := by
  rw [hasBSeriesOrder_succ_iff]
  simp only [ButcherTree.mem_treesOfOrder_iff]

private lemma list_sum_order_zero {cs : List ButcherTree}
    (h : (cs.map ButcherTree.order).sum = 0) : cs = [] := by
  cases cs with
  | nil => rfl
  | cons c _ => simp only [List.map_cons, List.sum_cons] at h; have := c.order_pos; omega

private lemma exists_cons_of_two_le_order {τ : ButcherTree} {n : ℕ} (h : τ.order = n)
    (hn : 2 ≤ n) :
    ∃ a cs, τ = .node (a :: cs) ∧ 1 ≤ a.order ∧
      a.order + (cs.map ButcherTree.order).sum + 1 = n := by
  cases τ with
  | node cs =>
    cases cs with
    | nil => simp [ButcherTree.order_node] at h; omega
    | cons a rest =>
      refine ⟨a, rest, rfl, a.order_pos, ?_⟩
      simp only [ButcherTree.order_node, List.map_cons, List.sum_cons] at h
      omega

private lemma order_eq_two_eq {τ : ButcherTree} (h : τ.order = 2) : τ = t2 := by
  obtain ⟨a, cs', rfl, ha, hsum⟩ := exists_cons_of_two_le_order h (by decide)
  have hcs' : (cs'.map ButcherTree.order).sum = 0 := by omega
  have hnil := list_sum_order_zero hcs'; subst hnil
  have ha1 : a.order = 1 := by omega
  rw [ButcherTree.order_eq_one_iff.mp ha1]

private lemma order_eq_three_cases {τ : ButcherTree} (h : τ.order = 3) :
    τ = t3_1 ∨ τ = t3_2 := by
  obtain ⟨a, cs', rfl, ha, hsum⟩ := exists_cons_of_two_le_order h (by decide)
  cases cs' with
  | nil =>
    have ha2 : a.order = 2 := by simp at hsum; omega
    exact Or.inr (congrArg (fun x ↦ ButcherTree.node [x]) (order_eq_two_eq ha2))
  | cons b cs'' =>
    simp only [List.map_cons, List.sum_cons] at hsum
    have hb := b.order_pos
    have hcs'' : (cs''.map ButcherTree.order).sum = 0 := by omega
    have hnil := list_sum_order_zero hcs''; subst hnil
    have ha1 : a.order = 1 := by omega
    have hb1 : b.order = 1 := by omega
    rw [ButcherTree.order_eq_one_iff.mp ha1, ButcherTree.order_eq_one_iff.mp hb1]
    exact Or.inl rfl

private lemma forall₂_isTreeIso_refl (l : List ButcherTree) :
    List.Forall₂ ButcherTree.IsTreeIso l l := by
  induction l with
  | nil => exact .nil
  | cons x _ ih => exact .cons (ButcherTree.IsTreeIso.refl x) ih

private lemma order_eq_four_iso {τ : ButcherTree} (h : τ.order = 4) :
    τ.IsTreeIso t4_1 ∨ τ.IsTreeIso t4_2 ∨ τ.IsTreeIso t4_3 ∨ τ.IsTreeIso t4_4 := by
  obtain ⟨a, cs1, rfl, ha, hsum⟩ := exists_cons_of_two_le_order h (by decide)
  cases cs1 with
  | nil =>
    have ha3 : a.order = 3 := by simp at hsum; omega
    rcases order_eq_three_cases ha3 with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl (ButcherTree.IsTreeIso.refl _)))
    · exact Or.inr (Or.inr (Or.inr (ButcherTree.IsTreeIso.refl _)))
  | cons b cs2 =>
    simp only [List.map_cons, List.sum_cons] at hsum
    have hb := b.order_pos
    cases cs2 with
    | nil =>
      simp only [List.map_nil, List.sum_nil, add_zero] at hsum
      have hab : (a.order = 1 ∧ b.order = 2) ∨ (a.order = 2 ∧ b.order = 1) := by omega
      rcases hab with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
      · rw [ButcherTree.order_eq_one_iff.mp ha1, order_eq_two_eq hb2]
        exact Or.inr (Or.inl (ButcherTree.IsTreeIso.refl _))
      · rw [order_eq_two_eq ha2, ButcherTree.order_eq_one_iff.mp hb1]
        exact Or.inr (Or.inl (.node (.swap _ _ _) (forall₂_isTreeIso_refl _)))
    | cons c cs3 =>
      simp only [List.map_cons, List.sum_cons] at hsum
      have hc := c.order_pos
      have hcs3 : (cs3.map ButcherTree.order).sum = 0 := by omega
      have hnil := list_sum_order_zero hcs3; subst hnil
      have ha1 : a.order = 1 := by omega
      have hb1 : b.order = 1 := by omega
      have hc1 : c.order = 1 := by omega
      rw [ButcherTree.order_eq_one_iff.mp ha1, ButcherTree.order_eq_one_iff.mp hb1,
        ButcherTree.order_eq_one_iff.mp hc1]
      exact Or.inl (ButcherTree.IsTreeIso.refl _)

private lemma order_eq_five_iso {τ : ButcherTree} (h : τ.order = 5) :
    τ.IsTreeIso t5_1 ∨ τ.IsTreeIso t5_2 ∨ τ.IsTreeIso t5_3 ∨ τ.IsTreeIso t5_4 ∨
      τ.IsTreeIso t5_5 ∨ τ.IsTreeIso t5_6 ∨ τ.IsTreeIso t5_7 ∨ τ.IsTreeIso t5_8 ∨
      τ.IsTreeIso t5_9 := by
  obtain ⟨a, cs1, rfl, ha, hsum⟩ := exists_cons_of_two_le_order h (by decide)
  cases cs1 with
  | nil =>
    have ha4 : a.order = 4 := by simp at hsum; omega
    rcases order_eq_four_iso ha4 with ha1 | ha2 | ha3 | ha4'
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (.node (.refl _) (.cons ha1 .nil)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (.node (.refl _) (.cons ha2 .nil))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (.node (.refl _) (.cons ha3 .nil)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (.node (.refl _) (.cons ha4' .nil)))))))))
  | cons b cs2 =>
    simp only [List.map_cons, List.sum_cons] at hsum
    have hb := b.order_pos
    cases cs2 with
    | nil =>
      simp only [List.map_nil, List.sum_nil, add_zero] at hsum
      have hab : (a.order = 1 ∧ b.order = 3) ∨ (a.order = 3 ∧ b.order = 1) ∨
          (a.order = 2 ∧ b.order = 2) := by omega
      rcases hab with ⟨ha1, hb3⟩ | ⟨ha3, hb1⟩ | ⟨ha2, hb2⟩
      · rw [ButcherTree.order_eq_one_iff.mp ha1]
        rcases order_eq_three_cases hb3 with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl (ButcherTree.IsTreeIso.refl _)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (ButcherTree.IsTreeIso.refl _))))
      · rw [ButcherTree.order_eq_one_iff.mp hb1]
        rcases order_eq_three_cases ha3 with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl (.node (.swap _ _ _) (forall₂_isTreeIso_refl _))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            (.node (.swap _ _ _) (forall₂_isTreeIso_refl _)))))
      · rw [order_eq_two_eq ha2, order_eq_two_eq hb2]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ButcherTree.IsTreeIso.refl _)))))
    | cons c cs3 =>
      simp only [List.map_cons, List.sum_cons] at hsum
      have hc := c.order_pos
      cases cs3 with
      | nil =>
        simp only [List.map_nil, List.sum_nil, add_zero] at hsum
        have habc : (a.order = 1 ∧ b.order = 1 ∧ c.order = 2) ∨
            (a.order = 1 ∧ b.order = 2 ∧ c.order = 1) ∨
            (a.order = 2 ∧ b.order = 1 ∧ c.order = 1) := by omega
        rcases habc with ⟨ha1, hb1, hc2⟩ | ⟨ha1, hb2, hc1⟩ | ⟨ha2, hb1, hc1⟩
        · rw [ButcherTree.order_eq_one_iff.mp ha1, ButcherTree.order_eq_one_iff.mp hb1,
            order_eq_two_eq hc2]
          exact Or.inr (Or.inl (ButcherTree.IsTreeIso.refl _))
        · rw [ButcherTree.order_eq_one_iff.mp ha1, order_eq_two_eq hb2,
            ButcherTree.order_eq_one_iff.mp hc1]
          exact Or.inr (Or.inl (.node (.cons _ (.swap _ _ _)) (forall₂_isTreeIso_refl _)))
        · rw [order_eq_two_eq ha2, ButcherTree.order_eq_one_iff.mp hb1,
            ButcherTree.order_eq_one_iff.mp hc1]
          exact Or.inr (Or.inl (.node ((List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _)))
            (forall₂_isTreeIso_refl _)))
      | cons d cs4 =>
        simp only [List.map_cons, List.sum_cons] at hsum
        have hd := d.order_pos
        have hcs4 : (cs4.map ButcherTree.order).sum = 0 := by omega
        have hnil := list_sum_order_zero hcs4; subst hnil
        have ha1 : a.order = 1 := by omega
        have hb1 : b.order = 1 := by omega
        have hc1 : c.order = 1 := by omega
        have hd1 : d.order = 1 := by omega
        rw [ButcherTree.order_eq_one_iff.mp ha1, ButcherTree.order_eq_one_iff.mp hb1,
          ButcherTree.order_eq_one_iff.mp hc1, ButcherTree.order_eq_one_iff.mp hd1]
        exact Or.inl (ButcherTree.IsTreeIso.refl _)

/-- Order 1 equivalence: `M.HasBSeriesOrder 1 ↔ M.IsOrderOne`. -/
theorem hasBSeriesOrder_one_iff (M : MDRKMethod s) : M.HasBSeriesOrder 1 ↔ M.IsOrderOne := by
  rw [hasBSeriesOrder_succ_order_iff, hasBSeriesOrder_zero_iff, true_and, isOrderOne_iff]
  refine ⟨fun h ↦ ?_, fun h τ hτ ↦ ?_⟩
  · simpa [treeWeight_t1, ButcherTree.density_leaf] using h t1 ButcherTree.order_leaf
  · rw [ButcherTree.order_eq_one_iff.mp hτ]
    simpa [treeWeight_t1, ButcherTree.density_leaf] using h

/-- Order 2 equivalence: `M.HasBSeriesOrder 2 ↔ M.IsOrderTwo`. -/
theorem hasBSeriesOrder_two_iff (M : MDRKMethod s) : M.HasBSeriesOrder 2 ↔ M.IsOrderTwo := by
  have ho2 : t2.order = 2 := by
    simp [t2, t1, ButcherTree.order_node, ButcherTree.order_leaf]
  have hd2 : t2.density = 2 := by
    simp [t2, t1, ButcherTree.density_node, ButcherTree.order_node, ButcherTree.order_leaf,
      ButcherTree.density_leaf]
  rw [hasBSeriesOrder_succ_order_iff, hasBSeriesOrder_one_iff, isOrderTwo_iff]
  refine ⟨fun ⟨h1, ht⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun τ hτ ↦ ?_⟩⟩
  · simpa [treeWeight_t2, hd2] using ht t2 ho2
  · rw [order_eq_two_eq hτ]; simpa [treeWeight_t2, hd2] using h2

/-- Order 3 equivalence: `M.HasBSeriesOrder 3 ↔ M.IsOrderThree`. -/
theorem hasBSeriesOrder_three_iff (M : MDRKMethod s) :
    M.HasBSeriesOrder 3 ↔ M.IsOrderThree := by
  have ho1 : t3_1.order = 3 := by
    simp [t3_1, t1, ButcherTree.order_node, ButcherTree.order_leaf]
  have ho2 : t3_2.order = 3 := by
    simp [t3_2, t2, t1, ButcherTree.order_node, ButcherTree.order_leaf]
  have hd1 : t3_1.density = 3 := by
    simp [t3_1, t1, ButcherTree.density_node, ButcherTree.order_node, ButcherTree.order_leaf,
      ButcherTree.density_leaf]
  have hd2 : t3_2.density = 6 := by
    simp [t3_2, t2, t1, ButcherTree.density_node, ButcherTree.order_node, ButcherTree.order_leaf,
      ButcherTree.density_leaf]
  rw [hasBSeriesOrder_succ_order_iff, hasBSeriesOrder_two_iff, isOrderThree_iff]
  refine ⟨fun ⟨h2, ht⟩ ↦ ⟨h2, ?_, ?_⟩, fun ⟨h2, eq1, eq2⟩ ↦ ⟨h2, fun τ hτ ↦ ?_⟩⟩
  · simpa [treeWeight_t3_1, hd1] using ht t3_1 ho1
  · simpa [treeWeight_t3_2, hd2] using ht t3_2 ho2
  · rcases order_eq_three_cases hτ with rfl | rfl
    · simpa [treeWeight_t3_1, hd1] using eq1
    · simpa [treeWeight_t3_2, hd2] using eq2

/-- Order 4 equivalence: `M.HasBSeriesOrder 4 ↔ M.IsOrderFour`. -/
theorem hasBSeriesOrder_four_iff (M : MDRKMethod s) :
    M.HasBSeriesOrder 4 ↔ M.IsOrderFour := by
  have ho1 : t4_1.order = 4 := by
    simp [t4_1, t1, ButcherTree.order_node, ButcherTree.order_leaf]
  have ho2 : t4_2.order = 4 := by
    simp [t4_2, t2, t1, ButcherTree.order_node, ButcherTree.order_leaf]
  have ho3 : t4_3.order = 4 := by
    simp [t4_3, t3_1, t1, ButcherTree.order_node, ButcherTree.order_leaf]
  have ho4 : t4_4.order = 4 := by
    simp [t4_4, t3_2, t2, t1, ButcherTree.order_node, ButcherTree.order_leaf]
  have hd1 : t4_1.density = 4 := by
    simp [t4_1, t1, ButcherTree.density_node, ButcherTree.order_node, ButcherTree.order_leaf,
      ButcherTree.density_leaf]
  have hd2 : t4_2.density = 8 := by
    simp [t4_2, t2, t1, ButcherTree.density_node, ButcherTree.order_node, ButcherTree.order_leaf,
      ButcherTree.density_leaf]
  have hd3 : t4_3.density = 12 := by
    simp [t4_3, t3_1, t1, ButcherTree.density_node, ButcherTree.order_node, ButcherTree.order_leaf,
      ButcherTree.density_leaf]
  have hd4 : t4_4.density = 24 := by
    simp [t4_4, t3_2, t2, t1, ButcherTree.density_node, ButcherTree.order_node,
      ButcherTree.order_leaf, ButcherTree.density_leaf]
  rw [hasBSeriesOrder_succ_order_iff, hasBSeriesOrder_three_iff, isOrderFour_iff]
  refine ⟨fun ⟨h3, ht⟩ ↦ ⟨h3, ?_, ?_, ?_, ?_⟩,
      fun ⟨h3, eq1, eq2, eq3, eq4⟩ ↦ ⟨h3, fun τ hτ ↦ ?_⟩⟩
  · simpa [treeWeight_t4_1, hd1] using ht t4_1 ho1
  · simpa [treeWeight_t4_2, hd2] using ht t4_2 ho2
  · simpa [treeWeight_t4_3, hd3] using ht t4_3 ho3
  · simpa [treeWeight_t4_4, hd4] using ht t4_4 ho4
  · rcases order_eq_four_iso hτ with hi | hi | hi | hi <;>
      rw [M.treeWeight_iso hi, hi.density_eq]
    · simpa [treeWeight_t4_1, hd1] using eq1
    · simpa [treeWeight_t4_2, hd2] using eq2
    · simpa [treeWeight_t4_3, hd3] using eq3
    · simpa [treeWeight_t4_4, hd4] using eq4

/-- Order 5 equivalence: `M.HasBSeriesOrder 5 ↔ M.IsOrderFive`. -/
theorem hasBSeriesOrder_five_iff (M : MDRKMethod s) :
    M.HasBSeriesOrder 5 ↔ M.IsOrderFive := by
  have ho1 : t5_1.order = 5 := by
    simp [t5_1, t1, ButcherTree.order_node, ButcherTree.order_leaf]
  have ho2 : t5_2.order = 5 := by
    simp [t5_2, t2, t1, ButcherTree.order_node, ButcherTree.order_leaf]
  have ho3 : t5_3.order = 5 := by
    simp [t5_3, t3_1, t1, ButcherTree.order_node, ButcherTree.order_leaf]
  have ho4 : t5_4.order = 5 := by
    simp [t5_4, t3_2, t2, t1, ButcherTree.order_node, ButcherTree.order_leaf]
  have ho5 : t5_5.order = 5 := by
    simp [t5_5, t2, t1, ButcherTree.order_node, ButcherTree.order_leaf]
  have ho6 : t5_6.order = 5 := by
    simp [t5_6, t4_1, t1, ButcherTree.order_node, ButcherTree.order_leaf]
  have ho7 : t5_7.order = 5 := by
    simp [t5_7, t4_2, t2, t1, ButcherTree.order_node, ButcherTree.order_leaf]
  have ho8 : t5_8.order = 5 := by
    simp [t5_8, t4_3, t3_1, t1, ButcherTree.order_node, ButcherTree.order_leaf]
  have ho9 : t5_9.order = 5 := by
    simp [t5_9, t4_4, t3_2, t2, t1, ButcherTree.order_node, ButcherTree.order_leaf]
  have hd1 : t5_1.density = 5 := by
    simp [t5_1, t1, ButcherTree.density_node, ButcherTree.order_node, ButcherTree.order_leaf,
      ButcherTree.density_leaf]
  have hd2 : t5_2.density = 10 := by
    simp [t5_2, t2, t1, ButcherTree.density_node, ButcherTree.order_node, ButcherTree.order_leaf,
      ButcherTree.density_leaf]
  have hd3 : t5_3.density = 15 := by
    simp [t5_3, t3_1, t1, ButcherTree.density_node, ButcherTree.order_node, ButcherTree.order_leaf,
      ButcherTree.density_leaf]
  have hd4 : t5_4.density = 30 := by
    simp [t5_4, t3_2, t2, t1, ButcherTree.density_node, ButcherTree.order_node,
      ButcherTree.order_leaf, ButcherTree.density_leaf]
  have hd5 : t5_5.density = 20 := by
    simp [t5_5, t2, t1, ButcherTree.density_node, ButcherTree.order_node, ButcherTree.order_leaf,
      ButcherTree.density_leaf]
  have hd6 : t5_6.density = 20 := by
    simp [t5_6, t4_1, t1, ButcherTree.density_node, ButcherTree.order_node, ButcherTree.order_leaf,
      ButcherTree.density_leaf]
  have hd7 : t5_7.density = 40 := by
    simp [t5_7, t4_2, t2, t1, ButcherTree.density_node, ButcherTree.order_node,
      ButcherTree.order_leaf, ButcherTree.density_leaf]
  have hd8 : t5_8.density = 60 := by
    simp [t5_8, t4_3, t3_1, t1, ButcherTree.density_node, ButcherTree.order_node,
      ButcherTree.order_leaf, ButcherTree.density_leaf]
  have hd9 : t5_9.density = 120 := by
    simp [t5_9, t4_4, t3_2, t2, t1, ButcherTree.density_node, ButcherTree.order_node,
      ButcherTree.order_leaf, ButcherTree.density_leaf]
  rw [hasBSeriesOrder_succ_order_iff, hasBSeriesOrder_four_iff, isOrderFive_iff]
  refine ⟨fun ⟨h4, ht⟩ ↦ ⟨h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      fun ⟨h4, eq1, eq2, eq3, eq4, eq5, eq6, eq7, eq8, eq9⟩ ↦ ⟨h4, fun τ hτ ↦ ?_⟩⟩
  · simpa [treeWeight_t5_1, hd1] using ht t5_1 ho1
  · simpa [treeWeight_t5_2, hd2] using ht t5_2 ho2
  · simpa [treeWeight_t5_3, hd3] using ht t5_3 ho3
  · simpa [treeWeight_t5_4, hd4] using ht t5_4 ho4
  · simpa [treeWeight_t5_5, hd5] using ht t5_5 ho5
  · simpa [treeWeight_t5_6, hd6] using ht t5_6 ho6
  · simpa [treeWeight_t5_7, hd7] using ht t5_7 ho7
  · simpa [treeWeight_t5_8, hd8] using ht t5_8 ho8
  · simpa [treeWeight_t5_9, hd9] using ht t5_9 ho9
  · rcases order_eq_five_iso hτ with hi | hi | hi | hi | hi | hi | hi | hi | hi <;>
      rw [M.treeWeight_iso hi, hi.density_eq]
    · simpa [treeWeight_t5_1, hd1] using eq1
    · simpa [treeWeight_t5_2, hd2] using eq2
    · simpa [treeWeight_t5_3, hd3] using eq3
    · simpa [treeWeight_t5_4, hd4] using eq4
    · simpa [treeWeight_t5_5, hd5] using eq5
    · simpa [treeWeight_t5_6, hd6] using eq6
    · simpa [treeWeight_t5_7, hd7] using eq7
    · simpa [treeWeight_t5_8, hd8] using eq8
    · simpa [treeWeight_t5_9, hd9] using eq9

/-- Forward implication from `HasBSeriesOrder M 5` to `IsOrderFive`. -/
theorem HasBSeriesOrder.isOrderFive {M : MDRKMethod s} (h : M.HasBSeriesOrder 5) :
    M.IsOrderFive :=
  M.hasBSeriesOrder_five_iff.mp h

end BSeriesOrder

end MDRKMethod

end Papers.arxiv_2412_15142
