module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Kharoof, "The geometry of simplicial
   distributions on suspension scenarios", arXiv:2412.10963 (v1),
   https://arxiv.org/abs/2412.10963v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_10963/README.md. -/

public import Papers.arxiv_2412_10963.ConeScenarios
import Mathlib.Tactic.Linarith
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Contextuality, Vertices, and Vertex Support on Cone Scenarios

Formalizes Theorem 4.11 (`thm:Decom`) and Proposition 4.12 (`pro:VsuppDecompo`) from
Section 4.2 of `arXiv:2412.10963v1`:

1. **Cone contextuality (`thm:Decom` part 1)**: a simplicial distribution
   $p \in \mathrm{sDist}(CX, \Delta_{\mathbb{Z}_m})$ is noncontextual if and only if every active
   component $p^{(j)}$ in `coneSDistEquiv X hX m p` is noncontextual (`isNoncontextual_cone_iff`,
   `isNoncontextual_cone_iff_active`), and each embedding $\beta^{(j)}$ preserves and reflects
   noncontextuality (`isNoncontextual_coneBeta_iff`).
2. **Cone vertices (`thm:Decom` part 2)**: $p \in \mathrm{sDist}(CX, \Delta_{\mathbb{Z}_m})$ is a
   vertex if and only if $p = \beta^{(j)}(q)$ for some $j \in \mathbb{Z}_m$ and vertex
   $q \in \mathrm{sDist}(X, \Delta_{\mathbb{Z}_m})$ (`isVertex_cone_iff_coneBeta`), equivalently
   $\lambda_j = 1$ and $p^{(j)}$ is a vertex (`isVertex_cone_iff`).
3. **Cone vertex support (`pro:VsuppDecompo`)**: $\beta^{(j)}(q) \preceq p$ if and only if
   $\lambda_j \ne 0$ and $q \preceq p^{(j)}$ (`SupportLe.coneBeta_iff`), and $\mathrm{Vsupp}(p)$
   decomposes as the pairwise-disjoint union of $\beta^{(j)}(\mathrm{Vsupp}(p^{(j)}))$ over
   active $j$ (`coneBeta_image_disjoint`, `vsupp_cone_eq`).

## Main declarations

- `Papers.arxiv_2412_10963.coneBeta_injective`,
  `Papers.arxiv_2412_10963.coneBeta_image_disjoint`: injectivity and disjoint images of the
  component embeddings $\beta^{(j)}$.
- `Papers.arxiv_2412_10963.isNoncontextual_coneBeta_iff`,
  `Papers.arxiv_2412_10963.isNoncontextual_cone_iff_active`,
  `Papers.arxiv_2412_10963.isNoncontextual_cone_iff`: contextuality characterization on cone
  scenarios (`thm:Decom` part 1).
- `Papers.arxiv_2412_10963.isVertex_coneBeta_iff`,
  `Papers.arxiv_2412_10963.isVertex_cone_iff_coneBeta`,
  `Papers.arxiv_2412_10963.isVertex_cone_iff`: vertex characterization on cone scenarios
  (`thm:Decom` part 2).
- `Papers.arxiv_2412_10963.SupportLe.coneBeta_iff`,
  `Papers.arxiv_2412_10963.vsupp_cone_eq`: support preorder and vertex support decomposition
  (`pro:VsuppDecompo`).

## Source correspondence

- Section 4.2 of
  `main.tex` (`arXiv:2412.10963v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_10963

open CategoryTheory Simplicial Opposite Convexity

private lemma simplexHom_ext {m n : ℕ} {f g : ⦋m⦌ ⟶ ⦋n⦌}
    (h : ∀ u : Fin (m + 1), (f.toOrderHom u : ℕ) = (g.toOrderHom u : ℕ)) : f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun u ↦ Fin.ext (h u)))

private lemma cone_simplex_eq_map_conePairSimplex {X : SSet.{0}} (hX : IsConnectedSSet X)
    {n : ℕ} (s : (coneSSet X) _⦋n⦌) :
    ∃ (l : ℕ) (x : X _⦋l⦌) (θ : ⦋n⦌ ⟶ ⦋l + 1⦌),
      (coneSSet X).map θ.op (conePairSimplex x) = s := by
  obtain ⟨r, rfl⟩ := (coneSimplexEquiv X n).symm.surjective s
  rcases r with ⟨⟩ | x | ⟨k, l, ⟨x, hkl⟩⟩
  · obtain ⟨x₀⟩ := ((isConnectedSSet_iff X).1 hX).1
    refine ⟨0, x₀, SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ 1, ?_⟩
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    change (coneSSet X).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
        ((coneSSet X).δ 1 (conePairSimplex x₀)) = _
    rw [conePairSimplex_δ_one_zero, ← coneDegenerateVertex_zero, coneDegenerateVertex_map,
      coneSimplexEquiv_symm_inl]
  · refine ⟨n, x, SimplexCategory.δ 0, ?_⟩
    change (coneSSet X).δ 0 (conePairSimplex x) = _
    rw [conePairSimplex_δ_zero, coneSimplexEquiv_symm_inr_inl]
  · refine ⟨l, x, coneCollapseHom k l hkl, ?_⟩
    rw [coneSimplexEquiv_symm_inr_inr, conePairSimplex_def,
      coneCellSimplex_map_split (k := 0) (l := l) (k' := k) (l' := l) (by omega) hkl x]
    · have hid : coneTailIncl k l hkl ≫ coneCollapseHom k l hkl ≫
          coneShiftHom 0 l (by omega) = 𝟙 ⦋l⦌ := simplexHom_ext fun u ↦ by
        have hu := u.isLt
        change (if (k + 1 + u.val : ℕ) ≤ k then (0 : Fin (l + 2))
          else ⟨k + 1 + u.val - k, by omega⟩).val - 1 = u.val
        split_ifs <;> simp <;> omega
      rw [hid, op_id, X.map_id]; rfl
    · intro t
      change (t : ℕ) ≤ k ↔
        (if (t : ℕ) ≤ k then (0 : Fin (l + 2)) else ⟨t.val - k, by omega⟩).val ≤ 0
      split_ifs <;> simp <;> omega

private lemma coneBeta_prob_conePairSimplex_cases {X : SSet.{0}} (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] (j₁ j₂ : ZMod m) (q : sDist X (deltaZMod m))
    {n : ℕ} (x : X _⦋n⦌) (b : (deltaZMod m) _⦋n⦌) :
    (coneBeta X hX m j₁ q).prob (conePairSimplex x)
        (Fin.cases (motive := fun _ ↦ ZMod m) j₂ b) =
      if j₂ = j₁ then q.prob x b else 0 := by
  let a : (deltaZMod m) _⦋n + 1⦌ := Fin.cases (motive := fun _ ↦ ZMod m) j₂ b
  have ha0 : (a : Fin (n + 2) → ZMod m) 0 = j₂ := Fin.cases_zero
  have hasucc : (fun t : Fin (n + 1) ↦ (a : Fin (n + 2) → ZMod m) t.succ) = b := by
    ext t; exact Fin.cases_succ t
  have hcb := coneBeta_prob_conePairSimplex X hX m j₁ q x a
  change _ = if j₂ = j₁ then _ else 0
  rw [hcb, ha0, hasucc]

/-! ### 1. Component Injectivity, Noncontextuality, and Vertices -/

/-- Each component embedding $\beta^{(j)} \colon \mathrm{sDist}(X, \Delta_{\mathbb{Z}_m}) \to
\mathrm{sDist}(CX, \Delta_{\mathbb{Z}_m})$ is injective (with left inverse $i^*$). -/
theorem coneBeta_injective (X : SSet.{0}) (hX : IsConnectedSSet X) (m : ℕ) [NeZero m]
    (j : ZMod m) : Function.Injective (coneBeta X hX m j) := by
  intro q₁ q₂ h
  have h₁ := pullbackMeas_coneIncl_coneBeta X hX m j q₁
  have h₂ := pullbackMeas_coneIncl_coneBeta X hX m j q₂
  rw [← h₁, ← h₂, h]

/-- Images of distinct component embeddings $\beta^{(j_1)}$ and $\beta^{(j_2)}$ ($j_1 \ne j_2$) are
disjoint. -/
theorem coneBeta_image_disjoint (X : SSet.{0}) (hX : IsConnectedSSet X) (m : ℕ) [NeZero m]
    {j₁ j₂ : ZMod m} (hne : j₁ ≠ j₂) (S₁ S₂ : Set (sDist X (deltaZMod m))) :
    Disjoint (coneBeta X hX m j₁ '' S₁) (coneBeta X hX m j₂ '' S₂) := by
  rw [Set.disjoint_left]
  rintro p ⟨q₁, _, rfl⟩ ⟨q₂, _, hp⟩
  obtain ⟨x₀⟩ := ((isConnectedSSet_iff X).1 hX).1
  let f : (deltaZMod m) _⦋0⦌ → (deltaZMod m) _⦋1⦌ :=
    fun b ↦ Fin.cases (motive := fun _ ↦ ZMod m) j₁ b
  have hterm : ∀ b : (deltaZMod m) _⦋0⦌,
      (coneBeta X hX m j₁ q₁).prob (conePairSimplex x₀) (f b) = (q₁.app (op ⦋0⦌) x₀).weights b :=
    fun b ↦ by
      dsimp only [f]
      rw [coneBeta_prob_conePairSimplex_cases, ite_eq_left rfl]
      exact sDist.prob_def q₁ x₀ b
  have hsum : ∑ b : (deltaZMod m) _⦋0⦌,
      (coneBeta X hX m j₁ q₁).prob (conePairSimplex x₀) (f b) = 1 := by
    simp_rw [hterm]
    exact (q₁.app (op ⦋0⦌) x₀).total_of_fintype
  have h0 : ∑ b : (deltaZMod m) _⦋0⦌,
      (coneBeta X hX m j₂ q₂).prob (conePairSimplex x₀) (f b) = 0 := by
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    dsimp only [f]
    rw [coneBeta_prob_conePairSimplex_cases, ite_eq_right hne]
  have hcongr : ∑ b : (deltaZMod m) _⦋0⦌,
      (coneBeta X hX m j₁ q₁).prob (conePairSimplex x₀) (f b) =
      ∑ b : (deltaZMod m) _⦋0⦌,
      (coneBeta X hX m j₂ q₂).prob (conePairSimplex x₀) (f b) :=
    Finset.sum_congr rfl fun b _ ↦ congrArg (fun d : sDist (coneSSet X) (deltaZMod m) ↦
      d.prob (conePairSimplex x₀) (f b)) hp.symm
  linarith [hsum, h0, hcongr]

/-- A component embedding $\beta^{(j)}(q)$ is noncontextual if and only if $q$ is noncontextual. -/
theorem isNoncontextual_coneBeta_iff (X : SSet.{0}) (hX : IsConnectedSSet X) (m : ℕ) [NeZero m]
    (j : ZMod m) (q : sDist X (deltaZMod m)) :
    IsNoncontextual (coneBeta X hX m j q) ↔ IsNoncontextual q := by
  rw [isNoncontextual_iff, isNoncontextual_iff]
  constructor
  · rintro ⟨P, hP⟩
    have hpull := DFunLike.congr_fun (pullbackMeas_comp_thetaMap (coneIncl X) (deltaZMod m)) P
    rw [ConvexSpace.AffineMap.comp_apply, Function.comp_apply, hP,
      pullbackMeas_coneIncl_coneBeta, ConvexSpace.AffineMap.comp_apply, Function.comp_apply]
      at hpull
    exact ⟨_, hpull.symm⟩
  · rintro ⟨Q, hQ⟩
    refine ⟨(coneHomStdSimplexJoinEquiv X hX m).symm (ConvexJoin.kappa _ j Q), ?_⟩
    have hcomm := DFunLike.congr_fun (thetaMap_coneBeta_comm X hX m) (ConvexJoin.kappa _ j Q)
    rw [ConvexSpace.AffineMap.comp_apply, Function.comp_apply, ConvexJoin.map_kappa_apply,
      ConvexEquiv.toAffineMap_apply, coneSDistEquiv_symm_kappa, hQ,
      ConvexSpace.AffineMap.comp_apply, Function.comp_apply, ConvexEquiv.toAffineMap_apply]
      at hcomm
    exact hcomm.symm

/-- Active-component characterization of noncontextuality on a cone scenario (`thm:Decom` part 1):
$p \in \mathrm{sDist}(CX, \Delta_{\mathbb{Z}_m})$ is noncontextual if and only if every active
component $p^{(j)}$ ($\lambda_j \ne 0$) of `coneSDistEquiv X hX m p` is noncontextual. -/
theorem isNoncontextual_cone_iff_active {X : SSet.{0}} (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] (p : sDist (coneSSet X) (deltaZMod m)) :
    IsNoncontextual p ↔
      ∀ (j : ZMod m) (q : sDist X (deltaZMod m)),
        ((coneSDistEquiv X hX m p).comp j).val = some q → IsNoncontextual q := by
  have hmem : p ∈ Set.range (thetaMap (coneSSet X) (deltaZMod m)) ↔
      coneSDistEquiv X hX m p ∈
        Set.range (ConvexJoin.map fun _ : ZMod m ↦ thetaMap X (deltaZMod m)) := by
    constructor
    · rintro ⟨P, rfl⟩
      refine ⟨coneHomStdSimplexJoinEquiv X hX m P, ?_⟩
      have h := DFunLike.congr_fun (coneSDistEquiv_comp_thetaMap X hX m) P
      simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
        ConvexEquiv.toAffineMap_apply] at h
      exact h.symm
    · rintro ⟨Z, hZ⟩
      refine ⟨(coneHomStdSimplexJoinEquiv X hX m).symm Z, ?_⟩
      have hcomm := DFunLike.congr_fun (thetaMap_coneBeta_comm X hX m) Z
      simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
        ConvexEquiv.toAffineMap_apply] at hcomm
      rw [← hcomm, hZ, ConvexEquiv.symm_apply_apply]
  rw [isNoncontextual_def, hmem, mem_range_convexJoin_map_iff]
  simp_rw [← isNoncontextual_def]

/-- Convex-decomposition characterization of noncontextuality on a cone scenario (`thm:Decom`
part 1): $p \in \mathrm{sDist}(CX, \Delta_{\mathbb{Z}_m})$ is noncontextual if and only if it
decomposes as $\sum_{j \in \mathbb{Z}_m} \lambda_j \beta^{(j)}(p^{(j)})$ with every $p^{(j)}$
noncontextual. -/
theorem isNoncontextual_cone_iff {X : SSet.{0}} (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] (p : sDist (coneSSet X) (deltaZMod m)) :
    IsNoncontextual p ↔
      ∃ (w : StdSimplex ℝ (ZMod m)) (q : ZMod m → sDist X (deltaZMod m)),
        p = iConvexComb w (fun j ↦ coneBeta X hX m j (q j)) ∧ ∀ j, IsNoncontextual (q j) := by
  classical
  constructor
  · intro hp
    have hact := (isNoncontextual_cone_iff_active hX m p).1 hp
    let z := coneSDistEquiv X hX m p
    let w : StdSimplex ℝ (ZMod m) :=
      { weights := Finsupp.onFinset Finset.univ (fun j ↦ (z.comp j).weight)
          (fun _ _ ↦ Finset.mem_univ _)
        nonneg := fun j ↦ (z.comp j).weight_nonneg
        total := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          exact z.sum_weights }
    let q : ZMod m → sDist X (deltaZMod m) := fun j ↦
      if hj : (z.comp j).val.isSome then (z.comp j).val.get hj else detDist (sMapZero X m)
    refine ⟨w, q, ?_, fun j ↦ ?_⟩
    · have hz_comb : z = iConvexComb z.activeSimplex
          (fun s ↦ ConvexJoin.kappa _ s.1 ((z.comp s.1).val.get s.2)) :=
        ConvexJoin.eq_iConvexComb_kappa z
      have hp_comb : p = iConvexComb z.activeSimplex
          (fun s ↦ coneBeta X hX m s.1 ((z.comp s.1).val.get s.2)) := by
        have h' := congrArg (coneSDistEquiv X hX m).symm hz_comb
        rw [ConvexEquiv.symm_apply_apply, ConvexEquiv.map_iConvexComb] at h'
        simpa only [coneSDistEquiv_symm_kappa] using h'
      rw [hp_comb]
      apply sDist.ext_prob; intro n s a
      rw [sDist.prob_iConvexComb, sDist.prob_iConvexComb,
        Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _),
        Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
      have hact_w : ∀ t : {i : ZMod m // (z.comp i).val.isSome},
          z.activeSimplex.weights t = (z.comp t.1).weight :=
        fun t ↦ ConvexJoin.activeSimplex_weights_apply z t
      have hw_w : ∀ j : ZMod m, w.weights j = (z.comp j).weight := fun _ ↦ rfl
      simp_rw [hact_w, hw_w]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : ZMod m ↦ (z.comp j).val.isSome)]
      have hzero : ∑ j ∈ Finset.univ.filter (fun j : ZMod m ↦ ¬ (z.comp j).val.isSome),
          (z.comp j).weight * (coneBeta X hX m j (q j)).prob s a = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hw0 : (z.comp j).weight = 0 := by
            by_contra hne
            exact (Finset.mem_filter.1 hj).2 ((z.comp j).weight_ne_zero_iff.1 hne)
          rw [hw0, zero_mul]
      rw [hzero, add_zero]
      refine Finset.sum_nbij Subtype.val
        (fun t _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, t.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.1 hj).2⟩, Finset.mem_univ _, rfl⟩)
        (fun t _ ↦ ?_)
      simp only [q, t.2, ↓reduceDIte]
    · by_cases hj : (z.comp j).val.isSome
      · simp only [q, hj, ↓reduceDIte]
        exact hact j _ (Option.some_get hj).symm
      · simp only [q, hj]
        exact isNoncontextual_detDist _
  · rintro ⟨w, q, rfl, hq⟩
    have hcomp : ∀ j : ZMod m, IsNoncontextual (coneBeta X hX m j (q j)) := fun j ↦
      (isNoncontextual_coneBeta_iff X hX m j (q j)).2 (hq j)
    simp_rw [isNoncontextual_iff] at hcomp
    choose P hP using hcomp
    rw [isNoncontextual_iff]
    refine ⟨iConvexComb w P, ?_⟩
    rw [(thetaMap (coneSSet X) (deltaZMod m)).isAffineMap.map_iConvexComb]
    exact iConvexComb_congr fun j _ ↦ hP j

/-- A component embedding $\beta^{(j)}(q)$ is a vertex in
$\mathrm{sDist}(CX, \Delta_{\mathbb{Z}_m})$ if and only if $q$ is a vertex in
$\mathrm{sDist}(X, \Delta_{\mathbb{Z}_m})$. -/
@[simp]
theorem isVertex_coneBeta_iff (X : SSet.{0}) (hX : IsConnectedSSet X) (m : ℕ) [NeZero m]
    (j : ZMod m) (q : sDist X (deltaZMod m)) :
    IsVertex (coneBeta X hX m j q) ↔ IsVertex q := by
  rw [← coneSDistEquiv_symm_kappa, ConvexEquiv.isVertex_iff, isVertex_convexJoin_kappa_iff]

/-- Vertex characterization on cone scenarios (`thm:Decom` part 2, component-embedding form):
$p \in \mathrm{sDist}(CX, \Delta_{\mathbb{Z}_m})$ is a vertex if and only if
$p = \beta^{(j)}(q)$ for some $j \in \mathbb{Z}_m$ and some vertex
$q \in \mathrm{sDist}(X, \Delta_{\mathbb{Z}_m})$. -/
theorem isVertex_cone_iff_coneBeta {X : SSet.{0}} (hX : IsConnectedSSet X) (m : ℕ) [NeZero m]
    (p : sDist (coneSSet X) (deltaZMod m)) :
    IsVertex p ↔
      ∃ (j : ZMod m) (q : sDist X (deltaZMod m)), IsVertex q ∧ p = coneBeta X hX m j q := by
  rw [← (coneSDistEquiv X hX m).isVertex_iff, isVertex_convexJoin_iff]
  constructor
  · rintro ⟨j, q, hq, hpk⟩
    refine ⟨j, q, hq, ?_⟩
    simpa using congrArg (coneSDistEquiv X hX m).symm hpk
  · rintro ⟨j, q, hq, rfl⟩
    exact ⟨j, q, hq, by rw [← coneSDistEquiv_symm_kappa, ConvexEquiv.apply_symm_apply']⟩

/-- Vertex characterization on cone scenarios (`thm:Decom` part 2, weight-and-component form):
$p \in \mathrm{sDist}(CX, \Delta_{\mathbb{Z}_m})$ is a vertex if and only if there is
$j \in \mathbb{Z}_m$ with $\lambda_j = 1$ and active component $p^{(j)}$ a vertex in
$\mathrm{sDist}(X, \Delta_{\mathbb{Z}_m})$. -/
theorem isVertex_cone_iff {X : SSet.{0}} (hX : IsConnectedSSet X) (m : ℕ) [NeZero m]
    (p : sDist (coneSSet X) (deltaZMod m)) :
    IsVertex p ↔
      ∃ (j : ZMod m) (q : sDist X (deltaZMod m)),
        ((coneSDistEquiv X hX m p).comp j).weight = 1 ∧
          ((coneSDistEquiv X hX m p).comp j).val = some q ∧ IsVertex q := by
  rw [isVertex_cone_iff_coneBeta hX]
  constructor
  · rintro ⟨j, q, hq, rfl⟩
    refine ⟨j, q, ?_, ?_, hq⟩
    · rw [← coneSDistEquiv_symm_kappa, ConvexEquiv.apply_symm_apply', ConvexJoin.comp_kappa_self,
        PointedConvex.ofOne_weight]
    · rw [← coneSDistEquiv_symm_kappa, ConvexEquiv.apply_symm_apply', ConvexJoin.comp_kappa_self,
        PointedConvex.ofOne_val]
  · rintro ⟨j, q, hw1, hval, hq⟩
    refine ⟨j, q, hq, ?_⟩
    apply (coneSDistEquiv X hX m).toEquiv.injective
    rw [← coneSDistEquiv_symm_kappa]
    change (coneSDistEquiv X hX m) p =
      (coneSDistEquiv X hX m) ((coneSDistEquiv X hX m).symm (ConvexJoin.kappa _ j q))
    rw [ConvexEquiv.apply_symm_apply']
    apply ConvexJoin.ext; funext i
    by_cases hij : i = j
    · subst hij
      rw [ConvexJoin.comp_kappa_self]
      exact PointedConvex.ext (hw1.trans (PointedConvex.ofOne_weight q).symm)
        (hval.trans (PointedConvex.ofOne_val q).symm)
    · rw [ConvexJoin.comp_kappa_ne hij]
      apply PointedConvex.eq_zero_of_weight_eq_zero
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({j, i} : Finset (ZMod m)))
        (fun k _ _ ↦ ((coneSDistEquiv X hX m p).comp k).weight_nonneg)
      rw [Finset.sum_pair (Ne.symm hij), (coneSDistEquiv X hX m p).sum_weights, hw1] at hle
      linarith [((coneSDistEquiv X hX m p).comp i).weight_nonneg]

/-! ### 2. Support Preorder and Vertex Support Decomposition -/

private lemma supportLe_coneBeta_of_supportLe {X : SSet.{0}} (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] (j : ZMod m) {q r : sDist X (deltaZMod m)} (hqr : SupportLe q r) :
    SupportLe (coneBeta X hX m j q) (coneBeta X hX m j r) := by
  rw [supportLe_iff]
  intro n s a ha
  rcases cone_simplex_eq_map_conePairSimplex hX s with ⟨l, x, θ, rfl⟩
  rw [(coneBeta X hX m j q).app_map θ.op (conePairSimplex x),
    StdSimplex.weights_map_apply] at ha
  rw [(coneBeta X hX m j r).app_map θ.op (conePairSimplex x),
    StdSimplex.weights_map_apply]
  obtain ⟨y₀, hy₀, hy₀_ne⟩ :
      ∃ y ∈ Finset.univ.filter (fun y : (deltaZMod m) _⦋l + 1⦌ ↦ (deltaZMod m).map θ.op y = a),
        ((coneBeta X hX m j q).app (op ⦋l + 1⦌) (conePairSimplex x)).weights y ≠ 0 := by
    by_contra hall
    push Not at hall
    exact ha (Finset.sum_eq_zero hall)
  by_cases hy0 : (y₀ : Fin (l + 2) → ZMod m) 0 = j
  · let y_tail : (deltaZMod m) _⦋l⦌ := fun t ↦ (y₀ : Fin (l + 2) → ZMod m) t.succ
    have hqcb : ((coneBeta X hX m j q).app (op ⦋l + 1⦌) (conePairSimplex x)).weights y₀ =
        (q.app (op ⦋l⦌) x).weights y_tail :=
      ((sDist.prob_def (coneBeta X hX m j q) (conePairSimplex x) y₀).symm.trans
        ((coneBeta_prob_conePairSimplex X hX m j q x y₀).trans (ite_eq_left hy0))).trans
        (sDist.prob_def q x y_tail)
    have hrcb : ((coneBeta X hX m j r).app (op ⦋l + 1⦌) (conePairSimplex x)).weights y₀ =
        (r.app (op ⦋l⦌) x).weights y_tail :=
      ((sDist.prob_def (coneBeta X hX m j r) (conePairSimplex x) y₀).symm.trans
        ((coneBeta_prob_conePairSimplex X hX m j r x y₀).trans (ite_eq_left hy0))).trans
        (sDist.prob_def r x y_tail)
    have hqy : (q.app (op ⦋l⦌) x).weights y_tail ≠ 0 := hqcb ▸ hy₀_ne
    have hry : ((coneBeta X hX m j r).app (op ⦋l + 1⦌) (conePairSimplex x)).weights y₀ ≠ 0 :=
      hrcb.symm ▸ (supportLe_iff q r).1 hqr l x y_tail hqy
    have hry_pos :
        0 < ((coneBeta X hX m j r).app (op ⦋l + 1⦌) (conePairSimplex x)).weights y₀ :=
      lt_of_le_of_ne
        (((coneBeta X hX m j r).app (op ⦋l + 1⦌) (conePairSimplex x)).weights_nonneg y₀)
        (Ne.symm hry)
    have hle : ((coneBeta X hX m j r).app (op ⦋l + 1⦌) (conePairSimplex x)).weights y₀ ≤
        ∑ y : (deltaZMod m) _⦋l + 1⦌ with (deltaZMod m).map θ.op y = a,
          ((coneBeta X hX m j r).app (op ⦋l + 1⦌) (conePairSimplex x)).weights y :=
      Finset.single_le_sum
        (fun y _ ↦ ((coneBeta X hX m j r).app (op ⦋l + 1⦌) (conePairSimplex x)).weights_nonneg y)
        hy₀
    exact (lt_of_lt_of_le hry_pos hle).ne'
  · have hy₀_zero :
        ((coneBeta X hX m j q).app (op ⦋l + 1⦌) (conePairSimplex x)).weights y₀ = 0 := by
      rw [← sDist.prob_def (coneBeta X hX m j q) (conePairSimplex x) y₀,
        coneBeta_prob_conePairSimplex]
      exact ite_eq_right hy0
    exact absurd hy₀_zero hy₀_ne

/-- Support-preorder characterization for component embeddings:
$\beta^{(j)}(q) \preceq p$ if and only if $\lambda_j \ne 0$ and $q \preceq p^{(j)}$. -/
theorem SupportLe.coneBeta_iff {X : SSet.{0}} (hX : IsConnectedSSet X) (m : ℕ) [NeZero m]
    (j : ZMod m) (q : sDist X (deltaZMod m)) (p : sDist (coneSSet X) (deltaZMod m)) :
    SupportLe (coneBeta X hX m j q) p ↔
      ∃ r : sDist X (deltaZMod m),
        ((coneSDistEquiv X hX m p).comp j).val = some r ∧ SupportLe q r := by
  classical
  let z := coneSDistEquiv X hX m p
  constructor
  · intro hle
    obtain ⟨x₀⟩ := ((isConnectedSSet_iff X).1 hX).1
    obtain ⟨b₀, hb₀⟩ := (q.app (op ⦋0⦌) x₀).support_weights_nonempty
    have hq0 : q.prob x₀ b₀ ≠ 0 := by
      rw [sDist.prob_def]
      exact Finsupp.mem_support_iff.1 hb₀
    let b₀' : Fin 1 → ZMod m := b₀
    let a₀ : (deltaZMod m) _⦋1⦌ := Fin.cases (motive := fun _ ↦ ZMod m) j b₀'
    have hpa₀ : (p.app (op ⦋1⦌) (conePairSimplex x₀)).weights a₀ ≠ 0 := by
      refine (supportLe_iff _ _).1 hle 1 (conePairSimplex x₀) a₀ ?_
      rw [← sDist.prob_def (coneBeta X hX m j q) (conePairSimplex x₀) a₀]
      dsimp only [a₀, b₀']
      rw [coneBeta_prob_conePairSimplex_cases, ite_eq_left rfl]
      exact hq0
    have hp0 : p.prob (conePairSimplex x₀) a₀ ≠ 0 := by
      rw [sDist.prob_def]
      exact hpa₀
    have hw : (z.comp j).weight ≠ 0 := by
      intro hzw
      have hcases := coneSDistEquiv_prob_conePairSimplex_cases X hX m p j x₀ b₀
      rw [(z.comp j).weight_eq_zero_iff.1 hzw] at hcases
      exact hp0 hcases
    let hj : (z.comp j).val.isSome := (z.comp j).weight_ne_zero_iff.1 hw
    refine ⟨(z.comp j).get hw, (z.comp j).val_eq_some_get hw, ?_⟩
    rw [supportLe_iff]
    intro n x b hb
    rw [← sDist.prob_def q x b] at hb
    rw [← sDist.prob_def ((z.comp j).get hw) x b]
    let b' : Fin (n + 1) → ZMod m := b
    let a : (deltaZMod m) _⦋n + 1⦌ := Fin.cases (motive := fun _ ↦ ZMod m) j b'
    have hpa : (p.app (op ⦋n + 1⦌) (conePairSimplex x)).weights a ≠ 0 := by
      refine (supportLe_iff _ _).1 hle (n + 1) (conePairSimplex x) a ?_
      rw [← sDist.prob_def (coneBeta X hX m j q) (conePairSimplex x) a]
      dsimp only [a, b']
      rw [coneBeta_prob_conePairSimplex_cases, ite_eq_left rfl]
      exact hb
    have hpb : p.prob (conePairSimplex x) a ≠ 0 := by
      rw [sDist.prob_def]
      exact hpa
    have hcases := coneSDistEquiv_prob_conePairSimplex_cases X hX m p j x b
    rw [(z.comp j).val_eq_some_get hw] at hcases
    dsimp only at hcases
    rw [hcases] at hpb
    exact right_ne_zero_of_mul hpb
  · rintro ⟨r, hval, hqr⟩
    have hw : (z.comp j).weight ≠ 0 :=
      (z.comp j).weight_ne_zero_iff.2 (by rw [hval]; rfl)
    have hj : (z.comp j).val.isSome := (z.comp j).weight_ne_zero_iff.1 hw
    have hr_eq : (z.comp j).val.get hj = r := Option.some.inj (by rw [Option.some_get, hval])
    have hz_comb : z = iConvexComb z.activeSimplex
        (fun s ↦ ConvexJoin.kappa _ s.1 ((z.comp s.1).val.get s.2)) :=
      ConvexJoin.eq_iConvexComb_kappa z
    have hp_comb : p = iConvexComb z.activeSimplex
        (fun s ↦ coneBeta X hX m s.1 ((z.comp s.1).val.get s.2)) := by
      have h' := congrArg (coneSDistEquiv X hX m).symm hz_comb
      rw [ConvexEquiv.symm_apply_apply, ConvexEquiv.map_iConvexComb] at h'
      simpa only [coneSDistEquiv_symm_kappa] using h'
    have hqr_beta : SupportLe (coneBeta X hX m j q) (coneBeta X hX m j r) :=
      supportLe_coneBeta_of_supportLe hX m j hqr
    rw [supportLe_iff]
    intro n s a ha
    have hbeta_ne : ((coneBeta X hX m j r).app (op ⦋n⦌) s).weights a ≠ 0 :=
      (supportLe_iff _ _).1 hqr_beta n s a ha
    have hbeta_pos : 0 < ((coneBeta X hX m j r).app (op ⦋n⦌) s).weights a :=
      lt_of_le_of_ne (((coneBeta X hX m j r).app (op ⦋n⦌) s).weights_nonneg a) (Ne.symm hbeta_ne)
    have hw_pos : 0 < z.activeSimplex.weights ⟨j, hj⟩ := by
      rw [ConvexJoin.activeSimplex_weights_apply]
      exact lt_of_le_of_ne (z.comp j).weight_nonneg (Ne.symm hw)
    rw [hp_comb, sDist.weights_iConvexComb_app, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
    have hle : z.activeSimplex.weights ⟨j, hj⟩ *
          ((coneBeta X hX m j r).app (op ⦋n⦌) s).weights a ≤
        ∑ t : {i : ZMod m // (z.comp i).val.isSome},
          z.activeSimplex.weights t *
            ((coneBeta X hX m t.1 ((z.comp t.1).val.get t.2)).app (op ⦋n⦌) s).weights a := by
      conv_lhs => rw [← hr_eq]
      exact Finset.single_le_sum
        (fun t _ ↦ mul_nonneg (z.activeSimplex.weights_nonneg t)
          (((coneBeta X hX m t.1 ((z.comp t.1).val.get t.2)).app (op ⦋n⦌) s).weights_nonneg a))
        (Finset.mem_univ (⟨j, hj⟩ : {i : ZMod m // (z.comp i).val.isSome}))
    exact (lt_of_lt_of_le (mul_pos hw_pos hbeta_pos) hle).ne'

/-- Vertex-support decomposition on cone scenarios:
$\mathrm{Vsupp}(p) = \bigsqcup_{j : \lambda_j \ne 0} \beta^{(j)}(\mathrm{Vsupp}(p^{(j)}))$. -/
theorem vsupp_cone_eq {X : SSet.{0}} (hX : IsConnectedSSet X) (m : ℕ) [NeZero m]
    (p : sDist (coneSSet X) (deltaZMod m)) :
    Vsupp p =
      ⋃ (j : ZMod m) (h : ((coneSDistEquiv X hX m p).comp j).val.isSome),
        coneBeta X hX m j '' Vsupp (((coneSDistEquiv X hX m p).comp j).val.get h) := by
  ext v
  simp only [mem_vsupp_iff, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨hv, hvp⟩
    rcases (isVertex_cone_iff_coneBeta hX m v).1 hv with ⟨j, q, hq, rfl⟩
    rcases (SupportLe.coneBeta_iff hX m j q p).1 hvp with ⟨r, hval, hqr⟩
    have hj : ((coneSDistEquiv X hX m p).comp j).val.isSome := by rw [hval]; rfl
    have hr_eq : ((coneSDistEquiv X hX m p).comp j).val.get hj = r :=
      Option.some.inj (by rw [Option.some_get, hval])
    exact ⟨j, hj, q, ⟨hq, hr_eq ▸ hqr⟩, rfl⟩
  · rintro ⟨j, hj, q, ⟨hq, hqr⟩, rfl⟩
    refine ⟨(isVertex_coneBeta_iff X hX m j q).2 hq, ?_⟩
    exact (SupportLe.coneBeta_iff hX m j q p).2 ⟨_, (Option.some_get hj).symm, hqr⟩

end Papers.arxiv_2412_10963
