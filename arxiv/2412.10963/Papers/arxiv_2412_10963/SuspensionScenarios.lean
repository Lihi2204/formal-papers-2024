module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Kharoof, "The geometry of simplicial
   distributions on suspension scenarios", arXiv:2412.10963 (v1),
   https://arxiv.org/abs/2412.10963v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_10963/README.md. -/

public import Papers.arxiv_2412_10963.SuspensionBase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Noncontextuality and Vertex Uniqueness on Suspension Scenarios

Formalizes Proposition 5.4 and the suspension specialization of Proposition 2.20 from Section
5.1 of `arXiv:2412.10963v1`:

1. **Discrete coupling lemma**: proves the conditional-product coupling lemma for pullbacks of
   standard simplices (`exists_coupling_of_map_eq`, following `[Lemma 4.5]{OkayQuan}`) directly
   under standard Lean axioms.
2. **Characterization of noncontextuality on $\Sigma X$ (Proposition 5.4)**: proves the
   cone-level (`isNoncontextual_susp_iff_cone`), join-level (`isNoncontextual_susp_iff_join`),
   componentwise (`isNoncontextual_susp_iff`), and `suspMkComb` (`isNoncontextual_suspMkComb_iff`)
   characterizations of noncontextuality on $(\Sigma X, \Delta_{\mathbb{Z}_m})$.
3. **Vertex uniqueness on $\Sigma X$**: specializes Proposition 2.20
   to the covering $\Sigma X = s_1(CX) \cup s_2(CX)$ (`isVertex_susp_iff_unique` and
   `isVertex_susp_iff_cone_unique`).

## Main declarations

- `Papers.arxiv_2412_10963.exists_coupling_of_map_eq`: discrete conditional-product
  coupling lemma.
- `Papers.arxiv_2412_10963.isNoncontextual_susp_iff_cone`,
  `Papers.arxiv_2412_10963.isNoncontextual_susp_iff_join`,
  `Papers.arxiv_2412_10963.joinWeightsSimplex`,
  `Papers.arxiv_2412_10963.isNoncontextual_susp_iff`,
  `Papers.arxiv_2412_10963.isNoncontextual_suspMkComb_iff`: noncontextuality on $\Sigma X$
  (Proposition 5.4).
- `Papers.arxiv_2412_10963.isVertex_susp_iff_unique`,
  `Papers.arxiv_2412_10963.isVertex_susp_iff_cone_unique`: vertex uniqueness on $\Sigma X$.

## Source correspondence

- Section 5.1 (Proposition 5.4 via Diagram `\label{eq:TheataConeeCompose}`, Remark
  `\label{rem:distinsuspen}`, and Proposition 2.20 `\label{thm:vertex on union}`) of
  `main.tex` (`arXiv:2412.10963v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_10963

open CategoryTheory CategoryTheory.Limits Simplicial Opposite Convexity

/-! ### 1. Discrete Coupling Lemma and Suspension Noncontextuality (Proposition 5.4) -/

private noncomputable def suspHomPairEquiv (X Y : SSet.{0}) :
    (suspSSet X ⟶ Y) ≃
      { ab : (coneSSet X ⟶ Y) × (coneSSet X ⟶ Y) // coneIncl X ≫ ab.1 = coneIncl X ≫ ab.2 } where
  toFun φ := ⟨(suspInl X ≫ φ, suspInr X ≫ φ), by
    rw [← Category.assoc, ← Category.assoc, susp_condition]⟩
  invFun s := suspDesc s.1.1 s.1.2 s.2
  left_inv φ := susp_hom_ext (suspInl_comp_suspDesc _ _ _) (suspInr_comp_suspDesc _ _ _)
  right_inv s := Subtype.ext (Prod.ext (suspInl_comp_suspDesc _ _ _) (suspInr_comp_suspDesc _ _ _))

/-- Discrete conditional-product coupling lemma: two distributions $P \in D(A)$ and $Q \in D(B)$
with equal push-forward $D(f)(P) = D(g)(Q) \in D(C)$ admit a joint coupling
$R \in D(A \times_C B)$ projecting to $P$ and $Q$. -/
theorem exists_coupling_of_map_eq {A B C : Type*} (f : A → C) (g : B → C)
    (P : StdSimplex ℝ A) (Q : StdSimplex ℝ B) (hfg : P.map f = Q.map g) :
    ∃ R : StdSimplex ℝ { ab : A × B // f ab.1 = g ab.2 },
      R.map (fun s ↦ s.1.1) = P ∧ R.map (fun s ↦ s.1.2) = Q := by
  classical
  let M : StdSimplex ℝ C := P.map f
  let supFilt : Finset (A × B) :=
    (P.weights.support ×ˢ Q.weights.support).filter (fun ab ↦ f ab.1 = g ab.2)
  let supS : Finset { ab : A × B // f ab.1 = g ab.2 } :=
    supFilt.subtype (fun ab ↦ f ab.1 = g ab.2)
  let wFun : { ab : A × B // f ab.1 = g ab.2 } → ℝ := fun s ↦
    if M.weights (f s.1.1) = 0 then 0
    else P.weights s.1.1 * Q.weights s.1.2 / M.weights (f s.1.1)
  have hsup : ∀ s : { ab : A × B // f ab.1 = g ab.2 }, wFun s ≠ 0 → s ∈ supS := by
    intro s hs
    rw [Finset.mem_subtype, Finset.mem_filter, Finset.mem_product, Finsupp.mem_support_iff,
      Finsupp.mem_support_iff]
    dsimp only [wFun] at hs
    split_ifs at hs with hm0
    · exact absurd rfl hs
    · exact ⟨⟨left_ne_zero_of_mul (div_ne_zero_iff.1 hs).1,
        right_ne_zero_of_mul (div_ne_zero_iff.1 hs).1⟩, s.2⟩
  let Rw : { ab : A × B // f ab.1 = g ab.2 } →₀ ℝ := Finsupp.onFinset supS wFun hsup
  have hRw_nn : ∀ s, 0 ≤ Rw s := fun s ↦ by
    dsimp only [Rw, Finsupp.onFinset_apply, wFun]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (P.weights_nonneg _) (Q.weights_nonneg _)) (M.weights_nonneg _)
  have hM_P : ∀ c : C, M.weights c = ∑ a ∈ P.weights.support, if f a = c then P.weights a else 0 :=
    fun c ↦ by
      change (P.map f).weights c = _
      rw [StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
      exact Finset.sum_congr rfl fun a _ ↦ by simp [Finsupp.single_apply]
  have hM_Q : ∀ c : C, M.weights c = ∑ b ∈ Q.weights.support, if g b = c then Q.weights b else 0 :=
    fun c ↦ by
      rw [show M = Q.map g from hfg]
      rw [StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
      exact Finset.sum_congr rfl fun b _ ↦ by simp [Finsupp.single_apply]
  have hM_ne_of_P : ∀ a : A, P.weights a ≠ 0 → M.weights (f a) ≠ 0 := fun a ha h0 ↦ by
    have hpos : 0 < P.weights a := lt_of_le_of_ne (P.weights_nonneg a) (Ne.symm ha)
    have hle : P.weights a ≤ ∑ a' ∈ P.weights.support, if f a' = f a then P.weights a' else 0 := by
      have hsingle := Finset.single_le_sum
        (f := fun a' : A ↦ if f a' = f a then P.weights a' else 0)
        (fun a' _ ↦ by split_ifs <;> [exact P.weights_nonneg a'; exact le_rfl])
        (Finsupp.mem_support_iff.2 ha)
      simpa only [↓reduceIte] using hsingle
    rw [← hM_P, h0] at hle
    linarith
  have hM_ne_of_Q : ∀ b : B, Q.weights b ≠ 0 → M.weights (g b) ≠ 0 := fun b hb h0 ↦ by
    have hpos : 0 < Q.weights b := lt_of_le_of_ne (Q.weights_nonneg b) (Ne.symm hb)
    have hle : Q.weights b ≤ ∑ b' ∈ Q.weights.support, if g b' = g b then Q.weights b' else 0 := by
      have hsingle := Finset.single_le_sum
        (f := fun b' : B ↦ if g b' = g b then Q.weights b' else 0)
        (fun b' _ ↦ by split_ifs <;> [exact Q.weights_nonneg b'; exact le_rfl])
        (Finsupp.mem_support_iff.2 hb)
      simpa only [↓reduceIte] using hsingle
    rw [← hM_Q, h0] at hle
    linarith
  have hsum_sub : ∀ (F : { ab : A × B // f ab.1 = g ab.2 } → ℝ),
      Rw.sum (fun s r ↦ r * F s) =
        ∑ ab ∈ supFilt,
          (if M.weights (f ab.1) = 0 then 0
            else P.weights ab.1 * Q.weights ab.2 / M.weights (f ab.1)) *
            if h : f ab.1 = g ab.2 then F ⟨ab, h⟩ else 0 := by
    intro F
    have hsub : Rw.support ⊆ supS := Finsupp.support_onFinset_subset
    rw [Finsupp.sum, Finset.sum_subset hsub (fun s _ hns ↦ by
      simp [Finsupp.notMem_support_iff.1 hns])]
    refine Finset.sum_nbij Subtype.val (fun s hs ↦ Finset.mem_subtype.1 hs)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun ab hab ↦ ⟨⟨ab, (Finset.mem_filter.1 hab).2⟩, Finset.mem_subtype.2 hab, rfl⟩)
      (fun s hs ↦ ?_)
    have hmem : s.1 ∈ supFilt := Finset.mem_subtype.1 hs
    have hfg_ab : f s.1.1 = g s.1.2 := s.2
    simp only [Rw, Finsupp.onFinset_apply, wFun, hfg_ab, ↓reduceDIte]
  have hfst_eq : Rw.mapDomain (fun s ↦ s.1.1) = P.weights := by
    ext a
    rw [Finsupp.mapDomain, Finsupp.sum_apply]
    have hmul : (Rw.sum fun s r ↦ Finsupp.single s.1.1 r a) =
        Rw.sum fun s r ↦ r * if s.1.1 = a then (1 : ℝ) else 0 := by
      refine Finsupp.sum_congr fun s _ ↦ ?_
      by_cases h : s.1.1 = a <;> simp [h]
    rw [hmul, hsum_sub]
    dsimp only [supFilt]
    rw [Finset.sum_filter, Finset.sum_product]
    by_cases ha : a ∈ P.weights.support
    · have hmne : M.weights (f a) ≠ 0 := hM_ne_of_P a (Finsupp.mem_support_iff.1 ha)
      rw [Finset.sum_eq_single a]
      · trans ∑ b ∈ Q.weights.support,
            if f a = g b then P.weights a * Q.weights b / M.weights (f a) else 0
        · refine Finset.sum_congr rfl fun b _ ↦ ?_
          by_cases hfg_ab : f a = g b
          · have hmne' : M.weights (g b) ≠ 0 := hfg_ab ▸ hmne
            simp only [hfg_ab, ↓reduceDIte, ↓reduceIte, hmne', mul_one]
          · simp [hfg_ab]
        · have hpull : (∑ b ∈ Q.weights.support,
              if f a = g b then P.weights a * Q.weights b / M.weights (f a) else 0) =
              (P.weights a / M.weights (f a)) *
                ∑ b ∈ Q.weights.support, if g b = f a then Q.weights b else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            by_cases hfg_ab : f a = g b
            · simp only [hfg_ab, ↓reduceIte]; ring
            · have hgf : g b ≠ f a := Ne.symm hfg_ab
              simp only [hfg_ab, hgf, ↓reduceIte, mul_zero]
          rw [hpull, ← hM_Q (f a), div_mul_cancel₀ _ hmne]
      · intro a' _ ha'
        exact Finset.sum_eq_zero fun b _ ↦ by simp [ha']
      · intro hna; exact absurd ha hna
    · rw [Finsupp.notMem_support_iff.1 ha]
      exact Finset.sum_eq_zero fun a' ha' ↦ Finset.sum_eq_zero fun b _ ↦ by
        have hne : a' ≠ a := fun h ↦ ha (h ▸ ha')
        simp [hne]
  have hsnd_eq : Rw.mapDomain (fun s ↦ s.1.2) = Q.weights := by
    ext b
    rw [Finsupp.mapDomain, Finsupp.sum_apply]
    have hmul : (Rw.sum fun s r ↦ Finsupp.single s.1.2 r b) =
        Rw.sum fun s r ↦ r * if s.1.2 = b then (1 : ℝ) else 0 := by
      refine Finsupp.sum_congr fun s _ ↦ ?_
      by_cases h : s.1.2 = b <;> simp [h]
    rw [hmul, hsum_sub]
    dsimp only [supFilt]
    rw [Finset.sum_filter, Finset.sum_product_right]
    by_cases hb : b ∈ Q.weights.support
    · have hmne : M.weights (g b) ≠ 0 := hM_ne_of_Q b (Finsupp.mem_support_iff.1 hb)
      rw [Finset.sum_eq_single b]
      · trans ∑ a ∈ P.weights.support,
            if f a = g b then P.weights a * Q.weights b / M.weights (g b) else 0
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases hfg_ab : f a = g b
          · simp only [hfg_ab, ↓reduceDIte, ↓reduceIte, hmne, mul_one]
          · simp [hfg_ab]
        · have hpull : (∑ a ∈ P.weights.support,
              if f a = g b then P.weights a * Q.weights b / M.weights (g b) else 0) =
              (Q.weights b / M.weights (g b)) *
                ∑ a ∈ P.weights.support, if f a = g b then P.weights a else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            split_ifs
            · ring
            · rw [mul_zero]
          rw [hpull, ← hM_P (g b), div_mul_cancel₀ _ hmne]
      · intro b' _ hb'
        exact Finset.sum_eq_zero fun a _ ↦ by simp [hb']
      · intro hnb; exact absurd hb hnb
    · rw [Finsupp.notMem_support_iff.1 hb]
      exact Finset.sum_eq_zero fun b' hb' ↦ Finset.sum_eq_zero fun a _ ↦ by
        have hne : b' ≠ b := fun h ↦ hb (h ▸ hb')
        simp [hne]
  have htot : Rw.sum (fun _ r ↦ r) = 1 := by
    have hs : (Rw.mapDomain (fun s ↦ s.1.1)).sum (fun _ r ↦ r) = Rw.sum (fun _ r ↦ r) := by
      rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    rw [← hs, hfst_eq, P.total]
  exact ⟨⟨Rw, hRw_nn, htot⟩, by apply StdSimplex.ext; exact hfst_eq,
    by apply StdSimplex.ext; exact hsnd_eq⟩

/-- Cone-level noncontextuality characterization on $\Sigma X$: $p$ is noncontextual if and only
if its restrictions to the two cones lift via $\Theta$ to distributions with matching
restrictions along $i \colon X \hookrightarrow CX$. -/
theorem isNoncontextual_susp_iff_cone {X : SSet.{0}} (m : ℕ)
    (p : sDist (suspSSet X) (deltaZMod m)) :
    IsNoncontextual p ↔
      ∃ Q₁ Q₂ : StdSimplex ℝ (coneSSet X ⟶ deltaZMod m),
        thetaMap (coneSSet X) (deltaZMod m) Q₁ = pullbackMeas (suspInl X) (deltaZMod m) p ∧
          thetaMap (coneSSet X) (deltaZMod m) Q₂ = pullbackMeas (suspInr X) (deltaZMod m) p ∧
          Q₁.map (fun φ : coneSSet X ⟶ deltaZMod m ↦ coneIncl X ≫ φ) =
            Q₂.map (fun φ : coneSSet X ⟶ deltaZMod m ↦ coneIncl X ≫ φ) := by
  rw [isNoncontextual_iff]
  constructor
  · rintro ⟨P, rfl⟩
    refine ⟨P.map (fun φ ↦ suspInl X ≫ φ), P.map (fun φ ↦ suspInr X ≫ φ), ?_, ?_, ?_⟩
    · have h := DFunLike.congr_fun (pullbackMeas_comp_thetaMap (suspInl X) (deltaZMod m)) P
      simpa [ConvexSpace.AffineMap.comp_apply, StdSimplex.coe_affineMap] using h.symm
    · have h := DFunLike.congr_fun (pullbackMeas_comp_thetaMap (suspInr X) (deltaZMod m)) P
      simpa [ConvexSpace.AffineMap.comp_apply, StdSimplex.coe_affineMap] using h.symm
    · rw [StdSimplex.map_map, StdSimplex.map_map]
      congr 1
      funext φ
      simp only [← Category.assoc, susp_condition]
  · rintro ⟨Q₁, Q₂, hQ₁, hQ₂, hmatch⟩
    obtain ⟨R, hR₁, hR₂⟩ := exists_coupling_of_map_eq
      (fun φ : coneSSet X ⟶ deltaZMod m ↦ coneIncl X ≫ φ)
      (fun φ : coneSSet X ⟶ deltaZMod m ↦ coneIncl X ≫ φ) Q₁ Q₂ hmatch
    refine ⟨R.map (suspHomPairEquiv X (deltaZMod m)).symm, sDist_susp_ext ?_ ?_⟩
    · have h := DFunLike.congr_fun (pullbackMeas_comp_thetaMap (suspInl X) (deltaZMod m))
        (R.map (suspHomPairEquiv X (deltaZMod m)).symm)
      simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
        StdSimplex.coe_affineMap, StdSimplex.map_map] at h
      have hmap : StdSimplex.map
          (fun x ↦ suspInl X ≫ (suspHomPairEquiv X (deltaZMod m)).symm x) R =
          StdSimplex.map (fun s ↦ s.1.1) R :=
        congrArg (fun f ↦ StdSimplex.map f R) (funext fun s ↦ suspInl_comp_suspDesc _ _ _)
      rw [h, hmap, hR₁, hQ₁]
    · have h := DFunLike.congr_fun (pullbackMeas_comp_thetaMap (suspInr X) (deltaZMod m))
        (R.map (suspHomPairEquiv X (deltaZMod m)).symm)
      simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
        StdSimplex.coe_affineMap, StdSimplex.map_map] at h
      have hmap : StdSimplex.map
          (fun x ↦ suspInr X ≫ (suspHomPairEquiv X (deltaZMod m)).symm x) R =
          StdSimplex.map (fun s ↦ s.1.2) R :=
        congrArg (fun f ↦ StdSimplex.map f R) (funext fun s ↦ suspInr_comp_suspDesc _ _ _)
      rw [h, hmap, hR₂, hQ₂]

/-- Join-level characterization of noncontextuality on $(\Sigma X, \Delta_{\mathbb{Z}_m})$:
$p$ is noncontextual iff its up- and down-cone join projections lift along $\Theta$ with
matching base-descended distributions. -/
theorem isNoncontextual_susp_iff_join {X : SSet.{0}} (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] (p : sDist (suspSSet X) (deltaZMod m)) :
    IsNoncontextual p ↔
      ∃ Zup Zdown : ConvexJoin fun _ : ZMod m ↦ StdSimplex ℝ (X ⟶ deltaZMod m),
        ConvexJoin.map (fun _ : ZMod m ↦ thetaMap X (deltaZMod m)) Zup =
          suspConeInlProj X hX m p ∧
        ConvexJoin.map (fun _ : ZMod m ↦ thetaMap X (deltaZMod m)) Zdown =
          suspConeInrProj X hX m p ∧
        convexJoinHomIdDesc X m Zup = convexJoinHomIdDesc X m Zdown := by
  rw [isNoncontextual_susp_iff_cone]
  constructor
  · rintro ⟨Q₁, Q₂, hQ₁, hQ₂, hmatch⟩
    refine ⟨coneHomStdSimplexJoinEquiv X hX m Q₁, coneHomStdSimplexJoinEquiv X hX m Q₂,
      ?_, ?_, ?_⟩
    · have h := DFunLike.congr_fun (coneSDistEquiv_comp_thetaMap X hX m) Q₁
      simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
        ConvexEquiv.toAffineMap_apply] at h
      rw [← h, hQ₁, suspConeInlProj_apply]
    · have h := DFunLike.congr_fun (coneSDistEquiv_comp_thetaMap X hX m) Q₂
      simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
        ConvexEquiv.toAffineMap_apply] at h
      rw [← h, hQ₂, suspConeInrProj_apply]
    · have h1 := DFunLike.congr_fun
        (convexJoinHomIdDesc_comp_coneHomStdSimplexJoinEquiv X hX m) Q₁
      have h2 := DFunLike.congr_fun
        (convexJoinHomIdDesc_comp_coneHomStdSimplexJoinEquiv X hX m) Q₂
      simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
        ConvexEquiv.toAffineMap_apply, StdSimplex.coe_affineMap] at h1 h2
      exact h1.trans (hmatch.trans h2.symm)
  · rintro ⟨Zup, Zdown, hup, hdown, hmatch⟩
    refine ⟨(coneHomStdSimplexJoinEquiv X hX m).symm Zup,
      (coneHomStdSimplexJoinEquiv X hX m).symm Zdown, ?_, ?_, ?_⟩
    · have h := DFunLike.congr_fun (thetaMap_coneBeta_comm X hX m) Zup
      simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
        ConvexEquiv.toAffineMap_apply] at h
      rw [← h, hup, suspConeInlProj_apply, ConvexEquiv.symm_apply_apply]
    · have h := DFunLike.congr_fun (thetaMap_coneBeta_comm X hX m) Zdown
      simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
        ConvexEquiv.toAffineMap_apply] at h
      rw [← h, hdown, suspConeInrProj_apply, ConvexEquiv.symm_apply_apply]
    · have h1 := DFunLike.congr_fun
        (pullbackMeas_coneIncl_hom_comp_coneHomStdSimplexJoinEquiv_symm X hX m) Zup
      have h2 := DFunLike.congr_fun
        (pullbackMeas_coneIncl_hom_comp_coneHomStdSimplexJoinEquiv_symm X hX m) Zdown
      simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
        ConvexEquiv.toAffineMap_apply, StdSimplex.coe_affineMap,
        ← convexJoinHomIdDesc_def] at h1 h2
      exact h1.trans (hmatch.trans h2.symm)

/-- Weight simplex $(\lambda_j)_{j \in \mathbb{Z}_m} \in D(\mathbb{Z}_m)$ extracted from an
element of the $m$-fold join $\bigstar_{j \in \mathbb{Z}_m} A$. -/
noncomputable def joinWeightsSimplex {A : Type*} (m : ℕ) [NeZero m]
    (z : ConvexJoin fun _ : ZMod m ↦ A) : StdSimplex ℝ (ZMod m) where
  weights := Finsupp.onFinset Finset.univ (fun j ↦ (z.comp j).weight)
    (fun _ _ ↦ Finset.mem_univ _)
  nonneg j := (z.comp j).weight_nonneg
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact z.sum_weights

@[simp]
theorem joinWeightsSimplex_weights {A : Type*} (m : ℕ) [NeZero m]
    (z : ConvexJoin fun _ : ZMod m ↦ A) (j : ZMod m) :
    (joinWeightsSimplex m z).weights j = (z.comp j).weight := by rfl

private lemma convexJoinIdDesc_eq_iConvexComb_of_map {X : SSet.{0}} (m : ℕ) [NeZero m]
    (Z : ConvexJoin fun _ : ZMod m ↦ StdSimplex ℝ (X ⟶ deltaZMod m))
    (Q : ZMod m → StdSimplex ℝ (X ⟶ deltaZMod m))
    (hQ : ∀ j Qj, (Z.comp j).val = some Qj → Q j = Qj) :
    convexJoinHomIdDesc X m Z = iConvexComb (joinWeightsSimplex m Z) Q := by
  classical
  have hZ : Z = iConvexComb Z.activeSimplex
      (fun s ↦ ConvexJoin.kappa _ s.1 ((Z.comp s.1).val.get s.2)) :=
    ConvexJoin.eq_iConvexComb_kappa Z
  conv_lhs => rw [hZ, (convexJoinHomIdDesc X m).isAffineMap.map_iConvexComb]
  have hkappa : ∀ s : {i : ZMod m // (Z.comp i).val.isSome},
      ((convexJoinHomIdDesc X m) ∘
        fun s : {i : ZMod m // (Z.comp i).val.isSome} ↦
          ConvexJoin.kappa (fun _ : ZMod m ↦ StdSimplex ℝ (X ⟶ deltaZMod m)) s.1
            ((Z.comp s.1).val.get s.2)) s = (Z.comp s.1).val.get s.2 :=
    fun s ↦ convexJoinHomIdDesc_kappa X m s.1 _
  rw [iConvexComb_congr fun s _ ↦ hkappa s]
  have hweights : ∀ {ι : Type} (w : StdSimplex ℝ ι)
      (f : ι → StdSimplex ℝ (X ⟶ deltaZMod m)) (φ : X ⟶ deltaZMod m),
      (iConvexComb w f).weights φ = w.weights.sum (fun i r ↦ r * (f i).weights φ) :=
    fun w f φ ↦ by
      rw [iConvexComb, StdSimplex.weights_sConvexComb, StdSimplex.weights_map,
        Finsupp.sum_mapDomain_index (fun d ↦ zero_smul ℝ d.weights)
          (fun d r₁ r₂ ↦ add_smul r₁ r₂ d.weights), Finsupp.sum_apply]
      rfl
  apply StdSimplex.ext; ext φ
  rw [hweights, hweights, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _),
    Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
  simp only [ConvexJoin.activeSimplex_weights_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : ZMod m ↦ (Z.comp j).val.isSome)]
  have hzero : ∑ j ∈ Finset.univ.filter (fun j : ZMod m ↦ ¬ (Z.comp j).val.isSome),
      (joinWeightsSimplex m Z).weights j * (Q j).weights φ = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hw0 : (Z.comp j).weight = 0 := by
        by_contra hne
        exact (Finset.mem_filter.1 hj).2 ((Z.comp j).weight_ne_zero_iff.1 hne)
      rw [joinWeightsSimplex_weights, hw0, zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_nbij Subtype.val
    (fun s _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, s.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.1 hj).2⟩, Finset.mem_univ _, rfl⟩)
    (fun s _ ↦ ?_)
  rw [hQ s.1 _ (Option.some_get s.2).symm, joinWeightsSimplex_weights]

/-- Explicit weight-and-component characterization of noncontextuality on $(\Sigma X,
\Delta_{\mathbb{Z}_m})$: $p$ is noncontextual iff there exist $Q^{\mathrm{up},j},
Q^{\mathrm{down},j} \in D(\mathbf{sSet}(X, \Delta_{\mathbb{Z}_m}))$ lifting every active
component $p^{\mathrm{up},j}$, $p^{\mathrm{down},j}$ via $\Theta$ and matching convex
combinations $\sum_j \lambda_j Q^{\mathrm{up},j} = \sum_j \mu_j Q^{\mathrm{down},j}$. -/
theorem isNoncontextual_susp_iff {X : SSet.{0}} (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] (p : sDist (suspSSet X) (deltaZMod m)) :
    IsNoncontextual p ↔
      ∃ Qup Qdown : ZMod m → StdSimplex ℝ (X ⟶ deltaZMod m),
        (∀ (j : ZMod m) (q : sDist X (deltaZMod m)),
          ((suspConeInlProj X hX m p).comp j).val = some q →
          thetaMap X (deltaZMod m) (Qup j) = q) ∧
        (∀ (j : ZMod m) (q : sDist X (deltaZMod m)),
          ((suspConeInrProj X hX m p).comp j).val = some q →
          thetaMap X (deltaZMod m) (Qdown j) = q) ∧
        iConvexComb (joinWeightsSimplex m (suspConeInlProj X hX m p)) Qup =
          iConvexComb (joinWeightsSimplex m (suspConeInrProj X hX m p)) Qdown := by
  classical
  let zup := suspConeInlProj X hX m p
  let zdown := suspConeInrProj X hX m p
  rw [isNoncontextual_susp_iff_join hX m p]
  constructor
  · rintro ⟨Zup, Zdown, hup, hdown, hmatch⟩
    let Q₀ : StdSimplex ℝ (X ⟶ deltaZMod m) := StdSimplex.single (sMapZero X m)
    let Qup : ZMod m → StdSimplex ℝ (X ⟶ deltaZMod m) := fun j ↦
      if hj : (Zup.comp j).val.isSome then (Zup.comp j).val.get hj else Q₀
    let Qdown : ZMod m → StdSimplex ℝ (X ⟶ deltaZMod m) := fun j ↦
      if hj : (Zdown.comp j).val.isSome then (Zdown.comp j).val.get hj else Q₀
    refine ⟨Qup, Qdown, ?_, ?_, ?_⟩
    · intro j q hq
      have hcomp := congrArg (fun z : ConvexJoin fun _ : ZMod m ↦ sDist X (deltaZMod m) ↦
        (z.comp j).val) hup
      rw [hq, ConvexJoin.comp_map_apply, PointedConvex.map_val, Option.map_eq_some_iff] at hcomp
      rcases hcomp with ⟨Qj, hQj_val, hQj_eq⟩
      have hj : (Zup.comp j).val.isSome := by rw [hQj_val]; rfl
      have hget : Qup j = Qj := by
        simp only [Qup, hj, ↓reduceDIte]
        exact Option.some.inj (by rw [Option.some_get, hQj_val])
      exact hget ▸ hQj_eq
    · intro j q hq
      have hcomp := congrArg (fun z : ConvexJoin fun _ : ZMod m ↦ sDist X (deltaZMod m) ↦
        (z.comp j).val) hdown
      rw [hq, ConvexJoin.comp_map_apply, PointedConvex.map_val, Option.map_eq_some_iff] at hcomp
      rcases hcomp with ⟨Qj, hQj_val, hQj_eq⟩
      have hj : (Zdown.comp j).val.isSome := by rw [hQj_val]; rfl
      have hget : Qdown j = Qj := by
        simp only [Qdown, hj, ↓reduceDIte]
        exact Option.some.inj (by rw [Option.some_get, hQj_val])
      exact hget ▸ hQj_eq
    · have hw_up : joinWeightsSimplex m Zup = joinWeightsSimplex m zup := by
        apply StdSimplex.ext; ext j
        have hcomp := congrArg (fun z : ConvexJoin fun _ : ZMod m ↦ sDist X (deltaZMod m) ↦
          (z.comp j).weight) hup
        rw [ConvexJoin.comp_map_apply, PointedConvex.map_weight] at hcomp
        exact hcomp
      have hw_down : joinWeightsSimplex m Zdown = joinWeightsSimplex m zdown := by
        apply StdSimplex.ext; ext j
        have hcomp := congrArg (fun z : ConvexJoin fun _ : ZMod m ↦ sDist X (deltaZMod m) ↦
          (z.comp j).weight) hdown
        rw [ConvexJoin.comp_map_apply, PointedConvex.map_weight] at hcomp
        exact hcomp
      rw [← hw_up, ← hw_down, ← convexJoinIdDesc_eq_iConvexComb_of_map m Zup Qup,
        ← convexJoinIdDesc_eq_iConvexComb_of_map m Zdown Qdown, hmatch]
      · intro j Qj hQj
        have hj : (Zdown.comp j).val.isSome := by rw [hQj]; rfl
        simp only [Qdown, hj, ↓reduceDIte]
        exact Option.some.inj (by rw [Option.some_get, hQj])
      · intro j Qj hQj
        have hj : (Zup.comp j).val.isSome := by rw [hQj]; rfl
        simp only [Qup, hj, ↓reduceDIte]
        exact Option.some.inj (by rw [Option.some_get, hQj])
  · rintro ⟨Qup, Qdown, hup, hdown, hmatch⟩
    let Zup : ConvexJoin fun _ : ZMod m ↦ StdSimplex ℝ (X ⟶ deltaZMod m) :=
      { comp := fun j ↦ PointedConvex.ofOption (zup.comp j).weight (zup.comp j).weight_nonneg
          (zup.comp j).weight_le_one (fun _ ↦ Qup j)
        sum_weights := by simp [PointedConvex.ofOption_weight, zup.sum_weights] }
    let Zdown : ConvexJoin fun _ : ZMod m ↦ StdSimplex ℝ (X ⟶ deltaZMod m) :=
      { comp := fun j ↦ PointedConvex.ofOption (zdown.comp j).weight (zdown.comp j).weight_nonneg
          (zdown.comp j).weight_le_one (fun _ ↦ Qdown j)
        sum_weights := by simp [PointedConvex.ofOption_weight, zdown.sum_weights] }
    refine ⟨Zup, Zdown, ?_, ?_, ?_⟩
    · apply ConvexJoin.ext; funext j
      rw [ConvexJoin.comp_map_apply]
      refine PointedConvex.ext (by
          rw [PointedConvex.map_weight]
          exact PointedConvex.ofOption_weight _ _ _ _) ?_
      rw [PointedConvex.map_val]
      by_cases hw : (zup.comp j).weight = 0
      · change (PointedConvex.ofOption _ _ _ _).val.map _ = _
        rw [PointedConvex.ofOption_val_of_eq_zero _ _ _ hw, Option.map_none,
          (zup.comp j).weight_eq_zero_iff.1 hw]
      · change (PointedConvex.ofOption _ _ _ _).val.map _ = _
        rw [PointedConvex.ofOption_val_of_ne_zero _ _ _ hw, Option.map_some,
          hup j _ ((zup.comp j).val_eq_some_get hw), (zup.comp j).val_eq_some_get hw]
    · apply ConvexJoin.ext; funext j
      rw [ConvexJoin.comp_map_apply]
      refine PointedConvex.ext (by
          rw [PointedConvex.map_weight]
          exact PointedConvex.ofOption_weight _ _ _ _) ?_
      rw [PointedConvex.map_val]
      by_cases hw : (zdown.comp j).weight = 0
      · change (PointedConvex.ofOption _ _ _ _).val.map _ = _
        rw [PointedConvex.ofOption_val_of_eq_zero _ _ _ hw, Option.map_none,
          (zdown.comp j).weight_eq_zero_iff.1 hw]
      · change (PointedConvex.ofOption _ _ _ _).val.map _ = _
        rw [PointedConvex.ofOption_val_of_ne_zero _ _ _ hw, Option.map_some,
          hdown j _ ((zdown.comp j).val_eq_some_get hw), (zdown.comp j).val_eq_some_get hw]
    · have hw_up : joinWeightsSimplex m Zup = joinWeightsSimplex m zup := by
        apply StdSimplex.ext; ext j
        rw [joinWeightsSimplex_weights, joinWeightsSimplex_weights]
        exact PointedConvex.ofOption_weight _ _ _ _
      have hw_down : joinWeightsSimplex m Zdown = joinWeightsSimplex m zdown := by
        apply StdSimplex.ext; ext j
        rw [joinWeightsSimplex_weights, joinWeightsSimplex_weights]
        exact PointedConvex.ofOption_weight _ _ _ _
      rw [convexJoinIdDesc_eq_iConvexComb_of_map m Zup Qup,
        convexJoinIdDesc_eq_iConvexComb_of_map m Zdown Qdown, hw_up, hw_down, hmatch]
      · intro j Qj hQj
        by_cases hw : (zdown.comp j).weight = 0
        · change (PointedConvex.ofOption _ _ _ _).val = some Qj at hQj
          rw [PointedConvex.ofOption_val_of_eq_zero _ _ _ hw] at hQj
          cases hQj
        · change (PointedConvex.ofOption _ _ _ _).val = some Qj at hQj
          rw [PointedConvex.ofOption_val_of_ne_zero _ _ _ hw] at hQj
          exact Option.some.inj hQj
      · intro j Qj hQj
        by_cases hw : (zup.comp j).weight = 0
        · change (PointedConvex.ofOption _ _ _ _).val = some Qj at hQj
          rw [PointedConvex.ofOption_val_of_eq_zero _ _ _ hw] at hQj
          cases hQj
        · change (PointedConvex.ofOption _ _ _ _).val = some Qj at hQj
          rw [PointedConvex.ofOption_val_of_ne_zero _ _ _ hw] at hQj
          exact Option.some.inj hQj

/-- Noncontextuality characterization specialized to `suspMkComb` (`rem:distinsuspen`, Prop 5.4). -/
theorem isNoncontextual_suspMkComb_iff {X : SSet.{0}} (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] (wup wdown : StdSimplex ℝ (ZMod m))
    (pup pdown : ZMod m → sDist X (deltaZMod m))
    (h : iConvexComb wup pup = iConvexComb wdown pdown) :
    IsNoncontextual (suspMkComb hX m wup wdown pup pdown h) ↔
      ∃ Qup Qdown : ZMod m → StdSimplex ℝ (X ⟶ deltaZMod m),
        (∀ j : ZMod m, wup.weights j ≠ 0 → thetaMap X (deltaZMod m) (Qup j) = pup j) ∧
        (∀ j : ZMod m, wdown.weights j ≠ 0 → thetaMap X (deltaZMod m) (Qdown j) = pdown j) ∧
        iConvexComb wup Qup = iConvexComb wdown Qdown := by
  rw [isNoncontextual_susp_iff hX m]
  have hw_up : joinWeightsSimplex m
      (suspConeInlProj X hX m (suspMkComb hX m wup wdown pup pdown h)) = wup := by
    apply StdSimplex.ext; ext j
    rw [joinWeightsSimplex_weights, suspConeInlProj_suspMkComb_comp, PointedConvex.ofOption_weight]
  have hw_down : joinWeightsSimplex m
      (suspConeInrProj X hX m (suspMkComb hX m wup wdown pup pdown h)) = wdown := by
    apply StdSimplex.ext; ext j
    rw [joinWeightsSimplex_weights, suspConeInrProj_suspMkComb_comp, PointedConvex.ofOption_weight]
  rw [hw_up, hw_down]
  have hiff_up : ∀ (Q : ZMod m → StdSimplex ℝ (X ⟶ deltaZMod m)),
      (∀ j q, ((suspConeInlProj X hX m (suspMkComb hX m wup wdown pup pdown h)).comp j).val =
        some q → thetaMap X (deltaZMod m) (Q j) = q) ↔
      (∀ j, wup.weights j ≠ 0 → thetaMap X (deltaZMod m) (Q j) = pup j) := fun Q ↦ by
    constructor
    · intro hq j hw
      refine hq j (pup j) ?_
      rw [suspConeInlProj_suspMkComb_comp, PointedConvex.ofOption_val_of_ne_zero _ _ _ hw]
    · intro hq j q hval
      rw [suspConeInlProj_suspMkComb_comp] at hval
      by_cases hw : wup.weights j = 0
      · rw [PointedConvex.ofOption_val_of_eq_zero _ _ _ hw] at hval; cases hval
      · rw [PointedConvex.ofOption_val_of_ne_zero _ _ _ hw] at hval
        exact (Option.some.inj hval) ▸ hq j hw
  have hiff_down : ∀ (Q : ZMod m → StdSimplex ℝ (X ⟶ deltaZMod m)),
      (∀ j q, ((suspConeInrProj X hX m (suspMkComb hX m wup wdown pup pdown h)).comp j).val =
        some q → thetaMap X (deltaZMod m) (Q j) = q) ↔
      (∀ j, wdown.weights j ≠ 0 → thetaMap X (deltaZMod m) (Q j) = pdown j) := fun Q ↦ by
    constructor
    · intro hq j hw
      refine hq j (pdown j) ?_
      rw [suspConeInrProj_suspMkComb_comp, PointedConvex.ofOption_val_of_ne_zero _ _ _ hw]
    · intro hq j q hval
      rw [suspConeInrProj_suspMkComb_comp] at hval
      by_cases hw : wdown.weights j = 0
      · rw [PointedConvex.ofOption_val_of_eq_zero _ _ _ hw] at hval; cases hval
      · rw [PointedConvex.ofOption_val_of_ne_zero _ _ _ hw] at hval
        exact (Option.some.inj hval) ▸ hq j hw
  simp_rw [hiff_up, hiff_down]

/-! ### 2. Vertex Characterization on Suspensions -/

private noncomputable def pullbackMeasEquivOfIso {X X' Y : SSet.{0}} (g : X ⟶ X') [IsIso g] :
    ConvexEquiv (sDist X' Y) (sDist X Y) where
  toFun := pullbackMeas g Y
  invFun := pullbackMeas (inv g) Y
  left_inv p := by
    rw [pullbackMeas_apply, pullbackMeas_apply, ← Category.assoc, IsIso.inv_hom_id,
      Category.id_comp]
  right_inv q := by
    rw [pullbackMeas_apply, pullbackMeas_apply, ← Category.assoc, IsIso.hom_inv_id,
      Category.id_comp]
  isAffineMap_toFun := (pullbackMeas g Y).isAffineMap

private lemma supportLe_pullbackMeas_iff_of_isIso {X X' Y : SSet.{0}} (g : X ⟶ X') [IsIso g]
    (q p : sDist X' Y) :
    SupportLe (pullbackMeas g Y q) (pullbackMeas g Y p) ↔ SupportLe q p := by
  have heq : ∀ (r : sDist X' Y) (n : ℕ) (x : X _⦋n⦌) (y : Y _⦋n⦌),
      ((pullbackMeas g Y r).app (op ⦋n⦌) x).weights y =
        (r.app (op ⦋n⦌) (g.app (op ⦋n⦌) x)).weights y := fun r _ _ _ ↦ by
    rw [pullbackMeas_apply]; rfl
  rw [supportLe_iff, supportLe_iff]
  constructor
  · intro h n x' y hx'
    let x : X _⦋n⦌ := (inv g).app (op ⦋n⦌) x'
    have hgx : g.app (op ⦋n⦌) x = x' :=
      congrArg (fun k : X' ⟶ X' ↦ k.app (op ⦋n⦌) x') (IsIso.inv_hom_id g)
    have h1 := h n x y (by rw [heq, hgx]; exact hx')
    rwa [heq, hgx] at h1
  · intro h n x y hx
    rw [heq] at hx ⊢
    exact h n (g.app (op ⦋n⦌) x) y hx

private lemma mem_convHull_vsupp_pullbackMeas_iff {X X' Y : SSet.{0}} (g : X ⟶ X') [IsIso g]
    (q p : sDist X' Y) :
    pullbackMeas g Y q ∈ convHull (Vsupp (pullbackMeas g Y p)) ↔ q ∈ convHull (Vsupp p) := by
  let e := pullbackMeasEquivOfIso (Y := Y) g
  have hvsupp : Vsupp (pullbackMeas g Y p) = e '' Vsupp p := by
    ext r
    simp only [mem_vsupp_iff, Set.mem_image]
    constructor
    · rintro ⟨hv, hle⟩
      refine ⟨e.symm r, ⟨?_, ?_⟩, e.apply_symm_apply' r⟩
      · exact (e.isVertex_iff (e.symm r)).1 (by rwa [e.apply_symm_apply'])
      · rw [← supportLe_pullbackMeas_iff_of_isIso g]
        change SupportLe (e (e.symm r)) (e p)
        rwa [e.apply_symm_apply']
    · rintro ⟨r₀, ⟨hv₀, hle₀⟩, rfl⟩
      exact ⟨(e.isVertex_iff r₀).2 hv₀, (supportLe_pullbackMeas_iff_of_isIso g r₀ p).2 hle₀⟩
  rw [hvsupp]
  constructor
  · intro hmem
    rw [mem_convHull_iff] at hmem ⊢
    rcases hmem with ⟨w, hw⟩
    refine ⟨w.map (fun s : ↥(e '' Vsupp p) ↦
        ⟨e.symm s.1, by
          rcases s.2 with ⟨r₀, hr₀, hr₀_eq⟩
          have heq : e.symm s.1 = r₀ := by rw [← hr₀_eq, e.symm_apply_apply]
          rwa [heq]⟩), ?_⟩
    apply e.toEquiv.injective
    change e (iConvexComb (w.map _) _) = e q
    rw [e.map_iConvexComb, iConvexComb_map]
    refine Eq.trans ?_ hw
    exact iConvexComb_congr fun s _ ↦ e.apply_symm_apply' s.1
  · intro hmem
    rw [mem_convHull_iff] at hmem ⊢
    rcases hmem with ⟨w, hw⟩
    refine ⟨w.map (fun s : ↥(Vsupp p) ↦ ⟨e s.1, Set.mem_image_of_mem e s.2⟩), ?_⟩
    rw [iConvexComb_map]
    change iConvexComb w (fun s ↦ e s.1) = e q
    rw [← e.map_iConvexComb, hw]

private lemma pullbackMeas_toRange_restrictSDist {X Z Y : SSet.{0}} (f : X ⟶ Z)
    (p : sDist Z Y) :
    pullbackMeas (SSet.Subcomplex.toRange f) Y (restrictSDist (SSet.Subcomplex.range f) p) =
      pullbackMeas f Y p := by
  rw [restrictSDist_apply, pullbackMeas_apply, pullbackMeas_apply, ← Category.assoc,
    SSet.Subcomplex.toRange_ι]

/-- Vertex uniqueness characterization on a suspension scenario:
for finitely generated $X$, a distribution $p \in \mathrm{sDist}(\Sigma X, \Delta_{\mathbb{Z}_m})$
is a vertex if and only if it is uniquely determined by
$s_1^*(q) \in \mathrm{conv}(\mathrm{Vsupp}(s_1^*(p)))$ and
$s_2^*(q) \in \mathrm{conv}(\mathrm{Vsupp}(s_2^*(p)))$. -/
theorem isVertex_susp_iff_unique {X : SSet.{0}} (hX : IsFinitelyGeneratedSSet X)
    (m : ℕ) [NeZero m] (p : sDist (suspSSet X) (deltaZMod m)) :
    IsVertex p ↔
      ∀ q : sDist (suspSSet X) (deltaZMod m),
        pullbackMeas (suspInl X) (deltaZMod m) q ∈
          convHull (Vsupp (pullbackMeas (suspInl X) (deltaZMod m) p)) →
        pullbackMeas (suspInr X) (deltaZMod m) q ∈
          convHull (Vsupp (pullbackMeas (suspInr X) (deltaZMod m) p)) →
        q = p := by
  have hS : IsFinitelyGeneratedSSet (suspSSet X) := isFinitelyGeneratedSSet_suspSSet hX
  let A := SSet.Subcomplex.range (suspInl X)
  let B := SSet.Subcomplex.range (suspInr X)
  have hXfin : (suspSSet X).Finite := (isFinitelyGeneratedSSet_iff_finite _).1 hS
  have hA : IsFinitelyGeneratedSSet A := (isFinitelyGeneratedSSet_iff_finite A).2 inferInstance
  have hB : IsFinitelyGeneratedSSet B := (isFinitelyGeneratedSSet_iff_finite B).2 inferInstance
  rw [isVertex_iff_unique_of_union hS A B (susp_range_sup_eq_top X) m p]
  have hself : restrictSDist A p ∈ convHull (Vsupp (restrictSDist A p)) ∧
      restrictSDist B p ∈ convHull (Vsupp (restrictSDist B p)) :=
    ⟨self_mem_convHull_vsupp hA m _, self_mem_convHull_vsupp hB m _⟩
  have hiffA : ∀ q : sDist (suspSSet X) (deltaZMod m),
      restrictSDist A q ∈ convHull (Vsupp (restrictSDist A p)) ↔
        pullbackMeas (suspInl X) (deltaZMod m) q ∈
          convHull (Vsupp (pullbackMeas (suspInl X) (deltaZMod m) p)) := fun q ↦ by
    have h1 := mem_convHull_vsupp_pullbackMeas_iff (Y := deltaZMod m)
      (SSet.Subcomplex.toRange (suspInl X)) (restrictSDist A q) (restrictSDist A p)
    rw [pullbackMeas_toRange_restrictSDist, pullbackMeas_toRange_restrictSDist] at h1
    exact h1.symm
  have hiffB : ∀ q : sDist (suspSSet X) (deltaZMod m),
      restrictSDist B q ∈ convHull (Vsupp (restrictSDist B p)) ↔
        pullbackMeas (suspInr X) (deltaZMod m) q ∈
          convHull (Vsupp (pullbackMeas (suspInr X) (deltaZMod m) p)) := fun q ↦ by
    have h1 := mem_convHull_vsupp_pullbackMeas_iff (Y := deltaZMod m)
      (SSet.Subcomplex.toRange (suspInr X)) (restrictSDist B q) (restrictSDist B p)
    rw [pullbackMeas_toRange_restrictSDist, pullbackMeas_toRange_restrictSDist] at h1
    exact h1.symm
  simp only [hself, true_and, hiffA, hiffB]

/-- Cone-pair form of `isVertex_susp_iff_unique`: $p$ is a vertex iff every pair $(p', p'')$
in the convex hulls of the up- and down-cone vertex supports with $i^*(p') = i^*(p'')$ equals
the up- and down-cone restrictions of $p$. -/
theorem isVertex_susp_iff_cone_unique {X : SSet.{0}} (hX : IsFinitelyGeneratedSSet X)
    (m : ℕ) [NeZero m] (p : sDist (suspSSet X) (deltaZMod m)) :
    IsVertex p ↔
      ∀ p' p'' : sDist (coneSSet X) (deltaZMod m),
        p' ∈ convHull (Vsupp (pullbackMeas (suspInl X) (deltaZMod m) p)) →
        p'' ∈ convHull (Vsupp (pullbackMeas (suspInr X) (deltaZMod m) p)) →
        pullbackMeas (coneIncl X) (deltaZMod m) p' =
          pullbackMeas (coneIncl X) (deltaZMod m) p'' →
        p' = pullbackMeas (suspInl X) (deltaZMod m) p ∧
          p'' = pullbackMeas (suspInr X) (deltaZMod m) p := by
  rw [isVertex_susp_iff_unique hX m p]
  constructor
  · intro h p' p'' hp' hp'' hbase
    rw [pullbackMeas_apply, pullbackMeas_apply] at hbase
    let q : sDist (suspSSet X) (deltaZMod m) := suspDesc p' p'' hbase
    have hq_eq : q = p := h q
      (by simpa [q, pullbackMeas_apply] using hp')
      (by simpa [q, pullbackMeas_apply] using hp'')
    have hl : p' = pullbackMeas (suspInl X) (deltaZMod m) p := by
      have hc := congrArg (pullbackMeas (suspInl X) (deltaZMod m)) hq_eq
      simpa [q, pullbackMeas_apply] using hc
    have hr : p'' = pullbackMeas (suspInr X) (deltaZMod m) p := by
      have hc := congrArg (pullbackMeas (suspInr X) (deltaZMod m)) hq_eq
      simpa [q, pullbackMeas_apply] using hc
    exact ⟨hl, hr⟩
  · intro h q hq1 hq2
    have hbase :
        pullbackMeas (coneIncl X) (deltaZMod m) (pullbackMeas (suspInl X) (deltaZMod m) q) =
        pullbackMeas (coneIncl X) (deltaZMod m) (pullbackMeas (suspInr X) (deltaZMod m) q) := by
      simp only [pullbackMeas_apply, ← Category.assoc, susp_condition]
    obtain ⟨hl, hr⟩ := h _ _ hq1 hq2 hbase
    exact sDist_susp_ext hl hr

end Papers.arxiv_2412_10963
